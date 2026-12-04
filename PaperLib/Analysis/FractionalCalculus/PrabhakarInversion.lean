module

public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator

/-!
# Prabhakar Fractional Left and Right Inversion Theorems on Banach Spaces

Develops Banach-space left and right inversion theory for the left-sided Prabhakar fractional
integral $\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma$ and derivative
$\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma$ on open intervals $(a, b)$:
1. Compact-interval continuity of $\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f$ for $\mu \ge 1$
   and `IntervalIntegrable` $f$, together with higher-order fundamental theorem of calculus for
   integer-order Riemann–Liouville integrals on real Banach spaces.
2. **Prabhakar left inversion**:
   $(\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma \mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f)(x)
   = f(x)$ on $(a, b)$ for $\rho, \mu > 0$ and $f \in C((a, b), E) \cap L^1((a, b), E)$.
3. **Prabhakar right inversion**: for $m \ge 1$ and $m - 1 < \mu \le m$,
   $(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f)(x)
   = f(x) + \sum_{j = 0}^{m - 1} e_{\rho, \mu - j}^\gamma(\omega; x - a) \cdot c_j$ on $(a, b)$,
   together with its two-term specialization ($1 < \mu \le 2$), left-endpoint vanishing reduction
   on $[a, b]$, and classical pointwise-differentiability regularity bridge.
4. Non-vacuity evaluation and endpoint-sharpness witnesses.

## Main declarations

- `MeasureTheory.continuousOn_prabhakarIntegral_of_one_le`: compact-interval continuity of
  `prabhakarIntegral` for $\mu \ge 1$ and `IntervalIntegrable` $f$.
- `MeasureTheory.iteratedDeriv_riemannLiouvilleIntegral_succ`: iterated differentiation of
  integer-order `riemannLiouvilleIntegral` on $(a, b)$.
- `MeasureTheory.prabhakarDeriv_prabhakarIntegral_on_Ioo`: Banach-space Prabhakar left inversion.
- `MeasureTheory.exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum_tendsto`,
  `MeasureTheory.exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum`,
  `MeasureTheory.exists_prabhakarIntegral_prabhakarDeriv_two_eq`,
  `MeasureTheory.exists_prabhakarIntegral_prabhakarDeriv_two_eq_of_eq_zero_left`: Banach-space
  Prabhakar right inversion (with explicit right-hand limit traces), two-term specialization, and
  left-vanishing reduction on $[a, b]$.
- `MeasureTheory.contDiffOn_aux_prabhakarIntegral_iff`,
  `MeasureTheory.contDiffOn_aux_prabhakarIntegral_of_differentiableOn`,
  `MeasureTheory.exists_prabhakarIntegral_prabhakarDeriv_eq_sum_of_differentiableOn`: classical
  pointwise-differentiability regularity equivalence and right-inversion corollary.
- `MeasureTheory.prabhakarDeriv_prabhakarIntegral_const_one_witness`,
  `MeasureTheory.not_all_prabhakarDeriv_prabhakarIntegral_on_Icc`,
  `MeasureTheory.not_all_exists_prabhakarIntegral_prabhakarDeriv_on_Icc`: non-vacuity and
  left-endpoint sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace MeasureTheory

/-! ### Continuity for $\mu \ge 1$ and Integer-Order Riemann–Liouville FTC -/

section ContinuityAndIteratedFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\rho > 0$, $\mu \ge 1$, $a \le b$, and `IntervalIntegrable` $f : \mathbb{R} \to E$ on
$[a, b]$, $\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f$ is continuous on $[a, b]$. -/
theorem continuousOn_prabhakarIntegral_of_one_le {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 1 ≤ μ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (prabhakarIntegral ρ μ ω γ a f) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [continuousOn_singleton]
  have hf_int : IntegrableOn f (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf
  let k := Real.prabhakarKernel ρ μ ω γ
  have hk_Ici := Real.continuousOn_prabhakarKernel_Ici hρ hμ ω γ
  let kext : ℝ → ℝ := fun t ↦ k (max 0 t)
  have hkext : Continuous kext := hk_Ici.comp_continuous (continuous_const.max continuous_id)
    fun _ ↦ le_max_left _ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk_Ici.mono fun _ ht ↦ ht.1 : ContinuousOn k (Icc (0 : ℝ) (b + 1 - a)))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  let F : ℝ → ℝ → E := fun x u ↦ (Ioo a x).indicator (fun u ↦ kext (x - u) • f u) u
  have hcont : ∀ x₀ ∈ Icc a b, ContinuousAt (fun x ↦ ∫ u in Ioo a b, F x u) x₀ := by
    intro x₀ hx₀
    have hnhds : Ioo (a - 1) (b + 1) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by linarith [hx₀.1]) (by linarith [hx₀.2])
    refine continuousAt_of_dominated (bound := fun u ↦ M * ‖f u‖)
      (Eventually.of_forall fun x ↦
        (((hkext.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
          hf_int.1).indicator measurableSet_Ioo)
      (by
        filter_upwards [hnhds] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hux : u ∈ Ioo a x
        · have hmem : x - u ∈ Icc (0 : ℝ) (b + 1 - a) :=
            ⟨(sub_pos.mpr hux.2).le, by linarith [hu.1, hx.2]⟩
          simp only [F, indicator_of_mem hux, kext, max_eq_right hmem.1, norm_smul]
          exact mul_le_mul_of_nonneg_right (hM (x - u) hmem) (norm_nonneg _)
        · simp only [F, indicator_of_notMem hux, norm_zero]
          exact mul_nonneg hM_nn (norm_nonneg _))
      (hf_int.norm.const_mul M)
      (by
        have hne_ae : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_ae]
          with u hu hne
        rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
        · refine ((hkext.continuousAt.comp (f := fun x ↦ x - u)
            (continuousAt_id.sub continuousAt_const)).smul
              (continuousAt_const (y := f u))).congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with x hx
          exact (indicator_of_mem (s := Ioo a x) ⟨hu.1, mem_Ioi.mp hx⟩
            (fun v ↦ kext (x - v) • f v)).symm
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with x hx
          exact (indicator_of_notMem (fun h : u ∈ Ioo a x ↦ by linarith [h.2, mem_Iio.mp hx])
            (fun v ↦ kext (x - v) • f v)).symm)
  refine (continuousOn_of_forall_continuousAt hcont).congr fun x hx ↦ ?_
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2), prabhakarIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    simp [k, kext, max_eq_right (sub_pos.mpr hu.2).le]

private lemma continuousOn_riemannLiouvilleIntegral_nat_succ {k : ℕ} {a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a f) (Icc a b) := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact (continuousOn_prabhakarIntegral_of_one_le (ρ := 1) (ω := 0) (γ := 0) zero_lt_one hk1 hab
    hf).congr fun x _ ↦ (prabhakarIntegral_zero_gamma 1 _ 0 a f x).symm

private lemma hasDerivAt_rlIntegral_one [CompleteSpace E] {a b x : ℝ} {f : ℝ → E}
    (hx : x ∈ Ioo a b) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : IntervalIntegrable f volume a b) :
    HasDerivAt (riemannLiouvilleIntegral 1 a f) (f x) x := by
  have hf_ax : IntervalIntegrable f volume a x :=
    hf_int.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le (hx.1.trans hx.2).le]
      exact Icc_subset_Icc_right hx.2.le)
  have hd : HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hf_ax
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

/-- On a real Banach space $E$, for $n \in \mathbb{N}$, $f$ continuous on $(a, b)$ and
`IntervalIntegrable` on $[a, b]$, and $x \in (a, b)$,
$\frac{\mathrm{d}^{n + 1}}{\mathrm{d}x^{n + 1}} (I_{a^+}^{n + 1} f)(x) = f(x)$. -/
theorem iteratedDeriv_riemannLiouvilleIntegral_succ [CompleteSpace E] (n : ℕ) {a b x : ℝ}
    {f : ℝ → E} (hx : x ∈ Ioo a b) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : IntervalIntegrable f volume a b) :
    iteratedDeriv (n + 1) (riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) a f) x = f x := by
  induction n generalizing f with
  | zero =>
    simpa only [zero_add, Nat.cast_one, iteratedDeriv_one] using
      (hasDerivAt_rlIntegral_one hx hf_cont hf_int).deriv
  | succ n ih =>
    have hab : a ≤ b := (hx.1.trans hx.2).le
    let F : ℝ → E := riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) a f
    have hF_eq : F = prabhakarIntegral 1 ((n + 1 : ℕ) : ℝ) 0 0 a f :=
      funext fun y ↦ (prabhakarIntegral_zero_gamma 1 _ 0 a f y).symm
    have hF_cont : ContinuousOn F (Ioo a b) := by
      rw [hF_eq]
      exact continuousOn_prabhakarIntegral_Ioo zero_lt_one (by positivity) hf_cont hf_int
    have hF_int : IntervalIntegrable F volume a b := by
      rw [hF_eq]
      exact intervalIntegrable_prabhakarIntegral_of_intervalIntegrable zero_lt_one (by positivity)
        hab hf_int
    have hev : deriv (riemannLiouvilleIntegral ((n + 2 : ℕ) : ℝ) a f) =ᶠ[𝓝 x] F := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hev_y : riemannLiouvilleIntegral ((n + 2 : ℕ) : ℝ) a f =ᶠ[𝓝 y]
          riemannLiouvilleIntegral 1 a F := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
          (ρ := 1) (μ := 1) (ν := ((n + 1 : ℕ) : ℝ)) (ω := 0) (γ := 0) (σ := 0)
          zero_lt_one zero_lt_one (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
          hf_int (Ioo_subset_Icc_self hz)
        rw [add_zero, prabhakarIntegral_zero_gamma, prabhakarIntegral_zero_gamma] at hsemi
        have hexp : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [← hexp, ← hsemi, ← hF_eq]
      exact ((hasDerivAt_rlIntegral_one hy hF_cont hF_int).congr_of_eventuallyEq hev_y).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
    exact ih hf_cont hf_int

end ContinuityAndIteratedFTC

/-! ### Prabhakar Left Inversion Theorem -/

section LeftInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Prabhakar left inversion on $(a, b)$**: on a real Banach space $E$, for $\rho > 0$,
$\mu > 0$, $f$ continuous on $(a, b)$ and `IntervalIntegrable` on $[a, b]$, and $x \in (a, b)$,
$(\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma \mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f)(x)
= f(x)$. -/
theorem prabhakarDeriv_prabhakarIntegral_on_Ioo {ρ μ ω γ a b x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : IntervalIntegrable f volume a b) (hx : x ∈ Ioo a b) :
    prabhakarDeriv ρ μ ω γ a (prabhakarIntegral ρ μ ω γ a f) x = f x := by
  let k : ℕ := Nat.floor μ
  let ν : ℝ := ((k + 1 : ℕ) : ℝ) - μ
  have hν : 0 < ν := by
    dsimp [ν, k]; rw [Nat.cast_add, Nat.cast_one, sub_pos]; exact Nat.lt_floor_add_one μ
  have hνμ : ν + μ = ((k + 1 : ℕ) : ℝ) := by dsimp [ν]; ring
  have h1 : 1 ≤ ν + μ := by rw [hνμ]; exact_mod_cast Nat.succ_pos k
  have hev : prabhakarIntegral ρ ν ω (-γ) a (prabhakarIntegral ρ μ ω γ a f) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
      (ω := ω) (γ := -γ) (σ := γ) hρ hν hμ h1 hf_int (Ioo_subset_Icc_self hy)
    rw [neg_add_cancel, prabhakarIntegral_zero_gamma, hνμ] at hsemi
    exact hsemi
  rw [prabhakarDeriv_def]
  change iteratedDeriv (k + 1)
    (prabhakarIntegral ρ ν ω (-γ) a (prabhakarIntegral ρ μ ω γ a f)) x = f x
  rw [hev.iteratedDeriv_eq]
  exact iteratedDeriv_riemannLiouvilleIntegral_succ k hx hf_cont hf_int

end LeftInversion

/-! ### Prabhakar Right Inversion Theorem and Regularity Bridge -/

section IteratedDerivAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDeriv_smul_const_of_contDiffOn {a x : ℝ} {ψ : ℝ → ℝ} (v : E)
    (hx : a < x) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioi a)) :
    ∀ n : ℕ, iteratedDeriv n (fun s ↦ ψ s • v) x = iteratedDeriv n ψ x • v
  | 0 => by simp
  | n + 1 => by
    have hderiv : deriv (fun s ↦ ψ s • v) =ᶠ[𝓝 x] fun s ↦ deriv ψ s • v := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      have hd : HasDerivAt ψ (deriv ψ s) s :=
        ((hψ.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      exact (hd.smul_const v).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, iteratedDeriv_succ']
    exact iteratedDeriv_smul_const_of_contDiffOn v hx
      (hψ.deriv_of_isOpen isOpen_Ioi (m := (⊤ : ℕ∞)) (by simp)) n

private lemma iteratedDeriv_finset_sum_of_contDiffAt {ι : Type*} {n : ℕ} {x : ℝ}
    {s_fin : Finset ι} {F : ι → ℝ → E}
    (hcd : ∀ j ∈ s_fin, ContDiffAt ℝ (n : WithTop ℕ∞) (F j) x) :
    iteratedDeriv n (fun t ↦ ∑ j ∈ s_fin, F j t) x =
      ∑ j ∈ s_fin, iteratedDeriv n (F j) x := by
  classical
  induction s_fin using Finset.induction_on with
  | empty => simp
  | insert j₀ s₀ hj₀ ih =>
    have hcd₀ : ContDiffAt ℝ (n : WithTop ℕ∞) (F j₀) x :=
      hcd j₀ (Finset.mem_insert_self j₀ s₀)
    have hcd_rest : ContDiffAt ℝ (n : WithTop ℕ∞) (fun t ↦ ∑ j ∈ s₀, F j t) x :=
      ContDiffAt.sum fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj)
    have hfn : (fun t ↦ ∑ j ∈ insert j₀ s₀, F j t) =
        F j₀ + fun t ↦ ∑ j ∈ s₀, F j t :=
      funext fun t ↦ Finset.sum_insert hj₀
    rw [hfn, Finset.sum_insert hj₀, iteratedDeriv_add hcd₀ hcd_rest,
      ih fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj)]

end IteratedDerivAux

section RightInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma rlIntegral_one_pow_sub_smul {a s : ℝ} (has : a < s) (i : ℕ) (v : E) :
    riemannLiouvilleIntegral 1 a (fun u ↦ ((u - a) ^ i / (i.factorial : ℝ)) • v) s =
      ((s - a) ^ (i + 1) / ((i + 1).factorial : ℝ)) • v := by
  rw [riemannLiouvilleIntegral_one, integral_smul_const]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le has.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ (u - a) ^ (i + 1) / ((i + 1).factorial : ℝ))
    (f' := fun u : ℝ ↦ (u - a) ^ i / (i.factorial : ℝ))
    (fun u _ ↦ by
      have hd := (((hasDerivAt_id' u).sub_const a).pow (i + 1)).div_const ((i + 1).factorial : ℝ)
      refine hd.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, mul_one]
      have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      push_cast; field_simp [hne, hfac])
    (Continuous.intervalIntegrable (by fun_prop) a s)
  simpa [sub_self, zero_pow (Nat.succ_ne_zero i)] using hftc

private lemma exists_eq_sum_add_rlIntegral_of_contDiffOn_Ioo {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {g : ℝ → E}, ContDiffOn ℝ (k + 1 : ℕ) g (Ioo a b) →
      IntervalIntegrable (iteratedDeriv (k + 1) g) volume a b →
      ∃ d : ℕ → E,
        (∀ r ≤ k, Tendsto (iteratedDeriv r g) (𝓝[>] a) (𝓝 (d r))) ∧
        ∀ s ∈ Ioo a b, g s =
          (∑ i ∈ Finset.range (k + 1), ((s - a) ^ i / (i.factorial : ℝ)) • d i) +
            riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (iteratedDeriv (k + 1) g) s
  | 0, g, hg_cd, hg_int => by
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hg_diff : DifferentiableOn ℝ g (Ioo a b) := hg_cd.differentiableOn one_ne_zero
    have hderiv_int : IntervalIntegrable (deriv g) volume a b := by
      simpa only [zero_add, iteratedDeriv_one] using hg_int
    let c₀ : E := g m - ∫ u in a..m, deriv g u
    have hrep : ∀ s ∈ Ioo a b, g s =
        c₀ + riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) a (iteratedDeriv (0 + 1) g) s := by
      intro s hs
      have hsub_ms : uIcc m s ⊆ Ioo a b := by
        rcases le_total m s with hms | hsm
        · rw [uIcc_of_le hms]; exact fun u hu ↦ ⟨hm.1.trans_le hu.1, hu.2.trans_lt hs.2⟩
        · rw [uIcc_of_ge hsm]; exact fun u hu ↦ ⟨hs.1.trans_le hu.1, hu.2.trans_lt hm.2⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ (hg_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub_ms hu))).hasDerivAt)
        (hderiv_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hm.1.le hm.2.le)
          (mem_uIcc_of_le hs.1.le hs.2.le)))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hderiv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hm.1.le hm.2.le)))
        (hderiv_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hm.1.le hm.2.le)
          (mem_uIcc_of_le hs.1.le hs.2.le)))
      have hrl : riemannLiouvilleIntegral 1 a (iteratedDeriv 1 g) s = ∫ u in a..s, deriv g u := by
        rw [iteratedDeriv_one, riemannLiouvilleIntegral_one,
          intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      dsimp only [c₀]
      rw [zero_add, Nat.cast_one, hrl, ← hadj, hftc]; abel
    refine ⟨fun _ ↦ c₀, ?_, fun s hs ↦ by
      simpa only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul] using hrep s hs⟩
    intro r hr
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    have hnhds_le : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hrl_tend : Tendsto (riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) a (iteratedDeriv (0 + 1) g))
        (𝓝[>] a) (𝓝 0) := by
      have hc := (continuousOn_riemannLiouvilleIntegral_nat_succ (k := 0) hab.le hg_int a
        (left_mem_Icc.mpr hab.le)).mono_left hnhds_le
      rwa [riemannLiouvilleIntegral_same] at hc
    have hsum_tend : Tendsto
        (fun s ↦ c₀ + riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) a (iteratedDeriv (0 + 1) g) s)
        (𝓝[>] a) (𝓝 c₀) := by
      simpa only [add_zero] using tendsto_const_nhds.add hrl_tend
    refine (hsum_tend.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    rw [iteratedDeriv_zero, hrep s hs]
  | k + 1, g, hg_cd, hg_int => by
    have hgd_cd : ContDiffOn ℝ (k + 1 : ℕ) (deriv g) (Ioo a b) :=
      hg_cd.deriv_of_isOpen isOpen_Ioo (m := (k + 1 : ℕ)) (by norm_cast)
    have hgd_iter : iteratedDeriv (k + 1) (deriv g) = iteratedDeriv (k + 2) g :=
      funext fun u ↦ (iteratedDeriv_succ' (f := g) (n := k + 1) ▸ rfl)
    obtain ⟨d', htd', hd'⟩ := exists_eq_sum_add_rlIntegral_of_contDiffOn_Ioo hab k hgd_cd
      (by rwa [hgd_iter])
    let P : ℝ → E := fun u ↦
      ∑ i ∈ Finset.range (k + 1), ((u - a) ^ i / (i.factorial : ℝ)) • d' i
    let R : ℝ → E := riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (iteratedDeriv (k + 2) g)
    have hP_cont : Continuous P := continuous_finsetSum _ fun i _ ↦
      (((continuous_id.sub continuous_const).pow i).div_const _).smul continuous_const
    have hR_eq : R = prabhakarIntegral 1 ((k + 1 : ℕ) : ℝ) 0 0 a (iteratedDeriv (k + 2) g) :=
      funext fun u ↦ (prabhakarIntegral_zero_gamma 1 _ 0 a _ u).symm
    have hR_int : IntervalIntegrable R volume a b := by
      rw [hR_eq]
      exact intervalIntegrable_prabhakarIntegral_of_intervalIntegrable zero_lt_one (by positivity)
        hab.le hg_int
    have hderiv_int : IntervalIntegrable (iteratedDeriv 1 g) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
        ((hP_cont.intervalIntegrable a b).add hR_int)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      rw [iteratedDeriv_one, hd' u hu, hgd_iter]
    have hg1_cd : ContDiffOn ℝ (0 + 1 : ℕ) g (Ioo a b) :=
      hg_cd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + 1)))
    obtain ⟨d₀, htd₀, hd₀⟩ :=
      exists_eq_sum_add_rlIntegral_of_contDiffOn_Ioo hab 0 hg1_cd hderiv_int
    refine ⟨Nat.rec (d₀ 0) (fun i _ ↦ d' i), ?_, fun s hs ↦ ?_⟩
    · intro r hr
      cases r with
      | zero => exact htd₀ 0 le_rfl
      | succ r =>
        simpa only [iteratedDeriv_succ'] using htd' r (Nat.le_of_succ_le_succ hr)
    have hgs := hd₀ s hs
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, iteratedDeriv_one] at hgs
    have hP_int : RiemannLiouvilleIntegrable 1 a P s :=
      hP_cont.continuousOn.riemannLiouvilleIntegrable one_pos
    have hR_rlint : RiemannLiouvilleIntegrable 1 a R s := by
      rw [riemannLiouvilleIntegrable_iff]
      simpa only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul] using
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hR_int).mono_set
          (Ioo_subset_Ioo_right hs.2.le)
    have hcongr : riemannLiouvilleIntegral 1 a (deriv g) s =
        riemannLiouvilleIntegral 1 a P s + riemannLiouvilleIntegral 1 a R s := by
      rw [riemannLiouvilleIntegral_congr (g := P + R) fun u hu ↦ by
        rw [Pi.add_apply, hd' u ⟨hu.1, hu.2.trans hs.2⟩, hgd_iter]]
      exact riemannLiouvilleIntegral_add hP_int hR_rlint
    have hIP : riemannLiouvilleIntegral 1 a P s =
        ∑ i ∈ Finset.range (k + 1),
          ((s - a) ^ (i + 1) / ((i + 1).factorial : ℝ)) • d' i := by
      rw [riemannLiouvilleIntegral_one]
      change (∫ u in Ioo a s, ∑ i ∈ Finset.range (k + 1),
        ((u - a) ^ i / (i.factorial : ℝ)) • d' i) = _
      rw [integral_finsetSum _ fun i _ ↦
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp
          (Continuous.intervalIntegrable (by fun_prop) a s)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← riemannLiouvilleIntegral_one]
      exact rlIntegral_one_pow_sub_smul hs.1 i (d' i)
    have hIR : riemannLiouvilleIntegral 1 a R s =
        riemannLiouvilleIntegral ((k + 2 : ℕ) : ℝ) a (iteratedDeriv (k + 2) g) s := by
      have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
        (ρ := 1) (μ := 1) (ν := ((k + 1 : ℕ) : ℝ)) (ω := 0) (γ := 0) (σ := 0)
        zero_lt_one zero_lt_one (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
        hg_int (Ioo_subset_Icc_self hs)
      rw [add_zero, prabhakarIntegral_zero_gamma, prabhakarIntegral_zero_gamma, ← hR_eq,
        show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hsemi
      exact hsemi
    rw [hgs, hcongr, hIP, hIR, ← add_assoc]
    congr 1; symm
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      add_comm]
    rfl

private lemma nat_floor_add_one_eq_of_mem_Ioo {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hm_lo : (m : ℝ) - 1 < r) (hm_hi : r < m) : Nat.floor r + 1 = m := by
  have hm : 1 ≤ m := by by_contra h; rw [show m = 0 by omega, Nat.cast_zero] at hm_hi; linarith
  have hfl : Nat.floor r = m - 1 := (Nat.floor_eq_iff hr.le).mpr
    ⟨by rw [Nat.cast_sub hm, Nat.cast_one]; exact hm_lo.le,
     by rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]; exact hm_hi⟩
  omega

private lemma exists_prabhakarIntegral_neg_gamma_eq_fin_sum
    {m : ℕ} {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hm : 1 ≤ m) (hρ : 0 < ρ) (hm_lo : (m : ℝ) - 1 < μ) (hm_hi : μ ≤ (m : ℝ))
    (hab : a < b) (hf_int : IntervalIntegrable f volume a b)
    (hg_cd : ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ α_coeff : Fin m → E,
      (∀ j : Fin m, Tendsto
        (iteratedDeriv (Nat.floor μ - (j : ℕ))
          (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f))
        (𝓝[>] a) (𝓝 (α_coeff j))) ∧
      ∀ s ∈ Ioo a b,
        prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f s =
          (∑ j : Fin m,
            ((s - a) ^ (((Nat.floor μ + 1 : ℕ) - μ) + (μ - (j : ℕ)) - 1) /
              Real.Gamma (((Nat.floor μ + 1 : ℕ) - μ) + (μ - (j : ℕ)))) • α_coeff j) +
          riemannLiouvilleIntegral ((Nat.floor μ + 1 : ℕ) : ℝ) a
            (prabhakarDeriv ρ μ ω γ a f) s := by
  have hμ : 0 < μ := lt_of_le_of_lt (sub_nonneg.mpr (by exact_mod_cast hm)) hm_lo
  have hg_deriv : iteratedDeriv (Nat.floor μ + 1)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) =
      prabhakarDeriv ρ μ ω γ a f :=
    funext fun s ↦ (prabhakarDeriv_def ρ μ ω γ a f s).symm
  obtain ⟨d, htd, hd⟩ := exists_eq_sum_add_rlIntegral_of_contDiffOn_Ioo hab (Nat.floor μ)
    hg_cd (by rwa [hg_deriv])
  rcases hm_hi.lt_or_eq with hlt | rfl
  · have hk1 : Nat.floor μ + 1 = m := nat_floor_add_one_eq_of_mem_Ioo hμ hm_lo hlt
    refine ⟨fun j ↦ d (j.rev : ℕ), fun j ↦ ?_, fun s hs ↦ ?_⟩
    · have hidx : Nat.floor μ - (j : ℕ) = (j.rev : ℕ) := by rw [Fin.val_rev]; omega
      rw [hidx]
      exact htd (j.rev : ℕ) (by rw [Fin.val_rev]; omega)
    rw [hd s hs, hg_deriv]
    congr 1
    rw [hk1, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) + 1 ≤ m := j.isLt
    have hrev_val : ((Fin.revPerm j : Fin m) : ℕ) = m - ((j : ℕ) + 1) := Fin.val_rev j
    have hexp1 : (m : ℝ) - μ + (μ - (j : ℕ)) - 1 =
        (((Fin.revPerm j : Fin m) : ℕ) : ℝ) := by
      rw [hrev_val, Nat.cast_sub hj_le]; push_cast; ring
    have hexp2 : (m : ℝ) - μ + (μ - (j : ℕ)) =
        (((Fin.revPerm j : Fin m) : ℕ) : ℝ) + 1 := by linarith
    rw [hexp1, hexp2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Fin.revPerm_apply]
  · have hk_eq : Nat.floor (m : ℝ) = m := Nat.floor_natCast m
    have hν1 : (((Nat.floor (m : ℝ) + 1 : ℕ) : ℝ) - (m : ℝ)) = 1 := by
      rw [hk_eq]; push_cast; ring
    have hnhds_le : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hd0 : d 0 = 0 := by
      have ht0 : Tendsto
          (prabhakarIntegral ρ ((Nat.floor (m : ℝ) + 1 : ℕ) - (m : ℝ)) ω (-γ) a f)
          (𝓝[>] a) (𝓝 0) := by
        rw [hν1]
        have hc := ((continuousOn_prabhakarIntegral_of_one_le (ω := ω) (γ := -γ)
          hρ le_rfl hab.le hf_int) a (left_mem_Icc.mpr hab.le)).mono_left hnhds_le
        rwa [prabhakarIntegral_same] at hc
      exact tendsto_nhds_unique (by simpa only [iteratedDeriv_zero] using htd 0 (Nat.zero_le _)) ht0
    refine ⟨fun j ↦ d ((j.rev : ℕ) + 1), fun j ↦ ?_, fun s hs ↦ ?_⟩
    · have hj : (j : ℕ) < m := j.isLt
      have hidx : Nat.floor (m : ℝ) - (j : ℕ) = (j.rev : ℕ) + 1 := by
        rw [hk_eq, Fin.val_rev]; omega
      rw [hidx]
      exact htd ((j.rev : ℕ) + 1) (by rw [hk_eq, Fin.val_rev]; omega)
    have hds := hd s hs
    rw [hg_deriv] at hds
    rw [hds, hk_eq]
    congr 1
    rw [Finset.sum_range_succ', hd0, smul_zero, add_zero, ← Fin.sum_univ_eq_sum_range,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) + 1 ≤ m := j.isLt
    have hrev_val : ((Fin.revPerm j : Fin m) : ℕ) = m - ((j : ℕ) + 1) := Fin.val_rev j
    have hexp1 : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) + ((m : ℝ) - (j : ℕ)) - 1 =
        ((((Fin.revPerm j : Fin m) : ℕ) + 1 : ℕ) : ℝ) := by
      rw [hrev_val]; push_cast [Nat.cast_sub hj_le]; ring
    have hexp2 : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) + ((m : ℝ) - (j : ℕ)) =
        ((((Fin.revPerm j : Fin m) : ℕ) + 1 : ℕ) : ℝ) + 1 := by linarith
    rw [hexp1, hexp2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Fin.revPerm_apply]

private lemma rlIntegral_sub_prabhakarIntegral_eq_sum
    {m : ℕ} {ρ μ ω γ a b : ℝ} {f : ℝ → E} {α_coeff : Fin m → E}
    (hm : 1 ≤ m) (hρ : 0 < ρ) (hm_lo : (m : ℝ) - 1 < μ) (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b)
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b)
    (hEh_int : IntervalIntegrable (prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f))
      volume a b)
    (hα_eq : ∀ s ∈ Ioo a b,
      prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f s =
        (∑ j : Fin m,
          ((s - a) ^ (((Nat.floor μ + 1 : ℕ) - μ) + (μ - (j : ℕ)) - 1) /
            Real.Gamma (((Nat.floor μ + 1 : ℕ) - μ) + (μ - (j : ℕ)))) • α_coeff j) +
        riemannLiouvilleIntegral ((Nat.floor μ + 1 : ℕ) : ℝ) a
          (prabhakarDeriv ρ μ ω γ a f) s) :
    ∀ s ∈ Ioo a b,
      riemannLiouvilleIntegral ((Nat.floor μ + 1 : ℕ) : ℝ) a
        (fun u ↦ f u - prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) u) s =
      ∑ j : Fin m,
        Real.prabhakarKernel ρ
          (((Nat.floor μ + 1 : ℕ) : ℝ) + μ - (j : ℕ)) ω γ (s - a) • α_coeff j := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ : 0 < μ := by linarith
  set k : ℕ := Nat.floor μ
  set ν : ℝ := ((k + 1 : ℕ) : ℝ) - μ
  let g : ℝ → E := prabhakarIntegral ρ ν ω (-γ) a f
  let h : ℝ → E := prabhakarDeriv ρ μ ω γ a f
  have hν : 0 < ν := by
    dsimp [ν, k]; rw [Nat.cast_add, Nat.cast_one, sub_pos]; exact Nat.lt_floor_add_one μ
  have hβ_pos : ∀ j : Fin m, 0 < μ - (j : ℕ) := fun j ↦ by
    have hj_lt : (j : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt j.isLt
    have hj_r : ((j : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      calc ((j : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hj_lt
        _ = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    linarith
  have hexp_nn : ∀ j : Fin m, 0 ≤ ν + (μ - (j : ℕ)) - 1 := fun j ↦ by
    have hk_ge : (m - 1 : ℕ) ≤ k :=
      Nat.le_floor (by rw [Nat.cast_sub hm, Nat.cast_one]; linarith)
    have hk1_ge : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k + 1)
    have hj1_le : ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
    dsimp [ν]; linarith
  let term : Fin m → ℝ → E := fun j u ↦
    ((u - a) ^ (ν + (μ - (j : ℕ)) - 1) / Real.Gamma (ν + (μ - (j : ℕ)))) • α_coeff j
  let P_poly : ℝ → E := fun u ↦ ∑ j : Fin m, term j u
  let I_h : ℝ → E := riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a h
  have hterm_cont : ∀ j : Fin m, ContinuousOn (term j) (Icc a b) := fun j ↦
    (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
      Or.inr (hexp_nn j)).div_const _).smul continuousOn_const
  have hP_cont : ContinuousOn P_poly (Icc a b) :=
    continuousOn_finsetSum _ fun j _ ↦ hterm_cont j
  have hIh_cont : ContinuousOn I_h (Icc a b) :=
    continuousOn_riemannLiouvilleIntegral_nat_succ hab.le hdf_int
  intro s hs
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsub_as : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1.le, uIcc_of_le hab.le]
    exact Icc_subset_Icc_right hs.2.le
  have hf_as : IntervalIntegrable f volume a s := hf_int.mono_set hsub_as
  have hEh_as : IntervalIntegrable (prabhakarIntegral ρ μ ω γ a h) volume a s :=
    hEh_int.mono_set hsub_as
  have hμν : 1 ≤ μ + ν := by dsimp [ν]; linarith
  have hlhs_g : prabhakarIntegral ρ μ ω γ a g s =
      riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a f s := by
    have hsemi := prabhakarIntegral_prabhakarIntegral_neg_gamma_of_intervalIntegrable
      (ω := ω) (γ := γ) hρ hμ hν hμν hf_int (Ioo_subset_Icc_self hs)
    rwa [show μ + ν = ((k + 1 : ℕ) : ℝ) by dsimp [ν]; ring] at hsemi
  have hP_as : ContinuousOn P_poly (Icc a s) := hP_cont.mono (Icc_subset_Icc_right hs.2.le)
  have hIh_as : ContinuousOn I_h (Icc a s) := hIh_cont.mono (Icc_subset_Icc_right hs.2.le)
  have hg_split : prabhakarIntegral ρ μ ω γ a g s =
      prabhakarIntegral ρ μ ω γ a P_poly s + prabhakarIntegral ρ μ ω γ a I_h s := by
    rw [prabhakarIntegral_congr (g := P_poly + I_h) fun u hu ↦ by
      rw [Pi.add_apply]; exact hα_eq u ⟨hu.1, hu.2.trans hs.2⟩]
    exact prabhakarIntegral_add
      (integrableOn_prabhakarKernel_smul_of_continuousOn hρ hμ hP_as)
      (integrableOn_prabhakarKernel_smul_of_continuousOn hρ hμ hIh_as)
  have hEP : prabhakarIntegral ρ μ ω γ a P_poly s =
      ∑ j : Fin m, Real.prabhakarKernel ρ
        (((k + 1 : ℕ) : ℝ) + μ - (j : ℕ)) ω γ (s - a) • α_coeff j := by
    rw [prabhakarIntegral_def]
    have hsum_congr : (∫ u in Ioo a s, Real.prabhakarKernel ρ μ ω γ (s - u) • P_poly u) =
        ∫ u in Ioo a s, ∑ j : Fin m, Real.prabhakarKernel ρ μ ω γ (s - u) • term j u :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp [P_poly]; rw [Finset.smul_sum]
    rw [hsum_congr, integral_finsetSum (f := fun (j : Fin m) (u : ℝ) ↦
        Real.prabhakarKernel ρ μ ω γ (s - u) • term j u) _ fun j _ ↦
          integrableOn_prabhakarKernel_smul_of_continuousOn hρ hμ
            ((hterm_cont j).mono (Icc_subset_Icc_right hs.2.le))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpull : (∫ u in Ioo a s, Real.prabhakarKernel ρ μ ω γ (s - u) • term j u) =
        prabhakarIntegral ρ μ ω γ a
          (fun u ↦ Real.prabhakarKernel ρ (ν + (μ - (j : ℕ))) ω 0 (u - a)) s •
            α_coeff j := by
      rw [prabhakarIntegral_def, ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp only [term]
      rw [smul_smul, Real.prabhakarKernel_zero_gamma, smul_eq_mul]
    rw [hpull, prabhakarIntegral_prabhakarKernel_sub hρ hμ (add_pos hν (hβ_pos j)) hs.1,
      add_zero, show μ + (ν + (μ - (j : ℕ))) = ((k + 1 : ℕ) : ℝ) + μ - (j : ℕ) by
        dsimp [ν]; ring]
  have hEIh : prabhakarIntegral ρ μ ω γ a I_h s =
      riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (prabhakarIntegral ρ μ ω γ a h) s := by
    have hIh_eq : I_h = prabhakarIntegral ρ ((k + 1 : ℕ) : ℝ) ω 0 a h :=
      funext fun u ↦ (prabhakarIntegral_zero_gamma ρ _ ω a h u).symm
    have h1 : 1 ≤ μ + ((k + 1 : ℕ) : ℝ) := by linarith
    have h2 : 1 ≤ ((k + 1 : ℕ) : ℝ) + μ := by linarith
    have hs1 := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
      (ω := ω) (γ := γ) (σ := 0) hρ hμ hk1_pos h1 hdf_int (Ioo_subset_Icc_self hs)
    have hs2 := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
      (ω := ω) (γ := 0) (σ := γ) hρ hk1_pos hμ h2 hdf_int (Ioo_subset_Icc_self hs)
    rw [add_zero] at hs1
    rw [zero_add, prabhakarIntegral_zero_gamma] at hs2
    rw [hIh_eq, hs1, add_comm μ _, ← hs2]
  have hrpow_f : RiemannLiouvilleIntegrable ((k + 1 : ℕ) : ℝ) a f s := by
    rw [riemannLiouvilleIntegrable_iff]
    simpa only [Real.prabhakarKernel_zero_gamma] using integrableOn_prabhakarKernel_smul
      (ρ := 1) (ω := 0) (γ := 0) zero_lt_one hk1_ge hs.1.le hf_as
  have hrpow_Eh :
      RiemannLiouvilleIntegrable ((k + 1 : ℕ) : ℝ) a (prabhakarIntegral ρ μ ω γ a h) s := by
    rw [riemannLiouvilleIntegrable_iff]
    simpa only [Real.prabhakarKernel_zero_gamma] using integrableOn_prabhakarKernel_smul
      (ρ := 1) (ω := 0) (γ := 0) zero_lt_one hk1_ge hs.1.le hEh_as
  change riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a
    (f - prabhakarIntegral ρ μ ω γ a h) s = _
  rw [riemannLiouvilleIntegral_sub hrpow_f hrpow_Eh, ← hlhs_g, hg_split, hEIh, ← hEP,
    add_sub_cancel_right]

/-- **Prabhakar right inversion on $(a, b)$ with explicit right-hand limit traces**: on a real
Banach space $E$, for $m \ge 1$, $\rho > 0$, $m - 1 < \mu \le m$, $a < b$,
$f \in C((a, b), E) \cap L^1((a, b), E)$, $C^{\lfloor\mu\rfloor_+ + 1}$ auxiliary integral
$g = \mathbf{E}_{\rho, \lfloor\mu\rfloor_+ + 1 - \mu, \omega, a+}^{-\gamma} f$ on $(a, b)$, and
$\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f \in L^1((a, b), E)$, there exist
$c : \mathrm{Fin}\, m \to E$ such that
$\lim_{x \to a^+} g^{(\lfloor\mu\rfloor_+ - j)}(x) = -c_j$ for each $j \in \mathrm{Fin}\, m$ and
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f)(x) =
f(x) + \sum_{j = 0}^{m - 1} e_{\rho, \mu - j}^\gamma(\omega; x - a) \cdot c_j$
for all $x \in (a, b)$. -/
theorem exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum_tendsto
    {m : ℕ} {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hm : 1 ≤ m) (hρ : 0 < ρ) (hm_lo : (m : ℝ) - 1 < μ) (hm_hi : μ ≤ (m : ℝ))
    (hab : a < b) (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hg_cd : ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ c : Fin m → E,
      (∀ j : Fin m, Tendsto
        (iteratedDeriv (Nat.floor μ - (j : ℕ))
          (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f))
        (𝓝[>] a) (𝓝 (-c j))) ∧
      ∀ x ∈ Ioo a b,
        prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
          f x + ∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • c j := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ : 0 < μ := by linarith
  set k : ℕ := Nat.floor μ
  let h : ℝ → E := prabhakarDeriv ρ μ ω γ a f
  have hdf_cont : ContinuousOn h (Ioo a b) := by
    refine (hg_cd.continuousOn_iteratedDerivWithin (m := k + 1) le_rfl
      isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ ?_
    dsimp only [h]
    rw [prabhakarDeriv_def]
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  obtain ⟨α_coeff, hα_tend, hα_eq⟩ :=
    exists_prabhakarIntegral_neg_gamma_eq_fin_sum hm hρ hm_lo hm_hi hab hf_int hg_cd hdf_int
  have hEh_cont : ContinuousOn (prabhakarIntegral ρ μ ω γ a h) (Ioo a b) :=
    continuousOn_prabhakarIntegral_Ioo hρ hμ hdf_cont hdf_int
  have hEh_int : IntervalIntegrable (prabhakarIntegral ρ μ ω γ a h) volume a b :=
    intervalIntegrable_prabhakarIntegral_of_intervalIntegrable hρ hμ hab.le hdf_int
  have hdiff_id := rlIntegral_sub_prabhakarIntegral_eq_sum hm hρ hm_lo hab hf_int
    hdf_int hEh_int hα_eq
  refine ⟨fun j ↦ -α_coeff j, fun j ↦ by simpa only [neg_neg] using hα_tend j, fun x hx ↦ ?_⟩
  have hlhs_deriv : iteratedDeriv (k + 1)
      (riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a
        (fun u ↦ f u - prabhakarIntegral ρ μ ω γ a h u)) x =
      f x - prabhakarIntegral ρ μ ω γ a h x :=
    iteratedDeriv_riemannLiouvilleIntegral_succ k hx (hf_cont.sub hEh_cont) (hf_int.sub hEh_int)
  let ψ : Fin m → ℝ → ℝ := fun j s ↦
    Real.prabhakarKernel ρ (((k + 1 : ℕ) : ℝ) + μ - (j : ℕ)) ω γ (s - a)
  have hev_id : riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a
      (fun u ↦ f u - prabhakarIntegral ρ μ ω γ a h u) =ᶠ[𝓝 x]
      fun s : ℝ ↦ ∑ j : Fin m, ψ j s • α_coeff j := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using hdiff_id s hs
  have hψ_cd : ∀ j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (ψ j) (Ioi a) := fun j ↦
    (Real.contDiffOn_prabhakarKernel_Ioi hρ _ ω γ).comp
      (contDiffOn_id.sub contDiffOn_const) fun s hs ↦ sub_pos.mpr hs
  have hker_smooth : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ ↦ ψ j s • α_coeff j) x :=
    fun j _ ↦ (((hψ_cd j).contDiffAt (Ioi_mem_nhds hx.1)).smul contDiffAt_const).of_le
      (by exact_mod_cast le_top)
  have hrhs_deriv : iteratedDeriv (k + 1) (fun s : ℝ ↦ ∑ j : Fin m, ψ j s • α_coeff j) x =
      ∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • α_coeff j := by
    rw [iteratedDeriv_finset_sum_of_contDiffAt hker_smooth]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_smul_const_of_contDiffOn (α_coeff j) hx.1 (hψ_cd j) (k + 1),
      congrFun (iteratedDeriv_comp_sub_const (k + 1)
        (Real.prabhakarKernel ρ (((k + 1 : ℕ) : ℝ) + μ - (j : ℕ)) ω γ) a) x,
      Real.iteratedDeriv_prabhakarKernel_of_pos hρ _ ω γ (k + 1) (sub_pos.mpr hx.1),
      show ((k + 1 : ℕ) : ℝ) + μ - (j : ℕ) - ((k + 1 : ℕ) : ℝ) = μ - (j : ℕ) by ring]
  rw [hev_id.iteratedDeriv_eq, hrhs_deriv] at hlhs_deriv
  have hneg_sum :
      (∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • (-α_coeff j)) =
      -(∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • α_coeff j) := by
    simp only [smul_neg, Finset.sum_neg_distrib]
  rw [hneg_sum, hlhs_deriv]
  abel

/-- **Prabhakar right inversion on $(a, b)$**: on a real Banach space $E$, for $m \ge 1$,
$\rho > 0$, $m - 1 < \mu \le m$, $a < b$, $f \in C((a, b), E) \cap L^1((a, b), E)$,
$C^{\lfloor\mu\rfloor_+ + 1}$ auxiliary integral
$\mathbf{E}_{\rho, \lfloor\mu\rfloor_+ + 1 - \mu, \omega, a+}^{-\gamma} f$ on $(a, b)$, and
$\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f \in L^1((a, b), E)$, there exist
$c : \mathrm{Fin}\, m \to E$ such that for all $x \in (a, b)$,
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f)(x) =
f(x) + \sum_{j = 0}^{m - 1} e_{\rho, \mu - j}^\gamma(\omega; x - a) \cdot c_j$. -/
theorem exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum
    {m : ℕ} {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hm : 1 ≤ m) (hρ : 0 < ρ) (hm_lo : (m : ℝ) - 1 < μ) (hm_hi : μ ≤ (m : ℝ))
    (hab : a < b) (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hg_cd : ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ c : Fin m → E, ∀ x ∈ Ioo a b,
      prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
        f x + ∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • c j := by
  obtain ⟨c, -, hc⟩ := exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum_tendsto hm hρ hm_lo hm_hi
    hab hf_cont hf_int hg_cd hdf_int
  exact ⟨c, hc⟩

/-- Two-term Prabhakar right-inversion specialization on $(a, b)$ for $1 < \mu \le 2$ on a real
Banach space $E$: there exist $c_1, c_2 \in E$ such that for all $x \in (a, b)$,
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f)(x) =
f(x) + e_{\rho, \mu}^\gamma(\omega; x - a) \cdot c_1 +
e_{\rho, \mu - 1}^\gamma(\omega; x - a) \cdot c_2$. -/
theorem exists_prabhakarIntegral_prabhakarDeriv_two_eq
    {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ1 : 1 < μ) (hμ2 : μ ≤ 2) (hab : a < b)
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hg_cd : ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ c₁ c₂ : E, ∀ x ∈ Ioo a b,
      prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
        f x + Real.prabhakarKernel ρ μ ω γ (x - a) • c₁ +
          Real.prabhakarKernel ρ (μ - 1) ω γ (x - a) • c₂ := by
  obtain ⟨c, hc⟩ := exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum (m := 2) (by decide) hρ
    (by norm_num; linarith) (by norm_num; exact hμ2) hab hf_cont hf_int hg_cd hdf_int
  refine ⟨c 0, c 1, fun x hx ↦ ?_⟩
  simpa only [Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_one, Nat.cast_one,
    add_assoc] using hc x hx

/-- Left-vanishing two-term Prabhakar right inversion on $[a, b]$ for $1 < \mu \le 2$: if $f$ is
continuous on $[a, b]$ with $f(a) = 0$, the singular $e_{\rho, \mu - 1}^\gamma$ term vanishes and
there exists $c_1 \in E$ such that for all $x \in [a, b]$,
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f)(x) =
f(x) + e_{\rho, \mu}^\gamma(\omega; x - a) \cdot c_1$. -/
theorem exists_prabhakarIntegral_prabhakarDeriv_two_eq_of_eq_zero_left
    {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ1 : 1 < μ) (hμ2 : μ ≤ 2) (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hfa : f a = 0)
    (hg_cd : ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ c₁ : E, ∀ x ∈ Icc a b,
      prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
        f x + Real.prabhakarKernel ρ μ ω γ (x - a) • c₁ := by
  obtain ⟨c₁, c₂, hc⟩ := exists_prabhakarIntegral_prabhakarDeriv_two_eq hρ hμ1 hμ2 hab
    (hf_cont.mono Ioo_subset_Icc_self) (hf_cont.intervalIntegrable_of_Icc hab.le) hg_cd hdf_int
  have hE_cont : ContinuousOn
      (prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f)) (Icc a b) :=
    continuousOn_prabhakarIntegral_of_one_le hρ hμ1.le hab.le hdf_int
  let k1 : ℝ → E := fun x ↦ Real.prabhakarKernel ρ μ ω γ (x - a) • c₁
  have hk1_cont : ContinuousOn k1 (Icc a b) :=
    ((Real.continuousOn_prabhakarKernel_Ici hρ hμ1.le ω γ).comp
      (continuousOn_id.sub continuousOn_const) fun _ (hx : _ ∈ Icc a b) ↦
        sub_nonneg.mpr hx.1).smul continuousOn_const
  have hnhds_le : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
  have hc2_zero : c₂ = 0 := by
    have ht_lhs : Tendsto (prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f))
        (𝓝[>] a) (𝓝 0) := by
      have ht := (hE_cont a (left_mem_Icc.mpr hab.le)).mono_left hnhds_le
      rwa [prabhakarIntegral_same] at ht
    have ht_f : Tendsto f (𝓝[>] a) (𝓝 0) := by
      have ht := (hf_cont a (left_mem_Icc.mpr hab.le)).mono_left hnhds_le
      rwa [hfa] at ht
    have ht_k1 : Tendsto k1 (𝓝[>] a) (𝓝 0) := by
      have ht := (hk1_cont a (left_mem_Icc.mpr hab.le)).mono_left hnhds_le
      dsimp only [k1] at ht
      rwa [sub_self, Real.prabhakarKernel_zero_of_one_lt hμ1, zero_smul] at ht
    have ht_k2 : Tendsto (fun x ↦ Real.prabhakarKernel ρ (μ - 1) ω γ (x - a) • c₂)
        (𝓝[>] a) (𝓝 0) := by
      have hsub := ht_lhs.sub (ht_f.add ht_k1)
      rw [add_zero, sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      rw [hc x hx, add_sub_cancel_left]
    have ht_prab : Tendsto (fun x : ℝ ↦ Real.prabhakar ρ (μ - 1) γ (ω * (x - a) ^ ρ))
        (𝓝[>] a) (𝓝 (Real.Gamma (μ - 1))⁻¹) := by
      have hcont : Continuous (fun x : ℝ ↦ Real.prabhakar ρ (μ - 1) γ (ω * (x - a) ^ ρ)) :=
        (Real.contDiff_prabhakar hρ (μ - 1) γ).continuous.comp
          (continuous_const.mul ((continuous_id.sub continuous_const).rpow_const fun _ ↦
            Or.inr hρ.le))
      simpa [sub_self, Real.zero_rpow hρ.ne', mul_zero, Real.prabhakar_zero] using
        (hcont.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds
    by_contra hne
    have hc2_pos : 0 < ‖c₂‖ := norm_pos_iff.mpr hne
    have hG_pos : 0 < (Real.Gamma (μ - 1))⁻¹ :=
      inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
    have hev1 : ∀ᶠ x in 𝓝[>] a, (Real.Gamma (μ - 1))⁻¹ / 2 <
        Real.prabhakar ρ (μ - 1) γ (ω * (x - a) ^ ρ) :=
      ht_prab.eventually (Ioi_mem_nhds (half_lt_self hG_pos))
    have ht_k2_norm :
        Tendsto (fun x ↦ ‖Real.prabhakarKernel ρ (μ - 1) ω γ (x - a) • c₂‖) (𝓝[>] a) (𝓝 0) := by
      simpa only [norm_zero] using ht_k2.norm
    have hev2 : ∀ᶠ x in 𝓝[>] a,
        ‖Real.prabhakarKernel ρ (μ - 1) ω γ (x - a) • c₂‖ <
          (Real.Gamma (μ - 1))⁻¹ / 2 * ‖c₂‖ :=
      ht_k2_norm.eventually (Iio_mem_nhds (mul_pos (half_pos hG_pos) hc2_pos))
    have hev3 : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a (a + 1) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨x, hx1, hx2, hx3⟩ := (hev1.and (hev2.and hev3)).exists
    have hxa_pos : 0 < x - a := sub_pos.mpr hx3.1
    have hxa_le1 : x - a ≤ 1 := by linarith [hx3.2]
    have hpow_ge1 : (1 : ℝ) ≤ (x - a) ^ (μ - 2) := by
      rw [← Real.one_rpow (μ - 2)]
      exact Real.rpow_le_rpow_of_nonpos hxa_pos hxa_le1 (by linarith)
    have hker_ge :
        (Real.Gamma (μ - 1))⁻¹ / 2 ≤ |Real.prabhakarKernel ρ (μ - 1) ω γ (x - a)| := by
      rw [Real.prabhakarKernel_def, show μ - 1 - 1 = μ - 2 by ring,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hxa_pos _) (lt_trans (half_pos hG_pos) hx1))]
      nlinarith [half_pos hG_pos]
    rw [norm_smul, Real.norm_eq_abs] at hx2
    nlinarith [mul_le_mul_of_nonneg_right hker_ge hc2_pos.le]
  refine ⟨c₁, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with hxa | hax
  · rw [← hxa]; simp [hfa, Real.prabhakarKernel_zero_of_one_lt hμ1]
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · rw [hxb_eq]
    have hnhds_lt : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
    have h1 := (hE_cont b (right_mem_Icc.mpr hab.le)).mono_left hnhds_lt
    have h2 := ((hf_cont.add hk1_cont) b (right_mem_Icc.mpr hab.le)).mono_left hnhds_lt
    exact tendsto_nhds_unique h1 (h2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      rw [Pi.add_apply, hc t ht, hc2_zero, smul_zero, add_zero]))
  · rw [hc x ⟨hax, hxb⟩, hc2_zero, smul_zero, add_zero]

end RightInversion

/-! ### Classical Pointwise-Differentiability Regularity Bridge -/

section DifferentiableBridge

private lemma contDiffOn_Ioo_iff_differentiableOn_iteratedDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} :
    ∀ (n : ℕ) {g : ℝ → E},
      ContDiffOn ℝ (n : ℕ) g (Ioo a b) ↔
        (∀ j < n, DifferentiableOn ℝ (iteratedDeriv j g) (Ioo a b)) ∧
        ContinuousOn (iteratedDeriv n g) (Ioo a b)
  | 0, _ => by
    rw [Nat.cast_zero, contDiffOn_zero]
    simp
  | n + 1, g => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,
      contDiffOn_Ioo_iff_differentiableOn_iteratedDeriv n]
    constructor
    · rintro ⟨hg_diff, -, hdiff, hcont⟩
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => simpa only [iteratedDeriv_zero] using hg_diff
        | succ j => rw [iteratedDeriv_succ']; exact hdiff j (Nat.lt_of_succ_lt_succ hj)
      · rw [iteratedDeriv_succ']; exact hcont
    · rintro ⟨hdiff, hcont⟩
      refine ⟨by simpa using hdiff 0 (Nat.zero_lt_succ n), by simp, fun j hj ↦ ?_, ?_⟩
      · rw [← iteratedDeriv_succ']
        exact hdiff (j + 1) (Nat.succ_lt_succ hj)
      · rw [← iteratedDeriv_succ']
        exact hcont

/-- Open-interval regularity characterization for the auxiliary Prabhakar integral on a real normed
space $E$: $\mathbf{E}_{\rho, \lfloor\mu\rfloor_+ + 1 - \mu, \omega, a+}^{-\gamma} f$ is
$C^{\lfloor\mu\rfloor_+ + 1}$ on $(a, b)$ if and only if its iterated derivatives of order
$0 \le k \le \lfloor\mu\rfloor_+$ are differentiable on $(a, b)$ and
$\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f$ is continuous on $(a, b)$. -/
theorem contDiffOn_aux_prabhakarIntegral_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ μ ω γ a b : ℝ} {f : ℝ → E} :
    ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
        (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b) ↔
      (∀ k ≤ Nat.floor μ, DifferentiableOn ℝ
        (iteratedDeriv k
          (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f)) (Ioo a b)) ∧
      ContinuousOn (prabhakarDeriv ρ μ ω γ a f) (Ioo a b) := by
  rw [contDiffOn_Ioo_iff_differentiableOn_iteratedDeriv (Nat.floor μ + 1)]
  refine and_congr
    ⟨fun h k hk ↦ h k (Nat.lt_succ_of_le hk), fun h k hk ↦ h k (Nat.le_of_lt_succ hk)⟩
    ⟨fun h ↦ h.congr fun x _ ↦ (prabhakarDeriv_def ρ μ ω γ a f x).symm,
      fun h ↦ h.congr fun x _ ↦ prabhakarDeriv_def ρ μ ω γ a f x⟩

/-- Open-interval regularity bridge for `prabhakarDeriv` on a real normed space $E$: if all
iterated derivatives of order $j < \lfloor\mu\rfloor_+ + 1$ of the auxiliary integral
$\mathbf{E}_{\rho, \lfloor\mu\rfloor_+ + 1 - \mu, \omega, a+}^{-\gamma} f$ are pointwise
differentiable on $(a, b)$ and $\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f$ is continuous on
$(a, b)$, then the auxiliary integral is $C^{\lfloor\mu\rfloor_+ + 1}$ on $(a, b)$. -/
theorem contDiffOn_aux_prabhakarIntegral_of_differentiableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hg_diff : ∀ j < Nat.floor μ + 1, DifferentiableOn ℝ
      (iteratedDeriv j
        (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f)) (Ioo a b))
    (hdf_cont : ContinuousOn (prabhakarDeriv ρ μ ω γ a f) (Ioo a b)) :
    ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b) :=
  contDiffOn_aux_prabhakarIntegral_iff.mpr ⟨fun k hk ↦ hg_diff k (Nat.lt_succ_of_le hk), hdf_cont⟩

/-- Banach-space Prabhakar right inversion on $(a, b)$ under classical pointwise differentiability
of the auxiliary iterates up to order $\lfloor\mu\rfloor_+$ and
$f, \mathbf{D}_{\rho, \mu, \omega, a+}^\gamma f \in C((a, b), E) \cap L^1((a, b), E)$. -/
theorem exists_prabhakarIntegral_prabhakarDeriv_eq_sum_of_differentiableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hm : 1 ≤ m) (hρ : 0 < ρ) (hm_lo : (m : ℝ) - 1 < μ) (hm_hi : μ ≤ (m : ℝ))
    (hab : a < b) (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hg_diff : ∀ j < Nat.floor μ + 1, DifferentiableOn ℝ
      (iteratedDeriv j
        (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f)) (Ioo a b))
    (hdf_cont : ContinuousOn (prabhakarDeriv ρ μ ω γ a f) (Ioo a b))
    (hdf_int : IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b) :
    ∃ c : Fin m → E, ∀ x ∈ Ioo a b,
      prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
        f x + ∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • c j :=
  exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum hm hρ hm_lo hm_hi hab hf_cont hf_int
    (contDiffOn_aux_prabhakarIntegral_of_differentiableOn hg_diff hdf_cont) hdf_int

end DifferentiableBridge

/-! ### Non-Vacuity Evaluation and Left-Endpoint Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Prabhakar left inversion: applying
`prabhakarDeriv_prabhakarIntegral_on_Ioo` to the constant function $1$ on $(0, 1)$ at
$(\rho, \mu, \omega, \gamma) = (1, 2, 1, 1)$ and $x = 1 / 2$ recovers $1$. -/
theorem prabhakarDeriv_prabhakarIntegral_const_one_witness :
    prabhakarDeriv 1 2 1 1 0
      (prabhakarIntegral 1 2 1 1 0 (fun _ : ℝ ↦ (1 : ℝ))) (1 / 2) = 1 :=
  prabhakarDeriv_prabhakarIntegral_on_Ioo (a := 0) (b := 1) zero_lt_one two_pos
    continuousOn_const intervalIntegrable_const ⟨by norm_num, by norm_num⟩

private noncomputable def singletonZeroIndicator : ℝ → ℝ :=
  ({0} : Set ℝ).indicator fun _ ↦ 1

private lemma continuousOn_singletonZeroIndicator_Ioo :
    ContinuousOn singletonZeroIndicator (Ioo 0 1) :=
  (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ by
    simp [singletonZeroIndicator, hx.1.ne']

private lemma intervalIntegrable_singletonZeroIndicator :
    IntervalIntegrable singletonZeroIndicator volume 0 1 :=
  IntervalIntegrable.zero.congr fun _ hx ↦ by
    rw [uIoc_of_le zero_le_one] at hx; simp [singletonZeroIndicator, hx.1.ne']

private lemma prabhakarIntegral_singletonZeroIndicator (ν : ℝ) :
    prabhakarIntegral 1 ν 0 0 0 singletonZeroIndicator = (0 : ℝ → ℝ) :=
  funext fun s ↦ by
    rw [prabhakarIntegral_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      simp [singletonZeroIndicator, hu.1.ne']

/-- Sharpness witness for Prabhakar left inversion: the interior domain $(a, b)$ cannot be enlarged
to $[a, b]$ without further hypotheses, witnessed at $(\rho, \mu, \omega, \gamma, a, b) =
(1, 1, 0, 0, 0, 1)$ by $f = \mathbf{1}_{\{0\}}$ at the left endpoint $x = 0$. -/
theorem not_all_prabhakarDeriv_prabhakarIntegral_on_Icc :
    ¬ ∀ (ρ μ ω γ a b : ℝ) (f : ℝ → ℝ), 0 < ρ → 0 < μ → a < b →
      ContinuousOn f (Ioo a b) → IntervalIntegrable f volume a b →
      ∀ x ∈ Icc a b,
        prabhakarDeriv ρ μ ω γ a (prabhakarIntegral ρ μ ω γ a f) x = f x := by
  intro hall
  have heq := hall 1 1 0 0 0 1 singletonZeroIndicator zero_lt_one zero_lt_one zero_lt_one
    continuousOn_singletonZeroIndicator_Ioo intervalIntegrable_singletonZeroIndicator
    0 ⟨le_rfl, zero_le_one⟩
  rw [prabhakarIntegral_singletonZeroIndicator 1, prabhakarDeriv_zero_fun] at heq
  simp [singletonZeroIndicator] at heq

/-- Sharpness witness for Prabhakar right inversion: the expansion on $(a, b)$ does not extend to
the left endpoint $x = a$ on $[a, b]$ without continuity at $a$, witnessed at
$(m, \rho, \mu, \omega, \gamma, a, b) = (1, 1, 1, 0, 0, 0, 1)$ by $f = \mathbf{1}_{\{0\}}$. -/
theorem not_all_exists_prabhakarIntegral_prabhakarDeriv_on_Icc :
    ¬ ∀ (m : ℕ) (ρ μ ω γ a b : ℝ) (f : ℝ → ℝ),
      1 ≤ m → 0 < ρ → (m : ℝ) - 1 < μ → μ ≤ (m : ℝ) → a < b →
      ContinuousOn f (Ioo a b) → IntervalIntegrable f volume a b →
      ContDiffOn ℝ (Nat.floor μ + 1 : ℕ)
        (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) (Ioo a b) →
      IntervalIntegrable (prabhakarDeriv ρ μ ω γ a f) volume a b →
      ∃ c : Fin m → ℝ, ∀ x ∈ Icc a b,
        prabhakarIntegral ρ μ ω γ a (prabhakarDeriv ρ μ ω γ a f) x =
          f x + ∑ j : Fin m, Real.prabhakarKernel ρ (μ - (j : ℕ)) ω γ (x - a) • c j := by
  intro hall
  have haux0 : prabhakarIntegral 1 ((Nat.floor (1 : ℝ) + 1 : ℕ) - 1) 0 (-0) 0
      singletonZeroIndicator = (0 : ℝ → ℝ) := by
    rw [neg_zero]; exact prabhakarIntegral_singletonZeroIndicator _
  have hD0 : prabhakarDeriv 1 1 0 0 0 singletonZeroIndicator = (0 : ℝ → ℝ) :=
    funext fun x ↦ by rw [prabhakarDeriv_def, haux0]; exact iteratedDeriv_const_zero
  obtain ⟨c, hc⟩ := hall 1 1 1 0 0 0 1 singletonZeroIndicator le_rfl zero_lt_one (by norm_num)
    (by norm_num) zero_lt_one continuousOn_singletonZeroIndicator_Ioo
    intervalIntegrable_singletonZeroIndicator (by rw [haux0]; exact contDiffOn_const)
    (by rw [hD0]; exact intervalIntegrable_const)
  have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
  have h12 := hc (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hD0] at h0 h12
  simp [singletonZeroIndicator] at h0 h12
  linarith

end Witnesses

end MeasureTheory
