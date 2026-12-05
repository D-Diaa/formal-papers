module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpOpenResolvent

/-!
# Penalized Resolvents

Constructs the Neumann-series penalized resolvent `penalizedResolvent` on a measurable set `F`,
and establishes its measurability, uniform bounds, linearity, monotonicity, fixed-point identity,
uniqueness, difference identities, and antitone monotonicity in the penalty parameter `c`.

## Main definitions

- `ProbabilityTheory.penalizedTerm`: the `n`-th Neumann-series term.
- `ProbabilityTheory.penalizedResolvent`: the penalized `λ`-resolvent on `F`.

## Main results

- `ProbabilityTheory.penalizedResolvent_fixed_point`: fixed-point identity for
  `penalizedResolvent`.
- `ProbabilityTheory.penalizedResolvent_unique`: uniqueness of bounded measurable solutions.
- `ProbabilityTheory.pointwiseResolvent_sub_penalizedResolvent`: difference identity with the
  full-space resolvent.
- `ProbabilityTheory.penalizedResolvent_antitone_c`: antitone dependence on `c` for nonnegative
  bounded measurable functions.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section PenalizedResolvent

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The $n$-th Neumann-series term for the penalized resolvent on obstacle $F$. -/
noncomputable def penalizedTerm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, x => pointwiseResolvent hadm (lam + c) f x
  | n + 1, x => c * pointwiseResolvent hadm (lam + c)
      (Fᶜ.indicator (penalizedTerm hadm F lam c f n)) x

/-- The penalized $\lambda$-resolvent $R_\lambda^{c, F} f = \sum_{n=0}^\infty T_n f$. -/
noncomputable def penalizedResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' n : ℕ, penalizedTerm hadm F lam c f n x

lemma measurable_penalizedTerm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) (lam c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    ∀ n : ℕ, Measurable (penalizedTerm hadm F lam c f n)
  | 0 => measurable_pointwiseResolvent hadm (lam + c) hf
  | n + 1 => measurable_const.mul (measurable_pointwiseResolvent hadm (lam + c)
      ((measurable_penalizedTerm hadm hF lam c hf n).indicator hF.compl))

lemma abs_penalizedTerm_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      |penalizedTerm hadm F lam c f n x| ≤ (c / (lam + c)) ^ n * (M / (lam + c))
  | 0, x => by
      have hlc : 0 < lam + c := by linarith
      simpa [penalizedTerm] using abs_pointwiseResolvent_le hadm hlc hf_meas hM hf_bdd x
  | n + 1, x => by
      have hlc : 0 < lam + c := by linarith
      have hih := abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n
      let Mn := (c / (lam + c)) ^ n * (M / (lam + c))
      have hMn : 0 ≤ Mn := by positivity
      have hind_bdd : ∀ z, |Fᶜ.indicator (penalizedTerm hadm F lam c f n) z| ≤ Mn := by
        intro z
        by_cases hz : z ∈ Fᶜ
        · rw [Set.indicator_of_mem hz]; exact hih z
        · rw [Set.indicator_of_notMem hz, abs_zero]; exact hMn
      have hres := abs_pointwiseResolvent_le hadm hlc
        ((measurable_penalizedTerm hadm hF lam c hf_meas n).indicator hF.compl) hMn hind_bdd x
      dsimp only [penalizedTerm]
      rw [abs_mul, abs_of_nonneg hc]
      calc c * |pointwiseResolvent hadm (lam + c)
              (Fᶜ.indicator (penalizedTerm hadm F lam c f n)) x|
          ≤ c * (Mn / (lam + c)) := mul_le_mul_of_nonneg_left hres hc
        _ = (c / (lam + c)) ^ (n + 1) * (M / (lam + c)) := by
            dsimp only [Mn]; rw [pow_succ]; ring

private lemma summable_penalized_geom {lam c : ℝ} (M : ℝ) (hlam : 0 < lam) (hc : 0 ≤ c) :
    Summable (fun n : ℕ ↦ (c / (lam + c)) ^ n * (M / (lam + c))) := by
  have hlc : 0 < lam + c := by linarith
  have hq0 : 0 ≤ c / (lam + c) := div_nonneg hc hlc.le
  have hq1 : c / (lam + c) < 1 := (div_lt_one hlc).mpr (by linarith)
  exact (summable_geometric_of_lt_one hq0 hq1).mul_right (M / (lam + c))

lemma summable_penalizedTerm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun n ↦ penalizedTerm hadm F lam c f n x) := by
  refine .of_norm_bounded (summable_penalized_geom M hlam hc) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n x

lemma abs_penalizedResolvent_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    |penalizedResolvent hadm F lam c f x| ≤ M / lam := by
  have hlc : 0 < lam + c := by linarith
  have hq0 : 0 ≤ c / (lam + c) := div_nonneg hc hlc.le
  have hq1 : c / (lam + c) < 1 := (div_lt_one hlc).mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ (c / (lam + c)) ^ n * (M / (lam + c))) :=
    summable_penalized_geom M hlam hc
  have hs := summable_penalizedTerm hadm hF hlam hc hf_meas hM hf_bdd x
  calc |penalizedResolvent hadm F lam c f x|
      ≤ ∑' n : ℕ, |penalizedTerm hadm F lam c f n x| := by
        dsimp only [penalizedResolvent]
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, (c / (lam + c)) ^ n * (M / (lam + c)) :=
        hs.abs.tsum_le_tsum (fun n ↦ abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n x)
          hgeom
    _ = (∑' n : ℕ, (c / (lam + c)) ^ n) * (M / (lam + c)) := tsum_mul_right
    _ = (1 - c / (lam + c))⁻¹ * (M / (lam + c)) := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = M / lam := by
        have h1 : 1 - c / (lam + c) = lam / (lam + c) := by field_simp [hlc.ne']; ring
        rw [h1, inv_div]
        field_simp [hlc.ne', hlam.ne']

lemma measurable_penalizedResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    Measurable (penalizedResolvent hadm F lam c f) := by
  refine measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun n _ ↦
      measurable_penalizedTerm hadm hF lam c hf_meas n) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_penalizedTerm hadm hF hlam hc hf_meas hM hf_bdd x).hasSum.tendsto_sum_nat

lemma penalizedTerm_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z) :
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ penalizedTerm hadm F lam c f n x
  | 0, x => pointwiseResolvent_nonneg hadm (lam + c) hf_nn x
  | n + 1, x => mul_nonneg hc (pointwiseResolvent_nonneg hadm (lam + c)
      (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ penalizedTerm_nonneg hadm F lam hc hf_nn n z) z) x)

lemma penalizedResolvent_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ penalizedResolvent hadm F lam c f x :=
  tsum_nonneg fun n ↦ penalizedTerm_nonneg hadm F lam hc hf_nn n x

lemma penalizedTerm_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg) :
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      penalizedTerm hadm F lam c (fun z ↦ f z + g z) n x =
        penalizedTerm hadm F lam c f n x + penalizedTerm hadm F lam c g n x
  | 0, x => pointwiseResolvent_add hadm (by linarith) hf_meas hMf hf_bdd hg_meas hMg hg_bdd x
  | n + 1, x => by
      have hlc : 0 < lam + c := by linarith
      have ih := penalizedTerm_add hadm hF hlam hc hf_meas hMf hf_bdd hg_meas hMg hg_bdd n
      have hcongr : Fᶜ.indicator (penalizedTerm hadm F lam c (fun z ↦ f z + g z) n) =
          fun z ↦ Fᶜ.indicator (penalizedTerm hadm F lam c f n) z +
            Fᶜ.indicator (penalizedTerm hadm F lam c g n) z := by
        ext z
        by_cases hz : z ∈ Fᶜ
        · simp [hz, ih z]
        · simp [hz]
      have hf_n := abs_penalizedTerm_le hadm hF hlam hc hf_meas hMf hf_bdd n
      have hg_n := abs_penalizedTerm_le hadm hF hlam hc hg_meas hMg hg_bdd n
      have hMnf : 0 ≤ (c / (lam + c)) ^ n * (Mf / (lam + c)) := by positivity
      have hMng : 0 ≤ (c / (lam + c)) ^ n * (Mg / (lam + c)) := by positivity
      dsimp only [penalizedTerm]
      rw [hcongr, pointwiseResolvent_add hadm hlc
        ((measurable_penalizedTerm hadm hF lam c hf_meas n).indicator hF.compl) hMnf
        (fun z ↦ by
          by_cases hz : z ∈ Fᶜ <;> simp [hz, hMnf, hf_n z])
        ((measurable_penalizedTerm hadm hF lam c hg_meas n).indicator hF.compl) hMng
        (fun z ↦ by
          by_cases hz : z ∈ Fᶜ <;> simp [hz, hMng, hg_n z]) x, mul_add]

lemma penalizedResolvent_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c (fun z ↦ f z + g z) x =
      penalizedResolvent hadm F lam c f x + penalizedResolvent hadm F lam c g x := by
  dsimp only [penalizedResolvent]
  simp_rw [penalizedTerm_add hadm hF hlam hc hf_meas hMf hf_bdd hg_meas hMg hg_bdd]
  exact (summable_penalizedTerm hadm hF hlam hc hf_meas hMf hf_bdd x).tsum_add
    (summable_penalizedTerm hadm hF hlam hc hg_meas hMg hg_bdd x)

lemma penalizedTerm_const_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam c a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      penalizedTerm hadm F lam c (fun z ↦ a * f z) n x = a * penalizedTerm hadm F lam c f n x
  | 0, x => pointwiseResolvent_const_mul hadm (lam + c) a f x
  | n + 1, x => by
      have ih := penalizedTerm_const_mul hadm F lam c a f n
      have hcongr : Fᶜ.indicator (penalizedTerm hadm F lam c (fun z ↦ a * f z) n) =
          fun z ↦ a * Fᶜ.indicator (penalizedTerm hadm F lam c f n) z := by
        ext z
        by_cases hz : z ∈ Fᶜ <;> simp [hz, ih z]
      dsimp only [penalizedTerm]
      rw [hcongr, pointwiseResolvent_const_mul]
      ring

lemma penalizedResolvent_const_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (lam c a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c (fun z ↦ a * f z) x =
      a * penalizedResolvent hadm F lam c f x := by
  dsimp only [penalizedResolvent]
  simp_rw [penalizedTerm_const_mul]
  exact tsum_mul_left

lemma penalizedResolvent_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c (fun z ↦ f z - g z) x =
      penalizedResolvent hadm F lam c f x - penalizedResolvent hadm F lam c g x := by
  have hsub_eq : (fun z ↦ f z - g z) = fun z ↦ f z + (-1 : ℝ) * g z := funext fun z ↦ by ring
  rw [hsub_eq, penalizedResolvent_add hadm hF hlam hc hf_meas hMf hf_bdd
    (g := fun z ↦ (-1 : ℝ) * g z) (measurable_const.mul hg_meas) hMg
    (fun z ↦ by simpa [abs_mul] using hg_bdd z) x, penalizedResolvent_const_mul]
  ring

lemma penalizedResolvent_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (hle : ∀ z, f z ≤ g z) (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c f x ≤ penalizedResolvent hadm F lam c g x := by
  have hnn : 0 ≤ penalizedResolvent hadm F lam c (fun z ↦ g z - f z) x :=
    penalizedResolvent_nonneg hadm F lam hc (fun z ↦ sub_nonneg.mpr (hle z)) x
  rw [penalizedResolvent_sub hadm hF hlam hc hg_meas hMg hg_bdd hf_meas hMf hf_bdd x] at hnn
  linarith

lemma penalizedResolvent_fixed_point (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c f x =
      pointwiseResolvent hadm (lam + c) f x +
        c * pointwiseResolvent hadm (lam + c)
          (Fᶜ.indicator (penalizedResolvent hadm F lam c f)) x := by
  have hs := summable_penalizedTerm hadm hF hlam hc hf_meas hM hf_bdd x
  rw [penalizedResolvent, hs.tsum_eq_zero_add]
  congr 1
  have hlc : 0 < lam + c := by linarith
  have hgeom : Summable (fun n : ℕ ↦ (c / (lam + c)) ^ n * (M / (lam + c))) :=
    summable_penalized_geom M hlam hc
  let h_fn : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-((lam + c) * t)) *
    pointwiseSemigroup hadm t (Fᶜ.indicator (penalizedTerm hadm F lam c f n)) x
  have h_sum_t : ∀ t ∈ Ioi (0 : ℝ),
      pointwiseSemigroup hadm t (Fᶜ.indicator (penalizedResolvent hadm F lam c f)) x =
        ∑' n : ℕ, pointwiseSemigroup hadm t
          (Fᶜ.indicator (penalizedTerm hadm F lam c f n)) x := fun t ht ↦ by
    let g_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦
      pCan hadm t x z * Fᶜ.indicator (penalizedTerm hadm F lam c f n) z
    have hg_int : ∀ n, Integrable (g_n n) volume := fun n ↦
      pCan_mul_integrable hadm ht x
        ((measurable_penalizedTerm hadm hF lam c hf_meas n).indicator hF.compl)
        (fun z ↦ by
          by_cases hz : z ∈ Fᶜ
          · rw [Set.indicator_of_mem hz]
            exact abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n z
          · rw [Set.indicator_of_notMem hz, abs_zero]; positivity)
    have hg_sum : Summable (fun n ↦ ∫ z, ‖g_n n z‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hgeom
      have h1 : Integrable (fun z ↦ ‖g_n n z‖) volume := (hg_int n).norm
      have h2 : Integrable (fun z ↦
          pCan hadm t x z * ((c / (lam + c)) ^ n * (M / (lam + c)))) volume :=
        (pCan_integrable hadm ht x).mul_const _
      refine (integral_mono h1 h2 fun z ↦ ?_).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x z)]
        refine mul_le_mul_of_nonneg_left ?_ (pCan_nonneg hadm t x z)
        by_cases hz : z ∈ Fᶜ
        · rw [Set.indicator_of_mem hz]
          exact abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n z
        · rw [Set.indicator_of_notMem hz, abs_zero]; positivity
      · rw [integral_mul_const, integral_pCan_eq_one hadm ht x, one_mul]
    have hpt : ∀ z, pCan hadm t x z * Fᶜ.indicator (penalizedResolvent hadm F lam c f) z =
        ∑' n : ℕ, g_n n z := fun z ↦ by
      by_cases hz : z ∈ Fᶜ
      · simp only [g_n, Set.indicator_of_mem hz, penalizedResolvent]
        rw [tsum_mul_left]
      · simp [g_n, Set.indicator_of_notMem hz]
    change ∫ z, pCan hadm t x z * Fᶜ.indicator (penalizedResolvent hadm F lam c f) z =
      ∑' n : ℕ, pointwiseSemigroup hadm t (Fᶜ.indicator (penalizedTerm hadm F lam c f n)) x
    simp_rw [hpt]
    exact (integral_tsum_of_summable_integral_norm hg_int hg_sum).symm
  have hh_int : ∀ n, IntegrableOn (h_fn n) (Ioi 0) volume := fun n ↦
    integrableOn_exp_pointwiseSemigroup hadm hlc
      ((measurable_penalizedTerm hadm hF lam c hf_meas n).indicator hF.compl)
      (by positivity : (0 : ℝ) ≤ (c / (lam + c)) ^ n * (M / (lam + c)))
      (fun z ↦ by
        by_cases hz : z ∈ Fᶜ
        · rw [Set.indicator_of_mem hz]
          exact abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n z
        · rw [Set.indicator_of_notMem hz, abs_zero]; positivity) x
  have hh_sum : Summable (fun n ↦ ∫ t in Ioi (0 : ℝ), ‖h_fn n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      norm_nonneg _) (fun n ↦ ?_) (hgeom.div_const (lam + c))
    have h1 : IntegrableOn (fun t ↦ ‖h_fn n t‖) (Ioi 0) volume := (hh_int n).norm
    have h2 : IntegrableOn (fun t ↦ Real.exp (-((lam + c) * t)) *
        ((c / (lam + c)) ^ n * (M / (lam + c)))) (Ioi 0) volume :=
      (integrableOn_exp_Ioi_val hlc).1.mul_const _
    refine (setIntegral_mono_on h1 h2 measurableSet_Ioi fun t ht ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact abs_pointwiseSemigroup_le hadm ht x
        ((measurable_penalizedTerm hadm hF lam c hf_meas n).indicator hF.compl)
        (by positivity : (0 : ℝ) ≤ (c / (lam + c)) ^ n * (M / (lam + c)))
        (fun z ↦ by
          by_cases hz : z ∈ Fᶜ
          · rw [Set.indicator_of_mem hz]
            exact abs_penalizedTerm_le hadm hF hlam hc hf_meas hM hf_bdd n z
          · rw [Set.indicator_of_notMem hz, abs_zero]; positivity)
    · rw [integral_mul_const, (integrableOn_exp_Ioi_val hlc).2, mul_comm]
      simp only [div_eq_mul_inv]
  have htsum_int : pointwiseResolvent hadm (lam + c)
      (Fᶜ.indicator (penalizedResolvent hadm F lam c f)) x =
      ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), h_fn n t := by
    change ∫ t in Ioi (0 : ℝ), Real.exp (-((lam + c) * t)) *
        pointwiseSemigroup hadm t (Fᶜ.indicator (penalizedResolvent hadm F lam c f)) x =
      ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), h_fn n t
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [h_sum_t t ht, ← tsum_mul_left]]
    exact (integral_tsum_of_summable_integral_norm hh_int hh_sum).symm
  rw [htsum_int, ← tsum_mul_left]
  refine tsum_congr fun n ↦ rfl

lemma penalizedResolvent_unique (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hu_meas : Measurable u) {Mu : ℝ} (hMu : 0 ≤ Mu) (hu_bdd : ∀ z, |u z| ≤ Mu)
    (hfp : ∀ x, u x = pointwiseResolvent hadm (lam + c) f x +
      c * pointwiseResolvent hadm (lam + c) (Fᶜ.indicator u) x)
    (x : EuclideanSpace ℝ (Fin d)) :
    u x = penalizedResolvent hadm F lam c f x := by
  have hlc : 0 < lam + c := by linarith
  have h_p_meas := measurable_penalizedResolvent hadm hF hlam hc hf_meas hM hf_bdd
  let S₀ : ℝ := Mu + M / lam
  have hS₀ : 0 ≤ S₀ := by positivity
  have hstep : ∀ k : ℕ, ∀ z,
      |u z - penalizedResolvent hadm F lam c f z| ≤ (c / (lam + c)) ^ k * S₀ := by
    intro k
    induction k with
    | zero =>
        intro z
        simpa using (abs_sub _ _).trans (add_le_add (hu_bdd z)
          (abs_penalizedResolvent_le hadm hF hlam hc hf_meas hM hf_bdd z))
    | succ k ih =>
        intro z
        let Mk : ℝ := (c / (lam + c)) ^ k * S₀
        have hMk : 0 ≤ Mk := by positivity
        have heq_diff : u z - penalizedResolvent hadm F lam c f z =
            c * pointwiseResolvent hadm (lam + c)
              (fun w ↦ Fᶜ.indicator u w -
                Fᶜ.indicator (penalizedResolvent hadm F lam c f) w) z := by
          rw [hfp z, penalizedResolvent_fixed_point hadm hF hlam hc hf_meas hM hf_bdd z]
          have hsub := pointwiseResolvent_sub hadm hlc (hu_meas.indicator hF.compl) hMu
            (fun w ↦ by
              by_cases hw : w ∈ Fᶜ <;> simp [hw, hMu, hu_bdd w])
            (h_p_meas.indicator hF.compl) (div_nonneg hM hlam.le)
            (fun w ↦ by
              by_cases hw : w ∈ Fᶜ
              · simp [hw, abs_penalizedResolvent_le hadm hF hlam hc hf_meas hM hf_bdd w]
              · simp [hw, div_nonneg hM hlam.le]) z
          rw [hsub]; ring
        have hind_bdd : ∀ w,
            |Fᶜ.indicator u w - Fᶜ.indicator (penalizedResolvent hadm F lam c f) w| ≤ Mk := by
          intro w
          by_cases hw : w ∈ Fᶜ
          · simp only [Set.indicator_of_mem hw]; exact ih w
          · simp only [Set.indicator_of_notMem hw, sub_self, abs_zero]; exact hMk
        have hres := abs_pointwiseResolvent_le hadm hlc
          ((hu_meas.indicator hF.compl).sub (h_p_meas.indicator hF.compl)) hMk hind_bdd z
        rw [heq_diff, abs_mul, abs_of_nonneg hc]
        calc c * |pointwiseResolvent hadm (lam + c)
                (fun w ↦ Fᶜ.indicator u w -
                  Fᶜ.indicator (penalizedResolvent hadm F lam c f) w) z|
            ≤ c * (Mk / (lam + c)) := mul_le_mul_of_nonneg_left hres hc
          _ = (c / (lam + c)) ^ (k + 1) * S₀ := by dsimp only [Mk]; rw [pow_succ]; ring
  have hlim : Tendsto (fun k : ℕ ↦ (c / (lam + c)) ^ k * S₀) atTop (nhds (0 * S₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc hlc.le)
      ((div_lt_one hlc).mpr (by linarith))).mul_const S₀
  rw [zero_mul] at hlim
  have hle0 : |u x - penalizedResolvent hadm F lam c f x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ hstep k x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

lemma penalizedResolvent_eq_pointwiseResolvent_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c f x =
      pointwiseResolvent hadm lam
        (fun z ↦ f z - c * F.indicator (penalizedResolvent hadm F lam c f) z) x := by
  have hlc : 0 < lam + c := by linarith
  let u := penalizedResolvent hadm F lam c f
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z - c * F.indicator u z
  let v := pointwiseResolvent hadm lam g
  have hu_meas : Measurable u := measurable_penalizedResolvent hadm hF hlam hc hf_meas hM hf_bdd
  have hu_bdd : ∀ z, |u z| ≤ M / lam :=
    abs_penalizedResolvent_le hadm hF hlam hc hf_meas hM hf_bdd
  let Mg : ℝ := M + c * (M / lam)
  have hMg : 0 ≤ Mg := by positivity
  have hg_meas : Measurable g := hf_meas.sub (measurable_const.mul (hu_meas.indicator hF))
  have hg_bdd : ∀ z, |g z| ≤ Mg := fun z ↦ by
    refine (abs_sub _ _).trans (add_le_add (hf_bdd z) ?_)
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz]; exact hu_bdd z
    · rw [Set.indicator_of_notMem hz, abs_zero]; positivity
  have hv_meas : Measurable v := measurable_pointwiseResolvent hadm lam hg_meas
  have hv_bdd : ∀ z, |v z| ≤ Mg / lam := abs_pointwiseResolvent_le hadm hlam hg_meas hMg hg_bdd
  have hu_eq : ∀ z, u z = pointwiseResolvent hadm (lam + c) g z +
      c * pointwiseResolvent hadm (lam + c) u z := fun z ↦ by
    have hsplit_ind : (fun w ↦ f w + c * Fᶜ.indicator u w) =
        fun w ↦ g w + c * u w := funext fun w ↦ by
      by_cases hw : w ∈ F <;> simp [g, hw]
    have hu1 := penalizedResolvent_fixed_point hadm hF hlam hc hf_meas hM hf_bdd z
    have hadd1 := pointwiseResolvent_add hadm hlc hf_meas hM hf_bdd
      ((hu_meas.indicator hF.compl).const_mul c) (mul_nonneg hc (div_nonneg hM hlam.le))
      (fun w ↦ by
        rw [abs_mul, abs_of_nonneg hc]
        by_cases hw : w ∈ Fᶜ
        · rw [Set.indicator_of_mem hw]; exact mul_le_mul_of_nonneg_left (hu_bdd w) hc
        · rw [Set.indicator_of_notMem hw, abs_zero, mul_zero]; positivity) z
    have hadd2 := pointwiseResolvent_add hadm hlc hg_meas hMg hg_bdd
      (hu_meas.const_mul c) (mul_nonneg hc (div_nonneg hM hlam.le))
      (fun w ↦ by
        rw [abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hu_bdd w) hc) z
    rw [pointwiseResolvent_const_mul] at hadd1 hadd2
    rw [← hadd1, hsplit_ind, hadd2] at hu1
    exact hu1
  have hv_eq : ∀ z, v z = pointwiseResolvent hadm (lam + c) g z +
      c * pointwiseResolvent hadm (lam + c) v z := fun z ↦ by
    have hsub := pointwiseResolvent_sub_add hadm hlam hc hg_meas hMg hg_bdd z
    dsimp only [v]
    linarith
  let S₀ : ℝ := M / lam + Mg / lam
  have hS₀ : 0 ≤ S₀ := by positivity
  have hstep : ∀ k : ℕ, ∀ z, |u z - v z| ≤ (c / (lam + c)) ^ k * S₀ := by
    intro k
    induction k with
    | zero =>
        intro z
        simpa using (abs_sub _ _).trans (add_le_add (hu_bdd z) (hv_bdd z))
    | succ k ih =>
        intro z
        let Mk : ℝ := (c / (lam + c)) ^ k * S₀
        have hMk : 0 ≤ Mk := by positivity
        have heq : u z - v z = c * pointwiseResolvent hadm (lam + c) (fun w ↦ u w - v w) z := by
          rw [hu_eq z, hv_eq z,
            pointwiseResolvent_sub hadm hlc hu_meas (div_nonneg hM hlam.le) hu_bdd
              hv_meas (div_nonneg hMg hlam.le) hv_bdd z]
          ring
        have hres := abs_pointwiseResolvent_le hadm hlc (hu_meas.sub hv_meas) hMk ih z
        rw [heq, abs_mul, abs_of_nonneg hc]
        calc c * |pointwiseResolvent hadm (lam + c) (fun w ↦ u w - v w) z|
            ≤ c * (Mk / (lam + c)) := mul_le_mul_of_nonneg_left hres hc
          _ = (c / (lam + c)) ^ (k + 1) * S₀ := by dsimp only [Mk]; rw [pow_succ]; ring
  have hlim : Tendsto (fun k : ℕ ↦ (c / (lam + c)) ^ k * S₀) atTop (nhds (0 * S₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc hlc.le)
      ((div_lt_one hlc).mpr (by linarith))).mul_const S₀
  rw [zero_mul] at hlim
  have hle0 : |u x - v x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ hstep k x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

lemma pointwiseResolvent_sub_penalizedResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam f x - penalizedResolvent hadm F lam c f x =
      penalizedResolvent hadm F lam c
        (fun z ↦ c * F.indicator (pointwiseResolvent hadm lam f) z) x := by
  have hlc : 0 < lam + c := by linarith
  let Rf := pointwiseResolvent hadm lam f
  let u := penalizedResolvent hadm F lam c f
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c * F.indicator Rf z
  have hRf_meas : Measurable Rf := measurable_pointwiseResolvent hadm lam hf_meas
  have hRf_bdd : ∀ z, |Rf z| ≤ M / lam := abs_pointwiseResolvent_le hadm hlam hf_meas hM hf_bdd
  have hu_meas : Measurable u := measurable_penalizedResolvent hadm hF hlam hc hf_meas hM hf_bdd
  have hu_bdd : ∀ z, |u z| ≤ M / lam :=
    abs_penalizedResolvent_le hadm hF hlam hc hf_meas hM hf_bdd
  let Mg : ℝ := c * (M / lam)
  have hMg : 0 ≤ Mg := by positivity
  have hg_meas : Measurable g := (hRf_meas.indicator hF).const_mul c
  have hg_bdd : ∀ z, |g z| ≤ Mg := fun z ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz]; exact mul_le_mul_of_nonneg_left (hRf_bdd z) hc
    · rw [Set.indicator_of_notMem hz, abs_zero, mul_zero]; exact hMg
  refine penalizedResolvent_unique hadm hF hlam hc hg_meas hMg hg_bdd
    (hRf_meas.sub hu_meas) (by positivity)
    (fun z ↦ (abs_sub _ _).trans (add_le_add (hRf_bdd z) (hu_bdd z)))
    (fun z ↦ ?_) x
  have hRf_eq := pointwiseResolvent_sub_add hadm hlam hc hf_meas hM hf_bdd z
  have hu_eq := penalizedResolvent_fixed_point hadm hF hlam hc hf_meas hM hf_bdd z
  have hdiff : Rf z - u z = c * (pointwiseResolvent hadm (lam + c) Rf z -
      pointwiseResolvent hadm (lam + c) (Fᶜ.indicator u) z) := by
    dsimp only [Rf, u]; linarith
  have hsub1 := pointwiseResolvent_sub hadm hlc hRf_meas (div_nonneg hM hlam.le) hRf_bdd
    (hu_meas.indicator hF.compl) (div_nonneg hM hlam.le)
    (fun w ↦ by
      by_cases hw : w ∈ Fᶜ <;> simp [hw, div_nonneg hM hlam.le, hu_bdd w]) z
  have hsplit : (fun w ↦ Rf w - Fᶜ.indicator u w) =
      fun w ↦ F.indicator Rf w + Fᶜ.indicator (Rf - u) w := funext fun w ↦ by
    by_cases hw : w ∈ F <;> simp [hw]
  have hadd1 := pointwiseResolvent_add hadm hlc (hRf_meas.indicator hF) (div_nonneg hM hlam.le)
    (fun w ↦ by
      by_cases hw : w ∈ F <;> simp [hw, div_nonneg hM hlam.le, hRf_bdd w])
    ((hRf_meas.sub hu_meas).indicator hF.compl)
    (add_nonneg (div_nonneg hM hlam.le) (div_nonneg hM hlam.le))
    (fun w ↦ by
      by_cases hw : w ∈ Fᶜ
      · rw [Set.indicator_of_mem hw]; exact (abs_sub _ _).trans (add_le_add (hRf_bdd w) (hu_bdd w))
      · rw [Set.indicator_of_notMem hw, abs_zero]; positivity) z
  rw [← hsub1, hsplit, hadd1, mul_add] at hdiff
  dsimp only [Pi.sub_apply]
  rw [hdiff, ← pointwiseResolvent_const_mul]

lemma penalizedResolvent_sub_antitone_c (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c₁ c₂ : ℝ} (hlam : 0 < lam) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c₁ f x - penalizedResolvent hadm F lam c₂ f x =
      penalizedResolvent hadm F lam c₂
        (fun z ↦ (c₂ - c₁) * F.indicator (penalizedResolvent hadm F lam c₁ f) z) x := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc₁₂
  have hlc₂ : 0 < lam + c₂ := by linarith
  let u₁ := penalizedResolvent hadm F lam c₁ f
  let u₂ := penalizedResolvent hadm F lam c₂ f
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (c₂ - c₁) * F.indicator u₁ z
  have hu₁_meas : Measurable u₁ := measurable_penalizedResolvent hadm hF hlam hc₁ hf_meas hM hf_bdd
  have hu₂_meas : Measurable u₂ := measurable_penalizedResolvent hadm hF hlam hc₂ hf_meas hM hf_bdd
  have hu₁_bdd : ∀ z, |u₁ z| ≤ M / lam :=
    abs_penalizedResolvent_le hadm hF hlam hc₁ hf_meas hM hf_bdd
  have hu₂_bdd : ∀ z, |u₂ z| ≤ M / lam :=
    abs_penalizedResolvent_le hadm hF hlam hc₂ hf_meas hM hf_bdd
  let Mg : ℝ := (c₂ - c₁) * (M / lam)
  have hMg : 0 ≤ Mg := mul_nonneg (sub_nonneg.mpr hc₁₂) (div_nonneg hM hlam.le)
  have hg_meas : Measurable g := (hu₁_meas.indicator hF).const_mul (c₂ - c₁)
  have hg_bdd : ∀ z, |g z| ≤ Mg := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc₁₂)]
    by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left (hu₁_bdd z) (sub_nonneg.mpr hc₁₂)
    · rw [Set.indicator_of_notMem hz, abs_zero, mul_zero]; exact hMg
  refine penalizedResolvent_unique hadm hF hlam hc₂ hg_meas hMg hg_bdd
    (hu₁_meas.sub hu₂_meas) (by positivity)
    (fun z ↦ (abs_sub _ _).trans (add_le_add (hu₁_bdd z) (hu₂_bdd z)))
    (fun z ↦ ?_) x
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f w - c₁ * F.indicator u₁ w
  let Mf₁ : ℝ := M + c₁ * (M / lam)
  have hMf₁ : 0 ≤ Mf₁ := by positivity
  have hf₁_meas : Measurable f₁ := hf_meas.sub ((hu₁_meas.indicator hF).const_mul c₁)
  have hf₁_bdd : ∀ w, |f₁ w| ≤ Mf₁ := fun w ↦ by
    refine (abs_sub _ _).trans (add_le_add (hf_bdd w) ?_)
    rw [abs_mul, abs_of_nonneg hc₁]
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw]; exact mul_le_mul_of_nonneg_left (hu₁_bdd w) hc₁
    · rw [Set.indicator_of_notMem hw, abs_zero, mul_zero]; positivity
  have hu₁_fun : u₁ = pointwiseResolvent hadm lam f₁ := funext fun w ↦
    penalizedResolvent_eq_pointwiseResolvent_sub hadm hF hlam hc₁ hf_meas hM hf_bdd w
  have hu₁_add := pointwiseResolvent_sub_add hadm hlam hc₂ hf₁_meas hMf₁ hf₁_bdd z
  rw [← hu₁_fun] at hu₁_add
  have hu₁_rep : u₁ z = pointwiseResolvent hadm (lam + c₂) f₁ z +
      c₂ * pointwiseResolvent hadm (lam + c₂) u₁ z := by linarith
  have hu₂_rep := penalizedResolvent_fixed_point hadm hF hlam hc₂ hf_meas hM hf_bdd z
  have hu₁_split : pointwiseResolvent hadm (lam + c₂) f₁ z +
      c₂ * pointwiseResolvent hadm (lam + c₂) u₁ z =
      pointwiseResolvent hadm (lam + c₂) (fun w ↦ f w + g w) z +
        c₂ * pointwiseResolvent hadm (lam + c₂) (Fᶜ.indicator u₁) z := by
    have h1 := pointwiseResolvent_add hadm hlc₂ hf₁_meas hMf₁ hf₁_bdd
      (hu₁_meas.const_mul c₂) (mul_nonneg hc₂ (div_nonneg hM hlam.le))
      (fun w ↦ by
        rw [abs_mul, abs_of_nonneg hc₂]
        exact mul_le_mul_of_nonneg_left (hu₁_bdd w) hc₂) z
    have h2 := pointwiseResolvent_add hadm hlc₂ (hf_meas.add hg_meas)
      (hM.trans (le_add_of_nonneg_right hMg))
      (fun w ↦ (abs_add_le _ _).trans (add_le_add (hf_bdd w) (hg_bdd w)))
      ((hu₁_meas.indicator hF.compl).const_mul c₂) (mul_nonneg hc₂ (div_nonneg hM hlam.le))
      (fun w ↦ by
        rw [abs_mul, abs_of_nonneg hc₂]
        by_cases hw : w ∈ Fᶜ
        · rw [Set.indicator_of_mem hw]; exact mul_le_mul_of_nonneg_left (hu₁_bdd w) hc₂
        · rw [Set.indicator_of_notMem hw, abs_zero, mul_zero]; positivity) z
    have hfg : (fun w ↦ f₁ w + c₂ * u₁ w) =
        fun w ↦ (f w + g w) + c₂ * Fᶜ.indicator u₁ w := funext fun w ↦ by
      by_cases hw : w ∈ F
      · simp [f₁, g, hw]; ring
      · simp [f₁, g, hw]
    have h2' : pointwiseResolvent hadm (lam + c₂) (fun w ↦ (f w + g w) + c₂ * Fᶜ.indicator u₁ w) z =
        pointwiseResolvent hadm (lam + c₂) (fun w ↦ f w + g w) z +
          c₂ * pointwiseResolvent hadm (lam + c₂) (Fᶜ.indicator u₁) z := by
      rw [← pointwiseResolvent_const_mul]; exact h2
    rw [← pointwiseResolvent_const_mul, ← h1, hfg, h2']
  rw [hu₁_split] at hu₁_rep
  have hadd_fg := pointwiseResolvent_add hadm hlc₂ hf_meas hM hf_bdd hg_meas hMg hg_bdd z
  have hsub_ind := pointwiseResolvent_sub hadm hlc₂
    (hu₁_meas.indicator hF.compl) (div_nonneg hM hlam.le)
    (fun w ↦ by
      by_cases hw : w ∈ Fᶜ <;> simp [hw, div_nonneg hM hlam.le, hu₁_bdd w])
    (hu₂_meas.indicator hF.compl) (div_nonneg hM hlam.le)
    (fun w ↦ by
      by_cases hw : w ∈ Fᶜ <;> simp [hw, div_nonneg hM hlam.le, hu₂_bdd w]) z
  have hind_diff : (fun w ↦ Fᶜ.indicator u₁ w - Fᶜ.indicator u₂ w) =
      Fᶜ.indicator (fun w ↦ u₁ w - u₂ w) := funext fun w ↦ by
    by_cases hw : w ∈ Fᶜ <;> simp [hw]
  rw [hadd_fg] at hu₁_rep
  have hsub_final : u₁ z - u₂ z =
      pointwiseResolvent hadm (lam + c₂) g z +
        c₂ * (pointwiseResolvent hadm (lam + c₂) (Fᶜ.indicator u₁) z -
          pointwiseResolvent hadm (lam + c₂) (Fᶜ.indicator u₂) z) := by
    dsimp only [u₂] at hu₂_rep ⊢
    linarith
  dsimp only [Pi.sub_apply]
  rw [hsub_final, ← hsub_ind, hind_diff]
  rfl

lemma penalizedResolvent_antitone_c (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c₁ c₂ : ℝ} (hlam : 0 < lam) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) (hf_nn : ∀ z, 0 ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c₂ f x ≤ penalizedResolvent hadm F lam c₁ f x := by
  have hdiff := penalizedResolvent_sub_antitone_c hadm hF hlam hc₁ hc₁₂ hf_meas hM hf_bdd x
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc₁₂
  have hnn : 0 ≤ penalizedResolvent hadm F lam c₂
      (fun z ↦ (c₂ - c₁) * F.indicator (penalizedResolvent hadm F lam c₁ f) z) x :=
    penalizedResolvent_nonneg hadm F lam hc₂ (fun z ↦ mul_nonneg (sub_nonneg.mpr hc₁₂)
      (Set.indicator_nonneg (fun _ _ ↦ penalizedResolvent_nonneg hadm F lam hc₁ hf_nn z) z)) x
  linarith

end PenalizedResolvent

end ProbabilityTheory

