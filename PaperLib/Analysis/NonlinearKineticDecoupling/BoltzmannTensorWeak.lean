module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakTools

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor-Product Weak $L^1$ Convergence and Vitali $L^1$ Convergence

Product-space uniqueness via Dynkin's $\pi$-$\lambda$ theorem, subsequence criterion for weak
$L^1$ convergence, tensor-product weak $L^1$ convergence for Boltzmann collision products (both
pre- and post-collisional on energy-invariant balls), and Vitali $L^1$ convergence via Egorov's
theorem.

## Main declarations

- Product uniqueness & weak $L^1$ criteria: `MeasureTheory.ae_eq_of_forall_rect_integral_eq`,
  `MeasureTheory.ae_eq_of_forall_rect3_integral_eq`,
  `MeasureTheory.tendstoWeakL1_of_subseq_unique`,
  `MeasureTheory.unif_high_tail_of_unifEquiIntegrable`.
- Tensor-product weak $L^1$ convergence: `MeasureTheory.tendstoWeakL1_tensorProd`,
  `MeasureTheory.tendstoWeakL1_elasticPostVelProd`.
- Vitali $L^1$ convergence: `MeasureTheory.exists_setIntegral_abs_le_of_integrable`,
  `MeasureTheory.tendsto_L1_of_ae_tendsto_of_unifEquiIntegrable_finite`,
  `MeasureTheory.tendsto_L1_of_ae_tendsto_of_unifEquiIntegrable_of_tight`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section TensorWeakL1

/-- Two integrable functions on a finite product measure space with equal integrals over all
measurable rectangles are equal almost everywhere. -/
theorem ae_eq_of_forall_rect_integral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g : α × β → ℝ} (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hrect : ∀ (A : Set α) (B : Set β), MeasurableSet A → MeasurableSet B →
      ∫ p in A ×ˢ B, f p ∂(μ.prod ν) = ∫ p in A ×ˢ B, g p ∂(μ.prod ν)) :
    f =ᵐ[μ.prod ν] g := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ hf.integrableOn) (fun s _ _ ↦ hg.integrableOn) fun S hS _ ↦ ?_
  have huniv : ∫ p, f p ∂(μ.prod ν) = ∫ p, g p ∂(μ.prod ν) := by
    have h := hrect univ univ MeasurableSet.univ MeasurableSet.univ
    simpa [univ_prod_univ] using h
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (by simp) ?_ ?_ ?_ S hS
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · intro T hT hTeq
    have hfT := integral_add_compl hT hf
    have hgT := integral_add_compl hT hg
    linarith
  · intro F hFdisj hFmeas hFeq
    rw [integral_iUnion hFmeas hFdisj hf.integrableOn,
      integral_iUnion hFmeas hFdisj hg.integrableOn]
    simp_rw [hFeq]

/-- Three-fold product uniqueness on a finite product measure space: two integrable functions with
equal integrals over all measurable boxes $C \times (A \times B)$ are equal almost everywhere on
$Z \times (V \times V)$. -/
theorem ae_eq_of_forall_rect3_integral_eq {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    {ζ : Measure Z} {ν : Measure V} [IsFiniteMeasure ζ] [IsFiniteMeasure ν]
    {f g : Z × (V × V) → ℝ}
    (hf : Integrable f (ζ.prod (ν.prod ν))) (hg : Integrable g (ζ.prod (ν.prod ν)))
    (hbox : ∀ (C : Set Z) (A B : Set V),
      MeasurableSet C → MeasurableSet A → MeasurableSet B →
      ∫ q in C ×ˢ (A ×ˢ B), f q ∂(ζ.prod (ν.prod ν)) =
        ∫ q in C ×ˢ (A ×ˢ B), g q ∂(ζ.prod (ν.prod ν))) :
    f =ᵐ[ζ.prod (ν.prod ν)] g := by
  refine ae_eq_of_forall_rect_integral_eq hf hg fun C S hC hS ↦ ?_
  let FC : V × V → ℝ := fun p ↦ ∫ z in C, f (z, p) ∂ζ
  let GC : V × V → ℝ := fun p ↦ ∫ z in C, g (z, p) ∂ζ
  have hf_res : Integrable f ((ζ.restrict C).prod (ν.prod ν)) :=
    hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hg_res : Integrable g ((ζ.restrict C).prod (ν.prod ν)) :=
    hg.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hFC_int : Integrable FC (ν.prod ν) := hf_res.integral_prod_right
  have hGC_int : Integrable GC (ν.prod ν) := hg_res.integral_prod_right
  have hslice : ∀ (T : Set (V × V)), MeasurableSet T →
      (∫ q in C ×ˢ T, f q ∂(ζ.prod (ν.prod ν))) = ∫ p in T, FC p ∂(ν.prod ν) := by
    intro T hT
    rw [← Measure.prod_restrict,
      integral_prod_symm _ (hf.mono_measure (Measure.prod_mono
        Measure.restrict_le_self Measure.restrict_le_self))]
  have hslice_g : ∀ (T : Set (V × V)), MeasurableSet T →
      (∫ q in C ×ˢ T, g q ∂(ζ.prod (ν.prod ν))) = ∫ p in T, GC p ∂(ν.prod ν) := by
    intro T hT
    rw [← Measure.prod_restrict,
      integral_prod_symm _ (hg.mono_measure (Measure.prod_mono
        Measure.restrict_le_self Measure.restrict_le_self))]
  have hFG : FC =ᵐ[ν.prod ν] GC := by
    refine ae_eq_of_forall_rect_integral_eq hFC_int hGC_int fun A B hA hB ↦ ?_
    rw [← hslice (A ×ˢ B) (hA.prod hB), ← hslice_g (A ×ˢ B) (hA.prod hB)]
    exact hbox C A B hC hA hB
  rw [hslice S hS, hslice_g S hS]
  exact setIntegral_congr_ae hS (hFG.mono fun _ hp _ ↦ hp)

/-- Subsequence criterion for weak $L^1$ convergence on a finite measure space: if an
$L^1$-bounded uniformly equi-integrable sequence has every weakly convergent subsequence
converging a.e. to an integrable function $f$, then the whole sequence converges weakly to $f$. -/
theorem tendstoWeakL1_of_subseq_unique {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ) (hf_int : Integrable f μ)
    (hu_bdd : ∀ n, ∫ x, |u n x| ∂μ ≤ C) (hu_equi : UnifEquiIntegrable μ u)
    (huniq : ∀ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ →
      TendstoWeakL1 μ (u ∘ φ) h → h =ᵐ[μ] f) :
    TendstoWeakL1 μ u f := by
  refine ⟨hu_int, hf_int, fun g hgm hg_bdd ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ k : ℕ, ∃ n ≥ k,
      ε ≤ |∫ x, u n x * g x ∂μ - ∫ x, f x * g x ∂μ| := by
    intro k
    obtain ⟨n, hn, hdist⟩ := hbad k
    exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
  choose F hF_ge hF_bad using hstep
  let φ : ℕ → ℕ := Nat.rec (F 0) (fun _ prev ↦ F (prev + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hF_ge (φ n + 1))
  have hφ_bad : ∀ n, ε ≤ |∫ x, u (φ n) x * g x ∂μ - ∫ x, f x * g x ∂μ| := by
    intro n; cases n with
    | zero => exact hF_bad 0
    | succ m => exact hF_bad (φ m + 1)
  have huφ_equi : UnifEquiIntegrable μ (u ∘ φ) := fun η hη ↦ by
    obtain ⟨δ, hδ, hδb⟩ := hu_equi η hη
    exact ⟨δ, hδ, fun n s hs hμs ↦ hδb (φ n) s hs hμs⟩
  obtain ⟨h, ψ, _, hψ, hlim⟩ := exists_subseq_tendstoWeakL1_of_finite
    (fun n ↦ hu_int (φ n)) (fun n ↦ hu_bdd (φ n)) huφ_equi
  have heq : h =ᵐ[μ] f := huniq (φ ∘ ψ) h (hφ.comp hψ) hlim
  have hlim_f := (hlim.congr_limit heq).2.2 g hgm hg_bdd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_f) ε hε
  have hN1 : |∫ x, u (φ (ψ N)) x * g x ∂μ - ∫ x, f x * g x ∂μ| < ε := by
    simpa [Real.dist_eq] using hN N le_rfl
  linarith [hφ_bad (ψ N)]

/-- Pointwise truncation inequality for a non-negative product $a b$. -/
private lemma mul_le_sq_add_trunc {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) :
    a * b ≤ A ^ 2 + (if A < a then a else 0) * b + a * (if A < b then b else 0) := by
  split_ifs with haA hbA hbA
  · nlinarith [sq_nonneg A, mul_nonneg ha hb]
  · nlinarith [sq_nonneg A]
  · nlinarith [sq_nonneg A]
  · have ha' : a ≤ A := le_of_not_gt haA
    have hb' : b ≤ A := le_of_not_gt hbA
    nlinarith

/-- Uniform equi-integrability on a finite space implies uniform tail integrability over high
level sets $\{|u_n| > A\}$. -/
lemma unif_high_tail_of_unifEquiIntegrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ) (hu_bdd : ∀ n, ∫ x, |u n x| ∂μ ≤ C)
    (hu_equi : UnifEquiIntegrable μ u) (hu_meas : ∀ n, Measurable (u n)) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ n, ∫ x in {x | A < |u n x|}, |u n x| ∂μ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := hu_equi ε hε
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : ℝ := C' / δ
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, fun n ↦ ?_⟩
  have hS_meas : MeasurableSet {x | A < |u n x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hu_meas n))
  refine hδb n {x | A < |u n x|} hS_meas ?_
  have hmark : ENNReal.ofReal A * μ {x | A < |u n x|} ≤ ∫⁻ x, ENNReal.ofReal |u n x| ∂μ := by
    calc ENNReal.ofReal A * μ {x | A < |u n x|}
        = ∫⁻ _ in {x | A < |u n x|}, ENNReal.ofReal A ∂μ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x | A < |u n x|}, ENNReal.ofReal |u n x| ∂μ :=
            setLIntegral_mono' hS_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (le_of_lt hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal |u n x| ∂μ := setLIntegral_le_lintegral _ _
  have hlint : ∫⁻ x, ENNReal.ofReal |u n x| ∂μ ≤ ENNReal.ofReal C' := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hu_bdd n).trans (le_max_left _ _))
  have hmu_le : μ {x | A < |u n x|} ≤ ENNReal.ofReal (C' / A) := by
    rw [ENNReal.ofReal_div_of_pos hA_pos, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hA_pos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmark.trans hlint
  have hCA : C' / A = δ := by dsimp only [A]; field_simp
  rwa [hCA] at hmu_le

/-- Tensor-product weak $L^1$ convergence: if non-negative uniformly equi-integrable functions
$u_n(z, v)$ have uniformly bounded velocity mass $\int u_n(z, v)\,d\nu \le M$ and their velocity
averages $\int_A u_n(z, v)\,d\nu$ converge in $L^1(Z)$ to $\int_A f(z, v)\,d\nu$, then
$u_n(z, v) u_n(z, w) \rightharpoonup f(z, v) f(z, w)$ weakly in $L^1(Z \times V \times V)$. -/
theorem tendstoWeakL1_tensorProd {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    {ζ : Measure Z} {ν : Measure V} [IsFiniteMeasure ζ] [IsFiniteMeasure ν]
    {u : ℕ → Z → V → ℝ} {f : Z → V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_meas : ∀ n, Measurable (Function.uncurry (u n)))
    (hf_meas : Measurable (Function.uncurry f))
    (hu_nn : ∀ n z v, 0 ≤ u n z v) (hf_nn : ∀ z v, 0 ≤ f z v)
    (hu_int : ∀ n, Integrable (Function.uncurry (u n)) (ζ.prod ν))
    (hf_int : Integrable (Function.uncurry f) (ζ.prod ν))
    (hu_M : ∀ n, ∀ᵐ z ∂ζ, ∫ v, u n z v ∂ν ≤ M)
    (hf_M : ∀ᵐ z ∂ζ, ∫ v, f z v ∂ν ≤ M)
    (hu_equi : UnifEquiIntegrable (ζ.prod ν) (fun n p ↦ u n p.1 p.2))
    (havg : ∀ A : Set V, MeasurableSet A →
      Tendsto (fun n ↦ ∫ z, |(∫ v in A, u n z v ∂ν) - ∫ v in A, f z v ∂ν| ∂ζ)
        atTop (𝓝 0)) :
    TendstoWeakL1 (ζ.prod (ν.prod ν))
      (fun n q ↦ u n q.1 q.2.1 * u n q.1 q.2.2) (fun q ↦ f q.1 q.2.1 * f q.1 q.2.2) := by
  let μ3 : Measure (Z × (V × V)) := ζ.prod (ν.prod ν)
  let P : ℕ → Z × (V × V) → ℝ := fun n q ↦ u n q.1 q.2.1 * u n q.1 q.2.2
  let Pf : Z × (V × V) → ℝ := fun q ↦ f q.1 q.2.1 * f q.1 q.2.2
  -- Helper: integrability & L1 bound of tensor product `g(z,v)*g(z,w)`
  have hprod_int : ∀ (g : Z → V → ℝ),
      Measurable (Function.uncurry g) → (∀ z v, 0 ≤ g z v) →
      Integrable (Function.uncurry g) (ζ.prod ν) → (∀ᵐ z ∂ζ, ∫ v, g z v ∂ν ≤ M) →
      Integrable (fun q : Z × (V × V) ↦ g q.1 q.2.1 * g q.1 q.2.2) μ3 ∧
        ∫ q, |g q.1 q.2.1 * g q.1 q.2.2| ∂μ3 ≤ M ^ 2 * ζ.real univ := by
    intro g hgm hgnn hgint hgM
    have hmeas3 : Measurable (fun q : Z × (V × V) ↦ g q.1 q.2.1 * g q.1 q.2.2) :=
      (hgm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hgm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hslice_int : ∀ᵐ z ∂ζ, Integrable (g z) ν := hgint.prod_right_ae
    have hlint : ∫⁻ q, ‖g q.1 q.2.1 * g q.1 q.2.2‖ₑ ∂μ3 ≤
        ENNReal.ofReal (M ^ 2) * ζ univ := by
      rw [lintegral_prod _ hmeas3.eNorm.aemeasurable]
      have hae : ∀ᵐ z ∂ζ,
          (∫⁻ p : V × V, ‖g z p.1 * g z p.2‖ₑ ∂(ν.prod ν)) ≤ ENNReal.ofReal (M ^ 2) := by
        filter_upwards [hslice_int, hgM] with z hzint hzM
        have hgmz : Measurable (g z) := hgm.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_prod _ (show AEMeasurable (fun p : V × V ↦ ‖g z p.1 * g z p.2‖ₑ) (ν.prod ν)
          from ((hgmz.comp measurable_fst).mul (hgmz.comp measurable_snd)).eNorm.aemeasurable)]
        have hinner : ∀ v, (∫⁻ w, ‖g z v * g z w‖ₑ ∂ν) =
            ‖g z v‖ₑ * ∫⁻ w, ‖g z w‖ₑ ∂ν := fun v ↦ by
          simp_rw [eNorm_mul]; exact lintegral_const_mul _ hgmz.eNorm
        simp_rw [hinner, lintegral_mul_const _ hgmz.eNorm]
        have h1 : ∫⁻ v, ‖g z v‖ₑ ∂ν ≤ ENNReal.ofReal M := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hzint]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [Real.norm_of_nonneg (hgnn z _)] using hzM
        rw [sq, ENNReal.ofReal_mul hM]
        exact mul_le_mul' h1 h1
      calc ∫⁻ z, ∫⁻ p, ‖g z p.1 * g z p.2‖ₑ ∂(ν.prod ν) ∂ζ
          ≤ ∫⁻ _, ENNReal.ofReal (M ^ 2) ∂ζ := lintegral_mono_ae hae
        _ = ENNReal.ofReal (M ^ 2) * ζ univ := by rw [lintegral_const]
    have hint3 : Integrable (fun q : Z × (V × V) ↦ g q.1 q.2.1 * g q.1 q.2.2) μ3 :=
      ⟨hmeas3.aestronglyMeasurable, lt_of_le_of_lt hlint
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ζ univ))⟩
    refine ⟨hint3, ?_⟩
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ζ univ)) hlint
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint3,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg M)] at hle
    simpa only [Real.norm_eq_abs, Measure.real_def] using hle
  have hP_int : ∀ n, Integrable (P n) μ3 := fun n ↦
    (hprod_int (u n) (hu_meas n) (hu_nn n) (hu_int n) (hu_M n)).1
  have hP_bdd : ∀ n, ∫ q, |P n q| ∂μ3 ≤ M ^ 2 * ζ.real univ := fun n ↦
    (hprod_int (u n) (hu_meas n) (hu_nn n) (hu_int n) (hu_M n)).2
  have hPf_int : Integrable Pf μ3 := (hprod_int f hf_meas hf_nn hf_int hf_M).1
  -- Uniform L1 bound for `u n` on `ζ.prod ν`
  have hu_bdd : ∀ n, ∫ p, |u n p.1 p.2| ∂(ζ.prod ν) ≤ M * ζ.real univ := by
    intro n
    have heq : (∫ p, |u n p.1 p.2| ∂(ζ.prod ν)) = ∫ z, ∫ v, u n z v ∂ν ∂ζ := by
      have h1 : (fun p : Z × V ↦ |u n p.1 p.2|) = Function.uncurry (u n) := by
        ext p; exact abs_of_nonneg (hu_nn n p.1 p.2)
      rw [h1, integral_prod _ (hu_int n)]; rfl
    rw [heq]
    calc (∫ z, ∫ v, u n z v ∂ν ∂ζ)
        ≤ ∫ _, M ∂ζ := integral_mono_ae (hu_int n).integral_prod_left (integrable_const M) (hu_M n)
      _ = M * ζ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  -- Uniform equi-integrability of `P` on `μ3`
  have hP_equi : UnifEquiIntegrable μ3 P := by
    intro ε hε
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨A, hA_pos, hA_tail⟩ := unif_high_tail_of_unifEquiIntegrable
      hu_int hu_bdd hu_equi hu_meas (ε / (4 * M')) (by positivity)
    refine ⟨ε / (2 * A ^ 2), by positivity, fun n S hS hμS ↦ ?_⟩
    let hA_fun : Z → V → ℝ := fun z v ↦ if A < u n z v then u n z v else 0
    have hhA_meas : Measurable (Function.uncurry hA_fun) :=
      Measurable.ite (measurableSet_lt measurable_const (hu_meas n)) (hu_meas n) measurable_const
    have hhA_nn : ∀ z v, 0 ≤ hA_fun z v := fun z v ↦ by
      dsimp only [hA_fun]; split_ifs
      · exact hu_nn n z v
      · exact le_rfl
    have hhA_le_u : ∀ z v, hA_fun z v ≤ u n z v := fun z v ↦ by
      dsimp only [hA_fun]; split_ifs
      · exact le_rfl
      · exact hu_nn n z v
    have hhA_int : Integrable (Function.uncurry hA_fun) (ζ.prod ν) :=
      (hu_int n).mono' hhA_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (hhA_nn p.1 p.2)]
          exact hhA_le_u p.1 p.2)
    have hhA_int_le : (∫ p, hA_fun p.1 p.2 ∂(ζ.prod ν)) ≤ ε / (4 * M') := by
      have hset : {x : Z × V | A < |Function.uncurry (u n) x|} =
          {p : Z × V | A < u n p.1 p.2} := by
        ext p
        change A < |u n p.1 p.2| ↔ A < u n p.1 p.2
        rw [abs_of_nonneg (hu_nn n p.1 p.2)]
      have hS_m : MeasurableSet {p : Z × V | A < u n p.1 p.2} :=
        measurableSet_lt measurable_const (hu_meas n)
      have heq : (∫ p, hA_fun p.1 p.2 ∂(ζ.prod ν)) =
          ∫ p in {p : Z × V | A < u n p.1 p.2}, u n p.1 p.2 ∂(ζ.prod ν) := by
        rw [← integral_indicator hS_m]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : A < u n p.1 p.2 <;> simp [hA_fun, hp]
      rw [heq]
      have htail := hA_tail n
      rw [hset] at htail
      exact (integral_congr_ae (Eventually.of_forall fun p : Z × V ↦
        (abs_of_nonneg (hu_nn n p.1 p.2)).symm)).le.trans htail
    have hterm_int : Integrable (fun q : Z × (V × V) ↦ hA_fun q.1 q.2.1 * u n q.1 q.2.2) μ3 :=
      (hP_int n).mono'
        ((hhA_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          ((hu_meas n).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        ).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          dsimp only [P]
          rw [Real.norm_of_nonneg (mul_nonneg (hhA_nn q.1 q.2.1) (hu_nn n q.1 q.2.2))]
          exact mul_le_mul_of_nonneg_right (hhA_le_u q.1 q.2.1) (hu_nn n q.1 q.2.2))
    have hterm_int2 : Integrable (fun q : Z × (V × V) ↦ u n q.1 q.2.1 * hA_fun q.1 q.2.2) μ3 :=
      (hP_int n).mono'
        (((hu_meas n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          (hhA_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        ).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          dsimp only [P]
          rw [Real.norm_of_nonneg (mul_nonneg (hu_nn n q.1 q.2.1) (hhA_nn q.1 q.2.2))]
          exact mul_le_mul_of_nonneg_left (hhA_le_u q.1 q.2.2) (hu_nn n q.1 q.2.1))
    have hterm1_le : (∫ q, hA_fun q.1 q.2.1 * u n q.1 q.2.2 ∂μ3) ≤ ε / 4 := by
      rw [integral_prod _ hterm_int]
      have h1 : ∀ z, (∫ p : V × V, hA_fun z p.1 * u n z p.2 ∂(ν.prod ν)) =
          (∫ v, hA_fun z v ∂ν) * (∫ w, u n z w ∂ν) := fun z ↦ integral_prod_mul _ _
      simp_rw [h1]
      calc (∫ z, (∫ v, hA_fun z v ∂ν) * (∫ w, u n z w ∂ν) ∂ζ)
          ≤ ∫ z, (∫ v, hA_fun z v ∂ν) * M' ∂ζ := by
            refine integral_mono_ae ?_ (hhA_int.integral_prod_left.mul_const M') ?_
            · exact (hterm_int.integral_prod_left).congr
                (Eventually.of_forall fun z ↦ by dsimp only; exact integral_prod_mul _ _)
            · filter_upwards [hu_M n] with z hz
              exact mul_le_mul_of_nonneg_left (hz.trans (le_max_left M 1))
                (integral_nonneg fun v ↦ hhA_nn z v)
        _ = M' * ∫ p, hA_fun p.1 p.2 ∂(ζ.prod ν) := by
            rw [integral_mul_const, mul_comm,
              ← integral_prod (fun p : Z × V ↦ hA_fun p.1 p.2) hhA_int]
        _ ≤ M' * (ε / (4 * M')) := mul_le_mul_of_nonneg_left hhA_int_le hM'_pos.le
        _ = ε / 4 := by field_simp
    have hterm2_le : (∫ q, u n q.1 q.2.1 * hA_fun q.1 q.2.2 ∂μ3) ≤ ε / 4 := by
      rw [integral_prod _ hterm_int2]
      have h1 : ∀ z, (∫ p : V × V, u n z p.1 * hA_fun z p.2 ∂(ν.prod ν)) =
          (∫ v, u n z v ∂ν) * (∫ w, hA_fun z w ∂ν) := fun z ↦ integral_prod_mul _ _
      simp_rw [h1]
      calc (∫ z, (∫ v, u n z v ∂ν) * (∫ w, hA_fun z w ∂ν) ∂ζ)
          ≤ ∫ z, M' * (∫ w, hA_fun z w ∂ν) ∂ζ := by
            refine integral_mono_ae ?_ (hhA_int.integral_prod_left.const_mul M') ?_
            · exact (hterm_int2.integral_prod_left).congr
                (Eventually.of_forall fun z ↦ by dsimp only; exact integral_prod_mul _ _)
            · filter_upwards [hu_M n] with z hz
              exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left M 1))
                (integral_nonneg fun w ↦ hhA_nn z w)
        _ = M' * ∫ p, hA_fun p.1 p.2 ∂(ζ.prod ν) := by
            rw [integral_const_mul, ← integral_prod (fun p : Z × V ↦ hA_fun p.1 p.2) hhA_int]
        _ ≤ M' * (ε / (4 * M')) := mul_le_mul_of_nonneg_left hhA_int_le hM'_pos.le
        _ = ε / 4 := by field_simp
    have hμS_real : μ3.real S ≤ ε / (2 * A ^ 2) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμS
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h12_int : Integrable (fun q : Z × (V × V) ↦
        A ^ 2 + hA_fun q.1 q.2.1 * u n q.1 q.2.2) μ3 :=
      (integrable_const (A ^ 2)).add hterm_int
    calc (∫ q in S, |P n q| ∂μ3)
        ≤ ∫ q in S, (A ^ 2 + hA_fun q.1 q.2.1 * u n q.1 q.2.2 +
            u n q.1 q.2.1 * hA_fun q.1 q.2.2) ∂μ3 := by
          refine integral_mono (hP_int n).abs.integrableOn
            (h12_int.add hterm_int2).integrableOn fun q ↦ ?_
          rw [abs_of_nonneg (mul_nonneg (hu_nn n q.1 q.2.1) (hu_nn n q.1 q.2.2))]
          exact mul_le_sq_add_trunc (hu_nn n q.1 q.2.1) (hu_nn n q.1 q.2.2) hA_pos.le
      _ = (∫ _ in S, A ^ 2 ∂μ3) + (∫ q in S, hA_fun q.1 q.2.1 * u n q.1 q.2.2 ∂μ3) +
            (∫ q in S, u n q.1 q.2.1 * hA_fun q.1 q.2.2 ∂μ3) := by
          rw [integral_add h12_int.integrableOn hterm_int2.integrableOn,
            integral_add (integrable_const _).integrableOn hterm_int.integrableOn]
      _ ≤ A ^ 2 * (ε / (2 * A ^ 2)) + ε / 4 + ε / 4 := by
          have h1 : (∫ _ in S, A ^ 2 ∂μ3) ≤ A ^ 2 * (ε / (2 * A ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hμS_real (sq_nonneg A)
          have h2 : (∫ q in S, hA_fun q.1 q.2.1 * u n q.1 q.2.2 ∂μ3) ≤ ε / 4 :=
            (setIntegral_le_integral hterm_int (Eventually.of_forall fun q ↦
              mul_nonneg (hhA_nn q.1 q.2.1) (hu_nn n q.1 q.2.2))).trans hterm1_le
          have h3 : (∫ q in S, u n q.1 q.2.1 * hA_fun q.1 q.2.2 ∂μ3) ≤ ε / 4 :=
            (setIntegral_le_integral hterm_int2 (Eventually.of_forall fun q ↦
              mul_nonneg (hu_nn n q.1 q.2.1) (hhA_nn q.1 q.2.2))).trans hterm2_le
          linarith
      _ = ε := by field_simp; ring
  -- Identify every weak cluster point via rectangles `C × (A × B)`
  refine tendstoWeakL1_of_subseq_unique hP_int hPf_int hP_bdd hP_equi fun φ h hφ hlim ↦ ?_
  refine ae_eq_of_forall_rect3_integral_eq hlim.2.1 hPf_int fun C A B hC hA hB ↦ ?_
  have hlim_box : Tendsto (fun n ↦ ∫ q in C ×ˢ (A ×ˢ B), P (φ n) q ∂μ3) atTop
      (𝓝 (∫ q in C ×ˢ (A ×ˢ B), h q ∂μ3)) :=
    hlim.tendsto_setIntegral (hC.prod (hA.prod hB))
  have hbox_eq : ∀ (g : Z → V → ℝ),
      Integrable (fun q : Z × (V × V) ↦ g q.1 q.2.1 * g q.1 q.2.2) μ3 →
      (∫ q in C ×ˢ (A ×ˢ B), g q.1 q.2.1 * g q.1 q.2.2 ∂μ3) =
        ∫ z in C, (∫ v in A, g z v ∂ν) * (∫ w in B, g z w ∂ν) ∂ζ := by
    intro g hg3
    rw [← Measure.prod_restrict, ← Measure.prod_restrict,
      integral_prod _ (hg3.mono_measure (Measure.prod_mono Measure.restrict_le_self
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact integral_prod_mul (f := g z) (g := g z)
  have havg_prod : Tendsto (fun n ↦ ∫ q in C ×ˢ (A ×ˢ B), P n q ∂μ3) atTop
      (𝓝 (∫ q in C ×ˢ (A ×ˢ B), Pf q ∂μ3)) := by
    dsimp only [P, Pf]
    simp_rw [hbox_eq _ (hP_int _), hbox_eq f hPf_int]
    let a : ℕ → Z → ℝ := fun n z ↦ ∫ v in A, u n z v ∂ν
    let b : ℕ → Z → ℝ := fun n z ↦ ∫ w in B, u n z w ∂ν
    let af : Z → ℝ := fun z ↦ ∫ v in A, f z v ∂ν
    let bf : Z → ℝ := fun z ↦ ∫ w in B, f z w ∂ν
    have ha_int : ∀ n, Integrable (a n) ζ := fun n ↦
      ((hu_int n).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
        ).integral_prod_left
    have hb_int : ∀ n, Integrable (b n) ζ := fun n ↦
      ((hu_int n).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
        ).integral_prod_left
    have haf_int : Integrable af ζ :=
      (hf_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    have hbf_int : Integrable bf ζ :=
      (hf_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    have ha_le : ∀ n, ∀ᵐ z ∂ζ, 0 ≤ a n z ∧ a n z ≤ M := fun n ↦ by
      filter_upwards [(hu_int n).prod_right_ae, hu_M n] with z hzint hzM
      exact ⟨integral_nonneg fun v ↦ hu_nn n z v,
        (setIntegral_le_integral hzint (Eventually.of_forall fun v ↦ hu_nn n z v)).trans hzM⟩
    have hb_le : ∀ n, ∀ᵐ z ∂ζ, 0 ≤ b n z ∧ b n z ≤ M := fun n ↦ by
      filter_upwards [(hu_int n).prod_right_ae, hu_M n] with z hzint hzM
      exact ⟨integral_nonneg fun w ↦ hu_nn n z w,
        (setIntegral_le_integral hzint (Eventually.of_forall fun w ↦ hu_nn n z w)).trans hzM⟩
    have haf_le : ∀ᵐ z ∂ζ, 0 ≤ af z ∧ af z ≤ M := by
      filter_upwards [hf_int.prod_right_ae, hf_M] with z hzint hzM
      exact ⟨integral_nonneg fun v ↦ hf_nn z v,
        (setIntegral_le_integral hzint (Eventually.of_forall fun v ↦ hf_nn z v)).trans hzM⟩
    have hbf_le : ∀ᵐ z ∂ζ, 0 ≤ bf z ∧ bf z ≤ M := by
      filter_upwards [hf_int.prod_right_ae, hf_M] with z hzint hzM
      exact ⟨integral_nonneg fun w ↦ hf_nn z w,
        (setIntegral_le_integral hzint (Eventually.of_forall fun w ↦ hf_nn z w)).trans hzM⟩
    have hprod_int_z : ∀ n, Integrable (fun z ↦ a n z * b n z) ζ := fun n ↦
      ((ha_int n).const_mul M).mono' ((ha_int n).aestronglyMeasurable.mul
        (hb_int n).aestronglyMeasurable) (by
          filter_upwards [ha_le n, hb_le n] with z hza hzb
          rw [Real.norm_of_nonneg (mul_nonneg hza.1 hzb.1), mul_comm]
          exact mul_le_mul_of_nonneg_right hzb.2 hza.1)
    have hprod_int_zf : Integrable (fun z ↦ af z * bf z) ζ :=
      (haf_int.const_mul M).mono' (haf_int.aestronglyMeasurable.mul
        hbf_int.aestronglyMeasurable) (by
          filter_upwards [haf_le, hbf_le] with z hza hzb
          rw [Real.norm_of_nonneg (mul_nonneg hza.1 hzb.1), mul_comm]
          exact mul_le_mul_of_nonneg_right hzb.2 hza.1)
    have hbound : Tendsto (fun n ↦
        M * (∫ z, |a n z - af z| ∂ζ) + M * (∫ z, |b n z - bf z| ∂ζ)) atTop (𝓝 0) := by
      simpa using ((havg A hA).const_mul M).add ((havg B hB).const_mul M)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbound) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hprod_int_z n).integrableOn hprod_int_zf.integrableOn]
    have hdiff_le : |∫ z in C, (a n z * b n z - af z * bf z) ∂ζ| ≤
        M * (∫ z, |a n z - af z| ∂ζ) + M * (∫ z, |b n z - bf z| ∂ζ) := by
      calc |∫ z in C, (a n z * b n z - af z * bf z) ∂ζ|
          ≤ ∫ z in C, |a n z * b n z - af z * bf z| ∂ζ := abs_integral_le_integral_abs
        _ ≤ ∫ z, |a n z * b n z - af z * bf z| ∂ζ :=
            setIntegral_le_integral ((hprod_int_z n).sub hprod_int_zf).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ ≤ ∫ z, (M * |a n z - af z| + M * |b n z - bf z|) ∂ζ := by
            refine integral_mono_ae ((hprod_int_z n).sub hprod_int_zf).abs
              ((((ha_int n).sub haf_int).abs.const_mul M).add
                (((hb_int n).sub hbf_int).abs.const_mul M)) ?_
            filter_upwards [ha_le n, hb_le n, haf_le, hbf_le] with z hza hzb hzaf hzbf
            have htri : |a n z * b n z - af z * bf z| ≤
                |a n z - af z| * |b n z| + |af z| * |b n z - bf z| := by
              have hid : a n z * b n z - af z * bf z =
                  (a n z - af z) * b n z + af z * (b n z - bf z) := by ring
              rw [hid, ← abs_mul, ← abs_mul]
              exact abs_add_le _ _
            rw [abs_of_nonneg hzb.1, abs_of_nonneg hzaf.1] at htri
            have h1 : |a n z - af z| * b n z ≤ M * |a n z - af z| := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hzb.2 (abs_nonneg _)
            have h2 : af z * |b n z - bf z| ≤ M * |b n z - bf z| :=
              mul_le_mul_of_nonneg_right hzaf.2 (abs_nonneg _)
            linarith
        _ = M * (∫ z, |a n z - af z| ∂ζ) + M * (∫ z, |b n z - bf z| ∂ζ) := by
            have hi1 : Integrable (fun z ↦ M * |a n z - af z|) ζ :=
              ((ha_int n).sub haf_int).abs.const_mul M
            have hi2 : Integrable (fun z ↦ M * |b n z - bf z|) ζ :=
              ((hb_int n).sub hbf_int).abs.const_mul M
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact hdiff_le.trans_lt hN'
  exact tendsto_nhds_unique hlim_box (havg_prod.comp hφ.tendsto_atTop)

/-- Post-collisional tensor weak $L^1$ convergence on energy-invariant balls
$\Omega_R = \{(v, v_*) \mid \|v\|^2 + \|v_*\|^2 \le R^2\}$ integrated against
`sphereSurfaceMeasure d`, deduced from pre-collisional weak $L^1$ convergence on $\Omega_R$
for measurable nonnegative densities over a finite measure space $(Z, \zeta)$. -/
theorem tendstoWeakL1_elasticPostVelProd {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ζ : Measure Z} [IsFiniteMeasure ζ] {R : ℝ}
    {u : ℕ → Z → EuclideanSpace ℝ (Fin d) → ℝ} {f : Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ n, Measurable (Function.uncurry (u n)))
    (hf_meas : Measurable (Function.uncurry f))
    (hu_nn : ∀ n z v, 0 ≤ u n z v) (hf_nn : ∀ z v, 0 ≤ f z v)
    (hw : TendstoWeakL1
      (ζ.prod ((volume.prod volume).restrict
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}))
      (fun n q ↦ u n q.1 q.2.1 * u n q.1 q.2.2)
      (fun q ↦ f q.1 q.2.1 * f q.1 q.2.2)) :
    TendstoWeakL1
      ((ζ.prod ((volume.prod volume).restrict
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2})).prod (sphereSurfaceMeasure d))
      (fun n r ↦ u n r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        u n r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (fun r ↦ f r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        f r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  have hΩ_meas : MeasurableSet Ω :=
    measurableSet_le ((continuous_norm.pow 2).comp continuous_fst |>.add
      ((continuous_norm.pow 2).comp continuous_snd)).measurable measurable_const
  let μV : Measure (E × E) := (volume.prod volume).restrict Ω
  let μZV : Measure (Z × (E × E)) := ζ.prod μV
  let μFull : Measure ((Z × (E × E)) × E) := μZV.prod (sphereSurfaceMeasure d)
  have hmp_ω : ∀ (ω : E) (hω : ‖ω‖ = 1),
      MeasurePreserving (fun q : Z × (E × E) ↦ (q.1, elasticCollisionEquiv ω hω q.2))
        μZV μZV := by
    intro ω hω
    have hmpV : MeasurePreserving (elasticCollisionEquiv ω hω) μV μV := by
      have hmp0 : MeasurePreserving (elasticCollisionEquiv ω hω)
          (volume.prod volume) (volume.prod volume) := by
        simpa [Measure.volume_eq_prod] using measurePreserving_elasticCollisionEquiv ω hω
      have hpre : (elasticCollisionEquiv ω hω) ⁻¹' Ω = Ω := by
        ext p
        change ‖elasticPostVel p.1 p.2 ω‖ ^ 2 + ‖elasticPostVelStar p.1 p.2 ω‖ ^ 2 ≤ R ^ 2 ↔
          ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2
        rw [norm_sq_elasticPostVel_add_norm_sq p.1 p.2 hω]
      have hmp1 :=
        hmp0.restrict_preimage_emb (elasticCollisionEquiv ω hω).toHomeomorph.measurableEmbedding Ω
      rwa [hpre] at hmp1
    exact (MeasurePreserving.id ζ).prod hmpV
  have hpost_int : ∀ (g : Z → E → ℝ),
      Measurable (Function.uncurry g) → (∀ z v, 0 ≤ g z v) →
      Integrable (fun q : Z × (E × E) ↦ g q.1 q.2.1 * g q.1 q.2.2) μZV →
      Integrable (fun r : (Z × (E × E)) × E ↦
        g r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          g r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) μFull := by
    intro g hgm hgnn hgint
    have hmeas : Measurable (fun r : (Z × (E × E)) × E ↦
        g r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          g r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) := by
      have hc1 : Continuous (fun p : (E × E) × E ↦ elasticPostVel p.1.1 p.1.2 p.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      have hc2 : Continuous (fun p : (E × E) × E ↦ elasticPostVelStar p.1.1 p.1.2 p.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      have hmv : Measurable (fun r : (Z × (E × E)) × E ↦ (r.1.2, r.2)) :=
        (measurable_snd.comp measurable_fst).prodMk measurable_snd
      exact (hgm.comp ((measurable_fst.comp measurable_fst).prodMk (hc1.measurable.comp hmv))).mul
        (hgm.comp ((measurable_fst.comp measurable_fst).prodMk (hc2.measurable.comp hmv)))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
    have hae : ∀ᵐ ω ∂sphereSurfaceMeasure d,
        (∫⁻ q, ‖g q.1 (elasticPostVel q.2.1 q.2.2 ω) *
          g q.1 (elasticPostVelStar q.2.1 q.2.2 ω)‖ₑ ∂μZV) =
          ∫⁻ q, ‖g q.1 q.2.1 * g q.1 q.2.2‖ₑ ∂μZV := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
      exact (hmp_ω ω hω).lintegral_comp_emb
        ((MeasurableEquiv.refl Z).prodCongr
          (elasticCollisionEquiv ω hω).toHomeomorph.toMeasurableEquiv).measurableEmbedding
        (fun q : Z × (E × E) ↦ ‖g q.1 q.2.1 * g q.1 q.2.2‖ₑ)
    rw [lintegral_congr_ae hae, lintegral_const]
    exact ENNReal.mul_lt_top hgint.2 (measure_lt_top _ _)
  refine ⟨fun n ↦ hpost_int (u n) (hu_meas n) (hu_nn n) (hw.1 n),
    hpost_int f hf_meas hf_nn hw.2.1, fun h hhm ⟨M, hM⟩ ↦ ?_⟩
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hmass_lim := hw.tendsto_integral
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n, (∫ q, u n q.1 q.2.1 * u n q.1 q.2.2 ∂μZV) ≤ C := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmass_lim) 1 zero_lt_one
    let L := ∫ q, f q.1 q.2.1 * f q.1 q.2.2 ∂μZV
    let B := max (L + 1) (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun k ↦ ∫ q, u k q.1 q.2.1 * u k q.1 q.2.2 ∂μZV)
    refine ⟨B, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq] at h1
      exact (by linarith [(abs_lt.mp h1).2] : _ ≤ L + 1).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun k ↦ ∫ q, u k q.1 q.2.1 * u k q.1 q.2.2 ∂μZV)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hprod_mul_int : ∀ (g : Z → E → ℝ),
      Measurable (Function.uncurry g) → (∀ z v, 0 ≤ g z v) →
      Integrable (fun q : Z × (E × E) ↦ g q.1 q.2.1 * g q.1 q.2.2) μZV →
      Integrable (fun r : (Z × (E × E)) × E ↦
        g r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          g r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) * h r) μFull := fun g hgm hgnn hgint ↦ by
    have h0 := hpost_int g hgm hgnn hgint
    refine (h0.abs.const_mul M').mono' (h0.aestronglyMeasurable.mul hhm) ?_
    filter_upwards [hM] with r hr
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_max_left M 0)) (abs_nonneg _)
  have hslice_eq : ∀ n, (∫ r, u n r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        u n r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) * h r ∂μFull) =
      ∫ ω, (∫ q, u n q.1 (elasticPostVel q.2.1 q.2.2 ω) *
        u n q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω) ∂μZV)
        ∂sphereSurfaceMeasure d := fun n ↦
    integral_prod_symm _ (hprod_mul_int (u n) (hu_meas n) (hu_nn n) (hw.1 n))
  have hslice_eq_f : (∫ r, f r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        f r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) * h r ∂μFull) =
      ∫ ω, (∫ q, f q.1 (elasticPostVel q.2.1 q.2.2 ω) *
        f q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω) ∂μZV)
        ∂sphereSurfaceMeasure d :=
    integral_prod_symm _ (hprod_mul_int f hf_meas hf_nn hw.2.1)
  change Tendsto (fun n ↦ ∫ r, u n r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      u n r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) * h r ∂μFull) atTop
    (𝓝 (∫ r, f r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      f r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) * h r ∂μFull))
  simp_rw [hslice_eq, hslice_eq_f]
  let h0 := hhm.mk h
  have hh0_meas : StronglyMeasurable h0 := hhm.stronglyMeasurable_mk
  have hh0_ae : h =ᵐ[μFull] h0 := hhm.ae_eq_mk
  have hM_ae : ∀ᵐ ω ∂sphereSurfaceMeasure d, ∀ᵐ q ∂μZV, |h (q, ω)| ≤ M :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hM)
  have hh0_slice : ∀ᵐ ω ∂sphereSurfaceMeasure d, ∀ᵐ q ∂μZV, h (q, ω) = h0 (q, ω) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh0_ae)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M' * max C 0)
    (fun n ↦ (hprod_mul_int (u n) (hu_meas n) (hu_nn n) (hw.1 n)).integral_prod_right
      |>.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d),
      (hprod_mul_int (u n) (hu_meas n) (hu_nn n) (hw.1 n)).prod_left_ae,
      (hpost_int (u n) (hu_meas n) (hu_nn n) (hw.1 n)).prod_left_ae, hM_ae]
      with ω hω hint_h hint_0 hMω
    rw [Real.norm_eq_abs]
    calc |∫ q, u n q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            u n q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω) ∂μZV|
        ≤ ∫ q, |u n q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            u n q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω)| ∂μZV :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q, M' * (u n q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            u n q.1 (elasticPostVelStar q.2.1 q.2.2 ω)) ∂μZV := by
          refine integral_mono_ae hint_h.abs (hint_0.const_mul M') ?_
          filter_upwards [hMω] with q hq
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hu_nn n _ _) (hu_nn n _ _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hq.trans (le_max_left M 0))
            (mul_nonneg (hu_nn n _ _) (hu_nn n _ _))
      _ = M' * ∫ q, u n q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            u n q.1 (elasticPostVelStar q.2.1 q.2.2 ω) ∂μZV := integral_const_mul _ _
      _ = M' * ∫ q, u n q.1 q.2.1 * u n q.1 q.2.2 ∂μZV := by
          congr 1
          exact (hmp_ω ω hω).integral_comp
            ((MeasurableEquiv.refl Z).prodCongr
              (elasticCollisionEquiv ω hω).toHomeomorph.toMeasurableEquiv).measurableEmbedding
            (fun q : Z × (E × E) ↦ u n q.1 q.2.1 * u n q.1 q.2.2)
      _ ≤ M' * max C 0 := mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) hM'_nn
  · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d), hM_ae, hh0_slice]
      with ω hω hMω hh0ω
    let Tω := (MeasurableEquiv.refl Z).prodCongr
      (elasticCollisionEquiv ω hω).toHomeomorph.toMeasurableEquiv
    have hTω_inv : ∀ q : Z × (E × E), Tω (Tω q) = q := fun q ↦
      Prod.ext rfl (Prod.ext (elasticPostVel_involutive q.2.1 q.2.2 hω)
        (elasticPostVelStar_involutive q.2.1 q.2.2 hω))
    let gω : Z × (E × E) → ℝ := fun q ↦ h0 (Tω q, ω)
    have hgω_meas : AEStronglyMeasurable gω μZV :=
      (hh0_meas.comp_measurable
        ((Tω.measurable).prodMk measurable_const)).aestronglyMeasurable
    have hgω_bdd : ∀ᵐ q ∂μZV, |gω q| ≤ M := by
      have hae1 : ∀ᵐ q ∂μZV, |h (Tω q, ω)| ≤ M := (hmp_ω ω hω).quasiMeasurePreserving.ae hMω
      have hae2 : ∀ᵐ q ∂μZV, h (Tω q, ω) = h0 (Tω q, ω) :=
        (hmp_ω ω hω).quasiMeasurePreserving.ae hh0ω
      filter_upwards [hae1, hae2] with q h1 h2; dsimp only [gω]; rwa [← h2]
    have hconv := hw.2.2 gω hgω_meas ⟨M, hgω_bdd⟩
    have hrewrite : ∀ (g : Z → E → ℝ),
        (∫ q, g q.1 (elasticPostVel q.2.1 q.2.2 ω) *
          g q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω) ∂μZV) =
        ∫ q, g q.1 q.2.1 * g q.1 q.2.2 * gω q ∂μZV := fun g ↦ by
      have h1 : (∫ q, g q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            g q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h (q, ω) ∂μZV) =
          ∫ q, g q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            g q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h0 (q, ω) ∂μZV :=
        integral_congr_ae (hh0ω.mono fun q hq ↦ by dsimp only; rw [hq])
      rw [h1]
      have h2 := (hmp_ω ω hω).integral_comp Tω.measurableEmbedding
        (fun q : Z × (E × E) ↦ g q.1 q.2.1 * g q.1 q.2.2 * gω q)
      have h3 : (fun q : Z × (E × E) ↦ g q.1 (elasticPostVel q.2.1 q.2.2 ω) *
            g q.1 (elasticPostVelStar q.2.1 q.2.2 ω) * h0 (q, ω)) =
          (fun q : Z × (E × E) ↦ g q.1 q.2.1 * g q.1 q.2.2 * gω q) ∘
            (fun q ↦ (q.1, (elasticCollisionEquiv ω hω) q.2)) := by
        funext q
        dsimp only [Function.comp_apply, gω]
        have hq : Tω (q.1, (elasticCollisionEquiv ω hω) q.2) = q := hTω_inv q
        rw [hq]; rfl
      rw [h3]; exact h2
    simp_rw [hrewrite]
    exact hconv

end TensorWeakL1

/-! ### Section 4: Vitali $L^1$ Convergence Theorem via Egorov -/

section VitaliConvergence

/-- Absolute continuity of the integral of a single integrable function: for every $\varepsilon > 0$
there exists $\delta > 0$ such that $\mu(s) \le \delta \implies$
$\int_s |f| \, d\mu \le \varepsilon$. -/
lemma exists_setIntegral_abs_le_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set α, MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
      ∫ x in s, |f x| ∂μ ≤ ε := by
  let f0 := hf.aestronglyMeasurable.mk f
  have hf0_meas : StronglyMeasurable f0 := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf0_ae : f =ᵐ[μ] f0 := hf.aestronglyMeasurable.ae_eq_mk
  let t0 : ℕ → α → ℝ := fun M x ↦ if (M : ℝ) < |f0 x| then |f0 x| else 0
  have ht0_meas : ∀ M : ℕ, Measurable (t0 M) := fun M ↦
    Measurable.ite (measurableSet_lt measurable_const hf0_meas.measurable.norm)
      hf0_meas.measurable.norm measurable_const
  have hf0_int : Integrable f0 μ := hf.congr hf0_ae
  have ht0_tend : Tendsto (fun M : ℕ ↦ ∫ x, t0 M x ∂μ) atTop (𝓝 0) := by
    rw [← show ∫ _ : α, (0 : ℝ) ∂μ = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f0 x|)
      (fun M ↦ (ht0_meas M).aestronglyMeasurable) hf0_int.abs
      (fun M ↦ Eventually.of_forall fun x ↦ by
        dsimp only [t0]; split_ifs <;> simp [abs_nonneg])
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |f0 x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
    have hnot : ¬ (M : ℝ) < |f0 x| := not_lt.mpr (hN.trans (Nat.cast_le.mpr hM))
    simp [t0, hnot]
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht0_tend) (ε / 2) (half_pos hε)
  have hM_le : ∫ x, t0 M x ∂μ ≤ ε / 2 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ by
      dsimp only [t0]; split_ifs <;> positivity)] at h1
    exact h1.le
  let C : ℝ := (M : ℝ) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε / (2 * C), by positivity, fun s hs hμs ↦ ?_⟩
  have ht0_int : Integrable (t0 M) μ :=
    hf0_int.abs.mono' (ht0_meas M).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by dsimp only [t0]; split_ifs <;> simp [abs_nonneg])
  have hμs_lt : μ s < ∞ := lt_of_le_of_lt hμs ENNReal.ofReal_lt_top
  have hμs_real : μ.real s ≤ ε / (2 * C) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμs
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hcongr : (∫ x in s, |f x| ∂μ) = ∫ x in s, |f0 x| ∂μ :=
    setIntegral_congr_ae hs (hf0_ae.mono fun x hx _ ↦ by rw [hx])
  rw [hcongr]
  have hC_int : IntegrableOn (fun _ : α ↦ C) s μ := integrableOn_const hμs_lt.ne
  calc (∫ x in s, |f0 x| ∂μ)
      ≤ ∫ x in s, (C + t0 M x) ∂μ := by
        refine integral_mono hf0_int.abs.integrableOn (hC_int.add ht0_int.integrableOn) fun x ↦ ?_
        dsimp only [t0, C]
        split_ifs with h
        · linarith [Nat.cast_nonneg (α := ℝ) M]
        · linarith [not_lt.mp h]
    _ = (∫ _ in s, C ∂μ) + ∫ x in s, t0 M x ∂μ :=
        integral_add hC_int ht0_int.integrableOn
    _ ≤ C * (ε / (2 * C)) + ε / 2 := by
        have h1 : (∫ _ in s, C ∂μ) ≤ C * (ε / (2 * C)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hμs_real hC_pos.le
        have h2 : (∫ x in s, t0 M x ∂μ) ≤ ε / 2 :=
          (setIntegral_le_integral ht0_int (Eventually.of_forall fun x ↦ by
            dsimp only [t0]; split_ifs <;> positivity)).trans hM_le
        linarith
    _ = ε := by field_simp; ring

/-- Vitali convergence theorem on a finite measure space: a uniformly equi-integrable sequence
converging almost everywhere converges in $L^1$. -/
theorem tendsto_L1_of_ae_tendsto_of_unifEquiIntegrable_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu_int : ∀ n, Integrable (u n) μ) (hf_int : Integrable f μ)
    (hu_equi : UnifEquiIntegrable μ u)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := hu_equi (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ :=
    exists_setIntegral_abs_le_of_integrable hf_int (by positivity : 0 < ε / 4)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨t, ht_meas, ht_le, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n ↦ (hu_int n).aestronglyMeasurable) hae (ENNReal.ofReal_pos.mpr hδ_pos)
  have ht_le1 : μ t ≤ ENNReal.ofReal δ₁ := ht_le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht_le2 : μ t ≤ ENNReal.ofReal δ₂ := ht_le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  let M : ℝ := μ.real univ + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / (4 * M)) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub_int : Integrable (fun x ↦ |u n x - f x|) μ := ((hu_int n).sub hf_int).abs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    ← integral_add_compl ht_meas hsub_int]
  have hbad : (∫ x in t, |u n x - f x| ∂μ) ≤ ε / 2 := by
    calc (∫ x in t, |u n x - f x| ∂μ)
        ≤ ∫ x in t, (|u n x| + |f x|) ∂μ :=
          integral_mono hsub_int.integrableOn
            ((hu_int n).abs.add hf_int.abs).integrableOn fun x ↦ abs_sub _ _
      _ = (∫ x in t, |u n x| ∂μ) + ∫ x in t, |f x| ∂μ :=
          integral_add (hu_int n).abs.integrableOn hf_int.abs.integrableOn
      _ ≤ ε / 4 + ε / 4 := add_le_add (hδ₁b n t ht_meas ht_le1) (hδ₂b t ht_meas ht_le2)
      _ = ε / 2 := by ring
  have hgood : (∫ x in tᶜ, |u n x - f x| ∂μ) ≤ ε / 4 := by
    calc (∫ x in tᶜ, |u n x - f x| ∂μ)
        ≤ ∫ _ in tᶜ, ε / (4 * M) ∂μ := by
          refine integral_mono_ae hsub_int.integrableOn
            (integrable_const _).integrableOn ?_
          change ∀ᵐ x ∂μ.restrict tᶜ, |u n x - f x| ≤ ε / (4 * M)
          rw [ae_restrict_iff' ht_meas.compl]
          exact Eventually.of_forall fun x hx ↦ by
            have h1 := hN n hn x hx
            rw [Real.dist_eq, abs_sub_comm] at h1
            exact h1.le
      _ = μ.real tᶜ * (ε / (4 * M)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ M * (ε / (4 * M)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : μ.real tᶜ ≤ μ.real univ :=
            ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
          dsimp only [M]; linarith
      _ = ε / 4 := by field_simp
  linarith

/-- Vitali convergence theorem on a $\sigma$-finite exhaustion: almost-everywhere convergence plus
local uniform equi-integrability plus uniform tail tightness implies global $L^1$ convergence. -/
theorem tendsto_L1_of_ae_tendsto_of_unifEquiIntegrable_of_tight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : ℕ → Set α}
    (hB_meas : ∀ k, MeasurableSet (B k)) (hB_mono : Monotone B)
    (hB_fin : ∀ k, μ (B k) < ∞) (hB_univ : ⋃ k, B k = univ)
    {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu_int : ∀ n, Integrable (u n) μ) (hf_int : Integrable f μ)
    (hu_equi : ∀ k, UnifEquiIntegrable (μ.restrict (B k)) u)
    (hu_tight : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ n, ∫ x in (B k)ᶜ, |u n x| ∂μ ≤ ε)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := hu_tight (ε / 4) (by positivity)
  have hf_tail : Tendsto (fun k ↦ ∫ x in (B k)ᶜ, |f x| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ x in B k, |f x| ∂μ) atTop (𝓝 (∫ x, |f x| ∂μ)) := by
      have h2 := tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
        (fun k ↦ hf_int.abs.aestronglyMeasurable.indicator (hB_meas k)) hf_int.abs
        (fun k ↦ Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B k <;> simp [hx, abs_nonneg])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)
          exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
            indicator_of_mem (hB_mono hk hk₀) _)
      simpa only [integral_indicator (hB_meas _)] using h2
    have hsub : ∀ k, (∫ x in (B k)ᶜ, |f x| ∂μ) = (∫ x, |f x| ∂μ) - ∫ x in B k, |f x| ∂μ :=
      fun k ↦ by linarith [integral_add_compl (hB_meas k) hf_int.abs]
    simp_rw [hsub]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, |f x| ∂μ)).sub h1
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hf_tail) (ε / 4) (by positivity)
  let k := max k₁ k₂
  have : IsFiniteMeasure (μ.restrict (B k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin k⟩
  have hloc := tendsto_L1_of_ae_tendsto_of_unifEquiIntegrable_finite
    (fun n ↦ (hu_int n).integrableOn) hf_int.integrableOn (hu_equi k) (ae_restrict_of_ae hae)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hloc) (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub_int : Integrable (fun x ↦ |u n x - f x|) μ := ((hu_int n).sub hf_int).abs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    ← integral_add_compl (hB_meas k) hsub_int]
  have h1 : (∫ x in B k, |u n x - f x| ∂μ) < ε / 4 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  have h2 : (∫ x in (B k)ᶜ, |u n x| ∂μ) ≤ ε / 4 := by
    have hle : (∫ x in (B k)ᶜ, |u n x| ∂μ) ≤ ∫ x in (B k₁)ᶜ, |u n x| ∂μ :=
      setIntegral_mono_set (hu_int n).abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (compl_subset_compl.mpr (hB_mono (le_max_left _ _))))
    exact hle.trans (hk₁ n)
  have h3 : (∫ x in (B k)ᶜ, |f x| ∂μ) ≤ ε / 4 := by
    have hle : (∫ x in (B k)ᶜ, |f x| ∂μ) ≤ ∫ x in (B k₂)ᶜ, |f x| ∂μ :=
      setIntegral_mono_set hf_int.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (compl_subset_compl.mpr (hB_mono (le_max_right _ _))))
    have h := hk₂ k₂ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact hle.trans h.le
  have htail : (∫ x in (B k)ᶜ, |u n x - f x| ∂μ) ≤ ε / 2 := by
    calc (∫ x in (B k)ᶜ, |u n x - f x| ∂μ)
        ≤ ∫ x in (B k)ᶜ, (|u n x| + |f x|) ∂μ :=
          integral_mono hsub_int.integrableOn
            ((hu_int n).abs.add hf_int.abs).integrableOn fun x ↦ abs_sub _ _
      _ = (∫ x in (B k)ᶜ, |u n x| ∂μ) + ∫ x in (B k)ᶜ, |f x| ∂μ :=
          integral_add (hu_int n).abs.integrableOn hf_int.abs.integrableOn
      _ ≤ ε / 4 + ε / 4 := add_le_add h2 h3
      _ = ε / 2 := by ring
  linarith

end VitaliConvergence

end MeasureTheory
