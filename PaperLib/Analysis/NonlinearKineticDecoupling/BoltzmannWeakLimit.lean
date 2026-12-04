module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannEquicont

import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannTransportChar

/-!
# Weak $L^1$ Spacetime and All-Times Boltzmann Limit Extraction

From a bundled regularized sequence `DampedApproxSeq B f₀`, extracts a weak $L^1$ spacetime limit
`fSt` on $(0, T] \times \mathbb{R}^{2d}$ (for all $T > 0$) and weak $L^1$ all-times slices `fT`
at every $t \ge 0$, packaged in `WeakBoltzmannLimit B f₀`, with exact mass and momentum
conservation, Galilean and kinetic energy upper bounds, uniform moment and $L \log L$ integrability,
weak lower semicontinuity of the $H$-functional with cumulative entropy dissipation, and
almost-everywhere identification `fT t =ᵐ fSt t` for a.e. $t > 0$.

## Main declarations

* `MeasureTheory.boltzmann_H_dissip_le_of_weak`: weak lower semicontinuity of the Boltzmann
  $H$-functional with eventual entropy dissipation lower bounds along a `DampedApproxSeq`.
* `MeasureTheory.WeakBoltzmannLimit`: bundled weak $L^1$ spacetime and all-times limit structure.
* `MeasureTheory.WeakBoltzmannLimit.subseq`: stability of `WeakBoltzmannLimit` under passing to
  any strictly monotone subsequence while preserving `fSt` and `fT`.
* `MeasureTheory.exists_weakBoltzmannLimit`: existence of `WeakBoltzmannLimit B f₀` for any
  admissible Boltzmann collision kernel `B` and finite-energy, finite-entropy initial datum `f₀`.

## Source correspondence

* `\label{sec:nkd-boltzmann-renormalized}`: `MeasureTheory.WeakBoltzmannLimit`,
  `MeasureTheory.WeakBoltzmannLimit.subseq`, `MeasureTheory.exists_weakBoltzmannLimit`
* `\label{def:w2m014-boltzmann-kernel}`: `MeasureTheory.WeakBoltzmannLimit`,
  `MeasureTheory.exists_weakBoltzmannLimit`
* `\label{thm:w2m014-diperna-lions-boltzmann}`: `MeasureTheory.WeakBoltzmannLimit`,
  `MeasureTheory.exists_weakBoltzmannLimit`
* `\label{prop:nkd-boltzmann-weak-l1-compactness}`: `MeasureTheory.boltzmann_H_dissip_le_of_weak`,
  `MeasureTheory.WeakBoltzmannLimit`, `MeasureTheory.WeakBoltzmannLimit.subseq`,
  `MeasureTheory.exists_weakBoltzmannLimit`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Weak $L^1$ Exhaustion, Fatou, and Entropy Helpers -/

section WeakLimitHelpers

/-- Subsequence criterion for weak $L^1$ convergence on a $\sigma$-finite measure space with a
finite-measure exhaustion, uniform equi-integrability, and uniform tightness. -/
private theorem tendstoWeakL1_of_subseq_unique_of_exhaustion {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : ℕ → Set α}
    (hB_meas : ∀ k, MeasurableSet (B k)) (hB_mono : Monotone B)
    (hB_fin : ∀ k, μ (B k) < ⊤) (hB_univ : ⋃ k, B k = Set.univ)
    {u : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ) (hf_int : Integrable f μ)
    (hu_bdd : ∀ n, (∫ x, |u n x| ∂μ) ≤ C)
    (hu_equi : ∀ k, UnifEquiIntegrable (μ.restrict (B k)) u)
    (hu_tight : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n, (∫ x in (B k)ᶜ, |u n x| ∂μ) ≤ ε)
    (huniq : ∀ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ →
      TendstoWeakL1 μ (u ∘ φ) h → h =ᵐ[μ] f) :
    TendstoWeakL1 μ u f := by
  refine ⟨hu_int, hf_int, fun g hgm hg_bdd ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ k : ℕ, ∃ n ≥ k,
      ε ≤ |(∫ x, u n x * g x ∂μ) - ∫ x, f x * g x ∂μ| := fun k ↦ by
    obtain ⟨n, hn, hdist⟩ := hbad k
    exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
  choose F hF_ge hF_bad using hstep
  let φ : ℕ → ℕ := Nat.rec (F 0) (fun _ prev ↦ F (prev + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hF_ge (φ n + 1))
  have hφ_bad : ∀ n, ε ≤ |(∫ x, u (φ n) x * g x ∂μ) - ∫ x, f x * g x ∂μ| := fun n ↦ by
    cases n with
    | zero => exact hF_bad 0
    | succ m => exact hF_bad (φ m + 1)
  have huφ_equi : ∀ k, UnifEquiIntegrable (μ.restrict (B k)) (u ∘ φ) := fun k η hη ↦ by
    obtain ⟨δ, hδ, hδb⟩ := hu_equi k η hη
    exact ⟨δ, hδ, fun n s hs hμs ↦ hδb (φ n) s hs hμs⟩
  have huφ_tight : ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n, (∫ x in (B k)ᶜ, |(u ∘ φ) n x| ∂μ) ≤ η :=
    fun η hη ↦ by
      obtain ⟨k, hk⟩ := hu_tight η hη
      exact ⟨k, fun n ↦ hk (φ n)⟩
  obtain ⟨h, ψ, _, hψ, hlim⟩ := exists_subseq_tendstoWeakL1_of_exhaustion
    hB_meas hB_mono hB_fin hB_univ (fun n ↦ hu_int (φ n)) (fun n ↦ hu_bdd (φ n))
    huφ_equi huφ_tight
  have heq : h =ᵐ[μ] f := huniq (φ ∘ ψ) h (hφ.comp hψ) hlim
  have hlim_f := (hlim.congr_limit heq).2.2 g hgm hg_bdd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_f) ε hε
  have hN1 : |(∫ x, u (φ (ψ N)) x * g x ∂μ) - ∫ x, f x * g x ∂μ| < ε := by
    simpa [Real.dist_eq] using hN N le_rfl
  linarith [hφ_bad (ψ N)]

/-- Eventual weak $L^1$ Fatou bound: if `∫ w * u_n ≤ C + ε` eventually for every `ε > 0`, then
`w * f` is integrable with `∫ w * f ≤ C`. -/
private lemma integrable_mul_and_integral_le_of_eventually {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f w : α → ℝ} {C : ℝ}
    (h : TendstoWeakL1 μ u f) (hnn : ∀ n, 0 ≤ᵐ[μ] u n)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hint : ∀ n, Integrable (fun x ↦ w x * u n x) μ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, w x * u n x ∂μ) ≤ C + ε) :
    Integrable (fun x ↦ w x * f x) μ ∧ (∫ x, w x * f x ∂μ) ≤ C := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      Integrable (fun x ↦ w x * f x) μ ∧ (∫ x, w x * f x ∂μ) ≤ C + ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbound ε hε)
    have hCε_nn : 0 ≤ C + ε :=
      (integral_nonneg_of_ae ((hnn N).mono fun x hxu ↦ mul_nonneg (hw_nn x) hxu)).trans
        (hN N le_rfl)
    have hshift : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ hab ↦ Nat.add_lt_add_right hab N
    exact (h.comp_strictMono hshift).integrable_mul_and_integral_le
      (fun n ↦ hnn (n + N)) hw_meas hw_nn hCε_nn
      (fun n ↦ ⟨hint (n + N), hN (n + N) (Nat.le_add_left N n)⟩)
  exact ⟨(hstep 1 zero_lt_one).1,
    le_of_forall_pos_le_add fun ε hε ↦ (hstep ε hε).2⟩

/-- Weak lower semicontinuity of the Boltzmann $H$-functional along any `DampedApproxSeq` carrying
an eventual lower bound `C_d` on the time-integrated entropy dissipation. -/
theorem boltzmann_H_dissip_le_of_weak {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {t : ℝ} (ht : 0 ≤ t)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hw : TendstoWeakL1 volume
      (fun n (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ S.f n t p.1 p.2)
      (fun p ↦ g p.1 p.2))
    {C_d : ℝ}
    (hCd : ∀ᶠ n in atTop, C_d ≤ ∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (S.idx n) (S.f n s x)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2 * |Real.log (g p.1 p.2)|) volume ∧
      phaseBoltzmannHFunctional g + C_d ≤ phaseBoltzmannHFunctional f₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgal_sq : ∀ n,
      Integrable (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n t p.1 p.2) volume ∧
      (∫ p : E × E, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n t p.1 p.2) ≤ S.C₀ := fun n ↦ by
    have hcont : Continuous (fun p : E × E ↦ ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    have hi : Integrable (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n t p.1 p.2)
        volume :=
      (S.gal_int n t ht).mono'
        (hcont.measurable.mul
          ((S.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (S.nonneg n ht p.1 p.2))]
          nlinarith [S.nonneg n ht p.1 p.2])
    refine ⟨hi, (integral_mono hi (S.gal_int n t ht) fun p ↦ by
      nlinarith [S.nonneg n ht p.1 p.2]).trans (S.moment_le n t ht)⟩
  have hstep : ∀ ε : ℝ, 0 < ε →
      Integrable (fun p : E × E ↦ g p.1 p.2 * |Real.log (g p.1 p.2)|) volume ∧
        phaseBoltzmannHFunctional g + C_d ≤ phaseBoltzmannHFunctional f₀ + ε := fun ε hε ↦ by
    have hH0_ev : ∀ᶠ n in atTop,
        phaseBoltzmannHFunctional (S.f n 0) < phaseBoltzmannHFunctional f₀ + ε :=
      S.init_H.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hCd.and hH0_ev)
    have hshift : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ hab ↦ Nat.add_lt_add_right hab N
    have hres := boltzmann_entropy_weak_lsc_global (t := t) (K := S.C₀)
      (C := phaseBoltzmannHFunctional f₀ - C_d + ε) S.hC₀ hg_meas
      (fun n p ↦ S.nonneg (n + N) ht p.1 p.2) (hw.comp_strictMono hshift)
      (fun n ↦ (hgal_sq (n + N)).1) (fun n ↦ (hgal_sq (n + N)).2)
      (fun n ↦ S.llogl_int (n + N) t ht) (fun n ↦ by
        obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left N n)
        have heq := S.H_eq (n + N) t ht
        rw [phaseBoltzmannHFunctional_def] at heq
        linarith)
    refine ⟨hres.1, ?_⟩
    rw [phaseBoltzmannHFunctional_def]
    dsimp only [Function.uncurry] at hres
    linarith [hres.2]
  exact ⟨(hstep 1 zero_lt_one).1,
    le_of_forall_pos_le_add fun ε hε ↦ (hstep ε hε).2⟩

end WeakLimitHelpers

/-! ### Section 2: Exhaustion Geometry, Tightness, and Compactness Wrappers -/

section ExhaustionCompactness

/-- Galilean-adapted phase-space exhaustion balls for times $s \in [0, T]$. -/
private noncomputable def sliceBall {d : ℕ} (T : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 ((T + 2) * ((k : ℝ) + 1)) ×ˢ Metric.closedBall 0 ((k : ℝ) + 1)

private lemma sliceBall_props {d : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (∀ k, MeasurableSet (sliceBall (d := d) T k)) ∧
    Monotone (sliceBall (d := d) T) ∧
    (∀ k, volume (sliceBall (d := d) T k) < ⊤) ∧
    ⋃ k, sliceBall (d := d) T k = Set.univ := by
  refine ⟨fun k ↦ measurableSet_closedBall.prod measurableSet_closedBall,
    fun a b hab ↦ Set.prod_mono
      (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.add_le_add_right hab 1) (by linarith)))
      (Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1)),
    fun k ↦ by
      rw [sliceBall, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top, ?_⟩
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖p.1‖ ‖p.2‖)
  refine ⟨k, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖p.1‖ ≤ (k : ℝ) + 1 := (le_max_left _ _).trans (hk.trans (by linarith))
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans (hk.trans (by linarith))

/-- Outside `sliceBall T k`, the Galilean weight $\|x - s v\|^2 + \|v\|^2$ is at least $(k+1)^2$
uniformly for all $s \in [0, T]$. -/
private lemma galilean_ge_sq_of_notMem_sliceBall {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (k : ℕ) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∉ sliceBall T k) :
    ((k : ℝ) + 1) ^ 2 ≤ ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2 := by
  set r : ℝ := (k : ℝ) + 1
  have hr : 0 < r := by positivity
  by_cases hv : ‖p.2‖ ≤ r
  · have hx : (T + 2) * r < ‖p.1‖ := by
      by_contra hle
      push Not at hle
      exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
    have htri : ‖p.1‖ ≤ ‖p.1 - s • p.2‖ + s * ‖p.2‖ := by
      calc ‖p.1‖ = ‖(p.1 - s • p.2) + s • p.2‖ := by abel_nf
        _ ≤ ‖p.1 - s • p.2‖ + ‖s • p.2‖ := norm_add_le _ _
        _ = ‖p.1 - s • p.2‖ + s * ‖p.2‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs]
    have hsr : s * ‖p.2‖ ≤ T * r :=
      mul_le_mul hsT hv (norm_nonneg _) (hs.trans hsT)
    have hgal : r ≤ ‖p.1 - s • p.2‖ := by nlinarith
    nlinarith [sq_nonneg ‖p.2‖, norm_nonneg (p.1 - s • p.2)]
  · push Not at hv
    nlinarith [sq_nonneg ‖p.1 - s • p.2‖]

private lemma dampedApprox_slice_tail_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {T s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (k : ℕ) :
    (∫ p in (sliceBall (d := d) T k)ᶜ, |S.f n s p.1 p.2|) ≤ S.C₀ / ((k : ℝ) + 1) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  set r : ℝ := (k : ℝ) + 1
  have hr2 : 0 < r ^ 2 := by positivity
  have hmeas_compl : MeasurableSet (sliceBall (d := d) T k)ᶜ :=
    (sliceBall_props (hs.trans hsT)).1 k |>.compl
  calc (∫ p in (sliceBall (d := d) T k)ᶜ, |S.f n s p.1 p.2|)
      ≤ ∫ p in (sliceBall (d := d) T k)ᶜ,
          ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n s p.1 p.2) / r ^ 2 := by
        refine integral_mono_ae (S.integrable_slice n hs).abs.integrableOn
          ((S.gal_int n s hs).div_const (r ^ 2)).integrableOn ?_
        change ∀ᵐ p : E × E ∂volume.restrict (sliceBall T k)ᶜ,
          |S.f n s p.1 p.2| ≤ ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n s p.1 p.2) / r ^ 2
        rw [ae_restrict_iff' hmeas_compl]
        refine Eventually.of_forall fun p hp ↦ ?_
        rw [abs_of_nonneg (S.nonneg n hs p.1 p.2), le_div_iff₀ hr2]
        have hgal := galilean_ge_sq_of_notMem_sliceBall hs hsT k hp
        nlinarith [S.nonneg n hs p.1 p.2]
    _ = (∫ p in (sliceBall (d := d) T k)ᶜ,
          (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n s p.1 p.2) / r ^ 2 :=
        integral_div (r ^ 2) _
    _ ≤ (∫ p : E × E, (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n s p.1 p.2) / r ^ 2 :=
        div_le_div_of_nonneg_right
          (setIntegral_le_integral (S.gal_int n s hs)
            (Eventually.of_forall fun p ↦ mul_nonneg (by positivity) (S.nonneg n hs p.1 p.2)))
          hr2.le
    _ ≤ S.C₀ / r ^ 2 := div_le_div_of_nonneg_right (S.moment_le n s hs) hr2.le

private lemma dampedApprox_slice_equi_and_tight {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {t : ℝ} (ht : 0 ≤ t) :
    (∀ k, UnifEquiIntegrable (volume.restrict (sliceBall (d := d) t k))
      (fun n (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ S.f n t p.1 p.2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n,
      (∫ p in (sliceBall (d := d) t k)ᶜ, |S.f n t p.1 p.2|) ≤ ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine ⟨fun k ↦ ?_, fun ε hε ↦ ?_⟩
  · refine unifEquiIntegrable_of_llogl_bound (C := S.cLog)
      (fun n ↦ (S.integrable_slice n ht).integrableOn)
      (fun n ↦ ((S.llogl_int n t ht).congr (Eventually.of_forall fun p ↦ by
        rw [abs_of_nonneg (S.nonneg n ht p.1 p.2)])).integrableOn)
      (fun n ↦ ?_)
    have heq : (∫ p in sliceBall t k, |S.f n t p.1 p.2| * |Real.log (|S.f n t p.1 p.2|)|) =
        ∫ p in sliceBall t k, S.f n t p.1 p.2 * |Real.log (S.f n t p.1 p.2)| :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [abs_of_nonneg (S.nonneg n ht p.1 p.2)])
    rw [heq]
    exact (setIntegral_le_integral (S.llogl_int n t ht)
      (Eventually.of_forall fun p ↦ mul_nonneg (S.nonneg n ht p.1 p.2) (abs_nonneg _))).trans
      (S.llogl_le n t ht)
  · obtain ⟨k, hk⟩ := exists_nat_ge (S.C₀ / ε)
    refine ⟨k, fun n ↦ (dampedApprox_slice_tail_le S n ht le_rfl k).trans ?_⟩
    have hr1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr2 : S.C₀ / ε ≤ ((k : ℝ) + 1) ^ 2 := by
      have : S.C₀ / ε ≤ (k : ℝ) + 1 := hk.trans (by linarith)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hε).mp hr2
    linarith

private lemma dampedApprox_slab_integrable_and_llogl {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    let μ := volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      S.f n q.1 q.2.1 q.2.2) μ ∧
    (∫ q, |S.f n q.1 q.2.1 q.2.2| ∂μ) ≤ T * S.C₀ ∧
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)|) μ ∧
    (∫ q, |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)| ∂μ) ≤ T * S.cLog := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (ℝ × (E × E)) := volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
  have hμ_prod : μ = (volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume := by
    simp only [μ, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- Part 1: L1 bound on the slab
  have hlint1 : (∫⁻ q, ‖S.f n q.1 q.2.1 q.2.2‖ₑ ∂μ) ≤ ENNReal.ofReal (T * S.C₀) := by
    rw [hμ_prod, lintegral_prod _ (S.meas n).eNorm.aemeasurable]
    calc (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ p : E × E, ‖S.f n s p.1 p.2‖ₑ)
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) T, ENNReal.ofReal S.C₀ := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (S.integrable_slice n hs.1.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : (∫ p : E × E, ‖S.f n s p.1 p.2‖) = ∫ p : E × E, S.f n s p.1 p.2 :=
            integral_congr_ae (Eventually.of_forall fun p ↦
              Real.norm_of_nonneg (S.nonneg n hs.1.le p.1 p.2))
          rw [hnn]
          exact S.integral_slice_le n hs.1.le
      _ = ENNReal.ofReal (T * S.C₀) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
            ← ENNReal.ofReal_mul hT.le]
  have hint1 : Integrable (fun q : ℝ × (E × E) ↦ S.f n q.1 q.2.1 q.2.2) μ :=
    ⟨(S.meas n).aestronglyMeasurable, lt_of_le_of_lt hlint1 ENNReal.ofReal_lt_top⟩
  have hbdd1 : (∫ q, |S.f n q.1 q.2.1 q.2.2| ∂μ) ≤ T * S.C₀ := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint1
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg hT.le S.hC₀)] at hle
    simpa only [Real.norm_eq_abs] using hle
  -- Part 2: L log L bound on the slab
  have hlog_meas : Measurable (fun q : ℝ × (E × E) ↦
      |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)|) :=
    (continuous_abs.measurable.comp (S.meas n)).mul
      (continuous_abs.measurable.comp
        (Real.measurable_log.comp (continuous_abs.measurable.comp (S.meas n))))
  have hlint2 : (∫⁻ q, ‖|S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)|‖ₑ ∂μ) ≤
      ENNReal.ofReal (T * S.cLog) := by
    rw [hμ_prod, lintegral_prod _ hlog_meas.eNorm.aemeasurable]
    calc (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ p : E × E,
            ‖|S.f n s p.1 p.2| * |Real.log (|S.f n s p.1 p.2|)|‖ₑ)
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) T, ENNReal.ofReal S.cLog := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          have hhi : Integrable (fun p : E × E ↦
              |S.f n s p.1 p.2| * |Real.log (|S.f n s p.1 p.2|)|) volume :=
            (S.llogl_int n s hs.1.le).congr (Eventually.of_forall fun p ↦ by
              dsimp only; rw [abs_of_nonneg (S.nonneg n hs.1.le p.1 p.2)])
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hhi]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : (∫ p : E × E, ‖|S.f n s p.1 p.2| * |Real.log (|S.f n s p.1 p.2|)|‖) =
              ∫ p : E × E, S.f n s p.1 p.2 * |Real.log (S.f n s p.1 p.2)| :=
            integral_congr_ae (Eventually.of_forall fun p ↦ by
              dsimp only
              rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
                abs_of_nonneg (S.nonneg n hs.1.le p.1 p.2)])
          rw [hnn]
          exact S.llogl_le n s hs.1.le
      _ = ENNReal.ofReal (T * S.cLog) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
            ← ENNReal.ofReal_mul hT.le]
  have hint2 : Integrable (fun q : ℝ × (E × E) ↦
      |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)|) μ :=
    ⟨hlog_meas.aestronglyMeasurable, lt_of_le_of_lt hlint2 ENNReal.ofReal_lt_top⟩
  have hbdd2 : (∫ q, |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)| ∂μ) ≤
      T * S.cLog := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint2
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint2,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg hT.le S.hcLog)] at hle
    have hnorm : (∫ q, ‖|S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)|‖ ∂μ) =
        ∫ q, |S.f n q.1 q.2.1 q.2.2| * |Real.log (|S.f n q.1 q.2.1 q.2.2|)| ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    rwa [hnorm] at hle
  exact ⟨hint1, hbdd1, hint2, hbdd2⟩

private lemma dampedApprox_slab_compact {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {T : ℝ} (hT : 0 < T) :
    ∃ (g : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ) (φ : ℕ → ℕ),
      Measurable g ∧ StrictMono φ ∧
      TendstoWeakL1 (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ))
        (fun n q ↦ S.f (φ n) q.1 q.2.1 q.2.2) g := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (ℝ × (E × E)) := volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
  let Bk : ℕ → Set (ℝ × (E × E)) := fun k ↦ Set.univ ×ˢ sliceBall (d := d) T k
  obtain ⟨hsb_meas, hsb_mono, hsb_fin, hsb_univ⟩ := sliceBall_props (d := d) hT.le
  have hBk_meas : ∀ k, MeasurableSet (Bk k) := fun k ↦ MeasurableSet.univ.prod (hsb_meas k)
  have hBk_mono : Monotone Bk := fun _ _ hab ↦ Set.prod_mono Subset.rfl (hsb_mono hab)
  have hBk_fin : ∀ k, μ (Bk k) < ⊤ := fun k ↦ by
    rw [Measure.restrict_apply (hBk_meas k)]
    have hinter : Bk k ∩ (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) = Set.Ioc (0 : ℝ) T ×ˢ sliceBall T k := by
      ext q; simp [Bk, and_comm]
    rw [hinter, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsb_fin k)
  have hBk_univ : ⋃ k, Bk k = Set.univ := by
    ext q
    simp only [Bk, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, iff_true]
    exact Set.mem_iUnion.mp (hsb_univ.symm ▸ Set.mem_univ q.2)
  have hslab := fun n ↦ dampedApprox_slab_integrable_and_llogl S n hT
  have hBk_equi : ∀ k, UnifEquiIntegrable (μ.restrict (Bk k))
      (fun n (q : ℝ × (E × E)) ↦ S.f n q.1 q.2.1 q.2.2) := fun k ↦
    unifEquiIntegrable_of_llogl_bound (C := T * S.cLog)
      (fun n ↦ (hslab n).1.integrableOn)
      (fun n ↦ (hslab n).2.2.1.integrableOn)
      (fun n ↦ (setIntegral_le_integral (hslab n).2.2.1
        (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (hslab n).2.2.2)
  have hBk_tight : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n,
      (∫ q in (Bk k)ᶜ, |S.f n q.1 q.2.1 q.2.2| ∂μ) ≤ ε := fun ε hε ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge (T * S.C₀ / ε)
    refine ⟨k, fun n ↦ ?_⟩
    have hcompl : μ.restrict (Bk k)ᶜ =
        (volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (sliceBall (d := d) T k)ᶜ) := by
      rw [Measure.restrict_restrict (hBk_meas k).compl]
      have hinter : (Bk k)ᶜ ∩ (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) =
          Set.Ioc (0 : ℝ) T ×ˢ (sliceBall (d := d) T k)ᶜ := by
        ext q; simp [Bk, and_comm]
      rw [hinter, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have habs_int : Integrable (fun q : ℝ × (E × E) ↦ |S.f n q.1 q.2.1 q.2.2|)
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (sliceBall T k)ᶜ)) := by
      rw [← hcompl]; exact (hslab n).1.abs.integrableOn
    calc (∫ q in (Bk k)ᶜ, |S.f n q.1 q.2.1 q.2.2| ∂μ)
        = ∫ s in Set.Ioc (0 : ℝ) T, ∫ p in (sliceBall (d := d) T k)ᶜ, |S.f n s p.1 p.2| := by
          rw [hcompl, integral_prod _ habs_int]
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) T, S.C₀ / ((k : ℝ) + 1) ^ 2 := by
          refine integral_mono_ae habs_int.integral_prod_left
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
          exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            dampedApprox_slice_tail_le S n hs.1.le hs.2 k
      _ = T * (S.C₀ / ((k : ℝ) + 1) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
      _ ≤ ε := by
          have hr1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hr2 : T * S.C₀ / ε ≤ ((k : ℝ) + 1) ^ 2 := by
            have : T * S.C₀ / ε ≤ (k : ℝ) + 1 := hk.trans (by linarith)
            nlinarith
          have h1 := (div_le_iff₀ hε).mp hr2
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
  exact exists_subseq_tendstoWeakL1_of_exhaustion hBk_meas hBk_mono hBk_fin hBk_univ
    (fun n ↦ (hslab n).1) (fun n ↦ (hslab n).2.1) hBk_equi hBk_tight

end ExhaustionCompactness

/-! ### Section 3: Spacetime and All-Times Diagonal Extractions -/

section LimitExtraction

/-- Step 2: diagonal extraction of a global nonnegative measurable spacetime weak $L^1$ limit
`f_st` on $(0, T] \times \mathbb{R}^{2d}$ for all $T > 0$. -/
private lemma extract_spacetime_limit {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S₀ : DampedApproxSeq B f₀) :
    ∃ (Φ : ℕ → ℕ) (f_st : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono Φ ∧
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f_st q.1 q.2.1 q.2.2) ∧
      (∀ t x v, 0 ≤ f_st t x v) ∧
      ∀ T : ℝ, 0 < T →
        TendstoWeakL1 (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ))
          (fun n (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
            S₀.f (Φ n) q.1 q.2.1 q.2.2)
          (fun q ↦ f_st q.1 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μm : ℕ → Measure (ℝ × (E × E)) := fun m ↦
    volume.restrict (Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)))
  let P : ℕ → (ℕ → ℕ) → Prop := fun m φ ↦
    ∃ g : ℝ × (E × E) → ℝ, Measurable g ∧
      TendstoWeakL1 (μm m) (fun n q ↦ S₀.f (φ n) q.1 q.2.1 q.2.2) g
  have hstep : ∀ m (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ) := by
    intro m φ hφ
    obtain ⟨g, ψ, hgm, hψ, hlim⟩ :=
      dampedApprox_slab_compact (S₀.subseq hφ) (T := (m : ℝ) + 1) (by positivity)
    exact ⟨ψ, hψ, g, hgm, hlim⟩
  have htail : ∀ m (φ₁ φ₂ : ℕ → ℕ), P m φ₁ →
      (∃ (N : ℕ) (θ : ℕ → ℕ), Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) →
      P m φ₂ := by
    rintro m φ₁ φ₂ ⟨g, hgm, hlim⟩ htl
    refine ⟨g, hgm, fun n ↦
        (dampedApprox_slab_integrable_and_llogl S₀ (φ₂ n) (T := (m : ℝ) + 1) (by positivity)).1,
      hlim.2.1, fun h hhm hhb ↦ ?_⟩
    exact tendsto_comp_of_eventually_eq_comp
      (u := fun j ↦ ∫ q, S₀.f j q.1 q.2.1 q.2.2 * h q ∂μm m) (hlim.2.2 h hhm hhb) htl
  obtain ⟨Φ, hΦ, hP⟩ := exists_strictMono_diagonal hstep htail
  choose gm hgm_meas hgm_lim using hP
  -- Consistency across slabs `m₁ ≤ m₂`
  have hcompat : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → gm m₁ =ᵐ[μm m₁] gm m₂ := fun m₁ m₂ h12 ↦ by
    have hsub : Set.Ioc (0 : ℝ) ((m₁ : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)) ⊆
        Set.Ioc (0 : ℝ) ((m₂ : ℝ) + 1) ×ˢ Set.univ :=
      Set.prod_mono (Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right h12 1))
        Subset.rfl
    have hres : (μm m₂).restrict (Set.Ioc (0 : ℝ) ((m₁ : ℝ) + 1) ×ˢ Set.univ) = μm m₁ :=
      Measure.restrict_restrict_of_subset hsub
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ (hgm_lim m₁).2.1.integrableOn)
      (fun s _ _ ↦ ((hgm_lim m₂).2.1.mono_measure
        (Measure.restrict_mono hsub le_rfl)).integrableOn) fun s hs _ ↦ ?_
    have h1 := (hgm_lim m₁).tendsto_setIntegral hs
    have h2 := ((hgm_lim m₂).restrict (s := Set.Ioc (0 : ℝ) ((m₁ : ℝ) + 1) ×ˢ Set.univ)
      (measurableSet_Ioc.prod MeasurableSet.univ)).tendsto_setIntegral hs
    rw [hres] at h2
    exact tendsto_nhds_unique h1 h2
  -- Nonnegativity of each `gm m`
  have hgm_nn : ∀ m : ℕ, 0 ≤ᵐ[μm m] gm m := fun m ↦
    (hgm_lim m).ae_nonneg fun n ↦
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦
        S₀.nonneg (Φ n) hq.1.1.le q.2.1 q.2.2
  -- Glue using disjoint shells `Ioc k (k + 1)` indexed by `⌈t⌉₊ - 1`
  let f_st : ℝ → E → E → ℝ := fun t x v ↦
    if t ≤ 0 then 0 else max 0 (gm (⌈t⌉₊ - 1) (t, (x, v)))
  have hceil_iff : ∀ (t : ℝ) (k : ℕ),
      (0 < t ∧ ⌈t⌉₊ - 1 = k) ↔ t ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := fun t k ↦ by
    constructor
    · rintro ⟨ht, hk⟩
      have hpos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil t; rw [h0] at this; norm_num at this; linarith)
      have hceq : ⌈t⌉₊ = k + 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Nat.lt_ceil.mp (by omega)
      · have := Nat.le_ceil t; rw [hceq] at this; push_cast at this; exact this
    · rintro ⟨h1, h2⟩
      have ht : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg k) h1
      have hge : k + 1 ≤ ⌈t⌉₊ := Nat.succ_le_of_lt (Nat.lt_ceil.mpr h1)
      have hle : ⌈t⌉₊ ≤ k + 1 := Nat.ceil_le.mpr (by push_cast; exact h2)
      exact ⟨ht, by omega⟩
  have hf_st_meas : Measurable (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2) := by
    classical
    intro U hU
    have hpre : (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2) ⁻¹' U =
        ({q : ℝ × (E × E) | q.1 ≤ 0} ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) ∪
          ⋃ k : ℕ, ((Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E))) ∩
            (fun q : ℝ × (E × E) ↦ max (0 : ℝ) (gm k q)) ⁻¹' U) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_prod,
        Set.mem_univ, and_true]
      by_cases hq : q.1 ≤ 0
      · have hnot : ∀ k : ℕ, q.1 ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := fun k hk ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) k, hk.1]
        simp only [f_st, hq, ↓reduceIte, hnot, false_and, exists_false, or_false]
        split_ifs with h0
        · simp [h0, hq]
        · simp [h0]
      · push Not at hq
        have hnot0 : q ∉ {q : ℝ × (E × E) | q.1 ≤ 0} := fun hle ↦ not_le.mpr hq hle
        simp only [f_st, not_le.mpr hq, ↓reduceIte, hnot0, false_and, false_or]
        constructor
        · intro hmem
          refine ⟨⌈q.1⌉₊ - 1, (hceil_iff q.1 (⌈q.1⌉₊ - 1)).mp ⟨hq, rfl⟩, hmem⟩
        · rintro ⟨k, hk, hmem⟩
          have hk_eq := ((hceil_iff q.1 k).mpr hk).2
          rwa [hk_eq]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · refine (measurableSet_le measurable_fst measurable_const).inter ?_
      split_ifs <;> simp
    · exact MeasurableSet.iUnion fun k ↦
        (measurableSet_Ioc.prod MeasurableSet.univ).inter
          (hU.preimage (measurable_const.max (hgm_meas k)))
  have hf_st_nn : ∀ t x v, 0 ≤ f_st t x v := fun t x v ↦ by
    dsimp only [f_st]; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hf_st_eq : ∀ m : ℕ, (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2) =ᵐ[μm m] gm m := fun m ↦ by
    have hpieces : ∀ k ∈ Finset.range (m + 1),
        (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2) =ᵐ[volume.restrict
          (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)))] gm m := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)) ⊆
          Set.Ioc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ :=
        Set.prod_mono (Set.Ioc_subset_Ioc_left (Nat.cast_nonneg k)) Subset.rfl
      have h1 : (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2) =ᵐ[volume.restrict
          (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)))]
          fun q ↦ max 0 (gm k q) :=
        (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
          obtain ⟨hq0, hce⟩ := (hceil_iff q.1 k).mpr hq.1
          simp only [f_st, not_le.mpr hq0, ↓reduceIte, hce]
      have h2 : (fun q ↦ max 0 (gm k q)) =ᵐ[volume.restrict
          (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)))] gm k :=
        (ae_restrict_of_ae_restrict_of_subset hsub (hgm_nn k)).mono fun q hq ↦
          max_eq_right hq
      have h3 : gm k =ᵐ[volume.restrict
          (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)))] gm m :=
        ae_restrict_of_ae_restrict_of_subset hsub (hcompat k m hkm)
      exact (h1.trans h2).trans h3
    have hunion : Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)) =
        ⋃ k ∈ Finset.range (m + 1),
          Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)) := by
      ext q
      simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro hq
        have hce : ⌈q.1⌉₊ ≤ m + 1 := Nat.ceil_le.mpr (by push_cast; exact hq.2)
        have hpos : 1 ≤ ⌈q.1⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_ceil q.1; rw [h0] at this; norm_num at this; linarith [hq.1])
        exact ⟨⌈q.1⌉₊ - 1, by omega, (hceil_iff q.1 (⌈q.1⌉₊ - 1)).mp ⟨hq.1, rfl⟩⟩
      · rintro ⟨k, hk, hq⟩
        exact ⟨lt_of_le_of_lt (Nat.cast_nonneg k) hq.1,
          hq.2.trans (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hk) 1)⟩
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ),
      hunion, Set.inter_iUnion₂]
    refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun k hk ↦ ?_
    have hp := hpieces k hk
    rw [EventuallyEq, ae_iff,
      Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)] at hp
    simpa only [Set.inter_comm] using hp
  refine ⟨Φ, f_st, hΦ, hf_st_meas, hf_st_nn, fun T hT ↦ ?_⟩
  let m : ℕ := ⌈T⌉₊
  have hTm : T ≤ (m : ℝ) + 1 := (Nat.le_ceil T).trans (by linarith)
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)) ⊆
      Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hTm) Subset.rfl
  have hlim_m := ((hgm_lim m).congr_limit (hf_st_eq m).symm).restrict
    (s := Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
    (measurableSet_Ioc.prod MeasurableSet.univ)
  rwa [Measure.restrict_restrict_of_subset hsub] at hlim_m

/-- Steps 3–4: diagonal extraction across nonnegative rationals, followed by uniform weak time
equicontinuity and uniqueness of weak subsequential limits to obtain weak $L^1$ convergence at
every $t \ge 0$ with `f_t 0 = f₀`. -/
private lemma extract_all_times_limit {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S₁ : DampedApproxSeq B f₀)
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v, 0 ≤ f₀ x v)
    (hf₀_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₀ p.1 p.2) volume) :
    ∃ (Φ : ℕ → ℕ) (f_t : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono Φ ∧
      (∀ t ≥ 0, Measurable (Function.uncurry (f_t t))) ∧
      (∀ t ≥ 0, ∀ x v, 0 ≤ f_t t x v) ∧
      f_t 0 = f₀ ∧
      ∀ t ≥ 0, TendstoWeakL1 volume
        (fun n (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          S₁.f (Φ n) t p.1 p.2)
        (fun p ↦ f_t t p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let qRat : ℕ → ℝ := fun k ↦ ((Nat.unpair k).1 : ℝ) / ((Nat.unpair k).2 + 1 : ℝ)
  have hqRat_nn : ∀ k, 0 ≤ qRat k := fun k ↦ by dsimp only [qRat]; positivity
  have hqRat_dense : ∀ t : ℝ, 0 ≤ t → ∀ η : ℝ, 0 < η → ∃ k : ℕ, |t - qRat k| < η := by
    intro t ht η hη
    obtain ⟨b, hb⟩ := exists_nat_gt (1 / η)
    let a : ℕ := ⌊t * ((b : ℝ) + 1)⌋₊
    refine ⟨Nat.pair a b, ?_⟩
    have hq : qRat (Nat.pair a b) = (a : ℝ) / ((b : ℝ) + 1) := by
      simp only [qRat, Nat.unpair_pair]
    rw [hq]
    have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have h1 : (a : ℝ) ≤ t * ((b : ℝ) + 1) := Nat.floor_le (mul_nonneg ht hb_pos.le)
    have h2 : t * ((b : ℝ) + 1) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (a : ℝ) / ((b : ℝ) + 1) ≤ t := (div_le_iff₀ hb_pos).mpr h1
    have hlt : t - (a : ℝ) / ((b : ℝ) + 1) < 1 / ((b : ℝ) + 1) := by
      have : (t - (a : ℝ) / ((b : ℝ) + 1)) * ((b : ℝ) + 1) < 1 := by
        rw [sub_mul, div_mul_cancel₀ _ hb_pos.ne']; linarith
      exact (lt_div_iff₀ hb_pos).mpr (by linarith)
    have hinv : 1 / ((b : ℝ) + 1) < η := by
      rw [div_lt_iff₀ hb_pos]
      have h1' : 1 < (b : ℝ) * η := (div_lt_iff₀ hη).mp hb
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hlt.trans hinv
  -- Diagonal extraction on `qRat`
  let P : ℕ → (ℕ → ℕ) → Prop := fun k φ ↦
    ∃ g : E × E → ℝ, Measurable g ∧
      TendstoWeakL1 volume (fun n (p : E × E) ↦ S₁.f (φ n) (qRat k) p.1 p.2) g
  have hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ) := by
    intro k φ hφ
    let Sφ := S₁.subseq hφ
    obtain ⟨hB_m, hB_mono, hB_fin, hB_u⟩ := sliceBall_props (d := d) (hqRat_nn k)
    obtain ⟨h_equi, h_tight⟩ := dampedApprox_slice_equi_and_tight Sφ (hqRat_nn k)
    obtain ⟨g, ψ, hgm, hψ, hlim⟩ := exists_subseq_tendstoWeakL1_of_exhaustion
      hB_m hB_mono hB_fin hB_u
      (fun n ↦ Sφ.integrable_slice n (hqRat_nn k))
      (fun n ↦ by
        have hnn : (∫ p : E × E, |Sφ.f n (qRat k) p.1 p.2|) =
            ∫ p : E × E, Sφ.f n (qRat k) p.1 p.2 :=
          integral_congr_ae (Eventually.of_forall fun p ↦
            abs_of_nonneg (Sφ.nonneg n (hqRat_nn k) p.1 p.2))
        rw [hnn]; exact Sφ.integral_slice_le n (hqRat_nn k))
      h_equi h_tight
    exact ⟨ψ, hψ, g, hgm, hlim⟩
  have htail : ∀ k (φ₁ φ₂ : ℕ → ℕ), P k φ₁ →
      (∃ (N : ℕ) (θ : ℕ → ℕ), Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) →
      P k φ₂ := by
    rintro k φ₁ φ₂ ⟨g, hgm, hlim⟩ htl
    refine ⟨g, hgm, fun n ↦ S₁.integrable_slice (φ₂ n) (hqRat_nn k), hlim.2.1, fun h hhm hhb ↦ ?_⟩
    exact tendsto_comp_of_eventually_eq_comp
      (u := fun j ↦ ∫ p : E × E, S₁.f j (qRat k) p.1 p.2 * h p) (hlim.2.2 h hhm hhb) htl
  obtain ⟨Φ, hΦ, hP⟩ := exists_strictMono_diagonal hstep htail
  choose g_rat hg_rat_meas hg_rat_lim using hP
  let S₂ := S₁.subseq hΦ
  -- Uniqueness of subsequential weak limits at any `t ≥ 0`
  have huniq : ∀ t : ℝ, 0 ≤ t → ∀ (φ₁ φ₂ : ℕ → ℕ) (g₁ g₂ : E × E → ℝ),
      StrictMono φ₁ → StrictMono φ₂ →
      TendstoWeakL1 volume (fun n (p : E × E) ↦ S₂.f (φ₁ n) t p.1 p.2) g₁ →
      TendstoWeakL1 volume (fun n (p : E × E) ↦ S₂.f (φ₂ n) t p.1 p.2) g₂ →
      g₁ =ᵐ[volume] g₂ := by
    intro t ht φ₁ φ₂ g₁ g₂ hφ₁ hφ₂ hlim₁ hlim₂
    have htest : ∀ ψ : E × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ p : E × E, ψ p * g₁ p) = ∫ p : E × E, ψ p * g₂ p := fun ψ hψ_cd hψ_cs ↦ by
      have hψ_bdd : ∃ M : ℝ, ∀ᵐ p : E × E ∂volume, |ψ p| ≤ M := by
        obtain ⟨M, hM⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
        exact ⟨M, Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM p⟩
      have hψ_meas : AEStronglyMeasurable ψ volume := hψ_cd.continuous.aestronglyMeasurable
      have hclose : ∀ ε : ℝ, 0 < ε → |(∫ p : E × E, g₁ p * ψ p) - ∫ p : E × E, g₂ p * ψ p| ≤ ε :=
        fun ε hε ↦ by
          obtain ⟨η, hη, heq⟩ := S₂.equicont ψ (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_cs
            (ε / 2) (half_pos hε)
          obtain ⟨k, hk⟩ := hqRat_dense t ht η hη
          have h1 : |(∫ p : E × E, g₁ p * ψ p) - ∫ p : E × E, g_rat k p * ψ p| ≤ ε / 2 := by
            have hsub := ((hlim₁.2.2 ψ hψ_meas hψ_bdd).sub
              (((hg_rat_lim k).comp_strictMono hφ₁).2.2 ψ hψ_meas hψ_bdd)).abs
            exact le_of_tendsto hsub (Eventually.of_forall fun n ↦
              (heq (φ₁ n) (qRat k) t (hqRat_nn k) ht (by rwa [abs_sub_comm])).le)
          have h2 : |(∫ p : E × E, g₂ p * ψ p) - ∫ p : E × E, g_rat k p * ψ p| ≤ ε / 2 := by
            have hsub := ((hlim₂.2.2 ψ hψ_meas hψ_bdd).sub
              (((hg_rat_lim k).comp_strictMono hφ₂).2.2 ψ hψ_meas hψ_bdd)).abs
            exact le_of_tendsto hsub (Eventually.of_forall fun n ↦
              (heq (φ₂ n) (qRat k) t (hqRat_nn k) ht (by rwa [abs_sub_comm])).le)
          have htri := abs_sub_le (∫ p : E × E, g₁ p * ψ p)
            (∫ p : E × E, g_rat k p * ψ p) (∫ p : E × E, g₂ p * ψ p)
          rw [abs_sub_comm (∫ p : E × E, g_rat k p * ψ p)] at htri
          linarith
      have heq_mul : (∫ p : E × E, g₁ p * ψ p) = ∫ p : E × E, g₂ p * ψ p := by
        by_contra hne
        have hpos : 0 < |(∫ p : E × E, g₁ p * ψ p) - ∫ p : E × E, g₂ p * ψ p| :=
          abs_pos.mpr (sub_ne_zero.mpr hne)
        linarith [hclose (|(∫ p : E × E, g₁ p * ψ p) - ∫ p : E × E, g₂ p * ψ p| / 2)
          (half_pos hpos)]
      simpa only [mul_comm] using heq_mul
    have : (volume : Measure (E × E)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have hle : ∀ u v : E × E → ℝ, Integrable u volume → Integrable v volume →
        (∀ ψ : E × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          (∫ p : E × E, ψ p * u p) = ∫ p : E × E, ψ p * v p) →
        v ≤ᵐ[volume] u := fun u v hu hv huv ↦ by
      have hpos : 0 ≤ᵐ[volume] fun p ↦ u p - v p :=
        ae_nonneg_of_integral_contDiff_smul_nonneg (hu.sub hv).locallyIntegrable
          fun ψ hψ_cd hψ_cs _ ↦ by
            obtain ⟨M, hM⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
            have hmul_int : ∀ (z : E × E → ℝ), Integrable z volume →
                Integrable (fun p ↦ ψ p * z p) volume := fun z hz ↦
              (hz.abs.const_mul (max M 0)).mono'
                (hψ_cd.continuous.aestronglyMeasurable.mul hz.aestronglyMeasurable)
                (Eventually.of_forall fun p ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    ((by simpa [Real.norm_eq_abs] using hM p : |ψ p| ≤ M).trans (le_max_left _ _))
                    (abs_nonneg _))
            have hrew : (fun p : E × E ↦ ψ p * (u p - v p)) = fun p ↦ ψ p * u p - ψ p * v p :=
              funext fun p ↦ by ring
            rw [hrew, integral_sub (hmul_int u hu) (hmul_int v hv), huv ψ hψ_cd hψ_cs, sub_self]
      exact hpos.mono fun p hp ↦ sub_nonneg.mp hp
    exact (hle g₂ g₁ hlim₂.2.1 hlim₁.2.1 fun ψ hcd hcs ↦ (htest ψ hcd hcs).symm).antisymm
      (hle g₁ g₂ hlim₁.2.1 hlim₂.2.1 htest)
  -- Full-sequence weak limit for every `t ≥ 0`
  have hexists_t : ∀ t : ℝ, 0 ≤ t →
      ∃ g : E × E → ℝ, Measurable g ∧
        TendstoWeakL1 volume (fun n (p : E × E) ↦ S₂.f n t p.1 p.2) g := fun t ht ↦ by
    obtain ⟨hB_m, hB_mono, hB_fin, hB_u⟩ := sliceBall_props (d := d) ht
    obtain ⟨h_equi, h_tight⟩ := dampedApprox_slice_equi_and_tight S₂ ht
    have hbdd : ∀ n, (∫ p : E × E, |S₂.f n t p.1 p.2|) ≤ S₂.C₀ := fun n ↦ by
      have hnn : (∫ p : E × E, |S₂.f n t p.1 p.2|) = ∫ p : E × E, S₂.f n t p.1 p.2 :=
        integral_congr_ae (Eventually.of_forall fun p ↦ abs_of_nonneg (S₂.nonneg n ht p.1 p.2))
      rw [hnn]; exact S₂.integral_slice_le n ht
    obtain ⟨g, φ₀, hgm, hφ₀, hlim₀⟩ := exists_subseq_tendstoWeakL1_of_exhaustion
      hB_m hB_mono hB_fin hB_u (fun n ↦ S₂.integrable_slice n ht) hbdd h_equi h_tight
    refine ⟨g, hgm, tendstoWeakL1_of_subseq_unique_of_exhaustion hB_m hB_mono hB_fin hB_u
      (fun n ↦ S₂.integrable_slice n ht) hlim₀.2.1 hbdd h_equi h_tight
      fun φ h hφ hlim ↦ huniq t ht φ φ₀ h g hφ hφ₀ hlim hlim₀⟩
  -- Build globally nonnegative `f_t` with `f_t 0 = f₀`
  let f_t : ℝ → E → E → ℝ := fun t x v ↦
    if t = 0 then f₀ x v
    else if h : 0 ≤ t then max 0 (Classical.choose (hexists_t t h) (x, v))
    else 0
  have hf_t_zero : f_t 0 = f₀ := by funext x v; simp [f_t]
  have hf_t_meas : ∀ t ≥ 0, Measurable (Function.uncurry (f_t t)) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simpa [hf_t_zero] using hf₀_meas
    · have heq : Function.uncurry (f_t t) =
          fun p ↦ max 0 (Classical.choose (hexists_t t ht) p) := by
        funext p; simp [f_t, ht0, ht, Function.uncurry]
      rw [heq]
      exact measurable_const.max (Classical.choose_spec (hexists_t t ht)).1
  have hf_t_nn : ∀ t ≥ 0, ∀ x v, 0 ≤ f_t t x v := fun t ht x v ↦ by
    dsimp only [f_t]; split_ifs with ht0
    · exact hf₀_nn x v
    · exact le_max_left _ _
  have hweak_t : ∀ t ≥ 0, TendstoWeakL1 volume (fun n (p : E × E) ↦ S₂.f n t p.1 p.2)
      (fun p ↦ f_t t p.1 p.2) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      rw [hf_t_zero]
      exact tendstoWeakL1_of_strong_L1 (fun n ↦ S₂.integrable_slice n le_rfl) hf₀_int S₂.init_L1
    · have hspec := (Classical.choose_spec (hexists_t t ht)).2
      have hnn := hspec.ae_nonneg fun n ↦ Eventually.of_forall fun p ↦ S₂.nonneg n ht p.1 p.2
      refine hspec.congr_limit (hnn.mono fun p hp ↦ ?_)
      simp only [f_t, ht0, ↓reduceIte, ht, ↓reduceDIte, Prod.mk.eta]
      exact (max_eq_right hp).symm
  exact ⟨Φ, f_t, hΦ, hf_t_meas, hf_t_nn, hf_t_zero, hweak_t⟩

end LimitExtraction

/-! ### Section 4: A.e. Spacetime Identification and Initial Kinetic Energy Bound -/

section IdentificationAndMoments

/-- On a second-countable Borel space with a $\sigma$-finite measure, two integrable functions with
equal integrals over all finite intersections of elements of `TopologicalSpace.countableBasis` are
equal almost everywhere. -/
private lemma ae_eq_of_forall_basis_finInter_integral_eq
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SigmaFinite μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (heq : ∀ F : Finset (TopologicalSpace.countableBasis X),
      (∫ x in ⋂ U ∈ F, (U : Set X), f x ∂μ) = ∫ x in ⋂ U ∈ F, (U : Set X), g x ∂μ) :
    f =ᵐ[μ] g := by
  let ℬ : Set (Set X) := TopologicalSpace.countableBasis X
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isBasis_countableBasis X
  let A : Finset ℬ → Set X := fun F ↦ ⋂ U ∈ F, (U : Set X)
  have hA_open : ∀ F : Finset ℬ, IsOpen (A F) := fun F ↦
    isOpen_biInter_finset fun U _ ↦ hℬ_basis.isOpen U.2
  let 𝒞 : Set (Set X) := Set.range A
  have h𝒞_pi : IsPiSystem 𝒞 := by
    classical
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, or_imp, forall_and]
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := X), hℬ_basis.borel_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono fun U hU ↦ ⟨{⟨U, hU⟩}, ?_⟩
      ext x
      simp only [A, Set.mem_iInter, Finset.mem_singleton]
      exact ⟨fun h ↦ h ⟨U, hU⟩ rfl, fun hx _ hV ↦ hV ▸ hx⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨F, rfl⟩
      exact (hA_open F).measurableSet
  have huniv : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    have h0 := heq ∅
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
      Measure.restrict_univ] using h0
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ hf.integrableOn) (fun s _ _ ↦ hg.integrableOn) fun S hS _ ↦ ?_
  refine MeasurableSpace.induction_on_inter hgen h𝒞_pi (by simp) ?_ ?_ ?_ S hS
  · rintro _ ⟨F, rfl⟩
    exact heq F
  · intro T hT hTeq
    have hfT := integral_add_compl hT hf
    have hgT := integral_add_compl hT hg
    linarith
  · intro F hFdisj hFmeas hFeq
    rw [integral_iUnion hFmeas hFdisj hf.integrableOn,
      integral_iUnion hFmeas hFdisj hg.integrableOn]
    simp_rw [hFeq]

/-- Step 5: a.e. identification `f_t t =ᵐ f_st t` for almost every $t > 0$ via Dominated
Convergence, Fubini, and countable basis $\pi$-$\lambda$ uniqueness (requiring no joint
measurability of `f_t`). -/
private lemma ae_eq_spacetime_of_weak_limits {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀)
    {f_st f_t : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hweak_st : ∀ T : ℝ, 0 < T →
      TendstoWeakL1 (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ))
        (fun n (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
          S.f n q.1 q.2.1 q.2.2)
        (fun q ↦ f_st q.1 q.2.1 q.2.2))
    (hweak_t : ∀ t ≥ 0,
      TendstoWeakL1 volume
        (fun n (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ S.f n t p.1 p.2)
        (fun p ↦ f_t t p.1 p.2)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f_t t p.1 p.2) =ᵐ[volume]
        (fun p ↦ f_st t p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℬ : Set (Set (E × E)) := TopologicalSpace.countableBasis (E × E)
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isBasis_countableBasis (E × E)
  have hℬ_count : ℬ.Countable := TopologicalSpace.countable_countableBasis (E × E)
  -- First prove on each finite slab `Ioc 0 (m + 1)`
  have hslab : ∀ m : ℕ, ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) ((m : ℝ) + 1)),
      (fun p : E × E ↦ f_t t p.1 p.2) =ᵐ[volume] (fun p ↦ f_st t p.1 p.2) := fun m ↦ by
    let T : ℝ := (m : ℝ) + 1
    have hT : 0 < T := by positivity
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
    let μT : Measure (ℝ × (E × E)) :=
      volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
    have hμT_prod : μT = ν.prod volume := by
      simp only [μT, ν, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hwT : TendstoWeakL1 μT (fun n (q : ℝ × (E × E)) ↦ S.f n q.1 q.2.1 q.2.2)
        (fun q ↦ f_st q.1 q.2.1 q.2.2) := hweak_st T hT
    have hwT_prod : TendstoWeakL1 (ν.prod volume)
        (fun n (q : ℝ × (E × E)) ↦ S.f n q.1 q.2.1 q.2.2)
        (fun q ↦ f_st q.1 q.2.1 q.2.2) := hμT_prod ▸ hwT
    -- For any measurable `A ⊆ E × E`, `t ↦ ∫_A f_t t` and `t ↦ ∫_A f_st t` agree a.e. on `Ioc 0 T`
    have hset_ae : ∀ A : Set (E × E), MeasurableSet A →
        ∀ᵐ t : ℝ ∂ν, (∫ p in A, f_t t p.1 p.2) = ∫ p in A, f_st t p.1 p.2 := fun A hA ↦ by
      let Fn : ℕ → ℝ → ℝ := fun n t ↦ ∫ p in A, S.f n t p.1 p.2
      let Ft : ℝ → ℝ := fun t ↦ ∫ p in A, f_t t p.1 p.2
      let Fst : ℝ → ℝ := fun t ↦ ∫ p in A, f_st t p.1 p.2
      have hFn_meas : ∀ n, AEStronglyMeasurable (Fn n) ν := fun n ↦
        (S.meas n).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      have hFn_pt : ∀ᵐ t : ℝ ∂ν, Tendsto (fun n ↦ Fn n t) atTop (𝓝 (Ft t)) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          (hweak_t t ht.1.le).tendsto_setIntegral hA
      have hFn_bdd : ∀ n, ∀ᵐ t : ℝ ∂ν, ‖Fn n t‖ ≤ S.C₀ := fun n ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg hA fun p _ ↦ S.nonneg n ht.1.le p.1 p.2)]
          exact (setIntegral_le_integral (S.integrable_slice n ht.1.le)
            (Eventually.of_forall fun p ↦ S.nonneg n ht.1.le p.1 p.2)).trans
            (S.integral_slice_le n ht.1.le)
      have hFt_meas : AEStronglyMeasurable Ft ν :=
        aestronglyMeasurable_of_tendsto_ae atTop hFn_meas hFn_pt
      have hFt_int : Integrable Ft ν :=
        (integrableOn_const (C := S.C₀)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hFt_meas (by
            filter_upwards [hFn_pt, ae_all_iff.mpr hFn_bdd] with t ht hbd
            exact le_of_tendsto ht.norm (Eventually.of_forall fun n ↦ hbd n))
      have hfst_prod : Integrable (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2)
          (ν.prod (volume.restrict A)) :=
        hwT_prod.2.1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hFst_int : Integrable Fst ν := hfst_prod.integral_prod_left
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ ↦ hFt_int.integrableOn) (fun s _ _ ↦ hFst_int.integrableOn) fun I hI _ ↦ ?_
      have hlim_t : Tendsto (fun n ↦ ∫ t in I, Fn n t ∂ν) atTop (𝓝 (∫ t in I, Ft t ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ S.C₀)
          (fun n ↦ (hFn_meas n).restrict)
          (integrableOn_const (C := S.C₀) (by
            have h1 : ν I ≤ ν Set.univ := measure_mono (Set.subset_univ _)
            have h2 : ν Set.univ < ⊤ := by
              simp [ν, Real.volume_Ioc]
            exact (lt_of_le_of_lt h1 h2).ne))
          (fun n ↦ ae_restrict_of_ae (hFn_bdd n))
          (ae_restrict_of_ae hFn_pt)
      have hlim_st : Tendsto (fun n ↦ ∫ t in I, Fn n t ∂ν) atTop (𝓝 (∫ t in I, Fst t ∂ν)) := by
        have hfub_n : ∀ n, (∫ t in I, Fn n t ∂ν) = ∫ q in I ×ˢ A, S.f n q.1 q.2.1 q.2.2 ∂μT :=
          fun n ↦ by
            have hint_n : Integrable (fun q : ℝ × (E × E) ↦ S.f n q.1 q.2.1 q.2.2)
                ((ν.restrict I).prod (volume.restrict A)) :=
              (hwT_prod.1 n).mono_measure
                (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
            rw [hμT_prod, ← Measure.prod_restrict, integral_prod _ hint_n]
        have hfub_st : (∫ t in I, Fst t ∂ν) = ∫ q in I ×ˢ A, f_st q.1 q.2.1 q.2.2 ∂μT := by
          have hint_st : Integrable (fun q : ℝ × (E × E) ↦ f_st q.1 q.2.1 q.2.2)
              ((ν.restrict I).prod (volume.restrict A)) :=
            hwT_prod.2.1.mono_measure
              (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          rw [hμT_prod, ← Measure.prod_restrict, integral_prod _ hint_st]
        simp_rw [hfub_n, hfub_st]
        exact hwT.tendsto_setIntegral (hI.prod hA)
      exact tendsto_nhds_unique hlim_t hlim_st
    have hfst_slice : ∀ᵐ t : ℝ ∂ν, Integrable (fun p : E × E ↦ f_st t p.1 p.2) volume :=
      hwT_prod.2.1.prod_right_ae
    have hbasis_all : ∀ᵐ t : ℝ ∂ν, ∀ F : Finset ℬ,
        (∫ p in ⋂ U ∈ F, (U : Set (E × E)), f_t t p.1 p.2) =
          ∫ p in ⋂ U ∈ F, (U : Set (E × E)), f_st t p.1 p.2 := by
      have : Countable ℬ := hℬ_count.to_subtype
      exact ae_all_iff.mpr fun F ↦
        hset_ae (⋂ U ∈ F, (U : Set (E × E)))
          (isOpen_biInter_finset fun U _ ↦ hℬ_basis.isOpen U.2).measurableSet
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hfst_slice, hbasis_all]
      with t ht hfst_t hF_t
    exact ae_eq_of_forall_basis_finInter_integral_eq (hweak_t t ht.1.le).2.1 hfst_t hF_t
  -- Patch `⋃ m, Ioc 0 (m + 1) = Ioi 0`
  have hunion : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ioc (0 : ℝ) ((m : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact ⟨m, ht, hm.trans (by linarith)⟩
    · rintro ⟨_, ht, _⟩
      exact ht
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi, hunion, Set.inter_iUnion]
  refine measure_iUnion_null fun m ↦ ?_
  have hm := hslab m
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hm
  simpa only [Set.inter_comm] using hm

/-- Eventual upper bound on initial kinetic energy
$\iint \|v\|^2 f_n(0) \le \iint \|v\|^2 f_0 + \varepsilon$, deduced from strong $L^1$ convergence
`init_L1` and total Galilean convergence `init_gal`. -/
private lemma dampedApprox_init_kin_eventually_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀)
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v, 0 ≤ f₀ x v)
    (hf₀_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₀ p.1 p.2) volume)
    (hf₀_xsq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2 * f₀ p.1 p.2) volume)
    (hf₀_vsq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * f₀ p.1 p.2) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * S.f n 0 p.1 p.2) ≤
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖p.2‖ ^ 2 * f₀ p.1 p.2) + ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hw0 : TendstoWeakL1 volume (fun n (p : E × E) ↦ S.f n 0 p.1 p.2) (fun p ↦ f₀ p.1 p.2) :=
    tendstoWeakL1_of_strong_L1 (fun n ↦ S.integrable_slice n le_rfl) hf₀_int S.init_L1
  have htrunc_lim : Tendsto (fun k : ℕ ↦
      ∫ p : E × E, min (‖p.1‖ ^ 2) (k : ℝ) * f₀ p.1 p.2) atTop
      (𝓝 (∫ p : E × E, ‖p.1‖ ^ 2 * f₀ p.1 p.2)) := by
    refine tendsto_integral_of_dominated_convergence (fun p : E × E ↦ ‖p.1‖ ^ 2 * f₀ p.1 p.2)
      (fun k ↦ (((continuous_norm.pow 2).comp continuous_fst).measurable.min measurable_const |>.mul
        hf₀_meas).aestronglyMeasurable) hf₀_xsq
      (fun k ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg k))
          (hf₀_nn p.1 p.2))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hf₀_nn p.1 p.2))
      (Eventually.of_forall fun p ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_ge (‖p.1‖ ^ 2)
        exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ by
          rw [min_eq_left (hk₀.trans (Nat.cast_le.mpr hk))])
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (htrunc_lim.eventually (Ioi_mem_nhds (by linarith :
      (∫ p : E × E, ‖p.1‖ ^ 2 * f₀ p.1 p.2) - ε / 3 < ∫ p : E × E, ‖p.1‖ ^ 2 * f₀ p.1 p.2)))
  have hwk := hw0.2.2 (fun p : E × E ↦ min (‖p.1‖ ^ 2) (k : ℝ))
    (((continuous_norm.pow 2).comp continuous_fst).measurable.min measurable_const
      |>.aestronglyMeasurable)
    ⟨(k : ℝ), Eventually.of_forall fun p ↦ by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg k))]
      exact min_le_right _ _⟩
  have hwk_ev : ∀ᶠ n in atTop,
      (∫ p : E × E, f₀ p.1 p.2 * min (‖p.1‖ ^ 2) (k : ℝ)) - ε / 3 <
        ∫ p : E × E, S.f n 0 p.1 p.2 * min (‖p.1‖ ^ 2) (k : ℝ) :=
    hwk.eventually (Ioi_mem_nhds (by linarith))
  have hgal_ev : ∀ᶠ n in atTop,
      (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n 0 p.1 p.2) <
        (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) + ε / 3 :=
    S.init_gal.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hwk_ev, hgal_ev] with n hwn hgn
  have hfn_xsq : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 * S.f n 0 p.1 p.2) volume :=
    (S.gal_int n 0 le_rfl).mono'
      ((((continuous_norm.pow 2).comp continuous_fst).measurable).mul
        ((S.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (S.nonneg n le_rfl p.1 p.2))]
        simp only [zero_smul, sub_zero]
        nlinarith [sq_nonneg ‖p.2‖, S.nonneg n le_rfl p.1 p.2])
  have hfn_vsq : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * S.f n 0 p.1 p.2) volume :=
    (S.gal_int n 0 le_rfl).mono'
      ((((continuous_norm.pow 2).comp continuous_snd).measurable).mul
        ((S.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (S.nonneg n le_rfl p.1 p.2))]
        simp only [zero_smul, sub_zero]
        nlinarith [sq_nonneg ‖p.1‖, S.nonneg n le_rfl p.1 p.2])
  have htrunc_le : (∫ p : E × E, S.f n 0 p.1 p.2 * min (‖p.1‖ ^ 2) (k : ℝ)) ≤
      ∫ p : E × E, ‖p.1‖ ^ 2 * S.f n 0 p.1 p.2 := by
    refine integral_mono ?_ hfn_xsq fun p ↦ ?_
    · refine ((S.integrable_slice n le_rfl).const_mul (k : ℝ)).mono'
        (((S.meas n).comp (measurable_const.prodMk measurable_id)).mul
          (((continuous_norm.pow 2).comp continuous_fst).measurable.min
            measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (S.nonneg n le_rfl p.1 p.2)
            (le_min (sq_nonneg _) (Nat.cast_nonneg k))), mul_comm (k : ℝ)]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (S.nonneg n le_rfl p.1 p.2))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (S.nonneg n le_rfl p.1 p.2)
  have hsplit_n : (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * S.f n 0 p.1 p.2) =
      (∫ p : E × E, ‖p.1‖ ^ 2 * S.f n 0 p.1 p.2) +
        ∫ p : E × E, ‖p.2‖ ^ 2 * S.f n 0 p.1 p.2 := by
    rw [← integral_add hfn_xsq hfn_vsq]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have hsplit_0 : (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) =
      (∫ p : E × E, ‖p.1‖ ^ 2 * f₀ p.1 p.2) + ∫ p : E × E, ‖p.2‖ ^ 2 * f₀ p.1 p.2 := by
    rw [← integral_add hf₀_xsq hf₀_vsq]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have hcomm : (∫ p : E × E, f₀ p.1 p.2 * min (‖p.1‖ ^ 2) (k : ℝ)) =
      ∫ p : E × E, min (‖p.1‖ ^ 2) (k : ℝ) * f₀ p.1 p.2 :=
    integral_congr_ae (Eventually.of_forall fun p ↦ mul_comm _ _)
  have hk0 := hk k le_rfl
  linarith

end IdentificationAndMoments

/-! ### Section 5: Public `WeakBoltzmannLimit` API and Existence Theorem -/

section WeakBoltzmannLimitAPI

/-- Bundled weak $L^1$ spacetime and all-times limit extracted from a `DampedApproxSeq B f₀`,
carrying mass and momentum conservation, Galilean and kinetic energy upper bounds, uniform moment
and $L \log L$ integrability, weak lower semicontinuity of the $H$-functional, and a.e.
identification of time slices `fT` with the spacetime limit `fSt`. -/
structure WeakBoltzmannLimit {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Underlying damped Boltzmann approximation sequence. -/
  S : DampedApproxSeq B f₀
  /-- Jointly measurable nonnegative spacetime weak $L^1$ limit. -/
  fSt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Joint measurability of `fSt`. -/
  fSt_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    fSt q.1 q.2.1 q.2.2)
  /-- Pointwise nonnegativity of `fSt`. -/
  fSt_nn : ∀ t x v, 0 ≤ fSt t x v
  /-- Weak $L^1$ spacetime convergence on $(0, T] \times \mathbb{R}^{2d}$ for all $T > 0$. -/
  weak_spacetime : ∀ T : ℝ, 0 < T →
    TendstoWeakL1 (volume.restrict (Set.Ioc 0 T ×ˢ Set.univ))
      (fun n (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
        S.f n q.1 q.2.1 q.2.2)
      (fun q ↦ fSt q.1 q.2.1 q.2.2)
  /-- All-times weak $L^1$ limit slices `fT t` for $t \ge 0$. -/
  fT : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Measurability of every time slice `fT t` for $t \ge 0$. -/
  fT_meas : ∀ t ≥ 0, Measurable (Function.uncurry (fT t))
  /-- Pointwise nonnegativity of every time slice `fT t` for $t \ge 0$. -/
  fT_nn : ∀ t ≥ 0, ∀ x v, 0 ≤ fT t x v
  /-- Exact initial condition `fT 0 = f₀`. -/
  fT_zero : fT 0 = f₀
  /-- Weak $L^1(\mathbb{R}^{2d})$ convergence at every time $t \ge 0$. -/
  weak_time : ∀ t ≥ 0,
    TendstoWeakL1 volume
      (fun n (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ S.f n t p.1 p.2)
      (fun p ↦ fT t p.1 p.2)
  /-- Almost-everywhere identification of time slices `fT t` with `fSt t` for a.e. $t > 0$. -/
  ae_eq_spacetime : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ fT t p.1 p.2) =ᵐ[volume]
      (fun p ↦ fSt t p.1 p.2)
  /-- Exact conservation of total mass at every $t \ge 0$. -/
  mass_eq : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fT t p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), fT t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2
  /-- Exact conservation of total momentum at every $t \ge 0$. -/
  mom_eq : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fT t p.1 p.2 • p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), fT t p.1 p.2 • p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2 • p.2
  /-- Galilean second-moment upper bound at every $t \ge 0$. -/
  gal_le : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * fT t p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * fT t p.1 p.2) ≤
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2
  /-- Kinetic energy upper bound at every $t \ge 0$. -/
  kin_le : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * fT t p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * fT t p.1 p.2) ≤
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f₀ p.1 p.2
  /-- Uniform Galilean moment bound `S.C₀` at every $t \ge 0$. -/
  moment_le : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * fT t p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * fT t p.1 p.2) ≤ S.C₀
  /-- $L \log L$ integrability at every $t \ge 0$. -/
  llogl_int : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fT t p.1 p.2 * |Real.log (fT t p.1 p.2)|) volume
  /-- Signed entropy density integrability at every $t \ge 0$. -/
  H_int : ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fT t p.1 p.2 * Real.log (fT t p.1 p.2)) volume
  /-- Weak lower semicontinuity of the $H$-functional incorporating any eventual lower bound on
  the time-integrated entropy dissipation. -/
  H_dissip_le : ∀ t ≥ 0, ∀ C_d : ℝ,
    (∀ᶠ n in atTop, C_d ≤ ∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (S.idx n) (S.f n s x)) →
    phaseBoltzmannHFunctional (fT t) + C_d ≤ phaseBoltzmannHFunctional f₀

/-- Passing to any strictly monotone subsequence preserves `WeakBoltzmannLimit`, keeping the
spacetime limit `fSt` and all time slices `fT` identical. -/
noncomputable def WeakBoltzmannLimit.subseq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakBoltzmannLimit B f₀ where
  S := W.S.subseq hφ
  fSt := W.fSt
  fSt_meas := W.fSt_meas
  fSt_nn := W.fSt_nn
  weak_spacetime := fun T hT ↦ (W.weak_spacetime T hT).comp_strictMono hφ
  fT := W.fT
  fT_meas := W.fT_meas
  fT_nn := W.fT_nn
  fT_zero := W.fT_zero
  weak_time := fun t ht ↦ (W.weak_time t ht).comp_strictMono hφ
  ae_eq_spacetime := W.ae_eq_spacetime
  mass_eq := W.mass_eq
  mom_eq := W.mom_eq
  gal_le := W.gal_le
  kin_le := W.kin_le
  moment_le := W.moment_le
  llogl_int := W.llogl_int
  H_int := W.H_int
  H_dissip_le := fun t ht _ hCd ↦
    (boltzmann_H_dissip_le_of_weak (W.S.subseq hφ) ht (W.fT_meas t ht)
      ((W.weak_time t ht).comp_strictMono hφ) hCd).2

/-- Existence of a weak $L^1$ spacetime and all-times Boltzmann limit `WeakBoltzmannLimit B f₀`
for any admissible Boltzmann collision kernel `B` and finite-energy/finite-entropy initial datum
`f₀`. -/
theorem exists_weakBoltzmannLimit {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v, 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    Nonempty (WeakBoltzmannLimit B f₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  -- Initial datum integrability consequences from `hf₀_fin`
  have hE0_int : Integrable (fun p : E × E ↦
      f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) volume := by
    have hq_meas : Measurable (fun p : E × E ↦ 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
      (by fun_prop : Continuous _).measurable
    refine ⟨(hf₀_meas.mul (hq_meas.add
      (continuous_abs.measurable.comp hf₀_meas.log))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun p : E × E ↦
        ‖f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)‖ₑ) =
        fun p ↦ ENNReal.ofReal
          (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) := by
      ext p; exact Real.eNorm_eq_ofReal (mul_nonneg (hf₀_nn p.1 p.2) (by positivity))
    rw [hcongr, ← boltzmannInitialBound_def]; exact hf₀_fin
  have hf₀_int : Integrable (fun p : E × E ↦ f₀ p.1 p.2) volume :=
    hE0_int.mono' hf₀_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hf₀_nn p.1 p.2)]
      nlinarith [hf₀_nn p.1 p.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖,
        abs_nonneg (Real.log (f₀ p.1 p.2))])
  have hf₀_xsq : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 * f₀ p.1 p.2) volume :=
    hE0_int.mono' ((((continuous_norm.pow 2).comp continuous_fst).measurable).mul
      hf₀_meas).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf₀_nn p.1 p.2))]
        nlinarith [hf₀_nn p.1 p.2, sq_nonneg ‖p.2‖, abs_nonneg (Real.log (f₀ p.1 p.2))])
  have hf₀_vsq : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * f₀ p.1 p.2) volume :=
    hE0_int.mono' ((((continuous_norm.pow 2).comp continuous_snd).measurable).mul
      hf₀_meas).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf₀_nn p.1 p.2))]
        nlinarith [hf₀_nn p.1 p.2, sq_nonneg ‖p.1‖, abs_nonneg (Real.log (f₀ p.1 p.2))])
  -- Step 1–2: start from `DampedApproxSeq` and extract spacetime weak limit
  obtain ⟨S₀⟩ := exists_dampedApproxSeq hB hf₀_meas hf₀_nn hf₀_fin
  obtain ⟨Φ₁, f_st, hΦ₁, hf_st_meas, hf_st_nn, hweak_st₁⟩ := extract_spacetime_limit S₀
  let S₁ := S₀.subseq hΦ₁
  -- Step 3–4: extract rational and all-times weak limit
  obtain ⟨Φ₂, f_t, hΦ₂, hf_t_meas, hf_t_nn, hf_t_zero, hweak_t₂_raw⟩ :=
    extract_all_times_limit S₁ hf₀_meas hf₀_nn hf₀_int
  let S₂ := S₁.subseq hΦ₂
  have hweak_t₂ : ∀ t ≥ 0, TendstoWeakL1 volume (fun n (p : E × E) ↦ S₂.f n t p.1 p.2)
      (fun p ↦ f_t t p.1 p.2) := hweak_t₂_raw
  have hweak_st₂ : ∀ T : ℝ, 0 < T →
      TendstoWeakL1 (volume.restrict (Set.Ioc 0 T ×ˢ Set.univ))
        (fun n (q : ℝ × (E × E)) ↦ S₂.f n q.1 q.2.1 q.2.2)
        (fun q ↦ f_st q.1 q.2.1 q.2.2) := fun T hT ↦
    (hweak_st₁ T hT).comp_strictMono hΦ₂
  -- Step 5: a.e. identification `f_t t =ᵐ f_st t` for a.e. `t > 0`
  have hae_st := ae_eq_spacetime_of_weak_limits S₂ hweak_st₂ hweak_t₂
  -- Step 6: conservation laws, energy bounds, and entropy bounds
  have hmass_eq : ∀ t ≥ 0, Integrable (fun p : E × E ↦ f_t t p.1 p.2) volume ∧
      (∫ p : E × E, f_t t p.1 p.2) = ∫ p : E × E, f₀ p.1 p.2 := fun t ht ↦ by
    refine ⟨(hweak_t₂ t ht).2.1, ?_⟩
    have h1 := (hweak_t₂ t ht).tendsto_integral
    have h2 : Tendsto (fun n ↦ ∫ p : E × E, S₂.f n t p.1 p.2) atTop
        (𝓝 (∫ p : E × E, f₀ p.1 p.2)) :=
      S₂.init_mass.congr fun n ↦ (S₂.mass_eq n t ht).symm
    exact tendsto_nhds_unique h1 h2
  have hmom_eq : ∀ t ≥ 0, Integrable (fun p : E × E ↦ f_t t p.1 p.2 • p.2) volume ∧
      (∫ p : E × E, f_t t p.1 p.2 • p.2) = ∫ p : E × E, f₀ p.1 p.2 • p.2 := fun t ht ↦ by
    have hsq_n : ∀ n, Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * S₂.f n t p.1 p.2) volume ∧
        (∫ p : E × E, ‖p.2‖ ^ 2 * S₂.f n t p.1 p.2) ≤ S₂.C₀ := fun n ↦ by
      have hi : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * S₂.f n t p.1 p.2) volume :=
        (S₂.gal_int n t ht).mono'
          ((((continuous_norm.pow 2).comp continuous_snd).measurable).mul
            ((S₂.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (S₂.nonneg n ht p.1 p.2))]
            nlinarith [sq_nonneg ‖p.1 - t • p.2‖, S₂.nonneg n ht p.1 p.2])
      exact ⟨hi, (integral_mono hi (S₂.gal_int n t ht) fun p ↦ by
        nlinarith [sq_nonneg ‖p.1 - t • p.2‖, S₂.nonneg n ht p.1 p.2]).trans
        (S₂.moment_le n t ht)⟩
    obtain ⟨hint_m, hlim_m⟩ := (hweak_t₂ t ht).tendsto_integral_smul_of_sq_bound
      (fun n ↦ Eventually.of_forall fun p ↦ S₂.nonneg n ht p.1 p.2) measurable_snd S₂.hC₀ hsq_n
    refine ⟨hint_m, ?_⟩
    have h2 : Tendsto (fun n ↦ ∫ p : E × E, S₂.f n t p.1 p.2 • p.2) atTop
        (𝓝 (∫ p : E × E, f₀ p.1 p.2 • p.2)) :=
      S₂.init_mom.congr fun n ↦ (S₂.mom_eq n t ht).symm
    exact tendsto_nhds_unique hlim_m h2
  have hgal_le : ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f_t t p.1 p.2) volume ∧
      (∫ p : E × E, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f_t t p.1 p.2) ≤
        ∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2 := fun t ht ↦ by
    have hcont : Continuous (fun p : E × E ↦ ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    refine integrable_mul_and_integral_le_of_eventually (hweak_t₂ t ht)
      (fun n ↦ Eventually.of_forall fun p ↦ S₂.nonneg n ht p.1 p.2)
      hcont.measurable (fun p ↦ by positivity)
      (fun n ↦ (S₂.gal_int n t ht).mono'
        (hcont.measurable.mul
          ((S₂.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (S₂.nonneg n ht p.1 p.2))]
          nlinarith [S₂.nonneg n ht p.1 p.2]))
      (fun ε hε ↦ ?_)
    have hev := S₂.init_gal.eventually (Iio_mem_nhds (by
      linarith : (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) <
        (∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) + ε))
    filter_upwards [hev] with n hn
    rw [S₂.gal_eq n t ht]
    exact hn.le
  have hkin_le : ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * f_t t p.1 p.2) volume ∧
      (∫ p : E × E, ‖p.2‖ ^ 2 * f_t t p.1 p.2) ≤ ∫ p : E × E, ‖p.2‖ ^ 2 * f₀ p.1 p.2 :=
    fun t ht ↦ by
      refine integrable_mul_and_integral_le_of_eventually (hweak_t₂ t ht)
        (fun n ↦ Eventually.of_forall fun p ↦ S₂.nonneg n ht p.1 p.2)
        ((continuous_norm.pow 2).comp continuous_snd).measurable (fun p ↦ sq_nonneg _)
        (fun n ↦ (S₂.gal_int n t ht).mono'
          ((((continuous_norm.pow 2).comp continuous_snd).measurable).mul
            ((S₂.meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (S₂.nonneg n ht p.1 p.2))]
            nlinarith [sq_nonneg ‖p.1 - t • p.2‖, S₂.nonneg n ht p.1 p.2]))
        (fun ε hε ↦ ?_)
      filter_upwards [dampedApprox_init_kin_eventually_le S₂ hf₀_meas hf₀_nn hf₀_int hf₀_xsq
        hf₀_vsq hε] with n hn
      rwa [S₂.kin_eq n t ht]
  have hmoment_le : ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f_t t p.1 p.2) volume ∧
      (∫ p : E × E, (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f_t t p.1 p.2) ≤ S₂.C₀ :=
    fun t ht ↦ by
      have hcont : Continuous (fun p : E × E ↦ 1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
      exact (hweak_t₂ t ht).integrable_mul_and_integral_le
        (fun n ↦ Eventually.of_forall fun p ↦ S₂.nonneg n ht p.1 p.2)
        hcont.measurable (fun p ↦ by positivity) S₂.hC₀
        (fun n ↦ ⟨S₂.gal_int n t ht, S₂.moment_le n t ht⟩)
  have hllogl_int : ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ f_t t p.1 p.2 * |Real.log (f_t t p.1 p.2)|) volume :=
    fun t ht ↦
      (boltzmann_H_dissip_le_of_weak S₂ ht (hf_t_meas t ht) (hweak_t₂ t ht) (C_d := 0)
        (Eventually.of_forall fun n ↦
          setIntegral_nonneg measurableSet_Ioc fun s hs ↦
            integral_nonneg fun x ↦
              dampedEntropyDissipation_nonneg hB.nonneg (S₂.idx n) (S₂.pos n s hs.1.le x))).1
  have hH_int : ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ f_t t p.1 p.2 * Real.log (f_t t p.1 p.2)) volume :=
    fun t ht ↦
      (hllogl_int t ht).mono'
        ((hf_t_meas t ht).mul (Real.measurable_log.comp (hf_t_meas t ht))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_t_nn t ht p.1 p.2)])
  exact ⟨{
    S := S₂
    fSt := f_st
    fSt_meas := hf_st_meas
    fSt_nn := hf_st_nn
    weak_spacetime := hweak_st₂
    fT := f_t
    fT_meas := hf_t_meas
    fT_nn := hf_t_nn
    fT_zero := hf_t_zero
    weak_time := hweak_t₂
    ae_eq_spacetime := hae_st
    mass_eq := hmass_eq
    mom_eq := hmom_eq
    gal_le := hgal_le
    kin_le := hkin_le
    moment_le := hmoment_le
    llogl_int := hllogl_int
    H_int := hH_int
    H_dissip_le := fun t ht _ hCd ↦
      (boltzmann_H_dissip_le_of_weak S₂ ht (hf_t_meas t ht) (hweak_t₂ t ht) hCd).2
  }⟩

end WeakBoltzmannLimitAPI

end MeasureTheory
