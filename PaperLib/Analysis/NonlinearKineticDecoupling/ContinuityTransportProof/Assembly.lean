module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.CauchyExistence
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.Renormalization
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.SmoothApproximation
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModification

/-!
# Assembly Bridge for DiPerna–Lions Continuity-Transport Proof

Collects the (under standard Lean axioms) DiPerna–Lions renormalization, time modification,
smooth-datum Cauchy
approximation, and general $L^{p'}$ Cauchy completeness modules into a compact assembly bridge
for `PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransport`.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_cauchy_weak_of_smooth_init_bridge`: adapts
  `exists_cauchy_weak_continuity_solution_of_smooth_init` into the exact `h_smooth_init`
  hypothesis of `CauchyExistence.exists_cauchy_locCont_solution`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology

namespace MeasureTheory.ContinuityTransportProof

private lemma one_sub_one_div_toReal_le_one {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    1 - 1 / q.toReal ≤ 1 := by
  by_cases hq_top : q = ⊤
  · simp [hq_top]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    linarith [div_pos one_pos hq_pos]

/-- Adapts `exists_cauchy_weak_continuity_solution_of_smooth_init` into the exact `h_smooth_init`
interface required by `CauchyExistence.exists_cauchy_locCont_solution`. -/
theorem exists_cauchy_weak_of_smooth_init_bridge {d : ℕ} {T : ℝ} (hT : 0 < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁_meas : Measurable (Function.uncurry b₁))
    (hb₁_int : IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb₂_meas : Measurable (Function.uncurry b₂))
    (hb₂_lt : ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤)
    (hsplit : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤) :
    ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v₀ → HasCompactSupport v₀ →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry v) ∧
          (∀ q : ℝ≥0∞, 1 ≤ q → ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
            eLpNorm (v t) q volume ≤ ENNReal.ofReal C_exp * eLpNorm v₀ q volume) ∧
          ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            Integrable (fun x ↦ v₀ x * φ (0, x)) volume ∧
            (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))) +
              ∫ x, v₀ x * φ (0, x) = 0 := by
  set D_tot : ℝ := (∫ s in Set.Ioo 0 T,
    (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤ volume).toReal) + 1
  have hD_tot_pos : 0 ≤ D_tot := by
    have hnn : 0 ≤ ∫ s in Set.Ioo 0 T,
        (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤ volume).toReal :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  refine ⟨Real.exp D_tot, (Real.exp_pos _).le, fun v₀ hv₀_cd hv₀_cs ↦ ?_⟩
  obtain ⟨v, hv_meas, _, _, hv_eLp, hv_cauchy, _⟩ :=
    exists_cauchy_weak_continuity_solution_of_smooth_init hT hb_meas hDb_meas hDb_loc hb_weak
      hb₁_meas hb₁_int hb₂_meas hb₂_lt hsplit hdiv_lt hv₀_cd hv₀_cs
  refine ⟨v, hv_meas, fun q hq1 ↦ ?_, fun φ hφ ↦ ?_⟩
  · refine (hv_eLp q hq1).mono fun t ht ↦ ht.trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      zero_le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_sub_one_div_toReal_le_one hq1)
      hD_tot_pos
  · obtain ⟨hint, heq⟩ := hv_cauchy φ hφ
    have hv₀φ_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ x * φ (0, x) :=
      hv₀_cd.continuous.mul (hφ.1.continuous.comp (continuous_const.prodMk continuous_id))
    have hv₀φ_cs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ x * φ (0, x) :=
      hv₀_cs.mul_right
    exact ⟨hint, hv₀φ_cont.integrable_of_hasCompactSupport hv₀φ_cs, by linarith⟩

/-- Part 1 assembly: proves distributional renormalization, jointly measurable locally
time-continuous modification, and (for $p' < \infty$) global integrated renormalized balance for
every weak continuity solution. -/
theorem continuity_transport_renorm_and_mod_assembly {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hgrowth : ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_loc : LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hub_loc : LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0) :
    (∀ β : ℝ → ℝ, ContDiff ℝ 1 β →
      (p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C) →
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
              (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
                (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
              (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
                (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)) = 0) ∧
    ∃ uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry uMod) ∧
      LocallyIntegrableOn (Function.uncurry uMod) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uMod q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (uMod t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (uMod t - uMod t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] u t) ∧
      (p' ≠ ⊤ → ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → β 0 = 0 →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
          |β s| ≤ C * |s| ^ p'.toReal ∧ |s * deriv β s| ≤ C * |s| ^ p'.toReal) →
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
          Integrable (fun x ↦ β (uMod t₁ x)) volume ∧
          Integrable (fun x ↦ β (uMod t₂ x)) volume ∧
          IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)))
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume ∧
          (∫ x, β (uMod t₂ x)) - (∫ x, β (uMod t₁ x)) =
            -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
                (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2))) :=
  ⟨fun _ hβ_c1 hβ_bd φ hφ ↦ satisfies_renorm_continuity_of_weak hT hpp' hb_meas hDb_meas hb_loc
      hDb_loc hb_lp hDb_lp hb_weak hdiv_lp hu_meas hu_bdd hu_weak hβ_c1 hβ_bd φ hφ,
   exists_locContWeakSolution_and_renormBalance_of_weak hT hpp' hb_meas hDb_meas hb_loc hDb_loc
      hb_lp hDb_lp hb_weak hdiv_lp (fun _ ↦ hgrowth) hu_meas hu_bdd hu_loc hub_loc hu_weak⟩

/-- Uniform $L^{p'}$ Grönwall stability packaging helper over $[0, T]$ from pointwise-in-time
Grönwall estimates on $[0, t] \subseteq [0, T]$. -/
theorem continuity_transport_gronwall_uniform_le {d : ℕ} {T : ℝ} {p' : ℝ≥0∞}
    (hp' : 1 < p') (hptop : p' ≠ ⊤) {α : ℝ → ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hα_int : IntegrableOn α (Set.Ioc 0 T) volume)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤
      ENNReal.ofReal (Real.exp (((p'.toReal - 1) / p'.toReal) * ∫ s in Set.Ioc 0 t, α s)) *
        eLpNorm (v 0) p' volume) :
    ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤
      ENNReal.ofReal (Real.exp (((p'.toReal - 1) / p'.toReal) * ∫ s in Set.Ioc 0 T, α s)) *
        eLpNorm (v 0) p' volume := by
  have hq1 : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp'
  have hfac : 0 ≤ (p'.toReal - 1) / p'.toReal :=
    div_nonneg (sub_nonneg.mpr hq1.le) (zero_lt_one.trans hq1).le
  intro t ht
  refine (hv t ht).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hα_int (ae_of_all _ hα_nn)
        (ae_of_all _ (Set.Ioc_subset_Ioc_right ht.2))) hfac))) zero_le)

/-- Part 2 assembly: constructs a jointly measurable locally time-continuous weak Cauchy solution
with initial trace $u(0) = u_0$ a.e. from a bundled solution stability callback `h_stab`. -/
theorem continuity_transport_cauchy_assembly {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hgrowth : ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume)
    (Sol : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) → Prop)
    (hSol : ∀ {v},
      (Measurable (Function.uncurry v) ∧
        LocallyIntegrableOn (Function.uncurry v) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        LocallyIntegrableOn (fun q ↦ v q.1 q.2 • b q.1 q.2) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∀ φ, IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
          IntegrableOn (fun q ↦ v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ, v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2) = 0) ∧
        (∀ t ∈ Set.Icc 0 T, MemLp (v t) p' volume) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤ ENNReal.ofReal M) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (v t - v t₀) p' (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))) → Sol v)
    (h_stab : p' ≠ ⊤ → ∃ C_stab : ℝ, 0 ≤ C_stab ∧
      ∀ v₁ v₂, Sol v₁ → Sol v₂ → ∀ t ∈ Set.Icc 0 T,
        eLpNorm (v₁ t - v₂ t) p' volume ≤ ENNReal.ofReal C_stab * eLpNorm (v₁ 0 - v₂ 0) p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry u) ∧
      LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      u 0 =ᵐ[volume] u₀ := by
  obtain ⟨b₁, b₂, hb₁_m, hb₂_m, hb₁_i, hb₂_l, hsplit⟩ := hgrowth
  exact exists_cauchy_locCont_solution hT hpp' hb_meas hb_lp hu₀
    (exists_cauchy_weak_of_smooth_init_bridge hT hb_meas hDb_meas hDb_loc hb_weak
      hb₁_m hb₁_i hb₂_m hb₂_l hsplit hdiv_lp)
    (exists_locContWeakSolution_of_cauchy_weak hT hpp' hb_meas hDb_meas hb_loc hDb_loc
      hb_lp hDb_lp hb_weak hdiv_lp (fun _ ↦ ⟨b₁, b₂, hb₁_m, hb₂_m, hb₁_i, hb₂_l, hsplit⟩))
    fun hptop ↦
      let ⟨C, hC0, hC⟩ := h_stab hptop
      ⟨C, hC0, fun _ _ hv₁ hv₂ t ht ↦ hC _ _ (hSol hv₁) (hSol hv₂) t ht⟩

end MeasureTheory.ContinuityTransportProof
