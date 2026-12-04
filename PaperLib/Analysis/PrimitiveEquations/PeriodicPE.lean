module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPELimit
public import PaperLib.Analysis.PrimitiveEquations.PeriodicRegularity

/-!
# Global Periodic Primitive Equations: Spectral Chaining, Physical Synthesis, and Uniqueness

This module combines the local spectral PE existence (`exists_spectralPELocalSol`), time-gluing
(`IsSpectralPELocalSol.append`), and global uniform-in-$T$ a priori $H^3 / H^4$ regularity
(`peLocalSol_global_aPriori`) to establish:

* `TauCeti.PDE.exists_spectralPEGlobalSol`: global spectral $H^3 / H^4$ strong PE solution on
  $[0, \infty)$ with uniform-in-$T$ bounds.
* `TauCeti.PDE.aestronglyMeasurable_domainHkNormSq_of_fourier`,
  `TauCeti.PDE.aestronglyMeasurable_scalarGradHkNormSq_of_fourier`,
  `TauCeti.PDE.aestronglyMeasurable_horizHkNormSq_of_fourier`,
  `TauCeti.PDE.aestronglyMeasurable_horizGradHkNormSq_of_fourier`: reusable Fourier-truncation
  measurability bridges for `domainHkNormSq` and composite Sobolev norms.
* `TauCeti.PDE.exists_periodicPE_with_spectral`: global physical-space strong velocity solution
  `(uhPE, dtUhPE, u3PE, psPE)` coupled to its spectral trajectory `aPE`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ContDiff ENNReal

/-! ### 1. Global spectral PE chaining on `[0, ∞)` -/

section SpectralPEGlobal

/-- Restrict a spectral local PE solution from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsSpectralPELocalSol.restrict_le {ν₁ ν₂ ν₃ γ L₁ L₂ h T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T₂ a₀ a) :
    IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T₁ a₀ a := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  refine ⟨hsol.init,
    fun t ht ↦ hsol.herm t (hsub ht),
    fun t ht ↦ hsol.even t (hsub ht),
    fun t ht ↦ hsol.div t (hsub ht),
    fun i k ↦ (hsol.cont i k).mono hsub,
    fun t ht ↦ hsol.h3 t (hsub ht), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hsol.h3_bdd
    exact ⟨B, fun t ht ↦ hB t (hsub ht)⟩
  · exact ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae
  · exact fun i ↦ (hsol.h4_int i).mono_set hsub
  · exact fun i k ↦ (hsol.rhs_int i k).mono_set hsub
  · exact fun t ht i k ↦ hsol.eq_int t (hsub ht) i k

/-- Transfer `IsSpectralPELocalSol` between two trajectories agreeing on `Icc 0 T`. -/
theorem IsSpectralPELocalSol.congr {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ} (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a b : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a)
    (heq : ∀ t ∈ Icc 0 T, b t = a t) :
    IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ b := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨by rw [heq 0 h0, hsol.init],
    fun t ht ↦ by rw [heq t ht]; exact hsol.herm t ht,
    fun t ht ↦ by rw [heq t ht]; exact hsol.even t ht,
    fun t ht ↦ by rw [heq t ht]; exact hsol.div t ht,
    fun i k ↦ (hsol.cont i k).congr fun t ht ↦ by rw [heq t ht],
    fun t ht ↦ by rw [heq t ht]; exact hsol.h3 t ht, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hsol.h3_bdd
    exact ⟨B, fun t ht ↦ by rw [heq t ht]; exact hB t ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with t ht ht4
    rw [heq t ht]; exact ht4
  · exact fun i ↦ (hsol.h4_int i).congr_fun
      (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc
  · exact fun i k ↦ (hsol.rhs_int i k).congr_fun
      (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc
  · intro t ht i k
    rw [heq t ht, hsol.eq_int t ht i k]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]

/-- Trivial spectral PE local solution on `[0, 0]` given by the constant trajectory `a₀`. -/
private lemma isSpectralPELocalSol_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    (h0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2) :
    IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h 0 a₀ (fun _ ↦ a₀) := by
  have hvol0 : volume (Icc (0 : ℝ) 0) = 0 := by simp
  refine ⟨rfl, fun _ _ ↦ h0_herm, fun _ _ ↦ h0_even, fun _ _ ↦ h0_div,
    fun _ _ ↦ continuousOn_const, fun _ _ ↦ h0_h3,
    ⟨∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2, fun _ _ ↦ le_rfl⟩,
    ?_, fun _ ↦ integrableOn_const (hs := by simp),
    fun _ _ ↦ integrableOn_const (hs := by simp), fun t ht i k ↦ ?_⟩
  · have hμ0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := Measure.restrict_eq_zero.mpr hvol0
    rw [hμ0, ae_iff]; simp
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simp

/-- Global spectral $H^3 / H^4$ strong solution of the 3D viscous periodic primitive equations on
`[0, ∞)` with uniform-in-`T` regularity, dissipation, and zero-mean `H²` time-derivative bounds. -/
theorem exists_spectralPEGlobalSol {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    (h0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2) :
    ∃ (a : ℝ → Fin 2 → Mode3 → ℂ) (M₃ C_glob : ℝ), 0 ≤ M₃ ∧ 0 ≤ C_glob ∧
      ∀ (T : ℝ), 0 ≤ T →
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a ∧
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ M₃) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) ≤ C_glob ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) ≤ C_glob := by
  obtain ⟨M₃, C_glob, hM₃_nn, hC_nn, hglob⟩ :=
    peLocalSol_global_aPriori (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2
  let M : ℝ := max M₃ E0
  have hM_nn : 0 ≤ M := le_trans hM₃_nn (le_max_left _ _)
  let δ : ℝ := peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M
  have hδ_pos : 0 < δ := peLocalStep_pos hν₁ hν₂ hν₃ hM_nn
  let P : ℕ → (ℝ → Fin 2 → Mode3 → ℂ) → Prop := fun n a ↦
    IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ((n : ℝ) * δ) a₀ a
  have hbase : P 0 (fun _ ↦ a₀) := by
    dsimp only [P]; rw [Nat.cast_zero, zero_mul]
    exact isSpectralPELocalSol_zero h0_herm h0_even h0_div h0_h3
  have hstep : ∀ (n : ℕ) (a : ℝ → Fin 2 → Mode3 → ℂ), P n a →
      ∃ c : ℝ → Fin 2 → Mode3 → ℂ, P (n + 1) c ∧ ∀ t ≤ (n : ℝ) * δ, c t = a t := by
    intro n a ha
    have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ_pos.le
    have hmem : (n : ℝ) * δ ∈ Icc 0 ((n : ℝ) * δ) := ⟨hnδ, le_rfl⟩
    have hM3_end : (∑ i : Fin 2, ∑' k : Mode3,
        modeWeight L₁ L₂ h 3 k * ‖a ((n : ℝ) * δ) i k‖ ^ 2) ≤ M :=
      ((hglob ((n : ℝ) * δ) hnδ a ha).1 ((n : ℝ) * δ) hmem).trans (le_max_left _ _)
    obtain ⟨b, hb, _⟩ := exists_spectralPELocalSol (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM_nn
      (ha.herm _ hmem) (ha.even _ hmem) (ha.div _ hmem) (ha.h3 _ hmem) hM3_end
    let c : ℝ → Fin 2 → Mode3 → ℂ := fun t ↦ if t ≤ (n : ℝ) * δ then a t else b (t - (n : ℝ) * δ)
    refine ⟨c, ?_, fun t ht ↦ by simp only [c, ht, ↓reduceIte]⟩
    have hsum : (n : ℝ) * δ + δ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    have happ := ha.append hnδ hδ_pos.le hb
    dsimp only [P]
    rwa [← hsum]
  let seq : (n : ℕ) → { a : ℝ → Fin 2 → Mode3 → ℂ // P n a } := fun n ↦
    Nat.rec ⟨fun _ ↦ a₀, hbase⟩
      (fun k ih ↦ ⟨Classical.choose (hstep k ih.1 ih.2),
        (Classical.choose_spec (hstep k ih.1 ih.2)).1⟩) n
  have hseq_succ : ∀ (k : ℕ) (t : ℝ), t ≤ (k : ℝ) * δ →
      (seq (k + 1)).1 t = (seq k).1 t := fun k t ht ↦
    (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).2 t ht
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * δ,
      (seq n).1 t = (seq m).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * δ := ht.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hmk) hδ_pos.le)
      rw [hseq_succ k t htk, ih t ht]
  let a : ℝ → Fin 2 → Mode3 → ℂ := fun t ↦ (seq (Nat.floor (max t 0 / δ) + 1)).1 t
  have ha_eq : ∀ (n : ℕ) (t : ℝ), t ≤ (n : ℝ) * δ → a t = (seq n).1 t := by
    intro n t ht
    let m : ℕ := Nat.floor (max t 0 / δ) + 1
    change (seq m).1 t = (seq n).1 t
    rcases le_total m n with hmn | hnm
    · have hlt : max t 0 / δ < (m : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
      have htm : t ≤ (m : ℝ) * δ := (le_max_left t 0).trans ((div_lt_iff₀ hδ_pos).mp hlt).le
      exact (hseq_mono hmn t htm).symm
    · exact hseq_mono hnm t ht
  refine ⟨a, M₃, C_glob, hM₃_nn, hC_nn, fun T hT ↦ ?_⟩
  let n : ℕ := Nat.ceil (T / δ)
  have hTn : T ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (T / δ))
  have hsol_n : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ (seq n).1 :=
    (seq n).2.restrict_le hTn
  have hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a :=
    hsol_n.congr hT fun t ht ↦ ha_eq n t (ht.2.trans hTn)
  exact ⟨hsol, hglob T hT a hsol⟩

end SpectralPEGlobal

/-! ### 2. Measurability of `domainHkNormSq` and composite norms via Fourier truncation -/

section DomainNormMeasurability

private lemma isBoxPeriodicAE_sub {L₁ L₂ h : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsBoxPeriodicAE L₁ L₂ h f) (hg : IsBoxPeriodicAE L₁ L₂ h g) :
    IsBoxPeriodicAE L₁ L₂ h (f - g) := fun m ↦ by
  filter_upwards [hf m, hg m] with x hfx hgx
  simp only [Pi.sub_apply, hfx, hgx]

private lemma wkp_value_finset_sum_ae {Ω : Set (EuclideanSpace ℝ (Fin 3))} {hΩ : IsOpen Ω}
    {s : ℕ} {ι : Type*} (S : Finset ι) (U : ι → Wkp volume ⟨Ω, hΩ⟩ 2 s)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hU : ∀ i ∈ S, (Wkp.value s (U i) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] f i) :
    (Wkp.value s (∑ i ∈ S, U i) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (Wkp.value s (0 : Wkp volume ⟨Ω, hΩ⟩ 2 s) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict Ω] 0 := by
      rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    exact h0
  | @insert a S' ha ih =>
    rw [Finset.sum_insert ha]
    have hadd : (Wkp.value s (U a + ∑ i ∈ S', U i) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict Ω]
        (Wkp.value s (U a) : EuclideanSpace ℝ (Fin 3) → ℝ) +
          (Wkp.value s (∑ i ∈ S', U i) : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
      exact Lp.coeFn_add _ _
    have h1 := hU a (Finset.mem_insert_self a S')
    have h2 := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, h1, h2] with x hax h1x h2x
    simp only [Pi.add_apply] at hax
    rw [Finset.sum_insert ha, hax, h1x, h2x]

/-- Universal measurability bridge for `domainHkNormSq`: if the Fourier coefficients `a t k` of a
family `u t` are `AEStronglyMeasurable` on `Icc 0 T` and `u t ∈ H^s_per` a.e. with
`perFourierCoeff (u t) = a t`, then `t ↦ domainHkNormSq (periodicBox L₁ L₂ h) s (u t)` is
`AEStronglyMeasurable` on `Icc 0 T`. -/
theorem aestronglyMeasurable_domainHkNormSq_of_fourier {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {a : ℝ → Mode3 → ℂ}
    (ha_meas : ∀ k : Mode3, AEStronglyMeasurable (fun t ↦ a t k) (volume.restrict (Icc 0 T)))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h s (u t) ∧ IsBoxPeriodicAE L₁ L₂ h (u t) ∧
      ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u t) k = a t k) :
    AEStronglyMeasurable (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) s (u t))
      (volume.restrict (Icc 0 T)) := by
  let Ω := periodicBox L₁ L₂ h
  have hΩ : IsOpen Ω := isOpen_periodicBox L₁ L₂ h
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_periodicBox L₁ L₂ h
  have hcd_re : ∀ k : Mode3, ContDiff ℝ ∞ (fun x ↦ (perMode L₁ L₂ h k x).re) := fun k ↦
    Complex.reCLM.contDiff.comp (contDiff_perMode k)
  have hcd_im : ∀ k : Mode3, ContDiff ℝ ∞ (fun x ↦ (perMode L₁ L₂ h k x).im) := fun k ↦
    Complex.imCLM.contDiff.comp (contDiff_perMode k)
  have hex_re : ∀ k : Mode3, ∃ U : Wkp volume ⟨Ω, hΩ⟩ 2 s,
      (Wkp.value s U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ (perMode L₁ L₂ h k x).re := fun k ↦ by
    obtain ⟨_, U, hU⟩ := memDomainHk_of_contDiff_of_isBounded hΩ hΩ_bdd s (hcd_re k)
    exact ⟨U, hU⟩
  have hex_im : ∀ k : Mode3, ∃ U : Wkp volume ⟨Ω, hΩ⟩ 2 s,
      (Wkp.value s U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ (perMode L₁ L₂ h k x).im := fun k ↦ by
    obtain ⟨_, U, hU⟩ := memDomainHk_of_contDiff_of_isBounded hΩ hΩ_bdd s (hcd_im k)
    exact ⟨U, hU⟩
  let Ure : Mode3 → Wkp volume ⟨Ω, hΩ⟩ 2 s := fun k ↦ Classical.choose (hex_re k)
  let Uim : Mode3 → Wkp volume ⟨Ω, hΩ⟩ 2 s := fun k ↦ Classical.choose (hex_im k)
  have hUre : ∀ k : Mode3, (Wkp.value s (Ure k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict Ω] fun x ↦ (perMode L₁ L₂ h k x).re :=
    fun k ↦ Classical.choose_spec (hex_re k)
  have hUim : ∀ k : Mode3, (Wkp.value s (Uim k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict Ω] fun x ↦ (perMode L₁ L₂ h k x).im :=
    fun k ↦ Classical.choose_spec (hex_im k)
  let W : ℕ → ℝ → Wkp volume ⟨Ω, hΩ⟩ 2 s := fun N t ↦
    ∑ k ∈ modeBox N, ((a t k).re • Ure k - (a t k).im • Uim k)
  have hW_meas : ∀ N : ℕ, AEStronglyMeasurable (fun t ↦ ‖W N t‖ ^ 2)
      (volume.restrict (Icc 0 T)) := fun N ↦ by
    have h1 : AEStronglyMeasurable (W N) (volume.restrict (Icc 0 T)) :=
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        ((Complex.reCLM.continuous.comp_aestronglyMeasurable (ha_meas k)).smul_const (Ure k)).sub
          ((Complex.imCLM.continuous.comp_aestronglyMeasurable (ha_meas k)).smul_const (Uim k))
    exact h1.norm.pow 2
  have hW_val : ∀ N t, (Wkp.value s (W N t) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict Ω] fourierPoly L₁ L₂ h (modeBox N) (a t) := fun N t ↦ by
    have hterm : ∀ k ∈ modeBox N,
        (Wkp.value s ((a t k).re • Ure k - (a t k).im • Uim k) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ (a t k * perMode L₁ L₂ h k x).re := fun k _ ↦ by
      have hs1 : (Wkp.value s ((a t k).re • Ure k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict Ω] fun x ↦ (a t k).re * (perMode L₁ L₂ h k x).re := by
        have hsm : (Wkp.value s ((a t k).re • Ure k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
            volume.restrict Ω]
            (a t k).re • (Wkp.value s (Ure k) : EuclideanSpace ℝ (Fin 3) → ℝ) := by
          rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]
          exact Lp.coeFn_smul _ _
        filter_upwards [hsm, hUre k] with x h1 h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, h2]
      have hs2 : (Wkp.value s ((a t k).im • Uim k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict Ω] fun x ↦ (a t k).im * (perMode L₁ L₂ h k x).im := by
        have hsm : (Wkp.value s ((a t k).im • Uim k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
            volume.restrict Ω]
            (a t k).im • (Wkp.value s (Uim k) : EuclideanSpace ℝ (Fin 3) → ℝ) := by
          rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]
          exact Lp.coeFn_smul _ _
        filter_upwards [hsm, hUim k] with x h1 h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, h2]
      have hsub : (Wkp.value s ((a t k).re • Ure k - (a t k).im • Uim k) :
            EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
          (Wkp.value s ((a t k).re • Ure k) : EuclideanSpace ℝ (Fin 3) → ℝ) -
            (Wkp.value s ((a t k).im • Uim k) : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        exact Lp.coeFn_sub _ _
      filter_upwards [hsub, hs1, hs2] with x h1 h2 h3
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, h3, Complex.mul_re]
    have hsum := wkp_value_finset_sum_ae (modeBox N)
      (fun k ↦ (a t k).re • Ure k - (a t k).im • Uim k)
      (fun k x ↦ (a t k * perMode L₁ L₂ h k x).re) hterm
    filter_upwards [hsum] with x hx
    rw [hx, fourierPoly_def, Complex.re_sum]
  have hlim : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Tendsto (fun N : ℕ ↦ ‖W N t‖ ^ 2) atTop
        (𝓝 (domainHkNormSq Ω s (u t))) := by
    filter_upwards [hu_ae] with t ⟨hu_mem, hu_per, hu_fc⟩
    obtain ⟨_, U, hU⟩ := hu_mem.1
    rw [domainHkNormSq_eq_norm_sq U hU]
    have ha_herm : ∀ k, a t (-k) = starRingEnd ℂ (a t k) := fun k ↦ by
      rw [← hu_fc (-k), ← hu_fc k, perFourierCoeff_neg]
    have ha_sum : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2 := by
      simpa only [hu_fc] using summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu_mem hu_per
    have hnorm_diff : ∀ N : ℕ, ‖W N t - U‖ ^ 2 ≤
        boxVolume L₁ L₂ h *
          ((∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2) -
            ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2) := fun N ↦ by
      have hdiff_ae : (Wkp.value s (W N t - U) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict Ω] fourierPoly L₁ L₂ h (modeBox N) (a t) - u t := by
        have hsub : (Wkp.value s (W N t - U) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
            volume.restrict Ω] (Wkp.value s (W N t) : EuclideanSpace ℝ (Fin 3) → ℝ) -
              (Wkp.value s U : EuclideanSpace ℝ (Fin 3) → ℝ) := by
          rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
          exact Lp.coeFn_sub _ _
        filter_upwards [hsub, hW_val N t, hU] with x h1 h2 h3
        simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]
      rw [← domainHkNormSq_eq_norm_sq (W N t - U) hdiff_ae]
      have hp_mem : MemPeriodicDomainHk L₁ L₂ h s (fourierPoly L₁ L₂ h (modeBox N) (a t)) :=
        memPeriodicDomainHk_of_contDiff L₁ L₂ h s (contDiff_fourierPoly (modeBox N) (a t))
      have hp_per : IsBoxPeriodicAE L₁ L₂ h (fourierPoly L₁ L₂ h (modeBox N) (a t)) :=
        (isBoxPeriodic_fourierPoly hL₁.ne' hL₂.ne' hh.ne' (modeBox N) (a t)).isBoxPeriodicAE
      have hbd := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (hp_mem.sub hu_mem)
        (isBoxPeriodicAE_sub hp_per hu_per)
      rw [fourierHkSq_def] at hbd
      have hp_lp : MemLp (fourierPoly L₁ L₂ h (modeBox N) (a t)) 2 (volume.restrict Ω) :=
        (memDomainHk_zero_iff_memLp hΩ).mp (hp_mem.1.mono (Nat.zero_le s))
      have hu_lp : MemLp (u t) 2 (volume.restrict Ω) :=
        (memDomainHk_zero_iff_memLp hΩ).mp (hu_mem.1.mono (Nat.zero_le s))
      have hfc_diff : ∀ k : Mode3,
          perFourierCoeff L₁ L₂ h (fourierPoly L₁ L₂ h (modeBox N) (a t) - u t) k =
            if k ∈ modeBox N then 0 else -a t k := fun k ↦ by
        rw [perFourierCoeff_sub hp_lp hu_lp k,
          perFourierCoeff_fourierPoly hL₁ hL₂ hh (fun _ hm ↦ neg_mem_modeBox hm) ha_herm k,
          hu_fc k]
        split_ifs <;> ring
      have htsum_eq : (∑' k : Mode3, modeWeight L₁ L₂ h s k *
          ‖perFourierCoeff L₁ L₂ h (fourierPoly L₁ L₂ h (modeBox N) (a t) - u t) k‖ ^ 2) =
          (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2) -
            ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2 := by
        have hterm_eq : (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k *
            ‖perFourierCoeff L₁ L₂ h (fourierPoly L₁ L₂ h (modeBox N) (a t) - u t) k‖ ^ 2) =
            fun k ↦ (if k ∈ modeBox N then (0 : ℝ) else modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2) := by
          ext k; rw [hfc_diff k]; split_ifs <;> simp
        rw [hterm_eq]
        have hsplit := ha_sum.sum_add_tsum_compl (s := modeBox N)
        have hcompl : (∑' k : ↑((modeBox N : Set Mode3)ᶜ),
            modeWeight L₁ L₂ h s k.1 * ‖a t k.1‖ ^ 2) =
            ∑' k : Mode3,
              if k ∈ modeBox N then (0 : ℝ) else modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2 := by
          rw [tsum_subtype ((modeBox N : Set Mode3)ᶜ)
            (fun k ↦ modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2)]
          refine tsum_congr fun k ↦ ?_
          by_cases hk : k ∈ modeBox N <;> simp [Set.indicator, hk]
        linarith only [hsplit, hcompl]
      rwa [htsum_eq] at hbd
    have htail_lim : Tendsto (fun N : ℕ ↦
        boxVolume L₁ L₂ h *
          ((∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2) -
            ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t k‖ ^ 2)).sub
        (tendsto_sum_modeBox ha_sum)
      simpa only [sub_self, mul_zero] using h1.const_mul (boxVolume L₁ L₂ h)
    have hsq_lim : Tendsto (fun N : ℕ ↦ ‖W N t - U‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_diff htail_lim
    have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖W N t - U‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt
    have hW_lim : Tendsto (fun N : ℕ ↦ W N t) atTop (𝓝 U) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
    exact hW_lim.norm.pow 2
  exact aestronglyMeasurable_of_tendsto_ae atTop hW_meas hlim

/-- Measurability bridge for `scalarGradHkNormSq (periodicBox L₁ L₂ h) s (u t)`. -/
theorem aestronglyMeasurable_scalarGradHkNormSq_of_fourier {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {a : ℝ → Mode3 → ℂ}
    (ha_meas : ∀ k : Mode3, AEStronglyMeasurable (fun t ↦ a t k) (volume.restrict (Icc 0 T)))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h (s + 1) (u t) ∧ IsBoxPeriodicAE L₁ L₂ h (u t) ∧
      ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u t) k = a t k) :
    AEStronglyMeasurable (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) s (u t))
      (volume.restrict (Icc 0 T)) := by
  have hterm : ∀ j : Fin 3,
      AEStronglyMeasurable
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) s
          (weakPartialDeriv (periodicBox L₁ L₂ h) j (u t)))
        (volume.restrict (Icc 0 T)) := fun j ↦ by
    have hcongr : (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) s
          (weakPartialDeriv (periodicBox L₁ L₂ h) j (u t))) =ᵐ[volume.restrict (Icc 0 T)]
        fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) s
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j (u t)) := by
      filter_upwards [hu_ae] with t ⟨hu_mem, _, _⟩
      exact domainHkNormSq_congr_ae
        (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox (hu_mem.2.mono (by omega)) j).symm
    refine (aestronglyMeasurable_domainHkNormSq_of_fourier hL₁ hL₂ hh (s := s)
      (a := fun t k ↦ Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * a t k)
      (fun k ↦ (ha_meas k).const_mul _) ?_).congr hcongr.symm
    filter_upwards [hu_ae] with t ⟨hu_mem, hu_per, hu_fc⟩
    have hae := weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox (hu_mem.2.mono (by omega)) j
    refine ⟨⟨(hu_mem.1.weakPartialDeriv_mem j).congr_ae hae.symm,
      hu_mem.2.weakPartialDeriv_mem j⟩,
      hu_per.weakPartialDeriv_ext (hu_mem.2.mono (by omega)) j, fun k ↦ ?_⟩
    rw [perFourierCoeff_congr_ae hae,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (hu_mem.2.mono (by omega)) hu_per j k, hu_fc k]
  have hdef : (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) s (u t)) =
      fun t ↦ ∑ j : Fin 3, domainHkNormSq (periodicBox L₁ L₂ h) s
        (weakPartialDeriv (periodicBox L₁ L₂ h) j (u t)) := by
    ext t; simp only [scalarGradHkNormSq_apply, Fin.sum_univ_three]
  rw [hdef]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hterm j

/-- Measurability bridge for `horizHkNormSq (periodicBox L₁ L₂ h) s (uh t)`. -/
theorem aestronglyMeasurable_horizHkNormSq_of_fourier {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {a : ℝ → Fin 2 → Mode3 → ℂ}
    (ha_meas : ∀ (i : Fin 2) (k : Mode3),
      AEStronglyMeasurable (fun t ↦ a t i k) (volume.restrict (Icc 0 T)))
    (huh_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicHorizHk L₁ L₂ h s (uh t) ∧
      (∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh t x i)) ∧
      ∀ (i : Fin 2) (k : Mode3), perFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k = a t i k) :
    AEStronglyMeasurable (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) s (uh t))
      (volume.restrict (Icc 0 T)) := by
  have hdef : (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) s (uh t)) =
      fun t ↦ ∑ i : Fin 2, domainHkNormSq (periodicBox L₁ L₂ h) s (fun x ↦ uh t x i) := by
    ext t; exact horizHkNormSq_def _ _ _
  rw [hdef]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    aestronglyMeasurable_domainHkNormSq_of_fourier hL₁ hL₂ hh (ha_meas i)
      (huh_ae.mono fun _ h ↦ ⟨⟨h.1.1 i, h.1.2 i⟩, h.2.1 i, h.2.2 i⟩)

/-- Measurability bridge for `horizGradHkNormSq (periodicBox L₁ L₂ h) s (uh t)`. -/
theorem aestronglyMeasurable_horizGradHkNormSq_of_fourier {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {a : ℝ → Fin 2 → Mode3 → ℂ}
    (ha_meas : ∀ (i : Fin 2) (k : Mode3),
      AEStronglyMeasurable (fun t ↦ a t i k) (volume.restrict (Icc 0 T)))
    (huh_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicHorizHk L₁ L₂ h (s + 1) (uh t) ∧
      (∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh t x i)) ∧
      ∀ (i : Fin 2) (k : Mode3), perFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k = a t i k) :
    AEStronglyMeasurable (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) s (uh t))
      (volume.restrict (Icc 0 T)) := by
  have hdef : (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) s (uh t)) =
      fun t ↦ ∑ i : Fin 2, scalarGradHkNormSq (periodicBox L₁ L₂ h) s (fun x ↦ uh t x i) := by
    ext t; simp only [horizGradHkNormSq_apply, Fin.sum_univ_two]
  rw [hdef]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    aestronglyMeasurable_scalarGradHkNormSq_of_fourier hL₁ hL₂ hh (ha_meas i)
      (huh_ae.mono fun _ h ↦ ⟨⟨h.1.1 i, h.1.2 i⟩, h.2.1 i, h.2.2 i⟩)

end DomainNormMeasurability

/-! ### 3. Physical-space PE strong solution synthesis -/

section PhysicalPESynthesis

/-- Promote an a.e. property holding on every `[0, n + 1]` (`n : ℕ`) to a.e. on `[0, ∞)`. -/
theorem ae_restrict_Ici_of_forall_Icc {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ((n : ℝ) + 1)), P t) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), P t := by
  have hsub : Ici (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) := fun t ht ↦ by
    refine mem_iUnion.mpr ⟨Nat.floor t, ht, ?_⟩
    exact (Nat.lt_floor_add_one t).le
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_iUnion_iff]
  exact h

/-- `L²(Ω)` membership of `weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω w` for `w ∈ H²(Ω)`. -/
theorem memLp_weakAnisotropicLaplacian {L₁ L₂ h ν₁ ν₂ ν₃ : ℝ}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : MemDomainHk (periodicBox L₁ L₂ h) 2 w) :
    MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) w) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  have h2 : ∀ j : Fin 3,
      MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j
        (weakPartialDeriv (periodicBox L₁ L₂ h) j w)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((hw.weakPartialDeriv_mem j).weakPartialDeriv_mem j)
  exact (((h2 0).const_mul ν₁).add ((h2 1).const_mul ν₂)).add ((h2 2).const_mul ν₃)

/-- `L²(Ω)` membership of `weakConvect3D Ω uh u3 w` for periodic `(uh, u3) ∈ H²` and `w ∈ H¹`. -/
theorem memLp_weakConvect3D {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hw : MemDomainHk (periodicBox L₁ L₂ h) 1 w) :
    MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 w) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hd_lp : ∀ j : Fin 3,
      MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j w) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hw.weakPartialDeriv_mem j)
  have hterm : ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemPeriodicDomainHk L₁ L₂ h 2 f → IsBoxPeriodic L₁ L₂ h f →
      MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h)) →
      MemLp (fun x ↦ f x * g x) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    intro f g hf hfp hg
    have hf2 := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hf hfp.isBoxPeriodicAE
    obtain ⟨_, hfe_cont, _, hfe_fc⟩ :=
      fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl (perFourierCoeff_neg f) hf2
    have hfe_lp : MemLp (fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memLp_two_iff_integrable_sq hfe_cont.aestronglyMeasurable).mpr
        (integrableOn_periodicBox_of_continuous (hfe_cont.pow 2))
    have hf_lp : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hf.1.mono (by decide))
    have hae : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f) :=
      ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hf_lp hfe_lp (fun m ↦ (hfe_fc m).symm)
    let C : ℝ := ∑' m, ‖perFourierCoeff L₁ L₂ h f m‖
    have hmul_fe : MemLp (fun x ↦ fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f) x * g x) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      refine MemLp.mono' (hg.norm.const_mul C)
        (hfe_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_fourierEval_le_tsum_norm (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hf2) x)
        (norm_nonneg _)
    exact hmul_fe.ae_eq (hae.symm.mono fun x hx ↦ by simp [hx])
  have hcomp_per : ∀ i : Fin 2, IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) := fun i ↦
    ⟨fun x ↦ congrArg (fun v ↦ v i) (huh_per.1 x),
     fun x ↦ congrArg (fun v ↦ v i) (huh_per.2.1 x),
     fun x ↦ congrArg (fun v ↦ v i) (huh_per.2.2 x)⟩
  exact ((hterm ⟨huh.1 0, huh.2 0⟩ (hcomp_per 0) (hd_lp 0)).add
    (hterm ⟨huh.1 1, huh.2 1⟩ (hcomp_per 1) (hd_lp 1))).add
    (hterm hu3 hu3_per (hd_lp 2))

private lemma isBoxPeriodic_zero_fun {E : Type*} [Zero E] (L₁ L₂ h : ℝ) :
    IsBoxPeriodic L₁ L₂ h (0 : EuclideanSpace ℝ (Fin 3) → E) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma isEvenInZ_zero_fun {E : Type*} [Zero E] :
    IsEvenInZ (0 : EuclideanSpace ℝ (Fin 3) → E) := fun _ ↦ rfl

/-- Componentwise box periodicity of a 2D horizontal vector field. -/
theorem isBoxPeriodic_comp {L₁ L₂ h : ℝ}
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hper : IsBoxPeriodic L₁ L₂ h uh) (i : Fin 2) :
    IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) :=
  ⟨fun x ↦ congrArg (fun v ↦ v i) (hper.1 x),
   fun x ↦ congrArg (fun v ↦ v i) (hper.2.1 x),
   fun x ↦ congrArg (fun v ↦ v i) (hper.2.2 x)⟩

private def peRawTerm (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ)
    (a : Fin 2 → Mode3 → ℂ) (k : Mode3) (j : Fin 2) : ℂ :=
  -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
    convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k

private def pePressureMode (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ)
    (a : Fin 2 → Mode3 → ℂ) (k : Mode3) : ℂ :=
  -pePressureCoeff L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k)

private lemma peRawAndPressure_props {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha_even : ∀ i k, a i (modeVertReflect k) = a i k)
    (ha4 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a i k‖ ^ 2) :
    (∀ i k, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i (-k) =
      starRingEnd ℂ (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k)) ∧
    (∀ i k, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i (modeVertReflect k) =
      peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k) ∧
    (∀ i, Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ∧
    (∀ k, pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a (-k) =
      starRingEnd ℂ (pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k)) ∧
    (∀ k, pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a (modeVertReflect k) =
      pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k) ∧
    (∀ k, k 2 ≠ 0 → pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k = 0) ∧
    Summable (fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k‖ ^ 2) := by
  have ha3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    (baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 le_rfl).1
  have hbar_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hbar_odd := baroclinicCoeff_odd (L₁ := L₁) (L₂ := L₂) (h := h) ha_even
  have hv_herm : ∀ k j, peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a (-k) j =
      starRingEnd ℂ (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j) := fun k j ↦ by
    dsimp only [peRawTerm]
    rw [anisoViscCoeff_neg, ha_herm j k, coriolisCoeff_herm γ ha_herm j k,
      convect3DCoeff_herm L₁ L₂ h ha_herm hbar_herm (ha_herm j) k]
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal]
  have hv_even : ∀ k j, peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a (modeVertReflect k) j =
      peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j := fun k j ↦ by
    dsimp only [peRawTerm]
    rw [anisoViscCoeff_vertReflect, ha_even j k, coriolisCoeff_even γ ha_even j k,
      convect3DCoeff_even L₁ L₂ h ha_even hbar_odd (ha_even j) k]
  have hv_sum : ∀ j : Fin 2, Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j‖ ^ 2 := fun j ↦ by
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    have hconv_s : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2 :=
      (convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hw2 (ha3 j)).1
    have hdom : Summable fun k : Mode3 ↦
        3 * (νmax ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2) +
          γ ^ 2 * (modeWeight L₁ L₂ h 4 k * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) +
          modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) :=
      ((((ha4 j).mul_left (νmax ^ 2)).add
        (((ha4 0).add (ha4 1)).congr (fun k ↦ by ring) |>.mul_left (γ ^ 2))).add hconv_s).mul_left 3
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) (fun k ↦ ?_) hdom
    set x := -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k
    set y := -coriolisCoeff γ a j k
    set z := -convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k
    have hsub : peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j = x + y + z := by
      dsimp only [peRawTerm, x, y, z]; ring
    have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
      (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
    have h3 : ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
      rw [hsub]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]
    have hx : modeWeight L₁ L₂ h 2 k * ‖x‖ ^ 2 ≤
        νmax ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2) := by
      have hxn : ‖x‖ ^ 2 = anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 := by
        dsimp only [x]
        rw [norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k), mul_pow]
      have hsq := pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
        (anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k) 2
      rw [mul_pow] at hsq
      have h24 : modeWeight L₁ L₂ h 4 k = modeWeight L₁ L₂ h 2 k * modeWeight L₁ L₂ h 2 k := by
        rw [modeWeight_def, modeWeight_def]; ring
      have hmw : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 4 k := by
        rw [h24]; exact mul_le_mul_of_nonneg_left (modeFreqSq_pow_le_modeWeight L₁ L₂ h 2 k)
          (modeWeight_pos 2 k).le
      rw [hxn]
      calc modeWeight L₁ L₂ h 2 k * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2)
          ≤ modeWeight L₁ L₂ h 2 k * ((νmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2) * ‖a j k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
              (modeWeight_pos 2 k).le
        _ = νmax ^ 2 * ((modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2) * ‖a j k‖ ^ 2) := by
            ring
        _ ≤ νmax ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmw (sq_nonneg _)) (sq_nonneg _)
    have hy : modeWeight L₁ L₂ h 2 k * ‖y‖ ^ 2 ≤
        γ ^ 2 * (modeWeight L₁ L₂ h 4 k * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) := by
      have hyn : ‖y‖ ^ 2 ≤ γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) := by
        dsimp only [y]; rw [norm_neg]
        have hcs := coriolisCoeff_norm_sq γ a k; rw [Fin.sum_univ_two] at hcs
        fin_cases j
        · exact (le_add_of_nonneg_right (sq_nonneg ‖coriolisCoeff γ a 1 k‖)).trans_eq hcs
        · exact (le_add_of_nonneg_left (sq_nonneg ‖coriolisCoeff γ a 0 k‖)).trans_eq hcs
      have h24 := modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (by decide : 2 ≤ 4) k
      calc modeWeight L₁ L₂ h 2 k * ‖y‖ ^ 2
          ≤ modeWeight L₁ L₂ h 2 k * (γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hyn (modeWeight_pos 2 k).le
        _ ≤ modeWeight L₁ L₂ h 4 k * (γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right h24 (by positivity)
        _ = _ := by ring
    have hz : ‖z‖ ^ 2 = ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2 := by
      dsimp only [z]; rw [norm_neg]
    have hm := mul_le_mul_of_nonneg_left h3 (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    rw [hz] at hm; linarith only [hm, hx, hy]
  refine ⟨fun i k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [peModalRHS_def, peModalRHS_def]
    have hfun : (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (-k) : ℂ) * a j (-k) -
          coriolisCoeff γ a j (-k) -
          convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) (-k)) =
        fun j ↦ starRingEnd ℂ (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k j) := funext fun j ↦ hv_herm k j
    rw [hfun]; exact leray2D_conj L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) i
  · rw [peModalRHS_def, peModalRHS_def]
    have hfun : (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (modeVertReflect k) : ℂ) *
            a j (modeVertReflect k) - coriolisCoeff γ a j (modeVertReflect k) -
          convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) (modeVertReflect k)) =
        peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k := funext fun j ↦ hv_even k j
    rw [hfun]; exact leray2D_vertReflect L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) i
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) (fun k ↦ ?_)
      ((hv_sum 0).add (hv_sum 1))
    have h1 := leray2D_norm_sq_le L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1
    have hle : ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 ≤
        ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 0‖ ^ 2 + ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 1‖ ^ 2 := by
      rw [peModalRHS_def]
      change ‖leray2D L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) i‖ ^ 2 ≤ _
      fin_cases i
      · change ‖leray2D L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) 0‖ ^ 2 ≤ _
        linarith only [h1, sq_nonneg ‖leray2D L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) 1‖]
      · change ‖leray2D L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) 1‖ ^ 2 ≤ _
        linarith only [h1, sq_nonneg ‖leray2D L₁ L₂ h k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k) 0‖]
    have hm := mul_le_mul_of_nonneg_left hle (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    linarith only [hm]
  · dsimp only [pePressureMode]
    rw [pePressureCoeff_herm L₁ L₂ h hv_herm k, map_neg]
  · dsimp only [pePressureMode]
    rw [pePressureCoeff_even L₁ L₂ h hv_even k]
  · dsimp only [pePressureMode]
    rw [pePressureCoeff_of_ne_zero L₁ L₂ h hk, neg_zero]
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) (fun k ↦ ?_)
      (((hv_sum 0).add (hv_sum 1)).mul_left (poincareFreqSq L₁ L₂ h)⁻¹)
    dsimp only [pePressureMode]; rw [norm_neg]
    have hp := norm_pePressureCoeff_sq_le hL₁ hL₂ hh k (peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k)
    have hm := mul_le_mul_of_nonneg_left hp (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have heq : modeWeight L₁ L₂ h 2 k * ((poincareFreqSq L₁ L₂ h)⁻¹ *
          (‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 0‖ ^ 2 +
            ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 1‖ ^ 2)) =
        (poincareFreqSq L₁ L₂ h)⁻¹ *
          (modeWeight L₁ L₂ h 2 k * ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 0‖ ^ 2 +
            modeWeight L₁ L₂ h 2 k * ‖peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k 1‖ ^ 2) := by ring
    linarith only [hm, heq]

private lemma peModalRHS_zero_sq_le {ν₁ ν₂ ν₃ γ L₁ L₂ h M₃ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM₃_nn : 0 ≤ M₃)
    {a : Fin 2 → Mode3 → ℂ}
    (ha3 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2)
    (hM3 : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2) ≤ M₃) :
    (∑ i : Fin 2, ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i 0‖ ^ 2) ≤
      4 * (γ ^ 2 * M₃ + 192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ ^ 2) := by
  have hsc := sobolevConst_nonneg L₁ L₂ h
  have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have hbar2 := baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 hM3
  have hpt0 : ∀ i : Fin 2, ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i 0‖ ^ 2 ≤
      2 * (‖coriolisCoeff γ a i 0‖ ^ 2 +
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2) := fun i ↦ by
    rw [peModalRHS_def, leray2D_apply]
    have hmf0 : modeFreq L₁ L₂ h 0 i.castSucc = 0 := by simp [modeFreq_def]
    have hvisc0 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h 0 = 0 := by
      simp [anisoViscCoeff_def, modeFreq_def]
    rw [hmf0, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, hvisc0, Complex.ofReal_zero,
      neg_zero, zero_mul, zero_sub]
    set x := -coriolisCoeff γ a i 0
    set y := -convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0
    have h1 : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have ht2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
      have hid : 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) - (‖x‖ + ‖y‖) ^ 2 = (‖x‖ - ‖y‖) ^ 2 := by ring
      linarith only [ht2, hid, sq_nonneg (‖x‖ - ‖y‖)]
    have hxn : ‖x‖ ^ 2 = ‖coriolisCoeff γ a i 0‖ ^ 2 := by dsimp only [x]; rw [norm_neg]
    have hyn : ‖y‖ ^ 2 =
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2 := by
      dsimp only [y]; rw [norm_neg]
    have hxy : -coriolisCoeff γ a i 0 -
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0 = x + y := by
      dsimp only [x, y]; ring
    rw [hxy, ← hxn, ← hyn]; exact h1
  have hcor0 : ∑ i : Fin 2, ‖coriolisCoeff γ a i 0‖ ^ 2 ≤ γ ^ 2 * M₃ := by
    rw [coriolisCoeff_norm_sq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
    have hm0 : ∀ j : Fin 2, ‖a j 0‖ ^ 2 ≤
        ∑' k, modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 := fun j ↦ by
      have h1 : ‖a j 0‖ ^ 2 = modeWeight L₁ L₂ h 3 0 * ‖a j 0‖ ^ 2 := by
        simp [modeWeight_def, modeFreqSq_def, modeFreq_def]
      rw [h1]
      exact (ha3 j).le_tsum 0 fun k _ ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
    rw [Fin.sum_univ_two] at hM3
    linarith only [hm0 0, hm0 1, hM3]
  have hconv0 : ∀ i : Fin 2,
      ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2 ≤
        192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ ^ 2 := fun i ↦ by
    obtain ⟨hcs, hcb⟩ := convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hbar2.1 (ha3 i)
    have h0le : ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2 ≤
        ∑' k, modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2 := by
      have h1 : ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2 =
          modeWeight L₁ L₂ h 2 0 *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) 0‖ ^ 2 := by
        simp [modeWeight_def, modeFreqSq_def, modeFreq_def]
      rw [h1]
      exact hcs.le_tsum 0 fun k _ ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
    have hgrad_le : (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2) ≤ M₃ := by
      have hs_g : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k))
            (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            have h3 : modeWeight L₁ L₂ h 3 k =
                modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
              rw [modeWeight_def, modeWeight_def, pow_succ]
            nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]) (sq_nonneg _)) (ha3 i)
      have hle_i : (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2 :=
        hs_g.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (by
          have h3 : modeWeight L₁ L₂ h 3 k =
              modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
            rw [modeWeight_def, modeWeight_def, pow_succ]
          nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]) (sq_nonneg _)) (ha3 i)
      have hnn : ∀ j, 0 ≤ ∑' k, modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
        fun j ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
      rw [Fin.sum_univ_two] at hM3
      fin_cases i
      · change (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2) ≤ M₃
        change (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2 at hle_i
        linarith only [hle_i, hM3, hnn 1]
      · change (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) ≤ M₃
        change (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2 at hle_i
        linarith only [hle_i, hM3, hnn 0]
    have hprod := mul_le_mul hbar2.2 hgrad_le
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k))
        (sq_nonneg _))
      (mul_nonneg (by positivity) hM₃_nn)
    have h3 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (show (0 : ℝ) ≤ 192 by norm_num) hsc)
    rw [mul_assoc (192 * sobolevConst L₁ L₂ h)] at hcb
    have heq : 192 * sobolevConst L₁ L₂ h * ((1 + h ^ 2) * M₃ * M₃) =
        192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ ^ 2 := by ring
    linarith only [h0le, hcb, h3, heq]
  rw [Fin.sum_univ_two] at hcor0 ⊢
  linarith only [hpt0 0, hpt0 1, hcor0, hconv0 0, hconv0 1, mul_nonneg (sq_nonneg γ) hM₃_nn]

private lemma peHorizMomentumResidual_ae_zero_of_fourier {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 2 → Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hdt : MemPeriodicHorizHk L₁ L₂ h 2 dtUh)
    (hps : MemPeriodicDomainHk L₁ L₂ h 2 ps) (hps_per : IsBoxPeriodic L₁ L₂ h ps)
    (huh_fc : ∀ i k, perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i k)
    (hu3_fc : ∀ k, perFourierCoeff L₁ L₂ h u3 k = baroclinicCoeff L₁ L₂ h a k)
    (hdt_fc : ∀ i k, perFourierCoeff L₁ L₂ h (fun x ↦ dtUh x i) k =
      peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k)
    (hps_fc : ∀ k, perFourierCoeff L₁ L₂ h ps k = pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k)
    (i : Fin 2) :
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) uh dtUh u3 ps i
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
  have huh_lp : ∀ j : Fin 2, MemLp (fun x ↦ uh x j) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh.1 j).mono (by decide))
  have hdt_lp : MemLp (fun x ↦ dtUh x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((hdt.1 i).mono (by decide))
  have hconv_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y i)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per ((huh.1 i).mono (by decide))
  have hlap_lp : MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h)
      (fun y ↦ uh y i)) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakAnisotropicLaplacian (huh.1 i)
  have hcor_lp : MemLp (fun x ↦ horizCoriolisVec γ (uh x) i) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    fin_cases i
    · change MemLp (fun x ↦ horizCoriolisVec γ (uh x) 0) 2 _
      simpa only [horizCoriolisVec_zero] using (huh_lp 1).const_mul (-γ)
    · change MemLp (fun x ↦ horizCoriolisVec γ (uh x) 1) 2 _
      simpa only [horizCoriolisVec_one] using (huh_lp 0).const_mul γ
  have hdp_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) i.castSucc ps) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((hps.1.mono (by decide : 1 ≤ 2)).weakPartialDeriv_mem i.castSucc)
  have hres_eq : peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) uh dtUh u3 ps i =
      ((((fun x ↦ dtUh x i) +
        weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y i)) -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y i)) +
        (fun x ↦ horizCoriolisVec γ (uh x) i)) +
        weakPartialDeriv (periodicBox L₁ L₂ h) i.castSucc ps := rfl
  have hres_lp : MemLp (peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) uh dtUh u3 ps i) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    rw [hres_eq]
    exact (((hdt_lp.add hconv_lp).sub hlap_lp).add hcor_lp).add hdp_lp
  refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hres_lp MemLp.zero fun k ↦ ?_
  rw [hres_eq,
    perFourierCoeff_add (((hdt_lp.add hconv_lp).sub hlap_lp).add hcor_lp) hdp_lp,
    perFourierCoeff_add ((hdt_lp.add hconv_lp).sub hlap_lp) hcor_lp,
    perFourierCoeff_sub (hdt_lp.add hconv_lp) hlap_lp,
    perFourierCoeff_add hdt_lp hconv_lp, perFourierCoeff_zero]
  have hconv_fc : perFourierCoeff L₁ L₂ h
        (weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y i)) k =
      convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k := by
    rw [perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
      ⟨(huh.1 i).mono (by decide), (huh.2 i).mono (by decide)⟩ (isBoxPeriodic_comp huh_per i)]
    have h1 : (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) = a :=
      funext fun j ↦ funext fun m ↦ huh_fc j m
    have h2 : perFourierCoeff L₁ L₂ h u3 = baroclinicCoeff L₁ L₂ h a := funext hu3_fc
    have h3 : perFourierCoeff L₁ L₂ h (fun y ↦ uh y i) = a i := funext (huh_fc i)
    rw [h1, h2, h3]
  have hlap_fc : perFourierCoeff L₁ L₂ h
        (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y i)) k =
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a i k := by
    rw [perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh ⟨huh.1 i, huh.2 i⟩
      (isBoxPeriodic_comp huh_per i), huh_fc i k]
  have hcor_fc : perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) i) k =
      coriolisCoeff γ a i k := by
    fin_cases i
    · change perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) 0) k =
        coriolisCoeff γ a 0 k
      have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 0) = fun x ↦ (-γ) * uh x 1 := by
        ext x; exact horizCoriolisVec_zero γ (uh x)
      rw [hfun, perFourierCoeff_const_mul (-γ), huh_fc 1 k, coriolisCoeff_zero]
      push_cast; ring
    · change perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) 1) k =
        coriolisCoeff γ a 1 k
      have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 1) = fun x ↦ γ * uh x 0 := by
        ext x; exact horizCoriolisVec_one γ (uh x)
      rw [hfun, perFourierCoeff_const_mul γ, huh_fc 0 k, coriolisCoeff_one]
  have hdp_fc : perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) i.castSucc ps) k =
      Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h a k := by
    rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (hps.2.mono (by decide : 1 ≤ 2))
      hps_per.isBoxPeriodicAE i.castSucc k, hps_fc k]
  rw [hdt_fc i k, hconv_fc, hlap_fc, hcor_fc, hdp_fc, peModalRHS_def, leray2D_apply]
  have hraw : (fun j ↦ -↑(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k) * a j k -
      coriolisCoeff γ a j k -
      convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k) =
      peRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a k := rfl
  dsimp only [pePressureMode]; rw [hraw]; ring

private lemma tsum_modeWeight_two_split {L₁ L₂ h : ℝ} {f : Mode3 → ℂ}
    (hf : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) :
    (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) =
      (∑' k : Mode3, (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) * ‖f k‖ ^ 2) +
      ‖f 0‖ ^ 2 := by
  have hzm_s : Summable fun k : Mode3 ↦
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) * ‖f k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by split_ifs <;> [exact le_rfl; exact (modeWeight_pos 2 k).le])
        (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (by split_ifs <;> [exact (modeWeight_pos 2 k).le; exact le_rfl]) (sq_nonneg _)) hf
  have h0_s : Summable fun k : Mode3 ↦
      (if k = 0 then modeWeight L₁ L₂ h 2 0 * ‖f 0‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [hk]
  have hadd := hzm_s.tsum_add h0_s
  have h0_eq : (∑' k : Mode3, if k = 0 then modeWeight L₁ L₂ h 2 0 * ‖f 0‖ ^ 2 else 0) =
      ‖f 0‖ ^ 2 := by
    rw [tsum_ite_eq]; simp [modeWeight_def, modeFreqSq_def, modeFreq_def]
  rw [h0_eq] at hadd; rw [← hadd]
  refine tsum_congr fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp [hk0]

/-- Synthesize a periodic horizontal $H^s$ vector field from two Hermitian spectral sequences. -/
theorem fourierEvalHoriz_props {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {s : ℕ} (hs : 2 ≤ s) {b : Fin 2 → Mode3 → ℂ}
    (hherm : ∀ i k, b i (-k) = star (b i k))
    (hsum : ∀ i, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖b i k‖ ^ 2) :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![fourierEval L₁ L₂ h (b 0) x, fourierEval L₁ L₂ h (b 1) x]
    MemPeriodicHorizHk L₁ L₂ h s u ∧ IsBoxPeriodic L₁ L₂ h u ∧
      ∀ (i : Fin 2) (k : Mode3), perFourierCoeff L₁ L₂ h (fun x ↦ u x i) k = b i k := by
  intro u
  have hc : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h s (fourierEval L₁ L₂ h (b i)) ∧
      IsBoxPeriodic L₁ L₂ h (fourierEval L₁ L₂ h (b i)) ∧
      ∀ k, perFourierCoeff L₁ L₂ h (fourierEval L₁ L₂ h (b i)) k = b i k := fun i ↦ by
    obtain ⟨hm, _, hp, hfc⟩ := fourierEval_props hL₁ hL₂ hh hs (hherm i) (hsum i)
    exact ⟨hm, hp, hfc⟩
  refine ⟨⟨fun i ↦ by fin_cases i <;> [exact (hc 0).1.1; exact (hc 1).1.1],
      fun i ↦ by fin_cases i <;> [exact (hc 0).1.2; exact (hc 1).1.2]⟩,
    ⟨fun x ↦ by ext i; fin_cases i <;> [exact (hc 0).2.1.1 x; exact (hc 1).2.1.1 x],
     fun x ↦ by ext i; fin_cases i <;> [exact (hc 0).2.1.2.1 x; exact (hc 1).2.1.2.1 x],
     fun x ↦ by ext i; fin_cases i <;> [exact (hc 0).2.1.2.2 x; exact (hc 1).2.1.2.2 x]⟩,
    fun i k ↦ by fin_cases i <;> [exact (hc 0).2.2 k; exact (hc 1).2.2 k]⟩

private lemma pe_wt_glob_aux {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} {aPE : ℝ → Fin 2 → Mode3 → ℂ}
    {uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {Good4 : ℝ → Prop}
    (hsol : ∀ t, 0 ≤ t → IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h t a₀ aPE)
    (hGood4_ae : ∀ {T : ℝ}, 0 ≤ T → ∀ᵐ t ∂volume.restrict (Icc 0 T), Good4 t)
    (huh_mem : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uhPE t))
    (huh_fc : ∀ t, 0 ≤ t → ∀ i k, perFourierCoeff L₁ L₂ h (fun x ↦ uhPE t x i) k = aPE t i k)
    (hdt_good : ∀ t, Good4 t → MemPeriodicHorizHk L₁ L₂ h 2 (dtUhPE t) ∧
      IsBoxPeriodic L₁ L₂ h (dtUhPE t) ∧
      ∀ i k, perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE t x i) k =
        peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k)
    (hdt2_int : ∀ T, 0 ≤ T →
      IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUhPE t)) (Icc 0 T) volume) :
    HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uhPE dtUhPE := by
  intro t ht φ hφ
  have hs := hsol t ht
  have hdt_l2_int : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2)
      (Icc 0 t) volume := fun i ↦ by
    have hmeas : AEStronglyMeasurable
        (fun s ↦ (boxVolume L₁ L₂ h)⁻¹ *
          domainHkNormSq (periodicBox L₁ L₂ h) 0 (fun x ↦ dtUhPE s x i))
        (volume.restrict (Icc 0 t)) :=
      (aestronglyMeasurable_domainHkNormSq_of_fourier hL₁ hL₂ hh (s := 0)
        (fun k ↦ (hs.rhs_int i k).aestronglyMeasurable)
        (by
          filter_upwards [hGood4_ae ht] with s hg
          have hgp := hdt_good s hg
          exact ⟨⟨(hgp.1.1 i).mono (by decide), (hgp.1.2 i).mono (by decide)⟩,
            (isBoxPeriodic_comp hgp.2.1 i).isBoxPeriodicAE, hgp.2.2 i⟩)).const_mul _
    have hcongr : (fun s ↦ (boxVolume L₁ L₂ h)⁻¹ *
          domainHkNormSq (periodicBox L₁ L₂ h) 0 (fun x ↦ dtUhPE s x i))
        =ᵐ[volume.restrict (Icc 0 t)]
        (fun s ↦ ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2) := by
      filter_upwards [hGood4_ae ht] with s hg
      have h0eq := domainHkNormSq_zero_eq_fourierHkSq hL₁ hL₂ hh
        (((hdt_good s hg).1.1 i).mono (by decide))
      rw [fourierHkSq_def] at h0eq
      have hmw0 : (∑' k : Mode3, modeWeight L₁ L₂ h 0 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2) =
          ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2 :=
        tsum_congr fun k ↦ by simp [modeWeight_def]
      rw [h0eq, hmw0, inv_mul_cancel_left₀ (boxVolume_pos hL₁ hL₂ hh).ne']
    refine Integrable.mono' ((hdt2_int t ht).const_mul (boxVolume L₁ L₂ h)⁻¹)
      (hmeas.congr hcongr) ?_
    filter_upwards [hGood4_ae ht] with s hg
    have hgp := hdt_good s hg
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    have h0eq := domainHkNormSq_zero_eq_fourierHkSq hL₁ hL₂ hh ((hgp.1.1 i).mono (by decide))
    rw [fourierHkSq_def] at h0eq
    have hmw0 : (∑' k : Mode3, modeWeight L₁ L₂ h 0 k *
        ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2) =
        ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2 :=
      tsum_congr fun k ↦ by simp [modeWeight_def]
    rw [← inv_mul_cancel_left₀ (boxVolume_pos hL₁ hL₂ hh).ne'
      (∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k‖ ^ 2), ← hmw0, ← h0eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (boxVolume_pos hL₁ hL₂ hh).le)
    have hle_i : domainHkNormSq (periodicBox L₁ L₂ h) 0 (fun x ↦ dtUhPE s x i) ≤
        domainHkNormSq (periodicBox L₁ L₂ h) 2 (fun x ↦ dtUhPE s x i) :=
      domainHkNormSq_mono (Nat.zero_le 2) (hgp.1.1 i)
    rw [horizHkNormSq_def, Fin.sum_univ_two]
    fin_cases i
    · exact le_add_of_le_of_nonneg hle_i (domainHkNormSq_nonneg _ _ _)
    · exact le_add_of_nonneg_of_le (domainHkNormSq_nonneg _ _ _) hle_i
  have hdt_mode_int : ∀ (i : Fin 2) (k : Mode3),
      IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE s x i) k)
        (Icc 0 t) volume := fun i k ↦
    (hs.rhs_int i k).congr_fun_ae (by
      filter_upwards [hGood4_ae ht] with s hg; exact ((hdt_good s hg).2.2 i k).symm)
  exact hasHorizWeakTimeDerivOn_of_modal_integral hL₁ hL₂ hh ht
    (fun s hs' i ↦ (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (((huh_mem s hs'.1).1 i).mono (by decide)))
    (by
      filter_upwards [hGood4_ae ht] with s hg
      intro i
      exact (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        (((hdt_good s hg).1.1 i).mono (by decide)))
    hdt_l2_int hdt_mode_int
    (fun i k s hs' ↦ by
      rw [huh_fc s hs'.1 i k, huh_fc 0 le_rfl i k, hs.init, hs.eq_int s hs' i k]
      congr 1
      refine integral_congr_ae ?_
      have hsub : Ioo 0 s ⊆ Icc 0 t := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs'.2)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hGood4_ae ht)] with r hr
      exact ((hdt_good r hr).2.2 i k).symm) t ⟨ht, le_rfl⟩ φ hφ

private lemma pe_u3_grad_int_aux {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {aPE : ℝ → Fin 2 → Mode3 → ℂ} {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcont : ∀ i k, ContinuousOn (fun t ↦ aPE t i k) (Icc 0 T))
    (hh4_int : ∀ i, IntegrableOn
      (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖aPE t i k‖ ^ 2) (Icc 0 T) volume)
    (hgood : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∀ i, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖aPE t i k‖ ^ 2) ∧
      MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) ∧ IsBoxPeriodic L₁ L₂ h (u3PE t) ∧
      ∀ k, perFourierCoeff L₁ L₂ h (u3PE t) k = baroclinicCoeff L₁ L₂ h (aPE t) k) :
    IntegrableOn (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t))
      (Icc 0 T) volume := by
  have hbar_meas : ∀ k : Mode3,
      AEStronglyMeasurable (fun t ↦ baroclinicCoeff L₁ L₂ h (aPE t) k)
        (volume.restrict (Icc 0 T)) := fun k ↦ by
    by_cases hk2 : k 2 = 0
    · have h0 : (fun t ↦ baroclinicCoeff L₁ L₂ h (aPE t) k) = fun _ ↦ 0 :=
        funext fun t ↦ by rw [baroclinicCoeff_def]; simp [hk2]
      rw [h0]; exact aestronglyMeasurable_const
    · have hne : (fun t ↦ baroclinicCoeff L₁ L₂ h (aPE t) k) = fun t ↦
          -((modeFreq L₁ L₂ h k 0 : ℂ) * aPE t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * aPE t 1 k) *
            (modeFreq L₁ L₂ h k 2 : ℂ)⁻¹ :=
        funext fun t ↦ by rw [baroclinicCoeff_def, div_eq_mul_inv]; simp [hk2]
      rw [hne]
      exact ((((hcont 0 k).aestronglyMeasurable measurableSet_Icc).const_mul _).add
        (((hcont 1 k).aestronglyMeasurable measurableSet_Icc).const_mul _)).neg.mul_const _
  have hmeas : AEStronglyMeasurable
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t))
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_scalarGradHkNormSq_of_fourier hL₁ hL₂ hh (s := 2) hbar_meas
      (hgood.mono fun _ hg ↦ ⟨hg.2.1, hg.2.2.1.isBoxPeriodicAE, hg.2.2.2⟩)
  refine Integrable.mono'
    (((hh4_int 0).add (hh4_int 1)).const_mul (boxVolume L₁ L₂ h * h ^ 2)) hmeas ?_
  filter_upwards [hgood] with t hg
  rw [Real.norm_of_nonneg (scalarGradHkNormSq_nonneg _ _ _)]
  have hbd := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2)
    hg.2.1 hg.2.2.1.isBoxPeriodicAE).1
  have hdom : Summable fun k : Mode3 ↦ h ^ 2 *
      (modeWeight L₁ L₂ h 4 k * ‖aPE t 0 k‖ ^ 2 + modeWeight L₁ L₂ h 4 k * ‖aPE t 1 k‖ ^ 2) :=
    ((hg.1 0).add (hg.1 1)).mul_left (h ^ 2)
  have hpt : ∀ k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
      ‖perFourierCoeff L₁ L₂ h (u3PE t) k‖ ^ 2 ≤ h ^ 2 *
      (modeWeight L₁ L₂ h 4 k * ‖aPE t 0 k‖ ^ 2 + modeWeight L₁ L₂ h 4 k * ‖aPE t 1 k‖ ^ 2) :=
    fun k ↦ by
      rw [hg.2.2.2 k]
      have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh (aPE t) k
      have h24 : modeWeight L₁ L₂ h 4 k = modeWeight L₁ L₂ h 2 k * modeWeight L₁ L₂ h 2 k := by
        rw [modeWeight_def, modeWeight_def]; ring
      have hmf : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ≤
          modeWeight L₁ L₂ h 4 k := by
        nlinarith [h24, modeFreqSq_pow_le_modeWeight L₁ L₂ h 2 k,
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le]
      calc modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
              ‖baroclinicCoeff L₁ L₂ h (aPE t) k‖ ^ 2
          ≤ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
              (h ^ 2 * modeFreqSq L₁ L₂ h k * (‖aPE t 0 k‖ ^ 2 + ‖aPE t 1 k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hb
              (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        _ = h ^ 2 * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k) *
              (‖aPE t 0 k‖ ^ 2 + ‖aPE t 1 k‖ ^ 2) := by ring
        _ ≤ h ^ 2 * modeWeight L₁ L₂ h 4 k * (‖aPE t 0 k‖ ^ 2 + ‖aPE t 1 k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmf (sq_nonneg h))
              (add_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
  have hs_lhs : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
      ‖perFourierCoeff L₁ L₂ h (u3PE t) k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _)) hpt hdom
  have hle : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
      ‖perFourierCoeff L₁ L₂ h (u3PE t) k‖ ^ 2) ≤
      h ^ 2 * ((∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖aPE t 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖aPE t 1 k‖ ^ 2)) := by
    calc _ ≤ _ := hs_lhs.tsum_le_tsum hpt hdom
      _ = _ := by rw [tsum_mul_left, (hg.1 0).tsum_add (hg.1 1)]
  have hmul := mul_le_mul_of_nonneg_left hle (boxVolume_pos hL₁ hL₂ hh).le
  rw [← mul_assoc] at hmul
  simpa only [Pi.add_apply] using hbd.trans hmul

/-- Global physical-space strong velocity solution of the 3D viscous periodic primitive equations
coupled with its global spectral trajectory `aPE` and uniform-in-`T` regularity/dissipation bounds
(used downstream in the Li–Titi hydrostatic limit proof). -/
theorem exists_periodicPE_with_spectral {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (aPE : ℝ → Fin 2 → Mode3 → ℂ)
      (M₃ C_glob : ℝ),
      0 ≤ M₃ ∧ 0 ≤ C_glob ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      (∀ t : ℝ, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ uhPE t x i) k = aPE t i k) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k : Mode3,
        perFourierCoeff L₁ L₂ h (u3PE t) k = baroclinicCoeff L₁ L₂ h (aPE t) k) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE t x i) k =
          peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k) ∧
      ∀ (T : ℝ), 0 ≤ T →
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T
          (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i)) aPE ∧
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖aPE t i k‖ ^ 2) ≤ M₃) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖aPE s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖aPE s i k‖ ^ 2) ≤ C_glob ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE s) i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE s) i k‖ ^ 2) ≤ C_glob := by
  obtain ⟨hL₁, hL₂, hh, huh₀_mem, hu3₀_mem, huh₀_per, huh₀_even, hu3₀_per, hu3₀_odd, hu3₀_bar⟩ :=
    hinit
  let a₀ : Fin 2 → Mode3 → ℂ := fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i)
  have huh₀_ceven : ∀ i : Fin 2, IsEvenInZ (fun x ↦ uh₀ x i) := fun i x ↦
    congrArg (fun v ↦ v i) (huh₀_even x)
  have h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k) := fun i k ↦
    perFourierCoeff_neg (fun x ↦ uh₀ x i) k
  have h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k := fun i k ↦
    perFourierCoeff_vertReflect_of_even (huh₀_ceven i) k
  have hbar0 := perFourierCoeff_baroclinic_eq hL₁ hL₂ hh
    ⟨fun i ↦ (huh₀_mem.1 i).mono (by decide : 1 ≤ 3),
     fun i ↦ (huh₀_mem.2 i).mono (by decide : 1 ≤ 3)⟩
    (fun i ↦ (isBoxPeriodic_comp huh₀_per i).isBoxPeriodicAE)
    (hu3₀_mem.mono (by decide : 1 ≤ 2)) hu3₀_per.isBoxPeriodicAE hu3₀_odd hu3₀_bar
  have h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0 :=
    fun k hk ↦ (hbar0.1 k hk).2
  have h0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2 := fun i ↦
    summable_modeWeight_perFourierCoeff hL₁ hL₂ hh ⟨huh₀_mem.1 i, huh₀_mem.2 i⟩
      (isBoxPeriodic_comp huh₀_per i).isBoxPeriodicAE
  obtain ⟨aPE, M₃, C_glob, hM₃_nn, hC_nn, hglob⟩ :=
    exists_spectralPEGlobalSol (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh h0_herm h0_even h0_div h0_h3
  let Good4 : ℝ → Prop := fun t ↦
    0 < t ∧ ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖aPE t i k‖ ^ 2
  let uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t = 0 then uh₀ else
      fun x ↦ WithLp.toLp 2 ![fourierEval L₁ L₂ h (aPE t 0) x, fourierEval L₁ L₂ h (aPE t 1) x]
  let u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if t = 0 then u3₀ else fourierEval L₁ L₂ h (baroclinicCoeff L₁ L₂ h (aPE t))
  let dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun t ↦
    @ite _ (Good4 t) (Classical.propDecidable _)
      (fun x ↦ WithLp.toLp 2
        ![fourierEval L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 0) x,
          fourierEval L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 1) x]) 0
  let psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    @ite _ (Good4 t) (Classical.propDecidable _)
      (fourierEval L₁ L₂ h (pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t))) 0
  have hsol_at : ∀ {t : ℝ}, 0 ≤ t → IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h t a₀ aPE :=
    fun {t} ht ↦ (hglob t ht).1
  have hGood4_ae_Icc : ∀ {T : ℝ}, 0 ≤ T → ∀ᵐ t ∂volume.restrict (Icc 0 T), Good4 t :=
    fun {T} hT ↦ by
      have hpos_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), (0 : ℝ) < t := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (0 : ℝ))
        exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp ht.1) ht.2.1)
      filter_upwards [hpos_ae, (hglob T hT).1.h4_ae] with t ht ht4
      exact ⟨ht, ht4⟩
  have hGood4_ae_Ici : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Good4 t :=
    ae_restrict_Ici_of_forall_Icc fun n ↦ hGood4_ae_Icc (by positivity)
  have huh_props : ∀ t, 0 ≤ t →
      IsBoxPeriodic L₁ L₂ h (uhPE t) ∧ IsEvenInZ (uhPE t) ∧
      MemPeriodicHorizHk L₁ L₂ h 3 (uhPE t) ∧
      ∀ (i : Fin 2) (k : Mode3), perFourierCoeff L₁ L₂ h (fun x ↦ uhPE t x i) k = aPE t i k := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [uhPE, ↓reduceIte, (hsol_at le_rfl).init]
      exact ⟨huh₀_per, huh₀_even, huh₀_mem, fun _ _ ↦ rfl⟩
    · simp only [uhPE, ht0, ↓reduceIte]
      have hs := hsol_at ht
      have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      obtain ⟨hm, hp, hfc⟩ := fourierEvalHoriz_props hL₁ hL₂ hh (by decide : 2 ≤ 3)
        (hs.herm t ht_mem) (hs.h3 t ht_mem)
      exact ⟨hp, fun x ↦ by
        ext i; fin_cases i <;>
          [exact isEvenInZ_fourierEval (hs.even t ht_mem 0) x;
           exact isEvenInZ_fourierEval (hs.even t ht_mem 1) x], hm, hfc⟩
  have hu3_props : ∀ t, 0 ≤ t →
      IsBoxPeriodic L₁ L₂ h (u3PE t) ∧ IsOddInZ (u3PE t) ∧
      MemPeriodicDomainHk L₁ L₂ h 2 (u3PE t) ∧
      (∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3PE t) k = baroclinicCoeff L₁ L₂ h (aPE t) k) ∧
      u3PE t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uhPE t) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [u3PE, uhPE, ↓reduceIte, (hsol_at le_rfl).init]
      refine ⟨hu3₀_per, hu3₀_odd, hu3₀_mem, fun k ↦ ?_, hu3₀_bar⟩
      rw [baroclinicCoeff_def]
      by_cases hk2 : k 2 = 0
      · simp only [hk2, ↓reduceIte]; exact (hbar0.1 k hk2).1
      · simp only [hk2, ↓reduceIte]; exact hbar0.2 k hk2
    · simp only [u3PE, uhPE, ht0, ↓reduceIte]
      have hs := hsol_at ht
      have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      obtain ⟨hm, _, hp, ho, hfc, hbar⟩ := fourierEval_baroclinic_props hL₁ hL₂ hh (s := 2) le_rfl
        (hs.herm t ht_mem) (hs.even t ht_mem) (hs.div t ht_mem) (hs.h3 t ht_mem)
      exact ⟨hp, ho, hm, hfc, hbar⟩
  have hps_per_even : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (psPE t) ∧ IsEvenInZ (psPE t) := by
    intro t ht
    by_cases hg : Good4 t
    · have hps_eq : psPE t = fourierEval L₁ L₂ h (pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t)) := by
        dsimp only [psPE]; simp only [hg, ↓reduceIte]
      rw [hps_eq]
      have hs := hsol_at ht
      obtain ⟨_, _, _, hp_herm, hp_even, _, hp_h2⟩ :=
        peRawAndPressure_props hν₁ hν₂ hν₃ hL₁ hL₂ hh (hs.herm t ⟨ht, le_rfl⟩)
          (hs.even t ⟨ht, le_rfl⟩) hg.2
      exact ⟨(fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hp_herm hp_h2).2.2.1,
        isEvenInZ_fourierEval hp_even⟩
    · have hps_eq : psPE t = 0 := by dsimp only [psPE]; simp only [hg, ↓reduceIte]
      rw [hps_eq]; exact ⟨isBoxPeriodic_zero_fun L₁ L₂ h, isEvenInZ_zero_fun⟩
  have hgood4_props : ∀ t, Good4 t →
      MemPeriodicHorizHk L₁ L₂ h 4 (uhPE t) ∧ MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) ∧
      MemPeriodicHorizHk L₁ L₂ h 2 (dtUhPE t) ∧ IsBoxPeriodic L₁ L₂ h (dtUhPE t) ∧
      MemPeriodicDomainHk L₁ L₂ h 2 (psPE t) ∧
      (∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE t x i) k =
          peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k) ∧
      (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (psPE t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        0) ∧
      (∀ i : Fin 2, peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h)
        (uhPE t) (dtUhPE t) (u3PE t) (psPE t) i =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) := by
    intro t hg
    have ht : 0 ≤ t := hg.1.le
    have ht0 : t ≠ 0 := hg.1.ne'
    have hs := hsol_at ht
    have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    obtain ⟨hrhs_herm, _, hrhs_h2, hp_herm, _, hp_baro, hp_h2⟩ :=
      peRawAndPressure_props hν₁ hν₂ hν₃ hL₁ hL₂ hh (hs.herm t ht_mem) (hs.even t ht_mem) hg.2
    have huh_p := huh_props t ht
    have hu3_p := hu3_props t ht
    have hps_pe := hps_per_even t ht
    have hdt_eq : dtUhPE t = fun x ↦ WithLp.toLp 2
        ![fourierEval L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 0) x,
          fourierEval L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 1) x] := by
      dsimp only [dtUhPE]; simp only [hg, ↓reduceIte]
    have hps_eq : psPE t = fourierEval L₁ L₂ h (pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t)) := by
      dsimp only [psPE]; simp only [hg, ↓reduceIte]
    have huh4 : MemPeriodicHorizHk L₁ L₂ h 4 (uhPE t) := by
      simp only [uhPE, ht0, ↓reduceIte]
      exact (fourierEvalHoriz_props hL₁ hL₂ hh (by decide : 2 ≤ 4) (hs.herm t ht_mem) hg.2).1
    have hu3_3 : MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) := by
      simp only [u3PE, ht0, ↓reduceIte]
      exact (fourierEval_baroclinic_props hL₁ hL₂ hh (s := 3) (by decide)
        (hs.herm t ht_mem) (hs.even t ht_mem) (hs.div t ht_mem) hg.2).1
    obtain ⟨hdt2_raw, hdt_per_raw, hdt_fc_raw⟩ :=
      fourierEvalHoriz_props hL₁ hL₂ hh le_rfl hrhs_herm hrhs_h2
    have hdt2 : MemPeriodicHorizHk L₁ L₂ h 2 (dtUhPE t) := by rwa [hdt_eq]
    have hdt_per : IsBoxPeriodic L₁ L₂ h (dtUhPE t) := by rwa [hdt_eq]
    have hdt_fc : ∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ dtUhPE t x i) k =
          peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k := by
      intro i k; rw [hdt_eq]; exact hdt_fc_raw i k
    obtain ⟨hps2_raw, _, _, hps_fc_raw⟩ :=
      fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hp_herm hp_h2
    have hps2 : MemPeriodicDomainHk L₁ L₂ h 2 (psPE t) := by rwa [hps_eq]
    have hps_fc : ∀ k, perFourierCoeff L₁ L₂ h (psPE t) k =
        pePressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) k := by
      intro k; rw [hps_eq]; exact hps_fc_raw k
    have hps_dz : weakPartialDeriv (periodicBox L₁ L₂ h) 2 (psPE t)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
      have hlp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (psPE t)) 2
          (volume.restrict (periodicBox L₁ L₂ h)) :=
        (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
          ((hps2.1.mono (by decide : 1 ≤ 2)).weakPartialDeriv_mem 2)
      refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hlp MemLp.zero fun k ↦ ?_
      rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (hps2.2.mono (by decide : 1 ≤ 2))
        hps_pe.1.isBoxPeriodicAE 2 k, hps_fc k, perFourierCoeff_zero]
      by_cases hk2 : k 2 = 0
      · simp [modeFreq_def, hk2]
      · rw [hp_baro k hk2, mul_zero]
    have hres : ∀ i : Fin 2, peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h)
        (uhPE t) (dtUhPE t) (u3PE t) (psPE t) i
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := fun i ↦
      peHorizMomentumResidual_ae_zero_of_fourier hL₁ hL₂ hh
        ⟨fun j ↦ (huh_p.2.2.1.1 j).mono (by decide), fun j ↦ (huh_p.2.2.1.2 j).mono (by decide)⟩
        huh_p.1 hu3_p.2.2.1 hu3_p.1 hdt2 hps2 hps_pe.1
        huh_p.2.2.2 hu3_p.2.2.2.1 hdt_fc hps_fc i
    exact ⟨huh4, hu3_3, hdt2, hdt_per, hps2, hdt_fc, hps_dz, hres⟩
  have hM3_phys : ∃ M₃', 0 ≤ M₃' ∧ ∀ t, 0 ≤ t →
      horizHkNormSq (periodicBox L₁ L₂ h) 3 (uhPE t) ≤ M₃' := by
    refine ⟨boxVolume L₁ L₂ h * M₃, mul_nonneg (boxVolume_pos hL₁ hL₂ hh).le hM₃_nn, fun t ht ↦ ?_⟩
    have huh_p := huh_props t ht
    have hbd := (horizHkNormSq_fourier_bounds hL₁ hL₂ hh huh_p.2.2.1
      (fun i ↦ (isBoxPeriodic_comp huh_p.1 i).isBoxPeriodicAE)).1
    have hs := hsol_at ht
    have hsum_eq : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * horizModeNormSq L₁ L₂ h (uhPE t) k) =
        ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖aPE t i k‖ ^ 2 := by
      rw [Fin.sum_univ_two, ← (hs.h3 t ⟨ht, le_rfl⟩ 0).tsum_add (hs.h3 t ⟨ht, le_rfl⟩ 1)]
      refine tsum_congr fun k ↦ ?_
      rw [horizModeNormSq_def, huh_p.2.2.2 0 k, huh_p.2.2.2 1 k]; ring
    rw [hsum_eq] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      ((hglob t ht).2.1 t ⟨ht, le_rfl⟩) (boxVolume_pos hL₁ hL₂ hh).le)
  have huh4_int : ∀ T, 0 ≤ T →
      IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 4 (uhPE t)) (Icc 0 T) volume := by
    intro T hT
    have hsol := (hglob T hT).1
    have hmeas : AEStronglyMeasurable (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 4 (uhPE t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_horizHkNormSq_of_fourier hL₁ hL₂ hh
        (fun i k ↦ (hsol.cont i k).aestronglyMeasurable measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hGood4_ae_Icc hT] with t ht hg
          have hp := huh_props t ht.1
          exact ⟨(hgood4_props t hg).1,
            fun i ↦ (isBoxPeriodic_comp hp.1 i).isBoxPeriodicAE, hp.2.2.2⟩)
    refine Integrable.mono' (((hsol.h4_int 0).add (hsol.h4_int 1)).const_mul (boxVolume L₁ L₂ h))
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hGood4_ae_Icc hT] with t ht hg
    have hp := huh_props t ht.1
    rw [Real.norm_of_nonneg (horizHkNormSq_nonneg _ _ _)]
    have hbd := (horizHkNormSq_fourier_bounds hL₁ hL₂ hh (hgood4_props t hg).1
      (fun i ↦ (isBoxPeriodic_comp hp.1 i).isBoxPeriodicAE)).1
    have hsum_eq : (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * horizModeNormSq L₁ L₂ h (uhPE t) k) =
        (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖aPE t 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖aPE t 1 k‖ ^ 2) := by
      rw [← (hg.2 0).tsum_add (hg.2 1)]
      refine tsum_congr fun k ↦ ?_
      rw [horizModeNormSq_def, hp.2.2.2 0 k, hp.2.2.2 1 k]; ring
    rwa [hsum_eq] at hbd
  let C₀ : ℝ := 4 * (γ ^ 2 * M₃ + 192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ ^ 2)
  have hdt2_int : ∀ T, 0 ≤ T →
      IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUhPE t)) (Icc 0 T) volume := by
    intro T hT
    have hsol := (hglob T hT).1
    have hzm_int := (hglob T hT).2.2.2.2.1
    have hmeas : AEStronglyMeasurable (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUhPE t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_horizHkNormSq_of_fourier hL₁ hL₂ hh
        (fun i k ↦ (hsol.rhs_int i k).aestronglyMeasurable)
        (by
          filter_upwards [hGood4_ae_Icc hT] with t hg
          have hgp := hgood4_props t hg
          exact ⟨hgp.2.2.1, fun i ↦ (isBoxPeriodic_comp hgp.2.2.2.1 i).isBoxPeriodicAE,
            hgp.2.2.2.2.2.1⟩)
    refine Integrable.mono'
      ((hzm_int.add (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne))).const_mul
        (boxVolume L₁ L₂ h)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hGood4_ae_Icc hT] with t ht hg
    have hgp := hgood4_props t hg
    rw [Real.norm_of_nonneg (horizHkNormSq_nonneg _ _ _)]
    have hbd := (horizHkNormSq_fourier_bounds hL₁ hL₂ hh hgp.2.2.1
      (fun i ↦ (isBoxPeriodic_comp hgp.2.2.2.1 i).isBoxPeriodicAE)).1
    have hs := hsol_at ht.1
    obtain ⟨_, _, hrhs_h2, _, _, _, _⟩ :=
      peRawAndPressure_props hν₁ hν₂ hν₃ hL₁ hL₂ hh (hs.herm t ⟨ht.1, le_rfl⟩)
        (hs.even t ⟨ht.1, le_rfl⟩) hg.2
    have hsplit : ∀ i : Fin 2,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k‖ ^ 2) =
          (∑' k : Mode3, (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k‖ ^ 2) +
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i 0‖ ^ 2 :=
      fun i ↦ tsum_modeWeight_two_split (hrhs_h2 i)
    have hsum_eq : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * horizModeNormSq L₁ L₂ h (dtUhPE t) k) =
        (∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i k‖ ^ 2) +
        (∑ i : Fin 2, ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) i 0‖ ^ 2) := by
      have h01 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * horizModeNormSq L₁ L₂ h (dtUhPE t) k) =
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (aPE t) 1 k‖ ^ 2) := by
        rw [← (hrhs_h2 0).tsum_add (hrhs_h2 1)]
        refine tsum_congr fun k ↦ ?_
        rw [horizModeNormSq_def, hgp.2.2.2.2.2.1 0 k, hgp.2.2.2.2.2.1 1 k]; ring
      rw [h01, hsplit 0, hsplit 1, Fin.sum_univ_two, Fin.sum_univ_two]; ring
    rw [hsum_eq] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (peModalRHS_zero_sq_le hL₁ hL₂ hh hM₃_nn
        (hs.h3 t ⟨ht.1, le_rfl⟩) ((hglob t ht.1).2.1 t ⟨ht.1, le_rfl⟩)))
      (boxVolume_pos hL₁ hL₂ hh).le)
  have hwt_glob : HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uhPE dtUhPE :=
    pe_wt_glob_aux hL₁ hL₂ hh (fun t ht ↦ hsol_at ht) hGood4_ae_Icc
      (fun t ht ↦ (huh_props t ht).2.2.1) (fun t ht ↦ (huh_props t ht).2.2.2)
      (fun t hg ↦ ⟨(hgood4_props t hg).2.2.1, (hgood4_props t hg).2.2.2.1,
        (hgood4_props t hg).2.2.2.2.2.1⟩) hdt2_int
  have hu3_grad_int : ∀ T, 0 ≤ T →
      IntegrableOn (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t))
        (Icc 0 T) volume := fun T hT ↦
    pe_u3_grad_int_aux hL₁ hL₂ hh (hglob T hT).1.cont (hglob T hT).1.h4_int (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hGood4_ae_Icc hT] with t ht hg
      have hp := hu3_props t ht.1
      exact ⟨hg.2, (hgood4_props t hg).2.1, hp.1, hp.2.2.2.1⟩)
  have hstrong : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE :=
    (isPeriodicPEVelocityStrongSolution_iff).mpr
      ⟨by simp [uhPE],
       fun t ht ↦ ⟨(huh_props t ht).1, (huh_props t ht).2.1⟩,
       fun t ht ↦ ⟨(hu3_props t ht).1, (hu3_props t ht).2.1⟩,
       hps_per_even,
       fun t ht ↦ (huh_props t ht).2.2.1,
       hM3_phys,
       hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).1,
       huh4_int,
       hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).2.2.1,
       hdt2_int,
       hwt_glob,
       fun t ht ↦ (hu3_props t ht).2.2.1,
       hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).2.1,
       hu3_grad_int,
       fun t ht ↦ (hu3_props t ht).2.2.2.2,
       hGood4_ae_Ici.mono fun t hg ↦
         ⟨(hgood4_props t hg).2.2.2.2.1.1.mono (by decide),
          (hgood4_props t hg).2.2.2.2.1.2.mono (by decide)⟩,
       hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).2.2.2.2.2.2.1,
       hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).2.2.2.2.2.2.2⟩
  exact ⟨uhPE, dtUhPE, u3PE, psPE, aPE, M₃, C_glob, hM₃_nn, hC_nn, hstrong,
    fun t ht ↦ (huh_props t ht).2.2.2,
    fun t ht ↦ (hu3_props t ht).2.2.2.1,
    hGood4_ae_Ici.mono fun t hg ↦ (hgood4_props t hg).2.2.2.2.2.1,
    hglob⟩

end PhysicalPESynthesis

end TauCeti.PDE

end

end
