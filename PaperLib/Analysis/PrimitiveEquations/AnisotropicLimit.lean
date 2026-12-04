module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicCauchy

/-!
# Constructive Spectral Local Strong Solutions of 3D $\varepsilon$-Anisotropic NS

This module upgrades the uniform local $H^2 / L^2 H^3$, parabolic smoothing, and $O(1/(N+1)^2)$
$L^2$ Cauchy bounds of `AnisotropicLocal` and `AnisotropicCauchy` to a constructive spectral local
strong solution on `[0, anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M]`.

## Main sections

1. **Spectral local solution predicate and gluing**: `IsSpectralAnisoLocalSol`, `restrict_le`,
   `congr`, `append`, and `isSpectralAnisoLocalSol_zero`.
2. **Constructive local existence**: `exists_spectralAnisoLocalSol` yields a spectral local strong
   solution with uniform $H^2$ bound `≤ 2 * M + 1` and instantaneous $H^3$ parabolic smoothing
   `t * E_3^ε(a t) ≤ anisoSmoothConst`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

/-! ### 1. Spectral local solution predicate and gluing -/

section SpectralAnisoLocalDef

/-- Spectral local strong solution of the 3D $\varepsilon$-anisotropic periodic Navier–Stokes
system on `[0, T]` with initial Fourier coefficients `a₀`. -/
structure IsSpectralAnisoLocalSol (ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ)
    (a₀ : Fin 3 → Mode3 → ℂ) (a : ℝ → Fin 3 → Mode3 → ℂ) : Prop where
  init : a 0 = a₀
  herm : ∀ t ∈ Icc 0 T, ∀ i k, a t i (-k) = starRingEnd ℂ (a t i k)
  even0 : ∀ t ∈ Icc 0 T, ∀ k, a t 0 (modeVertReflect k) = a t 0 k
  even1 : ∀ t ∈ Icc 0 T, ∀ k, a t 1 (modeVertReflect k) = a t 1 k
  odd2 : ∀ t ∈ Icc 0 T, ∀ k, a t 2 (modeVertReflect k) = -a t 2 k
  div : ∀ t ∈ Icc 0 T, ∀ k : Mode3,
    (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * a t 2 k = 0
  cont : ∀ i k, ContinuousOn (fun t ↦ a t i k) (Icc 0 T)
  h2 : ∀ t ∈ Icc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2
  h2_bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 T,
    (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B
  h3_pos : ∀ t ∈ Ioc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2
  h3_int : ∀ i,
    IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) (Icc 0 T) volume
  rhs_int : ∀ i k,
    IntegrableOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) (Icc 0 T) volume
  eq_int : ∀ t ∈ Icc 0 T, ∀ i k,
    a t i k = a₀ i k + ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k

theorem IsSpectralAnisoLocalSol.restrict_le {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₁ T₂ : ℝ}
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (hsol : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₂ a₀ a) (hT : T₁ ≤ T₂) :
    IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₁ a₀ a := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  have hsub_oc : Ioc 0 T₁ ⊆ Ioc 0 T₂ := Ioc_subset_Ioc_right hT
  refine ⟨hsol.init, fun t ht ↦ hsol.herm t (hsub ht), fun t ht ↦ hsol.even0 t (hsub ht),
    fun t ht ↦ hsol.even1 t (hsub ht), fun t ht ↦ hsol.odd2 t (hsub ht),
    fun t ht ↦ hsol.div t (hsub ht), fun i k ↦ (hsol.cont i k).mono hsub,
    fun t ht ↦ hsol.h2 t (hsub ht), ?_, fun t ht ↦ hsol.h3_pos t (hsub_oc ht),
    fun i ↦ (hsol.h3_int i).mono_set hsub, fun i k ↦ (hsol.rhs_int i k).mono_set hsub,
    fun t ht ↦ hsol.eq_int t (hsub ht)⟩
  obtain ⟨B, hB⟩ := hsol.h2_bdd
  exact ⟨B, fun t ht ↦ hB t (hsub ht)⟩

theorem IsSpectralAnisoLocalSol.congr {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ} (hT : 0 ≤ T)
    {a₀ : Fin 3 → Mode3 → ℂ} {a b : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a)
    (heq : ∀ t ∈ Icc 0 T, b t = a t) :
    IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ b := by
  refine ⟨by rw [heq 0 ⟨le_rfl, hT⟩, ha.init],
    fun t ht ↦ by rw [heq t ht]; exact ha.herm t ht,
    fun t ht ↦ by rw [heq t ht]; exact ha.even0 t ht,
    fun t ht ↦ by rw [heq t ht]; exact ha.even1 t ht,
    fun t ht ↦ by rw [heq t ht]; exact ha.odd2 t ht,
    fun t ht ↦ by rw [heq t ht]; exact ha.div t ht,
    fun i k ↦ (ha.cont i k).congr fun t ht ↦ by rw [heq t ht],
    fun t ht ↦ by rw [heq t ht]; exact ha.h2 t ht, ?_,
    fun t ht ↦ by rw [heq t ⟨ht.1.le, ht.2⟩]; exact ha.h3_pos t ht,
    fun i ↦ (ha.h3_int i).congr_fun (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc,
    fun i k ↦ (ha.rhs_int i k).congr_fun (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc,
    fun t ht i k ↦ ?_⟩
  · obtain ⟨B, hB⟩ := ha.h2_bdd
    exact ⟨B, fun t ht ↦ by rw [heq t ht]; exact hB t ht⟩
  · rw [heq t ht, ha.eq_int t ht i k]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]

private lemma aniso_integrableOn_comp_sub_Icc {E : Type*} [NormedAddCommGroup E]
    {T₁ T₂ : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc 0 T₂) volume) :
    IntegrableOn (fun s ↦ f (s - T₁)) (Icc T₁ (T₁ + T₂)) volume := by
  have hcomp := (measurePreserving_add_right volume (-T₁)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (-T₁)).measurableEmbedding |>.mpr hf
  have hpre : (fun x : ℝ ↦ x + -T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at hcomp
  exact hcomp.congr_fun (fun s _ ↦ by simp [sub_eq_add_neg]) measurableSet_Icc

/-- Glue two consecutive spectral local solutions on `[0, T₁]` and `[0, T₂]` into a spectral local
solution on `[0, T₁ + T₂]`. -/
theorem IsSpectralAnisoLocalSol.append {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {a₀ : Fin 3 → Mode3 → ℂ} {a b : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₁ a₀ a)
    (hb : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T₂ (a T₁) b) :
    IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (T₁ + T₂) a₀
      (fun t ↦ if t ≤ T₁ then a t else b (t - T₁)) := by
  let c : ℝ → Fin 3 → Mode3 → ℂ := fun t ↦ if t ≤ T₁ then a t else b (t - T₁)
  change IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (T₁ + T₂) a₀ c
  have hc_le : ∀ t, t ≤ T₁ → c t = a t := fun t ht ↦ by simp only [c, ht, ↓reduceIte]
  have hc_ge : ∀ t, T₁ ≤ t → c t = b (t - T₁) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp only [c, le_refl, ↓reduceIte, sub_self, hb.init]
    · simp only [c, not_le.mpr hlt, ↓reduceIte]
  have hpiece : ∀ (P : (Fin 3 → Mode3 → ℂ) → Prop),
      (∀ t ∈ Icc 0 T₁, P (a t)) → (∀ t ∈ Icc 0 T₂, P (b t)) →
      ∀ t ∈ Icc 0 (T₁ + T₂), P (c t) := fun P hPa hPb t ht ↦ by
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact hPa t ⟨ht.1, hle⟩
    · rw [hc_ge t (not_le.mp hle).le]
      exact hPb (t - T₁) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) :=
    (Icc_union_Icc_eq_Icc hT₁ (by linarith)).symm
  refine ⟨by rw [hc_le 0 hT₁, ha.init],
    hpiece (fun u ↦ ∀ i k, u i (-k) = starRingEnd ℂ (u i k)) ha.herm hb.herm,
    hpiece (fun u ↦ ∀ k, u 0 (modeVertReflect k) = u 0 k) ha.even0 hb.even0,
    hpiece (fun u ↦ ∀ k, u 1 (modeVertReflect k) = u 1 k) ha.even1 hb.even1,
    hpiece (fun u ↦ ∀ k, u 2 (modeVertReflect k) = -u 2 k) ha.odd2 hb.odd2,
    hpiece (fun u ↦ ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u 2 k = 0) ha.div hb.div,
    ?_, hpiece (fun u ↦ ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2) ha.h2 hb.h2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((ha.cont i k).congr fun t ht ↦ by rw [hc_le t ht.2]) ?_ isClosed_Icc isClosed_Icc
    exact ((hb.cont i k).comp (continuous_sub_right T₁).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ by
        simp only [Function.comp_apply]; rw [hc_ge t ht.1]
  · obtain ⟨B₁, hB₁⟩ := ha.h2_bdd
    obtain ⟨B₂, hB₂⟩ := hb.h2_bdd
    exact ⟨max B₁ B₂, hpiece
      (fun u ↦ (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2) ≤ max B₁ B₂)
      (fun t ht ↦ (hB₁ t ht).trans (le_max_left _ _))
      (fun t ht ↦ (hB₂ t ht).trans (le_max_right _ _))⟩
  · intro t ht i
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact ha.h3_pos t ⟨ht.1, hle⟩ i
    · have hlt : T₁ < t := not_le.mp hle
      rw [hc_ge t hlt.le]; exact hb.h3_pos (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i
  · intro i
    rw [hunion]
    exact IntegrableOn.union
      ((ha.h3_int i).congr_fun (fun t ht ↦ by rw [hc_le t ht.2]) measurableSet_Icc)
      ((aniso_integrableOn_comp_sub_Icc (hb.h3_int i)).congr_fun
        (fun t ht ↦ by rw [hc_ge t ht.1]) measurableSet_Icc)
  · intro i k
    rw [hunion]
    exact IntegrableOn.union
      ((ha.rhs_int i k).congr_fun (fun t ht ↦ by rw [hc_le t ht.2]) measurableSet_Icc)
      ((aniso_integrableOn_comp_sub_Icc (hb.rhs_int i k)).congr_fun
        (fun t ht ↦ by rw [hc_ge t ht.1]) measurableSet_Icc)
  · intro t ht i k
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]
      have hcongr : (∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k) =
          ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_le s (hs.2.le.trans hle)]
      rw [hcongr]; exact ha.eq_int t ⟨ht.1, hle⟩ i k
    · have hlt : T₁ < t := not_le.mp hle
      rw [hc_ge t hlt.le, hb.eq_int (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i k,
        ha.eq_int T₁ ⟨hT₁, le_rfl⟩ i k]
      have hi2 : (∫ s in Ioo T₁ t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k) =
          ∫ s in Ioo 0 (t - T₁), anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (b s) i k := by
        have hcon : (∫ s in Ioo T₁ t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k) =
            ∫ s in Ioo T₁ t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (b (s - T₁)) i k :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_ge s hs.1.le]
        rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hlt.le,
          ← intervalIntegral.integral_of_le (show 0 ≤ t - T₁ by linarith),
          intervalIntegral.integral_comp_sub_right
            (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (b s) i k) T₁]
        simp
      rcases hT₁.eq_or_lt with rfl | hT₁_pos
      · simp only [Ioo_self, setIntegral_empty, add_zero, sub_zero] at hi2 ⊢
        rw [hi2]
      · have hsplit : Ioo 0 t = Ioo 0 T₁ ∪ Ico T₁ t :=
          (Ioo_union_Ico_eq_Ioo hT₁_pos hlt.le).symm
        have hdisj : Disjoint (Ioo 0 T₁) (Ico T₁ t) :=
          Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs2.1 hs1.2
        have hint1 : IntegrableOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k)
            (Ioo 0 T₁) volume :=
          ((ha.rhs_int i k).mono_set Ioo_subset_Icc_self).congr_fun
            (fun s hs ↦ by rw [hc_le s hs.2.le]) measurableSet_Ioo
        have hint2 : IntegrableOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k)
            (Ico T₁ t) volume :=
          ((aniso_integrableOn_comp_sub_Icc (hb.rhs_int i k)).mono_set
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).congr_fun
            (fun s hs ↦ by rw [hc_ge s hs.1]) measurableSet_Ico
        have hcon1 : (∫ s in Ioo 0 T₁, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (c s) i k) =
            ∫ s in Ioo 0 T₁, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_le s hs.2.le]
        rw [hsplit, setIntegral_union hdisj measurableSet_Ico hint1 hint2,
          integral_Ico_eq_integral_Ioo, hcon1, hi2, add_assoc]

/-- Trivial spectral local solution on the degenerate interval `[0, 0]`. -/
theorem isSpectralAnisoLocalSol_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (h0_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) :
    IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε 0 a₀ (fun _ ↦ a₀) := by
  refine ⟨rfl, fun _ _ ↦ h0_herm, fun _ _ ↦ h0_even0, fun _ _ ↦ h0_even1, fun _ _ ↦ h0_odd2,
    fun _ _ ↦ h0_div, fun _ _ ↦ continuousOn_const, fun _ _ ↦ h0_h2,
    ⟨∑ i : Fin 3, epsCompWeight ε i * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2,
      fun _ _ ↦ le_rfl⟩,
    fun t ht ↦ absurd (lt_of_lt_of_le ht.1 ht.2) (lt_irrefl 0),
    fun _ ↦ integrableOn_const (hs := by simp),
    fun _ _ ↦ integrableOn_const (hs := by simp),
    fun t ht _ _ ↦ ?_⟩
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst ht0; simp

end SpectralAnisoLocalDef

/-! ### 2. Constructive spectral local existence with parabolic smoothing -/

section AnisoLocalExistence

private lemma aniso_norm_sub_sq_le_two_add (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have := norm_sub_le z w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z - w)]

private lemma summable_modeWeight_sub_sq {L₁ L₂ h : ℝ} {s : ℕ} {f g : Mode3 → ℂ}
    (hf : Summable fun m ↦ modeWeight L₁ L₂ h s m * ‖f m‖ ^ 2)
    (hg : Summable fun m ↦ modeWeight L₁ L₂ h s m * ‖g m‖ ^ 2) :
    Summable fun m ↦ modeWeight L₁ L₂ h s m * ‖f m - g m‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (modeWeight_pos s m).le (sq_nonneg _)) (fun m ↦ ?_)
    ((hf.mul_left 2).add (hg.mul_left 2))
  have hsub := aniso_norm_sub_sq_le_two_add (f m) (g m)
  nlinarith [mul_le_mul_of_nonneg_left hsub
    (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s m).le]

private lemma norm_fourierConv_sq_le {f g : Mode3 → ℂ}
    (hf : Summable fun m ↦ ‖f m‖ ^ 2) (hg : Summable fun m ↦ ‖g m‖ ^ 2) (k : Mode3) :
    ‖fourierConv f g k‖ ^ 2 ≤ (∑' m : Mode3, ‖f m‖ ^ 2) * ∑' m : Mode3, ‖g m‖ ^ 2 := by
  have hg_sh : Summable fun m : Mode3 ↦ ‖g (k - m)‖ ^ 2 :=
    hg.comp_injective (Equiv.subLeft k).injective
  have hg_eq : (∑' m : Mode3, ‖g (k - m)‖ ^ 2) = ∑' m : Mode3, ‖g m‖ ^ 2 :=
    (Equiv.subLeft k).tsum_eq fun m ↦ ‖g m‖ ^ 2
  obtain ⟨hprod, hcs⟩ := sq_tsum_mul_le_tsum_sq_mul_tsum_sq hf hg_sh
  have hnorm_le : ‖fourierConv f g k‖ ≤ ∑' m : Mode3, ‖f m‖ * ‖g (k - m)‖ := by
    rw [fourierConv_def]
    have hs : Summable fun m : Mode3 ↦ ‖f m * g (k - m)‖ := by
      simpa only [norm_mul] using hprod
    exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun m ↦ norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hcs.trans_eq (by rw [hg_eq]))

private lemma norm_convect3DCoeff_sq_le {L₁ L₂ h : ℝ} {v : Fin 3 → Mode3 → ℂ} {g : Mode3 → ℂ}
    (hv : ∀ r : Fin 3, Summable fun m ↦ ‖v r m‖ ^ 2)
    (hg : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2) (k : Mode3) :
    ‖convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) g k‖ ^ 2 ≤
      3 * (∑ r : Fin 3, ∑' m : Mode3, ‖v r m‖ ^ 2) *
        (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2) := by
  have hd : ∀ j : Fin 3, Summable (fun m ↦ ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2) ∧
      (∑' m, ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2) ≤
        ∑' m, modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2 := fun j ↦ by
    have hpt : ∀ m, ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2 ≤
        modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2 := by
      intro m
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeFreqSq_def]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hg
    exact ⟨hs, hs.tsum_le_tsum hpt hg⟩
  have h3 : ∀ z₀ z₁ z₂ : ℂ, ‖z₀ + z₁ + z₂‖ ^ 2 ≤ 3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
    intro z₀ z₁ z₂
    have h1 : ‖z₀ + z₁ + z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖), sq_nonneg (‖z₀‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hb : ∀ j : Fin 3,
      ‖fourierConv (v j) (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2 ≤
        (∑' m : Mode3, ‖v j m‖ ^ 2) * ∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2 := fun j ↦
    (norm_fourierConv_sq_le (hv j) (hd j).1 k).trans
      (mul_le_mul_of_nonneg_left (hd j).2 (tsum_nonneg fun _ ↦ sq_nonneg _))
  rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one, Fin.sum_univ_three]
  have hsum := h3 (fourierConv (v 0) (fourierDerivCoeff L₁ L₂ h 0 g) k)
    (fourierConv (v 1) (fourierDerivCoeff L₁ L₂ h 1 g) k)
    (fourierConv (v 2) (fourierDerivCoeff L₁ L₂ h 2 g) k)
  linarith [hb 0, hb 1, hb 2]

private lemma anisoConvect_sub_norm_lt {L₁ L₂ h B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (j : Fin 3) (k : Mode3) {u a : Fin 3 → Mode3 → ℂ}
    (hu2 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖u r m‖ ^ 2)
    (ha2 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖a r m‖ ^ 2)
    (huB : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖u r m‖ ^ 2) ≤ B)
    (haB : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a r m‖ ^ 2) ≤ B)
    (hd1 : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖u r m - a r m‖ ^ 2) <
      (η / 8) ^ 2 / (3 * B + 1)) :
    ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (u j) k -
      convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖ < η / 4 := by
  let d : Fin 3 → Mode3 → ℂ := fun r m ↦ u r m - a r m
  have hd_summ1 : ∀ r : Fin 3,
      Summable fun m : Mode3 ↦ modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := fun r ↦
    summable_modeWeight_sub_sq
      (summable_modeWeight_mono (by decide : 1 ≤ 2) (hu2 r))
      (summable_modeWeight_mono (by decide : 1 ≤ 2) (ha2 r))
  have hu_l2 : ∀ r, Summable fun m ↦ ‖u r m‖ ^ 2 := fun r ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (hu2 r)
  have ha_l2 : ∀ r, Summable fun m ↦ ‖a r m‖ ^ 2 := fun r ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (ha2 r)
  have hd_l2 : ∀ r, Summable fun m ↦ ‖d r m‖ ^ 2 := fun r ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 1) (hd_summ1 r)
  have hd_f1 : ∀ r, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖d r m‖ ^ 2 := fun r ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right
        (by rw [modeWeight_def, pow_one]; linarith) (sq_nonneg _)) (hd_summ1 r)
  have ha_f1 : ∀ r, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖a r m‖ ^ 2 := fun r ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 1 m by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 2) m)) (sq_nonneg _)) (ha2 r)
  have hu_eq : anisoHoriz u = anisoHoriz a + anisoHoriz d := by
    ext r m; fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, d]
  have hu2_eq : u 2 = a 2 + d 2 := funext fun m ↦ by simp [d]
  have huj_eq : u j = a j + d j := funext fun m ↦ by simp [d]
  have hsplit : convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (u j) k -
      convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (d j) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz d) (d 2) (a j) k := by
    have h1 := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh := anisoHoriz u) (u3 := u 2) (g₁ := a j) (g₂ := d j)
      (fun r ↦ by fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, hu_l2])
      (hu_l2 2) (ha_f1 j) (hd_f1 j) k
    have h2 := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh₁ := anisoHoriz a) (uh₂ := anisoHoriz d) (u3₁ := a 2) (u3₂ := d 2) (g := a j)
      (fun r ↦ by fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, ha_l2])
      (fun r ↦ by fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, hd_l2])
      (ha_l2 2) (hd_l2 2) (ha_f1 j) k
    rw [huj_eq, h1]
    have h2' : convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (a j) k =
        convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k +
          convect3DCoeff L₁ L₂ h (anisoHoriz d) (d 2) (a j) k := by
      rw [hu_eq, hu2_eq]; exact h2
    rw [h2']; ring
  rw [hsplit]
  have hu_l2_le : (∑ r : Fin 3, ∑' m : Mode3, ‖u r m‖ ^ 2) ≤ B := by
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans huB
    refine (hu_l2 r).tsum_le_tsum (fun m ↦ ?_) (hu2 r)
    have hge : 1 ≤ modeWeight L₁ L₂ h 2 m := by
      rw [modeWeight_def]
      exact one_le_pow₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m])
    nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖u r m‖)]
  have ha_f1_le : (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖a j m‖ ^ 2) ≤ B := by
    have h1 : (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖a j m‖ ^ 2) ≤
        ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a j m‖ ^ 2 :=
      (ha_f1 j).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 1 m by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 2) m)) (sq_nonneg _)) (ha2 j)
    exact h1.trans ((Finset.single_le_sum
      (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a r m‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 2 m).le (sq_nonneg _))
      (Finset.mem_univ j)).trans haB)
  have hd_f1_le : (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) ≤
      ∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 :=
    ((hd_f1 j).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
      (by rw [modeWeight_def, pow_one]; linarith) (sq_nonneg _)) (hd_summ1 j)).trans
      (Finset.single_le_sum
        (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
        (Finset.mem_univ j))
  have hd_l2_le : (∑ r : Fin 3, ∑' m : Mode3, ‖d r m‖ ^ 2) ≤
      ∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 :=
    Finset.sum_le_sum fun r _ ↦ (hd_l2 r).tsum_le_tsum (fun m ↦ by
      have hge : 1 ≤ modeWeight L₁ L₂ h 1 m := by
        rw [modeWeight_def, pow_one]
        linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]
      nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖d r m‖)]) (hd_summ1 r)
  have hC_pos : (0 : ℝ) < 3 * B + 1 := by positivity
  have hcan : (3 * B + 1) * ((η / 8) ^ 2 / (3 * B + 1)) = (η / 8) ^ 2 :=
    mul_div_cancel₀ _ hC_pos.ne'
  set t1 := convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (d j) k
  set t2 := convect3DCoeff L₁ L₂ h (anisoHoriz d) (d 2) (a j) k
  have ht1_sq : ‖t1‖ ^ 2 < (η / 8) ^ 2 := by
    have h1 := norm_convect3DCoeff_sq_le hu_l2 (hd_f1 j) k
    have h2 : 3 * (∑ r : Fin 3, ∑' m, ‖u r m‖ ^ 2) *
        (∑' m, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) ≤
        (3 * B + 1) * ∑ r : Fin 3, ∑' m, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 :=
      mul_le_mul (by linarith) hd_f1_le
        (tsum_nonneg fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _)) hC_pos.le
    exact ((h1.trans h2).trans_lt (mul_lt_mul_of_pos_left hd1 hC_pos)).trans_eq hcan
  have ht2_sq : ‖t2‖ ^ 2 < (η / 8) ^ 2 := by
    have h1 := norm_convect3DCoeff_sq_le hd_l2 (ha_f1 j) k
    have h2 : 3 * (∑ r : Fin 3, ∑' m, ‖d r m‖ ^ 2) *
        (∑' m, modeFreqSq L₁ L₂ h m * ‖a j m‖ ^ 2) ≤
        (3 * B + 1) * ∑ r : Fin 3, ∑' m, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hd_l2_le zero_le_three) ha_f1_le
        (tsum_nonneg fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (mul_nonneg zero_le_three (Finset.sum_nonneg fun _ _ ↦
          tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _)))
      have hnn : 0 ≤ ∑ r : Fin 3, ∑' m, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦
          tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _)
      nlinarith
    exact ((h1.trans h2).trans_lt (mul_lt_mul_of_pos_left hd1 hC_pos)).trans_eq hcan
  have ht1 : ‖t1‖ < η / 8 := by nlinarith [norm_nonneg t1]
  have ht2 : ‖t2‖ < η / 8 := by nlinarith [norm_nonneg t2]
  exact (norm_add_le t1 t2).trans_lt (by linarith)

private lemma anisoModalRHS_sub_norm_lt {ν₁ ν₂ ν₃ γ L₁ L₂ h ε B η : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hB : 0 < B) (hη : 0 < η) (i : Fin 3) (k : Mode3) {u a : Fin 3 → Mode3 → ℂ}
    (hu2 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖u r m‖ ^ 2)
    (ha2 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖a r m‖ ^ 2)
    (huB : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖u r m‖ ^ 2) ≤ B)
    (haB : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a r m‖ ^ 2) ≤ B)
    (hd1 : (∑ r : Fin 3, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖u r m - a r m‖ ^ 2) <
      min ((ε * η / (8 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1))) ^ 2)
        ((ε * η / 8) ^ 2 / (3 * B + 1))) :
    ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε u i k -
      anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ < η := by
  let L_lin : ℝ := anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1
  have hL_pos : 0 < L_lin := by
    have := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k; positivity
  let d : Fin 3 → Mode3 → ℂ := fun j m ↦ u j m - a j m
  have hd_summ1 : ∀ j : Fin 3,
      Summable fun m : Mode3 ↦ modeWeight L₁ L₂ h 1 m * ‖d j m‖ ^ 2 := fun j ↦
    summable_modeWeight_sub_sq
      (summable_modeWeight_mono (by decide : 1 ≤ 2) (hu2 j))
      (summable_modeWeight_mono (by decide : 1 ≤ 2) (ha2 j))
  have hd_pt : ∀ j : Fin 3, ‖d j k‖ < ε * η / (8 * L_lin) := fun j ↦ by
    have h1 : ‖d j k‖ ^ 2 ≤ modeWeight L₁ L₂ h 1 k * ‖d j k‖ ^ 2 := by
      have hge : 1 ≤ modeWeight L₁ L₂ h 1 k := by
        rw [modeWeight_def, pow_one]
        linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖d j k‖)]
    have h2 := h1.trans ((hd_summ1 j).le_tsum k fun m _ ↦
      mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
    have h3 := h2.trans (Finset.single_le_sum
      (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
      (Finset.mem_univ j))
    have hlt : ‖d j k‖ ^ 2 < (ε * η / (8 * L_lin)) ^ 2 :=
      (h3.trans_lt hd1).trans_le (min_le_left _ _)
    nlinarith [norm_nonneg (d j k), show 0 < ε * η / (8 * L_lin) by positivity]
  let diffRaw : Fin 3 → ℂ := fun j ↦
    anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h u j k - anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k
  have hcomp_lt : ∀ j : Fin 3, ‖diffRaw j‖ < ε * η / 2 := fun j ↦ by
    have hrew : diffRaw j =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k -
          (coriolis3DCoeff γ u j k - coriolis3DCoeff γ a j k) -
          (convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (u j) k -
            convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k) := by
      simp only [diffRaw, anisoRawTerm_apply, d]; ring
    rw [hrew]
    have hlin1 : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k‖ ≤
        anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖d j k‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)]
    have hlin2 : ‖coriolis3DCoeff γ u j k - coriolis3DCoeff γ a j k‖ ≤
        |γ| * (‖d 0 k‖ + ‖d 1 k‖) := by
      fin_cases j
      · simp only [Fin.zero_eta, coriolis3DCoeff_zero]
        rw [show -(γ : ℂ) * u 1 k - -(γ : ℂ) * a 1 k = -(γ : ℂ) * d 1 k by simp [d]; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg γ, norm_nonneg (d 0 k)]
      · simp only [Fin.mk_one, coriolis3DCoeff_one]
        rw [show (γ : ℂ) * u 0 k - (γ : ℂ) * a 0 k = (γ : ℂ) * d 0 k by simp [d]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg γ, norm_nonneg (d 1 k)]
      · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, sub_self, norm_zero]
        exact mul_nonneg (abs_nonneg γ) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hnl := anisoConvect_sub_norm_lt hB (mul_pos hε0 hη) j k hu2 ha2 huB haB
      (hd1.trans_le (min_le_right _ _))
    have hsum_lin : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖d j k‖ +
        |γ| * (‖d 0 k‖ + ‖d 1 k‖) < ε * η / 4 := by
      have hv_nn := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k
      have h1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖d j k‖ ≤
          anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (ε * η / (8 * L_lin)) :=
        mul_le_mul_of_nonneg_left (hd_pt j).le hv_nn
      have h2 : |γ| * (‖d 0 k‖ + ‖d 1 k‖) ≤ |γ| * (2 * (ε * η / (8 * L_lin))) :=
        mul_le_mul_of_nonneg_left (by linarith [hd_pt 0, hd_pt 1]) (abs_nonneg γ)
      have h3 : (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + 2 * |γ|) * (ε * η / (8 * L_lin)) <
          2 * L_lin * (ε * η / (8 * L_lin)) :=
        mul_lt_mul_of_pos_right (by dsimp only [L_lin]; linarith [abs_nonneg γ]) (by positivity)
      have h4 : 2 * L_lin * (ε * η / (8 * L_lin)) = ε * η / 4 := by
        field_simp [hL_pos.ne']; ring
      linarith
    calc ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k -
            (coriolis3DCoeff γ u j k - coriolis3DCoeff γ a j k) -
            (convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (u j) k -
              convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k)‖
        ≤ ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k‖ +
            ‖coriolis3DCoeff γ u j k - coriolis3DCoeff γ a j k‖ +
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) (u j) k -
              convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ < ε * η / 2 := by linarith
  have hsub_eq : anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε u i k -
      anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k =
      leray3DEps L₁ L₂ h ε k diffRaw i := by
    change leray3DEps L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h u j k) i -
      leray3DEps L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k) i = _
    rw [← leray3DEps_sub]; rfl
  rw [hsub_eq]
  have hnorm_sq : ε ^ 2 * ‖leray3DEps L₁ L₂ h ε k diffRaw i‖ ^ 2 < ε ^ 2 * η ^ 2 := by
    have h1 : ε ^ 2 * ‖leray3DEps L₁ L₂ h ε k diffRaw i‖ ^ 2 ≤
        ∑ j : Fin 3, epsCompWeight ε j * ‖leray3DEps L₁ L₂ h ε k diffRaw j‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i) (sq_nonneg _)).trans
        (Finset.single_le_sum
          (f := fun j ↦ epsCompWeight ε j * ‖leray3DEps L₁ L₂ h ε k diffRaw j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i))
    have h2 := h1.trans (leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k diffRaw)
    have h3 : (∑ j : Fin 3, epsCompWeight ε j * ‖diffRaw j‖ ^ 2) ≤
        ∑ j : Fin 3, ‖diffRaw j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (by
        fin_cases j
        · simp [epsCompWeight_zero]
        · simp [epsCompWeight_one]
        · simp only [Fin.reduceFinMk, epsCompWeight_two]; nlinarith)
    have h4 : (∑ j : Fin 3, ‖diffRaw j‖ ^ 2) < 3 * (ε * η / 2) ^ 2 := by
      rw [Fin.sum_univ_three]
      have hsq : ∀ j : Fin 3, ‖diffRaw j‖ ^ 2 < (ε * η / 2) ^ 2 := fun j ↦
        pow_lt_pow_left₀ (hcomp_lt j) (norm_nonneg _) two_ne_zero
      linarith [hsq 0, hsq 1, hsq 2]
    have h5 : 3 * (ε * η / 2) ^ 2 < ε ^ 2 * η ^ 2 := by
      have : 0 < ε ^ 2 * η ^ 2 := by positivity
      nlinarith
    exact (h2.trans h3).trans_lt (h4.trans h5)
  have hlt_sq : ‖leray3DEps L₁ L₂ h ε k diffRaw i‖ ^ 2 < η ^ 2 :=
    lt_of_mul_lt_mul_left hnorm_sq (sq_nonneg ε)
  nlinarith [norm_nonneg (leray3DEps L₁ L₂ h ε k diffRaw i)]

private lemma anisoLimit_diff_h1_unif {L₁ L₂ h δ B C η : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B) (hC : 0 ≤ C) (hη : 0 < η)
    {u : ℕ → ℝ → Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (hmode_dist : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖a t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1))
    (hu_h2 : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2)
    (hu_le : ∀ N, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) ≤ B)
    (ha_h2 : ∀ t ∈ Icc 0 δ, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_le : ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) < η := by
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (24 * B / (η * poincareFreqSq L₁ L₂ h)))
  have htail_lt :
      3 * ((1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ * (4 * B)) < η / 2 := by
    have hK1 : Real.sqrt (24 * B / (η * poincareFreqSq L₁ L₂ h)) < (K : ℝ) + 1 := by linarith
    have hsq : 24 * B / (η * poincareFreqSq L₁ L₂ h) < ((K : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hK1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := (div_lt_iff₀ (by positivity : 0 < η * poincareFreqSq L₁ L₂ h)).mp hsq
    have hden : 24 * B < η * (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2) := by nlinarith
    have hden_pos : (0 : ℝ) < 1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2 := by positivity
    have hdiv : 24 * B / (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2) < η :=
      (div_lt_iff₀ hden_pos).mpr (by linarith)
    have hrew : 3 * ((1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ * (4 * B)) =
        (24 * B / (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)) / 2 := by
      rw [inv_eq_one_div]; ring
    linarith
  let Wk : ℝ := ∑ k ∈ modeBox K, modeWeight L₁ L₂ h 1 k
  have hWk_nn : 0 ≤ Wk := Finset.sum_nonneg fun k _ ↦ (modeWeight_pos 1 k).le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt (6 * Wk * C / η))
  refine ⟨N₀, fun N hN t ht ↦ ?_⟩
  have hdiff_h2 : ∀ i : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2) ≤ 4 * B := fun i ↦ by
    have hsN := hu_h2 N t ht i
    have hsA := ha_h2 t ht i
    have hpt : ∀ k, modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2 ≤
        2 * (modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
          2 * (modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) := fun k ↦ by
      have hsub := aniso_norm_sub_sq_le_two_add (u N t i k) (a t i k)
      nlinarith [mul_le_mul_of_nonneg_left hsub
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le]
    have hs := summable_modeWeight_sub_sq hsN hsA
    refine ⟨hs, ?_⟩
    have hN_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) ≤ B :=
      (Finset.single_le_sum
        (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
        (Finset.mem_univ i)).trans (hu_le N t ht)
    have hA_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B :=
      (Finset.single_le_sum
        (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
        (Finset.mem_univ i)).trans (ha_le t ht)
    calc _ ≤ ∑' k : Mode3, (2 * (modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
            2 * (modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)) :=
          hs.tsum_le_tsum hpt ((hsN.mul_left 2).add (hsA.mul_left 2))
      _ = 2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
            2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) := by
          rw [(hsN.mul_left 2).tsum_add (hsA.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * B := by linarith
  have hi_le : ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) ≤
        Wk * (C / ((N : ℝ) + 1) ^ 2) +
          (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ * (4 * B) := fun i ↦ by
    have hsp := tsum_modeWeight_le_finite_add_tail hL₁ hL₂ hh 1 K (hdiff_h2 i).1
    have hfin_le : (∑ k ∈ modeBox K, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) ≤
        Wk * (C / ((N : ℝ) + 1) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 1 k).le
      rw [norm_sub_rev]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmode_dist N t ht i k) 2
      rwa [div_pow, Real.sq_sqrt hC] at hsq
    have ht_le := mul_le_mul_of_nonneg_left (hdiff_h2 i).2
      (inv_nonneg.mpr (by positivity :
        (0 : ℝ) ≤ 1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2))
    linarith
  have hfin_lt : 3 * (Wk * (C / ((N : ℝ) + 1) ^ 2)) < η / 2 := by
    have hN1 : Real.sqrt (6 * Wk * C / η) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have hsq : 6 * Wk * C / η < ((N : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hN1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := (div_lt_iff₀ hη).mp hsq
    have hden_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    have h2 : 6 * Wk * C / ((N : ℝ) + 1) ^ 2 < η := (div_lt_iff₀ hden_pos).mpr (by linarith)
    have hrew : 3 * (Wk * (C / ((N : ℝ) + 1) ^ 2)) =
        (6 * Wk * C / ((N : ℝ) + 1) ^ 2) / 2 := by
      ring
    linarith
  rw [Fin.sum_univ_three]
  linarith [hi_le 0, hi_le 1, hi_le 2]

private lemma anisoLimit_rhs_cont_and_eq_int {ν₁ ν₂ ν₃ γ L₁ L₂ h ε δ : ℝ} (hδ : 0 < δ)
    {a₀ : Fin 3 → Mode3 → ℂ} {u : ℕ → ℝ → Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha_lim : ∀ t ∈ Icc 0 δ, ∀ i k, Tendsto (fun N ↦ u N t i k) atTop (𝓝 (a t i k)))
    (hrhs_unif : ∀ i k, TendstoUniformlyOn
      (fun N s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k)
      (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) atTop (Icc 0 δ))
    (hu_rhs_cont : ∀ (i : Fin 3) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ContinuousOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k) (Icc 0 δ))
    (hu_eq_int : ∀ (t : ℝ), t ∈ Icc 0 δ → ∀ (i : Fin 3) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      u N t i k = a₀ i k +
        ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k) :
    (∀ i k, ContinuousOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) (Icc 0 δ)) ∧
      ∀ t ∈ Icc 0 δ, ∀ i k,
        a t i k = a₀ i k + ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k := by
  have hrhs_cont : ∀ i k,
      ContinuousOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) (Icc 0 δ) := by
    intro i k
    obtain ⟨N₀, hN₀⟩ := hu_rhs_cont i k
    exact (hrhs_unif i k).continuousOn (eventually_atTop.mpr ⟨N₀, hN₀⟩).frequently
  refine ⟨hrhs_cont, fun t ht i k ↦ ?_⟩
  obtain ⟨Nc, hNc⟩ := hu_rhs_cont i k
  obtain ⟨Ne, hNe⟩ := hu_eq_int t ht i k
  have hint_lim : Tendsto (fun N ↦ a₀ i k +
      ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k) atTop
      (𝓝 (a₀ i k + ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k)) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_atTop]
    intro η hη
    have hη' : 0 < η / (δ + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (hrhs_unif i k)) (η / (δ + 1)) hη')
    refine ⟨max Nc N₁, fun N hN ↦ ?_⟩
    have hintN : IntegrableOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k)
        (Ioo 0 t) volume :=
      (hNc N ((le_max_left _ _).trans hN)).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have hintA : IntegrableOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k)
        (Ioo 0 t) volume :=
      (hrhs_cont i k).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    rw [dist_eq_norm, ← integral_sub hintN hintA]
    calc ‖∫ s in Ioo 0 t, (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k -
            anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k)‖
        ≤ ∫ s in Ioo 0 t, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k -
            anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo 0 t, (η / (δ + 1)) := by
          refine setIntegral_mono_on (hintN.sub hintA).norm
            (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo
            fun s hs ↦ ?_
          have hlt := hN₁ N ((le_max_right _ _).trans hN) s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [dist_eq_norm, norm_sub_rev] at hlt
          exact hlt.le
      _ = t * (η / (δ + 1)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      _ ≤ δ * (η / (δ + 1)) := mul_le_mul_of_nonneg_right ht.2 hη'.le
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < δ + 1)]
          nlinarith
  have hev_eq : ∀ᶠ N in atTop, u N t i k = a₀ i k +
      ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k :=
    eventually_atTop.mpr ⟨Ne, hNe⟩
  exact tendsto_nhds_unique (ha_lim t ht i k) (hint_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Constructive local existence of a spectral $H^2 / L^2 H^3$ strong solution of the 3D
$\varepsilon$-anisotropic periodic Navier–Stokes equations on `[0, anisoLocalStep]`, with explicit
uniform $H^2$ bound `≤ 2 * M + 1` and instantaneous $H^3$ parabolic smoothing
`t * E_3^ε(a t) ≤ anisoSmoothConst`. -/
theorem exists_spectralAnisoLocalSol {ν₁ ν₂ ν₃ γ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (h0_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2)
    (h0_le : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) ≤ M) :
    let δ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M
    ∃ a : ℝ → Fin 3 → Mode3 → ℂ,
      IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε δ a₀ a ∧
      (∀ t ∈ Icc 0 δ,
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ 2 * M + 1) ∧
      (∀ t ∈ Icc 0 δ,
        t * (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤
          anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M) := by
  intro δ
  let R : ℝ := ε⁻¹ * Real.sqrt (2 * M + 1)
  have hR_nn : 0 ≤ R := by positivity
  have hδ_pos : 0 < δ := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by positivity
  let Bu : ℝ := (ε ^ 2)⁻¹ * B
  have hBu_pos : 0 < Bu := by positivity
  set sol : (N : ℕ) → ℝ → AnisoState N := fun N ↦
    anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N a₀ with hsol_def
  let u : ℕ → ℝ → Fin 3 → Mode3 → ℂ := fun N t ↦ anisoEmbed N (sol N t)
  have hsol_cont : ∀ N, Continuous (sol N) := fun N ↦
    continuous_anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N a₀
  have hu_cont : ∀ N i k, Continuous (fun t ↦ u N t i k) := fun N i k ↦ by
    by_cases hk : k ∈ modeBox N
    · let kN : ModeBoxSub N := ⟨k, hk⟩
      have heq : (fun t ↦ u N t i k) = fun t ↦ sol N t i kN :=
        funext fun t ↦ anisoEmbed_apply_of_mem (sol N t) i hk
      rw [heq]; exact (continuous_apply_apply i kN).comp (hsol_cont N)
    · have heq : (fun t ↦ u N t i k) = fun _ ↦ 0 :=
        funext fun t ↦ anisoEmbed_apply_of_not_mem (sol N t) i hk
      rw [heq]; exact continuous_const
  obtain ⟨Cw, hCw_nn, hCauchy⟩ := anisoGalerkinSol_l2_cauchy (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh
    hε0 hε1 hM h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le
  let C : ℝ := (ε ^ 2)⁻¹ * Cw
  have hC_nn : 0 ≤ C := by positivity
  have hmode_cauchy : ∀ {N M' : ℕ}, N ≤ M' → ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖u M' t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1) :=
    fun {N M'} hNM' t ht i k ↦ by
      have hsum := hCauchy hNM' t ht
      have hsumm : Summable fun m : Mode3 ↦ ‖u M' t i m - u N t i m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by
          have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono hNM' h)
          simp [u, hm, hmN]
      have h1 : ε ^ 2 * ‖u M' t i k - u N t i k‖ ^ 2 ≤
          epsCompWeight ε i * ∑' m : Mode3, ‖u M' t i m - u N t i m‖ ^ 2 :=
        mul_le_mul (eps_sq_le_epsCompWeight hε0.le hε1 i)
          (hsumm.le_tsum k fun _ _ ↦ sq_nonneg _) (sq_nonneg _) (epsCompWeight_nonneg ε i)
      have h2 := h1.trans ((Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j * ∑' m : Mode3, ‖u M' t j m - u N t j m‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (tsum_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_univ i)).trans hsum)
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
      have hcan : (ε ^ 2)⁻¹ * (ε ^ 2 * ‖u M' t i k - u N t i k‖ ^ 2) =
          ‖u M' t i k - u N t i k‖ ^ 2 := by field_simp [hε0.ne']
      have hsq : ‖u M' t i k - u N t i k‖ ^ 2 ≤ (Real.sqrt C / ((N : ℝ) + 1)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hC_nn, ← hcan]
        refine h3.trans_eq ?_; dsimp only [C]; ring
      exact le_of_sq_le_sq hsq (by positivity)
  have hcauchy_seq : ∀ t ∈ Icc 0 δ, ∀ i k, CauchySeq (fun N ↦ u N t i k) :=
    fun t ht i k ↦ by
      rw [Metric.cauchySeq_iff]
      intro η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C / η)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hbd : ∀ {p q : ℕ}, N₀ ≤ p → p ≤ q → ‖u q t i k - u p t i k‖ < η :=
        fun {p q} hp hpq ↦ by
          have h1 := hmode_cauchy hpq t ht i k
          have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
          have hlt : Real.sqrt C / ((p : ℝ) + 1) < η := by
            rw [div_lt_iff₀ hp_pos]
            have hgt : Real.sqrt C / η < (p : ℝ) + 1 := by
              have : (N₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
              linarith
            exact (div_lt_iff₀ hη).mp hgt |>.trans_eq (mul_comm _ _)
          exact h1.trans_lt hlt
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]; exact hbd hm hmn
      · exact hbd hn hnm
  let a : ℝ → Fin 3 → Mode3 → ℂ := fun t i k ↦
    if ht : t ∈ Icc 0 δ then (cauchySeq_tendsto_of_complete (hcauchy_seq t ht i k)).choose else 0
  have ha_lim : ∀ t ∈ Icc 0 δ, ∀ i k, Tendsto (fun N ↦ u N t i k) atTop (𝓝 (a t i k)) :=
    fun t ht i k ↦ by
      simp only [a, ht, ↓reduceDIte]
      exact (cauchySeq_tendsto_of_complete (hcauchy_seq t ht i k)).choose_spec
  have ha_zero : a 0 = a₀ := by
    ext i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    have hev : ∀ᶠ N in atTop, u N 0 i k = a₀ i k := by
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
      dsimp only [u]
      rw [anisoEmbed_apply_of_mem _ _ hkN]
      change anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
        (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N a₀ 0 i ⟨k, hkN⟩ = a₀ i k
      rw [anisoGalerkinSol_zero, anisoTrunc_apply]
    exact tendsto_nhds_unique (ha_lim 0 ⟨le_rfl, hδ_pos.le⟩ i k)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hmode_dist : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖a t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1) := fun N t ht i k ↦
    le_of_tendsto (((ha_lim t ht i k).sub_const _).norm)
      (eventually_atTop.mpr ⟨N, fun M' hNM' ↦ hmode_cauchy hNM' t ht i k⟩)
  have ha_unif : ∀ i k,
      TendstoUniformlyOn (fun N t ↦ u N t i k) (fun t ↦ a t i k) atTop (Icc 0 δ) := by
    intro i k
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C / η)
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hmode_dist N t ht i k
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt : Real.sqrt C / ((N : ℝ) + 1) < η := by
      rw [div_lt_iff₀ hN_pos]
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      have hgt : Real.sqrt C / η < (N : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ hη).mp hgt |>.trans_eq (mul_comm _ _)
    exact h1.trans_lt hlt
  have ha_cont : ∀ i k, ContinuousOn (fun t ↦ a t i k) (Icc 0 δ) := fun i k ↦
    (ha_unif i k).continuousOn
      (Eventually.of_forall fun N ↦ (hu_cont N i k).continuousOn).frequently
  have hsym := fun N t ↦ anisoGalerkinSol_symmetries (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N h0_herm h0_even0 h0_even1 h0_odd2 h0_div t
  have ha_herm : ∀ t ∈ Icc 0 δ, ∀ i k, a t i (-k) = starRingEnd ℂ (a t i k) := fun t ht i k ↦ by
    have h1 := ha_lim t ht i (-k)
    rw [show (fun N ↦ u N t i (-k)) = fun N ↦ starRingEnd ℂ (u N t i k) from
      funext fun N ↦ (hsym N t).1 i k] at h1
    exact tendsto_nhds_unique h1
      (Complex.continuous_conj.continuousAt.tendsto.comp (ha_lim t ht i k))
  have ha_even0 : ∀ t ∈ Icc 0 δ, ∀ k, a t 0 (modeVertReflect k) = a t 0 k := fun t ht k ↦ by
    have h1 := ha_lim t ht 0 (modeVertReflect k)
    rw [show (fun N ↦ u N t 0 (modeVertReflect k)) = fun N ↦ u N t 0 k from
      funext fun N ↦ (hsym N t).2.1 k] at h1
    exact tendsto_nhds_unique h1 (ha_lim t ht 0 k)
  have ha_even1 : ∀ t ∈ Icc 0 δ, ∀ k, a t 1 (modeVertReflect k) = a t 1 k := fun t ht k ↦ by
    have h1 := ha_lim t ht 1 (modeVertReflect k)
    rw [show (fun N ↦ u N t 1 (modeVertReflect k)) = fun N ↦ u N t 1 k from
      funext fun N ↦ (hsym N t).2.2.1 k] at h1
    exact tendsto_nhds_unique h1 (ha_lim t ht 1 k)
  have ha_odd2 : ∀ t ∈ Icc 0 δ, ∀ k, a t 2 (modeVertReflect k) = -a t 2 k := fun t ht k ↦ by
    have h1 := ha_lim t ht 2 (modeVertReflect k)
    rw [show (fun N ↦ u N t 2 (modeVertReflect k)) = fun N ↦ -u N t 2 k from
      funext fun N ↦ (hsym N t).2.2.2.1 k] at h1
    exact tendsto_nhds_unique h1 (ha_lim t ht 2 k).neg
  have ha_div : ∀ t ∈ Icc 0 δ, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a t 2 k = 0 := by
    intro t ht k
    have hlim : Tendsto (fun N ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * u N t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * u N t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u N t 2 k) atTop
        (𝓝 ((modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k +
          (modeFreq L₁ L₂ h k 2 : ℂ) * a t 2 k)) :=
      (((ha_lim t ht 0 k).const_mul _).add ((ha_lim t ht 1 k).const_mul _)).add
        ((ha_lim t ht 2 k).const_mul _)
    rw [show (fun N ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * u N t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * u N t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u N t 2 k) =
      fun _ ↦ 0 from funext fun N ↦ (hsym N t).2.2.2.2 k] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu_bounds : ∀ N, (∀ t ∈ Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (sol N t) ≤ B) ∧
      (∀ t ∈ Icc 0 δ, ballRetract R (sol N t) = sol N t) ∧
      ∫ s in Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 3 N (sol N s) ≤
        (δ + (min ν₁ (min ν₂ ν₃))⁻¹) * B := fun N ↦
    anisoGalerkinSol_uniform_bounds (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM
      h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le N
  have hu_smooth : ∀ N, ∀ t ∈ Icc 0 δ,
      t * anisoStateEnergy L₁ L₂ h ε 3 N (sol N t) ≤ anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M :=
    fun N ↦ anisoGalerkinSol_h3_smoothing (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM
      h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le N
  have hfatou_w : ∀ (s : ℕ) (t : ℝ) (ht : t ∈ Icc 0 δ) (L : ℝ),
      (∀ N, anisoStateEnergy L₁ L₂ h ε s N (sol N t) ≤ L) →
      (∀ i, Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2) ∧
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2) ≤ L := fun s t ht L hL ↦ by
    have hu_s : ∀ N i, Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2 := fun N i ↦
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [u, hk]
    have ha_s : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2 := fun i ↦
      (summable_and_tsum_le_of_tendsto_modes (W := modeWeight L₁ L₂ h s) (M := (ε ^ 2)⁻¹ * L)
        (fun k ↦ (modeWeight_pos s k).le) (ha_lim t ht i) (fun N ↦ hu_s N i) fun N ↦ by
          have h1 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2 ≤
              anisoStateEnergy L₁ L₂ h ε s N (sol N t) := by
            rw [anisoStateEnergy_eq_tsum]
            exact (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i)
              (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))).trans
              (Finset.single_le_sum
                (f := fun j ↦ epsCompWeight ε j *
                  ∑' k, modeWeight L₁ L₂ h s k * ‖u N t j k‖ ^ 2)
                (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
                  (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)))
                (Finset.mem_univ i))
          have h2 := mul_le_mul_of_nonneg_left (h1.trans (hL N)) (inv_nonneg.mpr (sq_nonneg ε))
          have hcan : (ε ^ 2)⁻¹ * (ε ^ 2 * ∑' k, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2) =
              ∑' k, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2 := by field_simp [hε0.ne']
          linarith).1
    refine ⟨ha_s, ?_⟩
    have hfin : ∀ K : ℕ,
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2) ≤ L := fun K ↦ by
      have hlim : Tendsto (fun N ↦ ∑ i : Fin 3, epsCompWeight ε i *
            ∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2) atTop
          (𝓝 (∑ i : Fin 3, epsCompWeight ε i *
            ∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2)) :=
        tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun k _ ↦
          ((ha_lim t ht i k).norm.pow 2).const_mul _).const_mul _
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      have hle_N : (∑ i : Fin 3, epsCompWeight ε i *
            ∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2) ≤
          ∑ i : Fin 3, epsCompWeight ε i * ∑' k, modeWeight L₁ L₂ h s k * ‖u N t i k‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((hu_s N i).sum_le_tsum (modeBox K) fun k _ ↦
            mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)) (epsCompWeight_nonneg ε i)
      rw [← anisoStateEnergy_eq_tsum L₁ L₂ h ε s N (sol N t)] at hle_N
      exact hle_N.trans (hL N)
    have hK_lim : Tendsto (fun K ↦ ∑ i : Fin 3, epsCompWeight ε i *
          ∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2) atTop
        (𝓝 (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a t i k‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦ (tendsto_sum_modeBox (ha_s i)).const_mul _
    exact le_of_tendsto hK_lim (Eventually.of_forall hfin)
  have ha_h2_pair : ∀ t ∈ Icc 0 δ,
      (∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ∧
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B :=
    fun t ht ↦ hfatou_w 2 t ht B fun N ↦ (hu_bounds N).1 t ht
  have ha_h2 : ∀ t ∈ Icc 0 δ, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2 :=
    fun t ht ↦ (ha_h2_pair t ht).1
  have ha_h2_le : ∀ t ∈ Icc 0 δ, (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B :=
    fun t ht ↦ (ha_h2_pair t ht).2
  have ha_h3_pos : ∀ t ∈ Ioc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2 :=
    fun t ht ↦ (hfatou_w 3 t ⟨ht.1.le, ht.2⟩ (anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M / t) fun N ↦
      (le_div_iff₀' ht.1).mpr (hu_smooth N t ⟨ht.1.le, ht.2⟩)).1
  have ha_smooth : ∀ t ∈ Icc 0 δ, t * (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤
      anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [zero_mul]
      exact anisoSmoothConst_nonneg hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM
    · have h3 := (hfatou_w 3 t ht (anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M / t) fun N ↦
        (le_div_iff₀' ht_pos).mpr (hu_smooth N t ht)).2
      exact (le_div_iff₀' ht_pos).mp h3
  have ha_h3_int : ∀ i : Fin 3,
      IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2)
        (Icc 0 δ) volume := by
    intro i
    have hE3_int : ∀ (N : ℕ) (j : Fin 3),
        IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2)
          (Icc 0 δ) volume := fun N j ↦ by
      have heq : (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2) =
          fun t ↦ ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2 := funext fun t ↦
        tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [u, hk]
      rw [heq]
      exact (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((hu_cont N j k).norm.pow 2)).continuousOn.integrableOn_Icc
    exact (integrableOn_tsum_le_of_tendsto_modes (T := δ)
      (M := (ε ^ 2)⁻¹ * ((δ + (min ν₁ (min ν₂ ν₃))⁻¹) * B)) (W := modeWeight L₁ L₂ h 3)
      (fun k ↦ (modeWeight_pos 3 k).le)
      (a_seq := fun N t k ↦ u N t i k) (a := fun t k ↦ a t i k)
      (fun k ↦ (ha_cont i k).aestronglyMeasurable measurableSet_Icc)
      (fun N k ↦ (hu_cont N i k).continuousOn.aestronglyMeasurable measurableSet_Icc)
      (fun t ht k ↦ ha_lim t ht i k)
      (fun N _ _ ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [u, hk])
      (fun N ↦ hE3_int N i)
      (fun N ↦ by
        have hsum_int : IntegrableOn (fun t ↦ anisoStateEnergy L₁ L₂ h ε 3 N (sol N t))
            (Icc 0 δ) volume :=
          IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ ↦
            (hE3_int N j).const_mul (epsCompWeight ε j))
            (fun t _ ↦ (anisoStateEnergy_eq_tsum L₁ L₂ h ε 3 N (sol N t)).symm) measurableSet_Icc
        have hmono : (∫ t in Icc 0 δ,
              ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2) ≤
            ∫ t in Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 3 N (sol N t) := by
          refine setIntegral_mono_on ((hE3_int N i).const_mul (ε ^ 2)) hsum_int
            measurableSet_Icc fun t _ ↦ ?_
          rw [anisoStateEnergy_eq_tsum]
          exact (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i)
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))).trans
            (Finset.single_le_sum
              (f := fun j ↦ epsCompWeight ε j *
                ∑' k, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2)
              (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
                (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)))
              (Finset.mem_univ i))
        rw [integral_const_mul] at hmono
        have h2 := mul_le_mul_of_nonneg_left (hmono.trans (hu_bounds N).2.2)
          (inv_nonneg.mpr (sq_nonneg ε))
        rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hε0).ne', one_mul] at h2)).2.1
  have hu_h2 : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2 := fun N _ _ i ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [u, hk]
  have hu_unw_le : ∀ N, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) ≤ Bu :=
    fun N t ht ↦ by
      rw [Fin.sum_univ_three]
      exact (anisoStateEnergy_unweighted_le hε0 hε1 2 N (sol N t)).trans
        (mul_le_mul_of_nonneg_left ((hu_bounds N).1 t ht) (by positivity))
  have ha_unw_le : ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Bu := fun t ht ↦ by
    have hinv_ge : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hε0)).mpr (by nlinarith)
    have hnn : ∀ i : Fin 3, 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2 :=
      fun i ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
    have hcan : (ε ^ 2)⁻¹ * (ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t 2 k‖ ^ 2) =
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t 2 k‖ ^ 2 := by field_simp [hε0.ne']
    have hle := mul_le_mul_of_nonneg_left (ha_h2_le t ht) (inv_nonneg.mpr (sq_nonneg ε))
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul, one_mul] at hle
    rw [Fin.sum_univ_three]
    nlinarith [hnn 0, hnn 1, hnn 2]
  have hrhs_unif : ∀ i k, TendstoUniformlyOn
      (fun N s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k)
      (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) atTop (Icc 0 δ) := by
    intro i k
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let L_lin : ℝ := anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1
    have hL_pos : 0 < L_lin := by
      have := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k; positivity
    let η₁ : ℝ := min ((ε * η / (8 * L_lin)) ^ 2) ((ε * η / 8) ^ 2 / (3 * Bu + 1))
    have hη₁_pos : 0 < η₁ := by positivity
    obtain ⟨N₀, hN₀⟩ := anisoLimit_diff_h1_unif hL₁ hL₂ hh hBu_pos hC_nn hη₁_pos
      hmode_dist hu_h2 hu_unw_le ha_h2 ha_unw_le
    refine eventually_atTop.mpr ⟨N₀, fun N hN s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact anisoModalRHS_sub_norm_lt hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hBu_pos hη i k
      (hu_h2 N s hs) (ha_h2 s hs) (hu_unw_le N s hs) (ha_unw_le s hs) (hN₀ N hN s hs)
  have hu_rhs_cont : ∀ (i : Fin 3) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ContinuousOn (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k) (Icc 0 δ) := by
    intro i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
    have hlipN := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N).choose_spec
    let kN : ModeBoxSub N := ⟨k, hkN⟩
    have hcontN : Continuous
        (fun s ↦ anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (sol N s) i kN) :=
      (continuous_apply_apply i kN).comp (hlipN.continuous.comp (hsol_cont N))
    exact hcontN.continuousOn.congr fun s hs ↦
      (anisoGalerkinField_eq_anisoModalRHS ((hu_bounds N).2.1 s hs) i kN).symm
  have hu_eq_int : ∀ (t : ℝ), t ∈ Icc 0 δ → ∀ (i : Fin 3) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      u N t i k = a₀ i k +
        ∫ s in Ioo 0 t, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (u N s) i k := by
    intro t ht i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
    have h1 := anisoGalerkinSol_eq_add_integral (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N a₀ i ⟨k, hkN⟩ ht.1
    change sol N t i ⟨k, hkN⟩ = a₀ i k + ∫ s in Ioo 0 t,
      anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (sol N s) i ⟨k, hkN⟩ at h1
    rw [show u N t i k = sol N t i ⟨k, hkN⟩ from anisoEmbed_apply_of_mem _ _ hkN, h1]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      anisoGalerkinField_eq_anisoModalRHS
        ((hu_bounds N).2.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩) i ⟨k, hkN⟩
  obtain ⟨hrhs_cont, ha_eq_int⟩ :=
    anisoLimit_rhs_cont_and_eq_int hδ_pos ha_lim hrhs_unif hu_rhs_cont hu_eq_int
  exact ⟨a, ⟨ha_zero, ha_herm, ha_even0, ha_even1, ha_odd2, ha_div, ha_cont, ha_h2, ⟨B, ha_h2_le⟩,
    ha_h3_pos, ha_h3_int, fun i k ↦ (hrhs_cont i k).integrableOn_Icc, ha_eq_int⟩,
    ha_h2_le, ha_smooth⟩

end AnisoLocalExistence

end TauCeti.PDE

end

end
