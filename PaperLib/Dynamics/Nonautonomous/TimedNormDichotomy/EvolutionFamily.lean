module

public import PaperLib.Dynamics.Nonautonomous.TimedNormDichotomy.TimedLp

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time-Dependent Evolution Families and Mild Integral Solutions

This module develops two-parameter evolution families $\{T(t, \tau)\}_{t \ge \tau}$ on a normed
space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with respect to a measurable
exponentially tempered norm family $\|\cdot\|_t$, including operator norm bounds, joint strong
continuity on $\{(\tau, t) : \tau \le t\}$, Bochner interval integrability for forcing in
$L^q(\mathbb{R}, X; \|\cdot\|_t)$, and exponential contraction benchmark families.

## Main definitions

- `PaperLib.Dynamics.IsTimedEvolutionFamilyWith`, `PaperLib.Dynamics.IsTimedEvolutionFamily`:
  strongly continuous two-parameter evolution families $\{T(t, \tau)\}_{t \ge \tau}$ on $X$ with
  growth bound $\|T(t, \tau) x\|_t \le K e^{a(t - \tau)} \|x\|_\tau$.
- `PaperLib.Dynamics.IsMildTimedSol`: mild variation-of-constants predicate
  $x(t) = T(t, \tau) x(\tau) + \int_\tau^t T(t, s) y(s)\,\mathrm{d}s$.
- `PaperLib.Dynamics.expContractionTimedEvol`: canonical exponential contraction evolution family.

## Main results

- `PaperLib.Dynamics.IsTimedEvolutionFamilyWith.opNorm_le`,
  `PaperLib.Dynamics.IsTimedEvolutionFamily.exists_opNorm_bound_on_Icc`,
  `PaperLib.Dynamics.IsTimedEvolutionFamily.jointContinuousOn`: operator norm bounds and joint
  strong continuity on $\{(\tau, t) : \tau \le t\}$.
- `PaperLib.Dynamics.stronglyMeasurable_of_continuousWithinAt_Ici`,
  `PaperLib.Dynamics.aestronglyMeasurable_clm_apply`: strong measurability from right-continuity
  and strong operator measurability.
- `PaperLib.Dynamics.IsTimedEvolutionFamily.intervalIntegrable_apply`: interval integrability
  for $L^q$ forcing.

## References

- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes in
  Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
- C. Chicone and Y. Latushkin, *Evolution Semigroups in Dynamical Systems and Differential
  Equations*, Mathematical Surveys and Monographs **70**, AMS, Providence, RI, 1999,
  doi:10.1090/surv/070.
- K.-J. Engel and R. J. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics **194**, Springer, New York, 2000, doi:10.1007/b97696.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences **44**, Springer, New York, 1983, doi:10.1007/978-1-4612-5561-1.
-/

public section

open Filter Function MeasureTheory Set
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Evolution families with respect to a timed norm family -/

section TimedEvolutionFamily

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Two-parameter evolution family $\{T(t, \tau)\}_{t \ge \tau}$ on $X$ with respect to a timed
norm family `pNorm` with growth constants $K > 0$ and $a > 0$. -/
@[expose] def IsTimedEvolutionFamilyWith (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) (K a : ℝ) : Prop :=
  0 < K ∧ 0 < a ∧
    (∀ t, T t t = ContinuousLinearMap.id 𝕜 X) ∧
    (∀ t s τ, τ ≤ s → s ≤ t → T t s ∘L T s τ = T t τ) ∧
    (∀ (x : X) (τ : ℝ), ContinuousOn (fun t ↦ T t τ x) (Set.Ici τ) ∧
      ContinuousOn (fun s ↦ T τ s x) (Set.Iic τ)) ∧
    (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ x) ≤ K * Real.exp (a * (t - τ)) * pNorm τ x)

lemma isTimedEvolutionFamilyWith_def (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) (K a : ℝ) :
    IsTimedEvolutionFamilyWith pNorm T K a =
      (0 < K ∧ 0 < a ∧ (∀ t, T t t = ContinuousLinearMap.id 𝕜 X) ∧
        (∀ t s τ, τ ≤ s → s ≤ t → T t s ∘L T s τ = T t τ) ∧
        (∀ (x : X) (τ : ℝ), ContinuousOn (fun t ↦ T t τ x) (Set.Ici τ) ∧
          ContinuousOn (fun s ↦ T τ s x) (Set.Iic τ)) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ x) ≤ K * Real.exp (a * (t - τ)) * pNorm τ x)) := rfl

lemma isTimedEvolutionFamilyWith_iff {pNorm : ℝ → Seminorm 𝕜 X}
    {T : ℝ → ℝ → X →L[𝕜] X} {K a : ℝ} :
    IsTimedEvolutionFamilyWith pNorm T K a ↔
      0 < K ∧ 0 < a ∧ (∀ t, T t t = ContinuousLinearMap.id 𝕜 X) ∧
        (∀ t s τ, τ ≤ s → s ≤ t → T t s ∘L T s τ = T t τ) ∧
        (∀ (x : X) (τ : ℝ), ContinuousOn (fun t ↦ T t τ x) (Set.Ici τ) ∧
          ContinuousOn (fun s ↦ T τ s x) (Set.Iic τ)) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ x) ≤ K * Real.exp (a * (t - τ)) * pNorm τ x) :=
  Iff.rfl

/-- Existential predicate asserting that `T` is a timed evolution family with respect to `pNorm`
for some constants $K > 0$ and $a > 0$. -/
@[expose] def IsTimedEvolutionFamily (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  ∃ K a, IsTimedEvolutionFamilyWith pNorm T K a

lemma isTimedEvolutionFamily_def (pNorm : ℝ → Seminorm 𝕜 X) (T : ℝ → ℝ → X →L[𝕜] X) :
    IsTimedEvolutionFamily pNorm T = ∃ K a, IsTimedEvolutionFamilyWith pNorm T K a := rfl

lemma isTimedEvolutionFamily_iff {pNorm : ℝ → Seminorm 𝕜 X} {T : ℝ → ℝ → X →L[𝕜] X} :
    IsTimedEvolutionFamily pNorm T ↔ ∃ K a, IsTimedEvolutionFamilyWith pNorm T K a := Iff.rfl

namespace IsTimedEvolutionFamilyWith

variable {pNorm : ℝ → Seminorm 𝕜 X} {T : ℝ → ℝ → X →L[𝕜] X} {K a : ℝ}
  (h : IsTimedEvolutionFamilyWith pNorm T K a)

include h

lemma K_pos : 0 < K := h.1

lemma a_pos : 0 < a := h.2.1

lemma diag (t : ℝ) : T t t = ContinuousLinearMap.id 𝕜 X := h.2.2.1 t

lemma diag_apply (t : ℝ) (x : X) : T t t x = x := by rw [h.diag t, ContinuousLinearMap.id_apply]

lemma comp {t s τ : ℝ} (hτs : τ ≤ s) (hst : s ≤ t) : T t s ∘L T s τ = T t τ :=
  h.2.2.2.1 t s τ hτs hst

lemma comp_apply {t s τ : ℝ} (hτs : τ ≤ s) (hst : s ≤ t) (x : X) :
    T t s (T s τ x) = T t τ x := DFunLike.congr_fun (h.comp hτs hst) x

lemma continuousOn_right (x : X) (τ : ℝ) : ContinuousOn (fun t ↦ T t τ x) (Set.Ici τ) :=
  (h.2.2.2.2.1 x τ).1

lemma continuousOn_left (x : X) (τ : ℝ) : ContinuousOn (fun s ↦ T τ s x) (Set.Iic τ) :=
  (h.2.2.2.2.1 x τ).2

lemma bound {t τ : ℝ} (hτt : τ ≤ t) (x : X) :
    pNorm t (T t τ x) ≤ K * Real.exp (a * (t - τ)) * pNorm τ x := h.2.2.2.2.2 t τ hτt x

lemma toIsTimedEvolutionFamily : IsTimedEvolutionFamily pNorm T := ⟨K, a, h⟩

/-- Operator norm bound $\|T(t, s)\| \le K C e^{a(t - s) + \varepsilon |s|}$ for $s \le t$ when
`pNorm` satisfies `IsTimedNormFamily pNorm C ε`. -/
theorem opNorm_le {C ε : ℝ} (hp : IsTimedNormFamily pNorm C ε) {t s : ℝ} (hst : s ≤ t) :
    ‖T t s‖ ≤ K * C * Real.exp (a * (t - s) + ε * |s|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [h.K_pos.le, hp.pos.le]) fun x ↦ ?_
  calc ‖T t s x‖
      ≤ pNorm t (T t s x) := hp.norm_le t (T t s x)
    _ ≤ K * Real.exp (a * (t - s)) * pNorm s x := h.bound hst x
    _ ≤ K * Real.exp (a * (t - s)) * (C * Real.exp (ε * |s|) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hp.le_mul_exp s x) (by positivity [h.K_pos.le])
    _ = K * C * Real.exp (a * (t - s) + ε * |s|) * ‖x‖ := by rw [Real.exp_add]; ring

end IsTimedEvolutionFamilyWith

namespace IsTimedEvolutionFamily

variable {pNorm : ℝ → Seminorm 𝕜 X} {T : ℝ → ℝ → X →L[𝕜] X}
  (h : IsTimedEvolutionFamily pNorm T)

include h

lemma diag (t : ℝ) : T t t = ContinuousLinearMap.id 𝕜 X := let ⟨_, _, h'⟩ := h; h'.diag t

lemma diag_apply (t : ℝ) (x : X) : T t t x = x := let ⟨_, _, h'⟩ := h; h'.diag_apply t x

lemma comp {t s τ : ℝ} (hτs : τ ≤ s) (hst : s ≤ t) : T t s ∘L T s τ = T t τ :=
  let ⟨_, _, h'⟩ := h; h'.comp hτs hst

lemma comp_apply {t s τ : ℝ} (hτs : τ ≤ s) (hst : s ≤ t) (x : X) :
    T t s (T s τ x) = T t τ x := let ⟨_, _, h'⟩ := h; h'.comp_apply hτs hst x

lemma continuousOn_right (x : X) (τ : ℝ) : ContinuousOn (fun t ↦ T t τ x) (Set.Ici τ) :=
  let ⟨_, _, h'⟩ := h; h'.continuousOn_right x τ

lemma continuousOn_left (x : X) (τ : ℝ) : ContinuousOn (fun s ↦ T τ s x) (Set.Iic τ) :=
  let ⟨_, _, h'⟩ := h; h'.continuousOn_left x τ

/-- Uniform operator norm bound on compact triangles $a \le s \le t \le b$. -/
theorem exists_opNorm_bound_on_Icc (hp : HasTimedNormFamily pNorm) {a b : ℝ} (_hab : a ≤ b) :
    ∃ M ≥ 0, ∀ t s : ℝ, a ≤ s → s ≤ t → t ≤ b → ‖T t s‖ ≤ M := by
  obtain ⟨K, r, hT⟩ := h
  obtain ⟨C, ε, hpC⟩ := hp
  let R : ℝ := max |a| |b|
  refine ⟨K * C * Real.exp (r * (b - a) + ε * R),
    by positivity [hT.K_pos.le, hpC.pos.le], fun t s has hst htb ↦ ?_⟩
  have hs_abs : |s| ≤ R := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
     by linarith [hst.trans htb, le_abs_self b, le_max_right |a| |b|]⟩
  refine (hT.opNorm_le hpC hst).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ ?_))
      (by positivity [hT.K_pos.le, hpC.pos.le]))
  · exact mul_le_mul_of_nonneg_left (by linarith) hT.a_pos.le
  · exact mul_le_mul_of_nonneg_left hs_abs hpC.nonneg

private lemma norm_sub_evol_le_of_intermediate {u s t : ℝ} (hus : u ≤ s) (hst : s ≤ t)
    {M : ℝ} (hM : ‖T t s‖ ≤ M) (v : X) :
    ‖T t s v - v‖ ≤ M * ‖v - T s u v‖ + ‖T t u v - v‖ := by
  have hid : T t s v - v = T t s (v - T s u v) + (T t u v - v) := by
    rw [map_sub, h.comp_apply hus hst v]; abel
  rw [hid]
  exact (norm_add_le (T t s (v - T s u v)) (T t u v - v)).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm (T t s) (v - T s u v)).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) le_rfl)

private lemma continuousWithinAt_joint_of_lt (hp : HasTimedNormFamily pNorm) (v : X)
    {s₀ t₀ : ℝ} (hst₀ : s₀ < t₀) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ T p.2 p.1 v) {p : ℝ × ℝ | p.1 ≤ p.2} (s₀, t₀) := by
  let m : ℝ := (s₀ + t₀) / 2
  have hsm : s₀ < m := by dsimp [m]; linarith
  have hmt : m < t₀ := by dsimp [m]; linarith
  obtain ⟨M, hM0, hM⟩ := h.exists_opNorm_bound_on_Icc hp (a := m) (b := t₀ + 1) (by linarith)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhds_nhds.mp
    (((h.continuousOn_left v m) s₀ hsm.le).continuousAt (Iic_mem_nhds hsm))
    (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.tendsto_nhds_nhds.mp
    (((h.continuousOn_right (T m s₀ v) m) t₀ hmt.le).continuousAt (Ici_mem_nhds hmt))
    (ε / 2) (by positivity)
  let δ : ℝ := min (m - s₀) (min (t₀ - m) (min 1 (min δ₁ δ₂)))
  refine ⟨δ, lt_min (sub_pos.mpr hsm)
      (lt_min (sub_pos.mpr hmt) (lt_min zero_lt_one (lt_min hδ₁ hδ₂))),
    fun ⟨s, t⟩ _ hdist ↦ ?_⟩
  have hs_abs : |s - s₀| < δ := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hdist
  have ht_abs : |t - t₀| < δ := by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hdist
  have hsm' : s ≤ m := by
    linarith [(abs_sub_lt_iff.mp hs_abs).1, min_le_left (m - s₀) (min (t₀ - m) (min 1 (min δ₁ δ₂)))]
  have hmt' : m ≤ t := by
    linarith [(abs_sub_lt_iff.mp ht_abs).2,
      (min_le_right (m - s₀) _).trans (min_le_left (t₀ - m) (min 1 (min δ₁ δ₂)))]
  have htb' : t ≤ t₀ + 1 := by
    linarith [(abs_sub_lt_iff.mp ht_abs).1,
      (min_le_right (m - s₀) _).trans ((min_le_right (t₀ - m) _).trans
        (min_le_left 1 (min δ₁ δ₂)))]
  have hsδ₁ : dist s s₀ < δ₁ := by
    rw [Real.dist_eq]
    exact hs_abs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have htδ₂ : dist t t₀ < δ₂ := by
    rw [Real.dist_eq]
    exact ht_abs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  rw [dist_eq_norm, ← h.comp_apply hsm' hmt' v, ← h.comp_apply hsm.le hmt.le v,
    show T t m (T m s v) - T t₀ m (T m s₀ v) =
      T t m (T m s v - T m s₀ v) + (T t m (T m s₀ v) - T t₀ m (T m s₀ v)) by rw [map_sub]; abel]
  have h1 : ‖T t m (T m s v - T m s₀ v)‖ ≤ ε / 2 := by
    calc ‖T t m (T m s v - T m s₀ v)‖
        ≤ M * (ε / (2 * (M + 1))) := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (hM t m le_rfl hmt' htb') (by simpa [dist_eq_norm] using (hball₁ hsδ₁).le)
          (norm_nonneg _) hM0)
      _ ≤ (M + 1) * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ‖T t m (T m s₀ v) - T t₀ m (T m s₀ v)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hball₂ htδ₂
  linarith [norm_add_le (T t m (T m s v - T m s₀ v)) (T t m (T m s₀ v) - T t₀ m (T m s₀ v))]

private lemma continuousWithinAt_joint_diag (hp : HasTimedNormFamily pNorm) (v : X) (t₀ : ℝ) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ T p.2 p.1 v) {p : ℝ × ℝ | p.1 ≤ p.2} (t₀, t₀) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_opNorm_bound_on_Icc hp (a := t₀ - 1) (b := t₀ + 1) (by linarith)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η : ℝ := ε / (3 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (show Tendsto (fun r ↦ T t₀ r v)
    (𝓝[Iic t₀] t₀) (𝓝 v) by simpa [h.diag_apply t₀ v] using
      ((h.continuousOn_left v t₀) t₀ self_mem_Iic).tendsto) η hη
  let r : ℝ := t₀ - min (δ₁ / 2) (1 / 2)
  have hr_lt : r < t₀ := by
    dsimp [r]; linarith [lt_min (half_pos hδ₁) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hr_val : ‖T t₀ r v - v‖ < η := by
    have hdist : dist r t₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
      dsimp [r]
      linarith [min_le_left (δ₁ / 2) (1 / 2)]
    simpa [dist_eq_norm] using hball₁ hr_lt.le hdist
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.tendsto_nhds_nhds.mp
    (((h.continuousOn_right v r) t₀ hr_lt.le).continuousAt (Ici_mem_nhds hr_lt)) η hη
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp (show Tendsto (fun u ↦ T u t₀ v)
    (𝓝[Ici t₀] t₀) (𝓝 v) by simpa [h.diag_apply t₀ v] using
      ((h.continuousOn_right v t₀) t₀ self_mem_Ici).tendsto) η hη
  let δ : ℝ := min (t₀ - r) (min 1 (min δ₁ (min δ₂ δ₃)))
  refine ⟨δ, lt_min (sub_pos.mpr hr_lt) (lt_min zero_lt_one (lt_min hδ₁ (lt_min hδ₂ hδ₃))),
    fun ⟨s, t⟩ hst hdist ↦ ?_⟩
  have hs_abs : |s - t₀| < δ := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hdist
  have ht_abs : |t - t₀| < δ := by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hdist
  have hδ_tr : δ ≤ t₀ - r := min_le_left _ _
  have hδ_1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1' : δ ≤ δ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_2 : δ ≤ δ₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_3 : δ ≤ δ₃ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs_lo : t₀ - 1 ≤ s := by linarith [(abs_sub_lt_iff.mp hs_abs).2, hδ_1]
  have ht_hi : t ≤ t₀ + 1 := by linarith [(abs_sub_lt_iff.mp ht_abs).1, hδ_1]
  have h_add_lt : ∀ {u w : ℝ}, u < η → w < η → M * u + w < ε := fun {u w} hu hw ↦ by
    have hM_eq : M * η + η = (M + 1) * η := by ring
    have h_eq : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by field_simp
    have hle := add_le_add (mul_le_mul_of_nonneg_left hu.le hM0) hw.le
    rw [hM_eq] at hle; dsimp [η] at hle; rw [h_eq] at hle; linarith
  rw [dist_eq_norm, h.diag_apply t₀ v]
  rcases le_total t₀ s with hts | hst₀
  · have h1 : ‖v - T s t₀ v‖ < η := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hball₃ hts (hs_abs.trans_le hδ_3)
    have h2 : ‖T t t₀ v - v‖ < η := by
      simpa [dist_eq_norm] using hball₃ (hts.trans hst) (ht_abs.trans_le hδ_3)
    exact (h.norm_sub_evol_le_of_intermediate hts hst (hM t s hs_lo hst ht_hi) v).trans_lt
      (h_add_lt h1 h2)
  · rcases le_total t₀ t with htt₀ | _
    · have h1 : ‖T t₀ s v - v‖ < η := by
        simpa [dist_eq_norm] using hball₁ hst₀ (hs_abs.trans_le hδ_1')
      have h2 : ‖T t t₀ v - v‖ < η := by
        simpa [dist_eq_norm] using hball₃ htt₀ (ht_abs.trans_le hδ_3)
      have hid : T t s v - v = T t t₀ (T t₀ s v - v) + (T t t₀ v - v) := by
        rw [map_sub, h.comp_apply hst₀ htt₀ v]; abel
      rw [hid]
      exact ((norm_add_le (T t t₀ (T t₀ s v - v)) (T t t₀ v - v)).trans
        (add_le_add ((ContinuousLinearMap.le_opNorm (T t t₀) (T t₀ s v - v)).trans
          (mul_le_mul_of_nonneg_right (hM t t₀ (by linarith) htt₀ ht_hi) (norm_nonneg _)))
          le_rfl)).trans_lt (h_add_lt h1 h2)
    · have hrs : r ≤ s := by linarith [(abs_sub_lt_iff.mp hs_abs).2, hδ_tr]
      have hv_sr : ‖v - T s r v‖ < 2 * η := by
        calc ‖v - T s r v‖
            = ‖(v - T t₀ r v) + (T t₀ r v - T s r v)‖ := by congr 1; abel
          _ ≤ ‖T t₀ r v - v‖ + ‖T s r v - T t₀ r v‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (T t₀ r v), norm_sub_rev v])
          _ < η + η := add_lt_add hr_val
              (by simpa [dist_eq_norm] using hball₂ (hs_abs.trans_le hδ_2))
          _ = 2 * η := by ring
      have htr_v : ‖T t r v - v‖ < 2 * η := by
        calc ‖T t r v - v‖
            = ‖(T t r v - T t₀ r v) + (T t₀ r v - v)‖ := by congr 1; abel
          _ ≤ ‖T t r v - T t₀ r v‖ + ‖T t₀ r v - v‖ := norm_add_le _ _
          _ < η + η := add_lt_add
              (by simpa [dist_eq_norm] using hball₂ (ht_abs.trans_le hδ_2)) hr_val
          _ = 2 * η := by ring
      have h_eq : M * (2 * η) + 2 * η = 2 * ((M + 1) * η) := by ring
      have h_eq' : 2 * ((M + 1) * (ε / (3 * (M + 1)))) = 2 * ε / 3 := by field_simp
      calc ‖T t s v - v‖
          ≤ M * ‖v - T s r v‖ + ‖T t r v - v‖ :=
            h.norm_sub_evol_le_of_intermediate hrs hst (hM t s hs_lo hst ht_hi) v
        _ ≤ M * (2 * η) + 2 * η := add_le_add (mul_le_mul_of_nonneg_left hv_sr.le hM0) htr_v.le
        _ < ε := by rw [h_eq]; dsimp [η]; rw [h_eq']; linarith

/-- Joint strong continuity of $(\tau, t) \mapsto T(t, \tau) v$ on $\{(\tau, t) : \tau \le t\}$. -/
theorem jointContinuousOn (hp : HasTimedNormFamily pNorm) (v : X) :
    ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1 v) {p : ℝ × ℝ | p.1 ≤ p.2} := by
  rintro ⟨s₀, t₀⟩ (hst₀ : s₀ ≤ t₀)
  rcases eq_or_lt_of_le hst₀ with rfl | hlt
  · exact h.continuousWithinAt_joint_diag hp v s₀
  · exact h.continuousWithinAt_joint_of_lt hp v hlt

end IsTimedEvolutionFamily

end TimedEvolutionFamily

/-! ### 2. Mild integral solutions and interval integrability -/

section MildSolutions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Right-continuity at every point $r \in \mathbb{R}$ implies strong measurability on $\mathbb{R}$
for any pseudo-metrizable topological codomain. -/
theorem stronglyMeasurable_of_continuousWithinAt_Ici {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℝ → E}
    (hf : ∀ r : ℝ, ContinuousWithinAt f (Set.Ici r) r) : StronglyMeasurable f := by
  let g : ℕ → ℝ → E := fun n r ↦ (fun m : ℤ ↦ f ((m : ℝ) / (2 : ℝ) ^ n)) ⌈(2 : ℝ) ^ n * r⌉
  have hg_meas : ∀ n, StronglyMeasurable (g n) := fun n ↦
    StronglyMeasurable.comp_measurable (f := fun m : ℤ ↦ f ((m : ℝ) / (2 : ℝ) ^ n))
      StronglyMeasurable.of_discrete
      (Int.ceil_mono.measurable.comp (measurable_const.mul measurable_id))
  refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun r ↦ ?_)
  let φ : ℕ → ℝ := fun n ↦ (⌈(2 : ℝ) ^ n * r⌉ : ℝ) / (2 : ℝ) ^ n
  have hφ_ge : ∀ n, r ≤ φ n := fun n ↦
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Int.le_ceil _)
  have hφ_le : ∀ n, φ n ≤ r + (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc φ n ≤ ((2 : ℝ) ^ n * r + 1) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (Int.ceil_lt_add_one ((2 : ℝ) ^ n * r)).le h2.le
      _ = r + (1 / 2 : ℝ) ^ n := by rw [add_div, mul_div_cancel_left₀ r h2.ne', one_div_pow]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (hf r).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow) hφ_ge hφ_le, Eventually.of_forall hφ_ge⟩)

/-- Applying an operator-valued map $r \mapsto A(r)$ that is $\mu$-a.e. strongly measurable in
the strong operator topology to a $\mu$-a.e. strongly measurable vector-valued map $y$ yields a
$\mu$-a.e. strongly measurable map. -/
theorem aestronglyMeasurable_clm_apply {α Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {A : α → X →L[𝕜] Y} {y : α → X}
    (hA : ∀ v : X, AEStronglyMeasurable (fun r ↦ A r v) μ)
    (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun r ↦ A r (y r)) μ := by
  let s : ℕ → SimpleFunc α X := hy.stronglyMeasurable_mk.approx
  have hs_meas : ∀ n, AEStronglyMeasurable (fun r ↦ A r (s n r)) μ := by
    intro n
    have heq : (fun r ↦ A r (s n r)) =
        fun r ↦ ∑ v ∈ (s n).range, ((s n) ⁻¹' {v}).indicator (fun u ↦ A u v) r := by
      ext r
      rw [Finset.sum_eq_single (s n r)]
      · simp
      · intro v _ hv; simp [Set.indicator_of_notMem, hv.symm]
      · intro hmem; exact False.elim (hmem (SimpleFunc.mem_range_self (s n) r))
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦
      (hA v).indicator ((s n).measurableSet_fiber v)
  refine aestronglyMeasurable_of_tendsto_ae atTop hs_meas ?_
  filter_upwards [hy.ae_eq_mk] with r hr
  have h_lim : Tendsto (fun n ↦ s n r) atTop (𝓝 (y r)) := by
    rw [hr]; exact hy.stronglyMeasurable_mk.tendsto_approx r
  exact ((A r).continuous.tendsto (y r)).comp h_lim

private lemma aestronglyMeasurable_evol_apply_Ioc {pNorm : ℝ → Seminorm 𝕜 X}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTimedEvolutionFamily pNorm T)
    (y : ℝ → X) (hy : AEStronglyMeasurable y volume) (τ t : ℝ) :
    AEStronglyMeasurable (fun s ↦ T t s (y s)) (volume.restrict (Ioc τ t)) := by
  let A : ℝ → X →L[𝕜] X := fun s ↦ if s < t then T t s else 0
  have hA : ∀ v : X, AEStronglyMeasurable (fun s ↦ A s v) (volume.restrict (Ioc τ t)) := by
    intro v
    refine (stronglyMeasurable_of_continuousWithinAt_Ici fun r₀ ↦ ?_).aestronglyMeasurable.restrict
    by_cases hr₀ : r₀ < t
    · have hev : (fun s ↦ A s v) =ᶠ[𝓝[Ici r₀] r₀] fun s ↦ T t s v := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with s (hs : s < t); simp [A, hs]
      exact (((hT.continuousOn_left v t) r₀ hr₀.le).continuousAt
        (Iic_mem_nhds hr₀)).continuousWithinAt.congr_of_eventuallyEq hev (by simp [A, hr₀])
    · have hev : (fun s ↦ A s v) =ᶠ[𝓝[Ici r₀] r₀] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : r₀ ≤ s)
        simp [A, not_lt.mpr ((not_lt.mp hr₀).trans hs)]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [A, hr₀])
  have hae : (fun s ↦ A s (y s)) =ᵐ[volume.restrict (Ioc τ t)] fun s ↦ T t s (y s) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs_ne ⟨_, hst⟩
    simp [A, lt_of_le_of_ne hst hs_ne]
  exact (aestronglyMeasurable_clm_apply hA hy.restrict).congr hae

section MildDef

variable [NormedSpace ℝ X]

/-- Mild integral solution predicate $x(t) = T(t, \tau) x(\tau) +
\int_\tau^t T(t, s) y(s)\,\mathrm{d}s$ for all $\tau \le t$ in $\mathbb{R}$. -/
@[expose] def IsMildTimedSol (T : ℝ → ℝ → X →L[𝕜] X) (y x : ℝ → X) : Prop :=
  ∀ t τ : ℝ, τ ≤ t → x t = T t τ (x τ) + ∫ s in τ..t, T t s (y s)

lemma isMildTimedSol_def (T : ℝ → ℝ → X →L[𝕜] X) (y x : ℝ → X) :
    IsMildTimedSol T y x =
      (∀ t τ : ℝ, τ ≤ t → x t = T t τ (x τ) + ∫ s in τ..t, T t s (y s)) := rfl

lemma isMildTimedSol_iff {T : ℝ → ℝ → X →L[𝕜] X} {y x : ℝ → X} :
    IsMildTimedSol T y x ↔
      ∀ t τ : ℝ, τ ≤ t → x t = T t τ (x τ) + ∫ s in τ..t, T t s (y s) := Iff.rfl

/-- Congruence of `IsMildTimedSol` under Lebesgue-a.e. equality of the forcing function $y$. -/
lemma IsMildTimedSol.congr_right_ae {T : ℝ → ℝ → X →L[𝕜] X} {y₁ y₂ x : ℝ → X}
    (h : IsMildTimedSol T y₁ x) (hy : y₁ =ᵐ[volume] y₂) :
    IsMildTimedSol T y₂ x := by
  intro t τ hτt
  have hint : ∫ s in τ..t, T t s (y₁ s) = ∫ s in τ..t, T t s (y₂ s) :=
    intervalIntegral.integral_congr_ae (hy.mono fun s hs _ ↦ by rw [hs])
  rw [← hint]
  exact h t τ hτt

end MildDef

section MildIntegrability

private lemma integrableOn_pNorm_Ioc {pNorm : ℝ → Seminorm 𝕜 X} (hp : HasTimedNormFamily pNorm)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (y : TimedLp 𝕜 X pNorm q) {τ t : ℝ} (hτt : τ ≤ t) :
    IntegrableOn (fun s ↦ pNorm s (y s)) (Ioc τ t) volume := by
  have hle := timedELpNorm_restrict_Ioc_le pNorm y le_rfl hq hτt
  simp only [ENNReal.toReal_one, div_one] at hle
  have hlt : eLpNorm (fun s ↦ pNorm s (y s)) 1 (volume.restrict (Ioc τ t)) < ⊤ := by
    calc eLpNorm (fun s ↦ pNorm s (y s)) 1 (volume.restrict (Ioc τ t))
        ≤ ENNReal.ofReal ((t - τ) ^ (1 - 1 / q.toReal)) *
            eLpNorm (fun s ↦ pNorm s (y s)) q (volume.restrict (Ioc τ t)) := hle
      _ ≤ ENNReal.ofReal ((t - τ) ^ (1 - 1 / q.toReal)) * timedELpNorm pNorm y q :=
        mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.timedELpNorm_lt_top
  have hmeas : AEStronglyMeasurable (fun s ↦ pNorm s (y s)) (volume.restrict (Ioc τ t)) :=
    (hp.aestronglyMeasurable_eval (Lp.aestronglyMeasurable y.toLp)).restrict
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_eNorm hmeas]
  exact hlt

/-- For any timed evolution family $T$ and $y \in L^q(\mathbb{R}, X; \|\cdot\|_t)$ ($1 \le q$),
$s \mapsto T(t, s) y(s)$ is interval-integrable on $[\tau, t]$ for all $\tau \le t$. -/
theorem IsTimedEvolutionFamily.intervalIntegrable_apply {pNorm : ℝ → Seminorm 𝕜 X}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (y : TimedLp 𝕜 X pNorm q) {τ t : ℝ} (hτt : τ ≤ t) :
    IntervalIntegrable (fun s ↦ T t s (y s)) volume τ t := by
  obtain ⟨K, a, hTa⟩ := hT
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτt]
  have hint_g : IntegrableOn (fun s ↦ K * Real.exp (a * (t - τ)) * pNorm s (y s))
      (Ioc τ t) volume :=
    (integrableOn_pNorm_Ioc hp hq y hτt).const_mul (K * Real.exp (a * (t - τ)))
  refine hint_g.mono' (aestronglyMeasurable_evol_apply_Ioc hTa.toIsTimedEvolutionFamily y
    (Lp.aestronglyMeasurable y.toLp) τ t) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun s ⟨_, hst⟩ ↦ ?_
  calc ‖T t s (y s)‖
      ≤ pNorm t (T t s (y s)) := hp.norm_le t _
    _ ≤ K * Real.exp (a * (t - s)) * pNorm s (y s) := hTa.bound hst (y s)
    _ ≤ K * Real.exp (a * (t - τ)) * pNorm s (y s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith) hTa.a_pos.le)) hTa.K_pos.le)
          (apply_nonneg (pNorm s) (y s))

end MildIntegrability

end MildSolutions

/-! ### 3. Benchmark contraction evolution family -/

section BenchmarkContraction

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma continuousOn_ofReal_exp_mul_sub (c τ : ℝ) (v : X) (s : Set ℝ) :
    ContinuousOn (fun t ↦ (Real.exp (c * (t - τ)) : 𝕜) • v) s :=
  ((RCLike.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).smul
    continuous_const).continuousOn

private lemma continuousOn_ofReal_exp_mul_sub_symm (c τ : ℝ) (v : X) (s : Set ℝ) :
    ContinuousOn (fun t ↦ (Real.exp (c * (τ - t)) : 𝕜) • v) s :=
  ((RCLike.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).smul
    continuous_const).continuousOn

/-- Exponential contraction evolution family $T(t, \tau) = e^{-r(t - \tau)} \mathrm{Id}_X$ over
$\mathbb{K}$. -/
@[expose] noncomputable def expContractionTimedEvol (r : ℝ) (t τ : ℝ) : X →L[𝕜] X :=
  (Real.exp (-r * (t - τ)) : 𝕜) • ContinuousLinearMap.id 𝕜 X

lemma expContractionTimedEvol_def (r t τ : ℝ) :
    expContractionTimedEvol 𝕜 X r t τ =
      (Real.exp (-r * (t - τ)) : 𝕜) • ContinuousLinearMap.id 𝕜 X := rfl

@[simp, grind =]
lemma expContractionTimedEvol_apply (r t τ : ℝ) (v : X) :
    expContractionTimedEvol 𝕜 X r t τ v = (Real.exp (-r * (t - τ)) : 𝕜) • v := rfl

/-- For any $r > 0$, `expContractionTimedEvol 𝕜 X r` is a timed evolution family with constants
$K = 1$ and $a = r$ for `constTimedNormFamily 𝕜 X`. -/
theorem isTimedEvolutionFamilyWith_expContractionTimedEvol_of_pos {r : ℝ} (hr : 0 < r) :
    IsTimedEvolutionFamilyWith (constTimedNormFamily 𝕜 X) (expContractionTimedEvol 𝕜 X r) 1 r := by
  refine ⟨zero_lt_one, hr, fun t ↦ by simp [expContractionTimedEvol_def],
    fun t s τ _ _ ↦ ?_, fun v τ ↦ ⟨continuousOn_ofReal_exp_mul_sub 𝕜 X (-r) τ v _,
      continuousOn_ofReal_exp_mul_sub_symm 𝕜 X (-r) τ v _⟩, fun t τ hτt v ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, expContractionTimedEvol_apply, smul_smul,
      ← RCLike.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  · simp only [constTimedNormFamily_apply, expContractionTimedEvol_apply, norm_smul,
      RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg v)

/-- For any $r \in \mathbb{R}$, `expContractionTimedEvol 𝕜 X r` is a timed evolution family with
constants $K = 1$ and $a = \max(|r|, 1)$ for `constTimedNormFamily 𝕜 X`. -/
theorem isTimedEvolutionFamilyWith_expContractionTimedEvol (r : ℝ) :
    IsTimedEvolutionFamilyWith (constTimedNormFamily 𝕜 X)
      (expContractionTimedEvol 𝕜 X r) 1 (max |r| 1) := by
  refine ⟨zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ↦ by simp [expContractionTimedEvol_def], fun t s τ _ _ ↦ ?_,
    fun v τ ↦ ⟨continuousOn_ofReal_exp_mul_sub 𝕜 X (-r) τ v _,
      continuousOn_ofReal_exp_mul_sub_symm 𝕜 X (-r) τ v _⟩, fun t τ hτt v ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, expContractionTimedEvol_apply, smul_smul,
      ← RCLike.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  · simp only [constTimedNormFamily_apply, expContractionTimedEvol_apply, norm_smul,
      RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((neg_le_abs r).trans (le_max_left _ _)) (sub_nonneg.mpr hτt)))
      (norm_nonneg v)

/-- For any $r \in \mathbb{R}$, `expContractionTimedEvol 𝕜 X r` is a timed evolution family for
`constTimedNormFamily 𝕜 X`. -/
theorem isTimedEvolutionFamily_expContractionTimedEvol (r : ℝ) :
    IsTimedEvolutionFamily (constTimedNormFamily 𝕜 X) (expContractionTimedEvol 𝕜 X r) :=
  (isTimedEvolutionFamilyWith_expContractionTimedEvol 𝕜 X r).toIsTimedEvolutionFamily

end BenchmarkContraction

end PaperLib.Dynamics
