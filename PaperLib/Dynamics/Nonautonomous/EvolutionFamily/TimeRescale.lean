module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.Basic

/-!
# Time-Rescaling Equivalence for Evolution Families

This module develops the exponential time-rescaling functor
$T_h(u, v) := T(h^{-1}(e^u), h^{-1}(e^v))$ attached to a growth rate
$h : (a_0, \infty) \to (0, \infty)$ and an operator family $T : \mathbb{R} \to \mathbb{R} \to
\mathcal{B}(X)$, reducing generalized $h$-asymptotics on subsets $J \subseteq (a_0, \infty)$ to
classical exponential asymptotics on $\ln h(J) \subseteq \mathbb{R}$.

## Main declarations

- `PaperLib.Dynamics.timeRescale`: the rescaled family $(u, v) \mapsto T(h^{-1}(e^u), h^{-1}(e^v))$,
  with `PaperLib.Dynamics.timeRescale_def`, `PaperLib.Dynamics.timeRescale_apply`,
  `PaperLib.Dynamics.timeRescale_log`, and `PaperLib.Dynamics.timeRescale_exp`.
- `PaperLib.Dynamics.IsEvolutionFamily.timeRescale`,
  `PaperLib.Dynamics.isEvolutionFamily_timeRescale_iff`,
  `PaperLib.Dynamics.isInvertibleEvolutionFamily_timeRescale_iff`,
  `PaperLib.Dynamics.twoSided_timeRescale`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.timeRescale`,
  `PaperLib.Dynamics.isTwoSidedEvolutionFamily_timeRescale_iff`,
  `PaperLib.Dynamics.boundedOrbitSubspace_timeRescale`: permanence of evolution families,
  invertibility, two-sided extensions, and forward bounded-orbit subspaces under time rescaling.
- `PaperLib.Dynamics.hasBoundedGrowthOn_timeRescale_iff`,
  `PaperLib.Dynamics.hasBoundedDecayOn_timeRescale_iff`,
  `PaperLib.Dynamics.hasDichotomyWith_timeRescale_iff`,
  `PaperLib.Dynamics.hasHDichotomy_timeRescale_iff`: exact equivalences between $h$-bounded growth,
  $h$-bounded decay, and $h$-dichotomies of $T$ on $J \subseteq (a_0, \infty)$ and exponential
  bounded growth, exponential bounded decay, and exponential dichotomies of $T_h$ on $\ln h(J)
  \subseteq \mathbb{R}$.
- `PaperLib.Dynamics.IsGrowthRate.image_log_Ici`,
  `PaperLib.Dynamics.hasBoundedGrowthOn_Ici_timeRescale_iff`,
  `PaperLib.Dynamics.hasBoundedDecayOn_Ici_timeRescale_iff`,
  `PaperLib.Dynamics.hasHDichotomy_Ici_timeRescale_iff`,
  `PaperLib.Dynamics.IsEvolutionFamily.hasBoundedGrowthOn_iff_ratio_step_bound`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasBoundedDecayOn_iff_ratio_step_bound`: half-line
  specializations and ratio-step-bound characterizations on intervals.
- `PaperLib.Dynamics.hasHDichotomy_sq_inv`, `PaperLib.Dynamics.not_hasHDichotomy_id_sq`: non-vacuity
  positive and negative witnesses for generalized $h$-dichotomies with $h(t) = t^2$ on $(0,
  \infty)$.
-/

public section

namespace PaperLib.Dynamics

section TimeRescale

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The exponential time-rescaling $T_h(u, v) := T(h^{-1}(e^u), h^{-1}(e^v))$ attached to a
growth rate `h : ℝ → ℝ` satisfying `hh : IsGrowthRate a₀ h`. -/
noncomputable def timeRescale (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (u v : ℝ) : X →L[𝕜] X :=
  T (hh.invExp u) (hh.invExp v)

/-- Definitional characterization of `timeRescale`. -/
theorem timeRescale_def (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (u v : ℝ) :
    timeRescale T hh u v = T (hh.invExp u) (hh.invExp v) := by
  rfl

@[simp]
theorem timeRescale_apply (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (u v : ℝ) (x : X) :
    timeRescale T hh u v x = T (hh.invExp u) (hh.invExp v) x := by
  rfl

/-- Evaluating `timeRescale T hh` at logarithmic coordinates `(log (h t), log (h s))` recovers
`T t s` for all `t, s ∈ openRay a₀`. -/
theorem timeRescale_log (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    timeRescale T hh (Real.log (h t)) (Real.log (h s)) = T t s := by
  rw [timeRescale_def, hh.invExp_log ht, hh.invExp_log hs]

/-- Time-rescaling with respect to the exponential growth rate `Real.exp` leaves `T` unchanged. -/
@[simp]
theorem timeRescale_exp (T : ℝ → ℝ → X →L[𝕜] X) :
    timeRescale T isGrowthRate_exp = T := by
  funext u v
  simp [timeRescale_def]

/-! ### Permanence of evolution families, invertibility, and bounded-orbit subspaces -/

/-- Time-rescaling an evolution family on `openRay a₀` produces an evolution family on `ℝ`. -/
theorem IsEvolutionFamily.timeRescale {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsEvolutionFamily 𝕜 a₀ T) :
    IsEvolutionFamily 𝕜 ⊥ (PaperLib.Dynamics.timeRescale T hh) := by
  rw [isEvolutionFamily_iff]
  refine ⟨fun u _ ↦ hT.id_of_mem (hh.invExp_mem u), ?_, ?_⟩
  · intro u v w _ hwu hvu
    exact hT.comp_of_le (hh.invExp_mem w) (hh.invExp_le_invExp.mpr hwu)
      (hh.invExp_le_invExp.mpr hvu)
  · intro v _ x
    have hcont_t : ContinuousOn (fun t ↦ T t (hh.invExp v) x) (Set.Ici (hh.invExp v)) :=
      hT.continuousOn (hh.invExp_mem v) x
    refine hcont_t.comp hh.invExp_continuous.continuousOn fun u hu ↦ ?_
    exact hh.invExp_le_invExp.mpr hu

/-- `timeRescale T hh` is an evolution family on `ℝ` if and only if `T` is an evolution family
on `openRay a₀`. -/
theorem isEvolutionFamily_timeRescale_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {T : ℝ → ℝ → X →L[𝕜] X} :
    IsEvolutionFamily 𝕜 ⊥ (timeRescale T hh) ↔ IsEvolutionFamily 𝕜 a₀ T := by
  refine ⟨fun hTh ↦ isEvolutionFamily_iff.mpr ⟨?_, ?_, ?_⟩, fun hT ↦ hT.timeRescale hh⟩
  · intro t ht
    rw [← timeRescale_log T hh ht ht]
    exact hTh.id_of_mem (by simp)
  · intro t s r hr hrs hst
    have hs : s ∈ openRay a₀ := mem_openRay_of_le hr hrs
    have ht : t ∈ openRay a₀ := mem_openRay_of_le hs hst
    rw [← timeRescale_log T hh ht hr, ← timeRescale_log T hh ht hs,
      ← timeRescale_log T hh hs hr]
    have hlog_rs : Real.log (h r) ≤ Real.log (h s) :=
      (hh.log_strictMonoOn.le_iff_le hr hs).mpr hrs
    have hlog_st : Real.log (h s) ≤ Real.log (h t) :=
      (hh.log_strictMonoOn.le_iff_le hs ht).mpr hst
    exact hTh.comp_of_le (by simp) hlog_rs hlog_st
  · intro s hs x
    have hcont_res : ContinuousOn (fun u ↦ timeRescale T hh u (Real.log (h s)) x)
        (Set.Ici (Real.log (h s))) :=
      hTh.continuousOn (by simp) x
    have hcomp : ContinuousOn
        (fun t ↦ timeRescale T hh (Real.log (h t)) (Real.log (h s)) x) (Set.Ici s) := by
      refine hcont_res.comp (hh.log_continuousOn.mono (Ici_subset_openRay hs)) fun t ht ↦ ?_
      have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le hs ht
      exact (hh.log_mem_Ici_iff hs ht_ray).mpr ht
    refine hcomp.congr fun t ht ↦ ?_
    have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le hs ht
    dsimp only
    rw [timeRescale_log T hh ht_ray hs]

/-- Time-rescaling an invertible evolution family on `openRay a₀` produces an invertible
evolution family on `ℝ`. -/
theorem IsInvertibleEvolutionFamily.timeRescale {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X}
    (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) :
    IsInvertibleEvolutionFamily 𝕜 ⊥ (PaperLib.Dynamics.timeRescale T hh) :=
  isInvertibleEvolutionFamily_iff.mpr
    ⟨hT.isEvolutionFamily.timeRescale hh,
      fun _ _ _ hvu ↦ hT.isUnit_of_le (hh.invExp_mem _) (hh.invExp_le_invExp.mpr hvu)⟩

/-- `timeRescale T hh` is an invertible evolution family on `ℝ` if and only if `T` is an
invertible evolution family on `openRay a₀`. -/
theorem isInvertibleEvolutionFamily_timeRescale_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X} :
    IsInvertibleEvolutionFamily 𝕜 ⊥ (timeRescale T hh) ↔
      IsInvertibleEvolutionFamily 𝕜 a₀ T := by
  refine ⟨fun hTh ↦ ?_, fun hT ↦ hT.timeRescale hh⟩
  rw [isInvertibleEvolutionFamily_iff]
  refine ⟨(isEvolutionFamily_timeRescale_iff hh).mp hTh.isEvolutionFamily, ?_⟩
  intro t s hs hst
  have ht : t ∈ openRay a₀ := mem_openRay_of_le hs hst
  rw [← timeRescale_log T hh ht hs]
  exact hTh.isUnit_of_le (by simp) ((hh.log_strictMonoOn.le_iff_le hs ht).mpr hst)

/-- The two-sided extension of `timeRescale T hh` coincides with the time-rescaling of the
two-sided extension `hT.twoSided`. -/
theorem twoSided_timeRescale {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) (u v : ℝ) :
    (hT.timeRescale hh).twoSided u v = hT.twoSided (hh.invExp u) (hh.invExp v) := by
  by_cases hvu : v ≤ u
  · rw [(hT.timeRescale hh).twoSided_eq_self hvu,
      hT.twoSided_eq_self (hh.invExp_le_invExp.mpr hvu), timeRescale_def]
  · have huv : u < v := lt_of_not_ge hvu
    rw [(hT.timeRescale hh).twoSided_eq_inv huv,
      hT.twoSided_eq_inv (hh.invExp_lt_invExp.mpr huv), timeRescale_def]

/-- Evaluating the two-sided extension of `timeRescale T hh` at logarithmic coordinates recovers
`hT.twoSided t s` for all `t, s ∈ openRay a₀`. -/
theorem twoSided_timeRescale_log {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T)
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    (hT.timeRescale hh).twoSided (Real.log (h t)) (Real.log (h s)) = hT.twoSided t s := by
  rw [twoSided_timeRescale, hh.invExp_log ht, hh.invExp_log hs]

/-- Time-rescaling a two-sided evolution family on `openRay a₀` produces a two-sided evolution
family on `ℝ`. -/
theorem IsTwoSidedEvolutionFamily.timeRescale {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X}
    (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) :
    IsTwoSidedEvolutionFamily 𝕜 ⊥ (PaperLib.Dynamics.timeRescale T hh) :=
  isTwoSidedEvolutionFamily_iff.mpr
    ⟨hT.isEvolutionFamily.timeRescale hh,
      fun u v w _ _ _ ↦ hT.comp (hh.invExp_mem u) (hh.invExp_mem v) (hh.invExp_mem w)⟩

/-- `timeRescale T hh` is a two-sided evolution family on `ℝ` if and only if `T` is a two-sided
evolution family on `openRay a₀`. -/
theorem isTwoSidedEvolutionFamily_timeRescale_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X} :
    IsTwoSidedEvolutionFamily 𝕜 ⊥ (timeRescale T hh) ↔
      IsTwoSidedEvolutionFamily 𝕜 a₀ T := by
  refine ⟨fun hTh ↦ isTwoSidedEvolutionFamily_iff.mpr
      ⟨(isEvolutionFamily_timeRescale_iff hh).mp hTh.isEvolutionFamily, ?_⟩,
    fun hT ↦ hT.timeRescale hh⟩
  intro t s r ht hs hr
  rw [← timeRescale_log T hh ht hr, ← timeRescale_log T hh ht hs,
    ← timeRescale_log T hh hs hr]
  exact hTh.comp (by simp) (by simp) (by simp)

/-- The forward bounded-orbit subspace of `timeRescale T hh` at `u : ℝ` equals that of `T` at
`hh.invExp u`. -/
theorem boundedOrbitSubspace_timeRescale (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) (u : ℝ) :
    boundedOrbitSubspace (timeRescale T hh) u = boundedOrbitSubspace T (hh.invExp u) := by
  ext v
  simp only [mem_boundedOrbitSubspace_iff, timeRescale_apply]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun t hle ↦ ?_⟩
    have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le (hh.invExp_mem u) hle
    have hlog : u ≤ Real.log (h t) := by
      simpa only [hh.log_apply_invExp] using
        (hh.log_strictMonoOn.le_iff_le (hh.invExp_mem u) ht_ray).mpr hle
    simpa only [hh.invExp_log ht_ray] using hM hlog
  · rintro ⟨M, hM⟩
    exact ⟨M, fun w hle ↦ hM (hh.invExp_le_invExp.mpr hle)⟩

/-- At logarithmic coordinate `Real.log (h s)` for `s ∈ openRay a₀`, the forward bounded-orbit
subspace of `timeRescale T hh` equals `boundedOrbitSubspace T s`. -/
theorem boundedOrbitSubspace_timeRescale_log (T : ℝ → ℝ → X →L[𝕜] X) {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {s : ℝ} (hs : s ∈ openRay a₀) :
    boundedOrbitSubspace (timeRescale T hh) (Real.log (h s)) = boundedOrbitSubspace T s := by
  rw [boundedOrbitSubspace_timeRescale, hh.invExp_log hs]

/-! ### Equivalence of $h$-bounded growth, $h$-bounded decay, and $h$-dichotomies -/

private lemma rpow_log_ratio {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (c : ℝ) :
    Real.exp (c * (Real.log (h t) - Real.log (h s))) = (h t / h s) ^ c := by
  have hht : 0 < h t := hh.pos_of_mem ht
  have hhs : 0 < h s := hh.pos_of_mem hs
  rw [← Real.log_div hht.ne' hhs.ne', mul_comm, Real.exp_mul,
    Real.exp_log (div_pos hht hhs)]

/-- For any `J ⊆ openRay a₀`, `T` exhibits $h$-bounded growth on `J` if and only if
`timeRescale T hh` exhibits exponential bounded growth on `(fun t ↦ Real.log (h t)) '' J`. -/
theorem hasBoundedGrowthOn_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {J : Set ℝ} (hJ : J ⊆ openRay a₀) :
    HasBoundedGrowthOn T h J ↔
      HasExpBoundedGrowthOn (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' J) := by
  rw [hasBoundedGrowthOn_iff, hasExpBoundedGrowthOn_iff]
  constructor
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K, hK, μ, hμ, ?_⟩
    rintro u v ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hvu
    have hts : s ≤ t := (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mp hvu
    rw [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
      rpow_log_ratio hh (hJ ht) (hJ hs)]
    exact hbound ht hs hts
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K, hK, μ, hμ, fun t s ht hs hts ↦ ?_⟩
    have hlog : Real.log (h s) ≤ Real.log (h t) :=
      (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mpr hts
    have hres := hbound ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
    rw [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
      rpow_log_ratio hh (hJ ht) (hJ hs)] at hres
    exact hres

/-- For any `J ⊆ openRay a₀`, `T` exhibits $h$-bounded decay on `J` if and only if
`timeRescale T hh` exhibits exponential bounded decay on `(fun t ↦ Real.log (h t)) '' J`. -/
theorem hasBoundedDecayOn_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {J : Set ℝ} (hJ : J ⊆ openRay a₀) :
    HasBoundedDecayOn T h J ↔
      HasExpBoundedDecayOn (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' J) := by
  rw [hasBoundedDecayOn_iff, hasExpBoundedDecayOn_iff]
  constructor
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K, hK, μ, hμ, ?_⟩
    rintro u v ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ huv
    have hts : t ≤ s := (hh.log_strictMonoOn.le_iff_le (hJ ht) (hJ hs)).mp huv
    rw [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
      rpow_log_ratio hh (hJ hs) (hJ ht)]
    exact hbound ht hs hts
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K, hK, μ, hμ, fun t s ht hs hts ↦ ?_⟩
    have hlog : Real.log (h t) ≤ Real.log (h s) :=
      (hh.log_strictMonoOn.le_iff_le (hJ ht) (hJ hs)).mpr hts
    have hres := hbound ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
    rw [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
      rpow_log_ratio hh (hJ hs) (hJ ht)] at hres
    exact hres

/-- For any `J ⊆ openRay a₀` and projection family `P`, `T` admits an $h$-dichotomy with
`(P, D, lam)` on `J` if and only if `timeRescale T hh` admits an exponential dichotomy with
`(fun u ↦ P (hh.invExp u), D, lam)` on `(fun t ↦ Real.log (h t)) '' J`. -/
theorem hasDichotomyWith_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {J : Set ℝ} (hJ : J ⊆ openRay a₀)
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasDichotomyWith T h J P D lam ↔
      HasExpDichotomyWith (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' J)
        (fun u ↦ P (hh.invExp u)) D lam := by
  rw [hasDichotomyWith_iff, hasExpDichotomyWith_iff]
  constructor
  · rintro ⟨hD, hlam, hP, hcomm, heqiv, hstab, hunstab⟩
    refine ⟨hD, hlam, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      simpa only [hh.invExp_log (hJ ht)] using hP ht
    · rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hst
      have hts : s ≤ t := (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mp hst
      simpa only [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs)] using
        hcomm ht hs hts
    · rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hst
      have hts : s ≤ t := (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mp hst
      dsimp only
      rw [hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), timeRescale_def,
        hh.invExp_log (hJ ht), hh.invExp_log (hJ hs)]
      exact heqiv ht hs hts
    · rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hst
      have hts : s ≤ t := (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mp hst
      simpa only [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
        rpow_log_ratio hh (hJ ht) (hJ hs)] using hstab ht hs hts
    · rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hts
      have hts' : t ≤ s := (hh.log_strictMonoOn.le_iff_le (hJ ht) (hJ hs)).mp hts
      dsimp only
      rw [hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), timeRescale_def,
        hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), rpow_log_ratio hh (hJ hs) (hJ ht)]
      exact hunstab ht hs hts'
  · rintro ⟨hD, hlam, hP, hcomm, heqiv, hstab, hunstab⟩
    refine ⟨hD, hlam, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa only [hh.invExp_log (hJ ht)] using hP ⟨t, ht, rfl⟩
    · intro t s ht hs hst
      have hlog : Real.log (h s) ≤ Real.log (h t) :=
        (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mpr hst
      simpa only [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs)] using
        hcomm ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
    · intro t s ht hs hst
      have hlog : Real.log (h s) ≤ Real.log (h t) :=
        (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mpr hst
      have hres := heqiv ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
      dsimp only at hres
      rwa [hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), timeRescale_def,
        hh.invExp_log (hJ ht), hh.invExp_log (hJ hs)] at hres
    · intro t s ht hs hst
      have hlog : Real.log (h s) ≤ Real.log (h t) :=
        (hh.log_strictMonoOn.le_iff_le (hJ hs) (hJ ht)).mpr hst
      simpa only [timeRescale_def, hh.invExp_log (hJ ht), hh.invExp_log (hJ hs),
        rpow_log_ratio hh (hJ ht) (hJ hs)] using hstab ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
    · intro t s ht hs hts
      have hlog : Real.log (h t) ≤ Real.log (h s) :=
        (hh.log_strictMonoOn.le_iff_le (hJ ht) (hJ hs)).mpr hts
      have hres := hunstab ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog
      dsimp only at hres
      rwa [hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), timeRescale_def,
        hh.invExp_log (hJ ht), hh.invExp_log (hJ hs), rpow_log_ratio hh (hJ hs) (hJ ht)] at hres

/-- Symmetric form of `hasDichotomyWith_timeRescale_iff` starting from projections `Q` on the
rescaled domain `(fun t ↦ Real.log (h t)) '' J`. -/
theorem hasExpDichotomyWith_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {J : Set ℝ} (hJ : J ⊆ openRay a₀)
    {Q : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasExpDichotomyWith (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' J) Q D lam ↔
      HasDichotomyWith T h J (fun t ↦ Q (Real.log (h t))) D lam := by
  have hres := hasDichotomyWith_timeRescale_iff (T := T) hh hJ
    (P := fun t ↦ Q (Real.log (h t))) (D := D) (lam := lam)
  simpa only [hh.log_apply_invExp] using hres.symm

/-- For any `J ⊆ openRay a₀`, `T` admits an $h$-dichotomy on `J` if and only if
`timeRescale T hh` admits an exponential dichotomy on `(fun t ↦ Real.log (h t)) '' J`. -/
theorem hasHDichotomy_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {J : Set ℝ} (hJ : J ⊆ openRay a₀) :
    HasHDichotomy T h J ↔
      HasExpDichotomy (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' J) := by
  rw [hasHDichotomy_iff, hasExpDichotomy_def, hasHDichotomy_iff]
  constructor
  · rintro ⟨P, D, lam, hP⟩
    exact ⟨fun u ↦ P (hh.invExp u), D, lam,
      (hasExpDichotomyWith_def _ _ _ _ _).mp
        ((hasDichotomyWith_timeRescale_iff hh hJ).mp hP)⟩
  · rintro ⟨Q, D, lam, hQ⟩
    exact ⟨fun t ↦ Q (Real.log (h t)), D, lam,
      (hasExpDichotomyWith_timeRescale_iff hh hJ).mp
        ((hasExpDichotomyWith_def _ _ _ _ _).mpr hQ)⟩

/-! ### Half-line specializations and ratio-step-bound characterizations -/

/-- Under logarithmic rescaling `t ↦ Real.log (h t)` for a growth rate `h` on `openRay a₀`, the
half-line `[a₀Star, ∞)` (`a₀Star ∈ openRay a₀`) maps onto `[Real.log (h a₀Star), ∞)`. -/
theorem IsGrowthRate.image_log_Ici {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {a₀Star : ℝ} (ha₀ : a₀Star ∈ openRay a₀) :
    (fun t ↦ Real.log (h t)) '' Set.Ici a₀Star = Set.Ici (Real.log (h a₀Star)) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (hh.log_mem_Ici_iff ha₀ (mem_openRay_of_le ha₀ ht)).mpr ht
  · intro hu
    refine ⟨hh.invExp u, (hh.invExp_mem_Ici_iff ha₀).mpr hu, hh.log_apply_invExp u⟩

/-- Half-line specialization of `hasBoundedGrowthOn_timeRescale_iff`: `T` has $h$-bounded growth
on `[a₀Star, ∞)` iff `timeRescale T hh` has exponential bounded growth on
`[Real.log (h a₀Star), ∞)`. -/
theorem hasBoundedGrowthOn_Ici_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {a₀Star : ℝ} (ha₀ : a₀Star ∈ openRay a₀) :
    HasBoundedGrowthOn T h (Set.Ici a₀Star) ↔
      HasExpBoundedGrowthOn (timeRescale T hh) (Set.Ici (Real.log (h a₀Star))) := by
  rw [hasBoundedGrowthOn_timeRescale_iff hh (Ici_subset_openRay ha₀), hh.image_log_Ici ha₀]

/-- Half-line specialization of `hasBoundedDecayOn_timeRescale_iff`: `T` has $h$-bounded decay on
`[a₀Star, ∞)` iff `timeRescale T hh` has exponential bounded decay on
`[Real.log (h a₀Star), ∞)`. -/
theorem hasBoundedDecayOn_Ici_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {a₀Star : ℝ} (ha₀ : a₀Star ∈ openRay a₀) :
    HasBoundedDecayOn T h (Set.Ici a₀Star) ↔
      HasExpBoundedDecayOn (timeRescale T hh) (Set.Ici (Real.log (h a₀Star))) := by
  rw [hasBoundedDecayOn_timeRescale_iff hh (Ici_subset_openRay ha₀), hh.image_log_Ici ha₀]

/-- Half-line specialization of `hasHDichotomy_timeRescale_iff`: `T` admits an $h$-dichotomy on
`[a₀Star, ∞)` iff `timeRescale T hh` admits an exponential dichotomy on
`[Real.log (h a₀Star), ∞)`. -/
theorem hasHDichotomy_Ici_timeRescale_iff {T : ℝ → ℝ → X →L[𝕜] X} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {a₀Star : ℝ} (ha₀ : a₀Star ∈ openRay a₀) :
    HasHDichotomy T h (Set.Ici a₀Star) ↔
      HasExpDichotomy (timeRescale T hh) (Set.Ici (Real.log (h a₀Star))) := by
  rw [hasHDichotomy_timeRescale_iff hh (Ici_subset_openRay ha₀), hh.image_log_Ici ha₀]

private lemma ordConnected_image_log {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJsub : J ⊆ openRay a₀) :
    ((fun t ↦ Real.log (h t)) '' J).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u ⟨hau, hub⟩
  have hle_a : a ≤ hh.invExp u := by
    simpa only [hh.invExp_log (hJsub ha)] using hh.invExp_le_invExp.mpr hau
  have hle_b : hh.invExp u ≤ b := by
    simpa only [hh.invExp_log (hJsub hb)] using hh.invExp_le_invExp.mpr hub
  exact ⟨hh.invExp u, hJ.out ha hb ⟨hle_a, hle_b⟩, hh.log_apply_invExp u⟩

/-- Ratio-step-bound criterion for $h$-bounded growth: on an interval `J ⊆ openRay a₀`, an
evolution family `T` exhibits $h$-bounded growth iff `‖T t s‖` is uniformly bounded whenever
`s ≤ t` and `h t ≤ ρ * h s` for some constant `ρ > 1`. -/
theorem IsEvolutionFamily.hasBoundedGrowthOn_iff_ratio_step_bound {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X}
    (hT : IsEvolutionFamily 𝕜 a₀ T) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJsub : J ⊆ openRay a₀) :
    HasBoundedGrowthOn T h J ↔
      ∃ C > (0 : ℝ), ∃ ρ > (1 : ℝ),
        ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → h t ≤ ρ * h s → ‖T t s‖ ≤ C := by
  rw [hasBoundedGrowthOn_timeRescale_iff hh hJsub,
    (hT.timeRescale hh).hasExpBoundedGrowthOn_iff_step_bound
      (ordConnected_image_log hh hJ hJsub) (by simp)]
  constructor
  · rintro ⟨C, hC, τ, hτ, hbound⟩
    refine ⟨C, hC, Real.exp τ, Real.one_lt_exp_iff.mpr hτ, fun t s ht hs hst hratio ↦ ?_⟩
    have hlog_st : Real.log (h s) ≤ Real.log (h t) :=
      (hh.log_strictMonoOn.le_iff_le (hJsub hs) (hJsub ht)).mpr hst
    have hlog_le : Real.log (h t) ≤ Real.log (h s) + τ := by
      have hpos_s : 0 < h s := hh.pos_of_mem (hJsub hs)
      have hpos_t : 0 < h t := hh.pos_of_mem (hJsub ht)
      have h1 := Real.log_le_log hpos_t hratio
      rw [Real.log_mul (Real.exp_pos τ).ne' hpos_s.ne', Real.log_exp] at h1
      linarith
    have hres := hbound ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog_st hlog_le
    simpa only [timeRescale_def, hh.invExp_log (hJsub ht), hh.invExp_log (hJsub hs)] using hres
  · rintro ⟨C, hC, ρ, hρ, hbound⟩
    have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
    refine ⟨C, hC, Real.log ρ, hlogρ, ?_⟩
    rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hst hle
    have hts : s ≤ t := (hh.log_strictMonoOn.le_iff_le (hJsub hs) (hJsub ht)).mp hst
    have hratio : h t ≤ ρ * h s := by
      have hpos_s : 0 < h s := hh.pos_of_mem (hJsub hs)
      have hpos_t : 0 < h t := hh.pos_of_mem (hJsub ht)
      have hpos_ρ : 0 < ρ := zero_lt_one.trans hρ
      have h1 : Real.log (h t) ≤ Real.log (ρ * h s) := by
        rw [Real.log_mul hpos_ρ.ne' hpos_s.ne']
        linarith
      exact (Real.log_le_log_iff hpos_t (mul_pos hpos_ρ hpos_s)).mp h1
    simpa only [timeRescale_def, hh.invExp_log (hJsub ht), hh.invExp_log (hJsub hs)] using
      hbound ht hs hts hratio

/-- Ratio-step-bound criterion for $h$-bounded decay: on an interval `J ⊆ openRay a₀`, a
two-sided evolution family `T` exhibits $h$-bounded decay iff `‖T t s‖` is uniformly bounded
whenever `t ≤ s` and `h s ≤ ρ * h t` for some constant `ρ > 1`. -/
theorem IsTwoSidedEvolutionFamily.hasBoundedDecayOn_iff_ratio_step_bound {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {T : ℝ → ℝ → X →L[𝕜] X}
    (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJsub : J ⊆ openRay a₀) :
    HasBoundedDecayOn T h J ↔
      ∃ C > (0 : ℝ), ∃ ρ > (1 : ℝ),
        ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s → h s ≤ ρ * h t → ‖T t s‖ ≤ C := by
  rw [hasBoundedDecayOn_timeRescale_iff hh hJsub,
    (hT.timeRescale hh).hasExpBoundedDecayOn_iff_step_bound
      (ordConnected_image_log hh hJ hJsub) (by simp)]
  constructor
  · rintro ⟨C, hC, τ, hτ, hbound⟩
    refine ⟨C, hC, Real.exp τ, Real.one_lt_exp_iff.mpr hτ, fun t s ht hs hts hratio ↦ ?_⟩
    have hlog_ts : Real.log (h t) ≤ Real.log (h s) :=
      (hh.log_strictMonoOn.le_iff_le (hJsub ht) (hJsub hs)).mpr hts
    have hlog_le : Real.log (h s) ≤ Real.log (h t) + τ := by
      have hpos_t : 0 < h t := hh.pos_of_mem (hJsub ht)
      have hpos_s : 0 < h s := hh.pos_of_mem (hJsub hs)
      have h1 := Real.log_le_log hpos_s hratio
      rw [Real.log_mul (Real.exp_pos τ).ne' hpos_t.ne', Real.log_exp] at h1
      linarith
    have hres := hbound ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hlog_ts hlog_le
    simpa only [timeRescale_def, hh.invExp_log (hJsub ht), hh.invExp_log (hJsub hs)] using hres
  · rintro ⟨C, hC, ρ, hρ, hbound⟩
    have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
    refine ⟨C, hC, Real.log ρ, hlogρ, ?_⟩
    rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ hts hle
    have hts' : t ≤ s := (hh.log_strictMonoOn.le_iff_le (hJsub ht) (hJsub hs)).mp hts
    have hratio : h s ≤ ρ * h t := by
      have hpos_t : 0 < h t := hh.pos_of_mem (hJsub ht)
      have hpos_s : 0 < h s := hh.pos_of_mem (hJsub hs)
      have hpos_ρ : 0 < ρ := zero_lt_one.trans hρ
      have h1 : Real.log (h s) ≤ Real.log (ρ * h t) := by
        rw [Real.log_mul hpos_ρ.ne' hpos_t.ne']
        linarith
      exact (Real.log_le_log_iff hpos_s (mul_pos hpos_ρ hpos_t)).mp h1
    simpa only [timeRescale_def, hh.invExp_log (hJsub ht), hh.invExp_log (hJsub hs)] using
      hbound ht hs hts' hratio

end TimeRescale

/-! ### Non-vacuity witnesses for generalized $h$-dichotomies -/

section Witnesses

/-- Explicit simplification of `timeRescale` on the polynomial scaling family
`(t, s) ↦ (s^2 / t^2) • id` under `isGrowthRate_sq_zero`. -/
theorem timeRescale_sqInv :
    timeRescale (fun t s ↦ (s ^ 2 / t ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      isGrowthRate_sq_zero =
      fun u v ↦ Real.exp (-(u - v)) • ContinuousLinearMap.id ℝ ℝ := by
  funext u v
  rw [timeRescale_def]
  congr 1
  have hu : (isGrowthRate_sq_zero.invExp u) ^ 2 = Real.exp u :=
    isGrowthRate_sq_zero.apply_invExp u
  have hv : (isGrowthRate_sq_zero.invExp v) ^ 2 = Real.exp v :=
    isGrowthRate_sq_zero.apply_invExp v
  rw [hu, hv, ← Real.exp_sub, neg_sub]

/-- Positive witness: `(t, s) ↦ (s^2 / t^2) • id` admits a `t^2`-dichotomy on `[1, ∞)`. -/
theorem hasHDichotomy_sq_inv :
    HasHDichotomy (fun t s ↦ (s ^ 2 / t ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      (fun t ↦ t ^ 2) (Set.Ici 1) := by
  have h1 : (1 : ℝ) ∈ openRay (0 : WithBot ℝ) := by simp
  rw [hasHDichotomy_Ici_timeRescale_iff isGrowthRate_sq_zero h1, timeRescale_sqInv]
  have hzero : Real.log ((1 : ℝ) ^ 2) = 0 := by simp
  rw [hzero]
  exact hasExpDichotomy_expNeg

/-- Negative witness: the constant identity family on `ℝ` does not admit a `t^2`-dichotomy on
`[1, ∞)`. -/
theorem not_hasHDichotomy_id_sq :
    ¬ HasHDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun t ↦ t ^ 2) (Set.Ici 1) := by
  have h1 : (1 : ℝ) ∈ openRay (0 : WithBot ℝ) := by simp
  rw [hasHDichotomy_Ici_timeRescale_iff isGrowthRate_sq_zero h1]
  have hzero : Real.log ((1 : ℝ) ^ 2) = 0 := by simp
  rw [hzero, show timeRescale (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) isGrowthRate_sq_zero =
    (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) from rfl]
  exact not_hasExpDichotomy_id

end Witnesses

end PaperLib.Dynamics
