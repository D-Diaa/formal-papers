module

public import PaperLib.MeasureTheory.Measure.IdempotentMeasure.Basic

/-!
# Kolokol'tsov–Maslov Representation of Idempotent Measures

This module develops the Kolokol'tsov–Maslov representation theory for idempotent (Maslov) measures
and idempotent probabilities on compact metric spaces, together with the pointwise convergence
topology on the space $I(X)$ of idempotent probabilities on an arbitrary topological space $X$,
all proved under standard Lean axioms.

We construct the space $\overline{C}(X, \mathbb{R})$ of pointwise antitone continuous limits in the
exponential metric on $\mathbb{R}_{\max} = \text{`WithBot ℝ`}$, extend every idempotent measure
$m \in C^*(X, \mathbb{R})$ canonically and maximally to
$\tilde{m} : \overline{C}(X, \mathbb{R}) \to \mathbb{R}_{\max}$ via Dini's theorem, extract its
unique Maslov density $\lambda_m(x) = \tilde{m}(g_x^0)$ via Dirac evaluation, establish the
max-plus semimodule isomorphism $U(X, \mathbb{R}_{\max}) \simeq C^*(X, \mathbb{R})$ and its
normalized restriction $U_0(X, \mathbb{R}_{\max}) \simeq I(X)$, prove the supremal formula for
$\tilde{m}$ on all of $\overline{C}(X, \mathbb{R})$, and characterize the pointwise convergence
topology $\tau_p$ on $I(X)$.

## Main definitions

- `PaperLib.MeasureTheory.AntitoneContinuousLimit`: cone $\overline{C}(X, \mathbb{R})$ of
  pointwise antitone continuous limits in the exponential metric on `WithBot ℝ`.
- `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension`: canonical maximal monotone
  extension $\tilde{m} : \overline{C}(X, \mathbb{R}) \to \mathbb{R}_{\max}$.
- `PaperLib.MeasureTheory.IdempotentMeasure.diracEval`: Dirac evaluation
  $F(a, x) = \tilde{m}(g_x^a)$.
- `PaperLib.MeasureTheory.IdempotentMeasure.sup`,
  `PaperLib.MeasureTheory.IdempotentMeasure.constAdd`,
  `PaperLib.MeasureTheory.IdempotentProb.sup`: pointwise max-plus semimodule operations on
  $C^*(X, \mathbb{R})$ and $I(X)$.
- `PaperLib.MeasureTheory.MaslovDensity`, `PaperLib.MeasureTheory.NormalizedMaslovDensity`,
  `PaperLib.MeasureTheory.MaslovDensity.sup`, `PaperLib.MeasureTheory.MaslovDensity.constAdd`,
  `PaperLib.MeasureTheory.NormalizedMaslovDensity.sup`: bundled (normalized) Maslov densities and
  their pointwise max-plus operations.
- `PaperLib.MeasureTheory.IdempotentMeasure.density`,
  `PaperLib.MeasureTheory.IdempotentProb.density`: canonical (normalized) Maslov density extracted
  via Dirac evaluation.
- `PaperLib.MeasureTheory.maslovDensityEquiv`, `PaperLib.MeasureTheory.maslovProbDensityEquiv`:
  Kolokol'tsov–Maslov bijections $U(X, \mathbb{R}_{\max}) \simeq C^*(X, \mathbb{R})$ and
  $U_0(X, \mathbb{R}_{\max}) \simeq I(X)$.
- `PaperLib.MeasureTheory.IdempotentProb.pointwiseTopology`: pointwise convergence topology
  $\tau_p$ on $I(X)$.

## Main results

- **Antitone limits $\overline{C}(X, \mathbb{R})$**:
  `PaperLib.MeasureTheory.antitoneContinuousLimit_coe`,
  `PaperLib.MeasureTheory.antitoneContinuousLimit_diracDensity`,
  `PaperLib.MeasureTheory.AntitoneContinuousLimit.sup`,
  `PaperLib.MeasureTheory.AntitoneContinuousLimit.const_add`,
  `PaperLib.MeasureTheory.AntitoneContinuousLimit.upperSemicontinuous`,
  `PaperLib.MeasureTheory.AntitoneContinuousLimit.bddAbove`.
- **Monotone extension $\tilde{m}$**:
  `PaperLib.MeasureTheory.IdempotentMeasure.iInf_eq_iInf_of_antitone_tendsto`,
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_eq_iInf`,
  `PaperLib.MeasureTheory.IdempotentMeasure.tendsto_monotoneExtension`,
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_coe`,
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_sup`,
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_const_add`,
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_mono`,
  `PaperLib.MeasureTheory.IdempotentMeasure.le_monotoneExtension_of_extends`.
- **Dirac evaluation & representation**:
  `PaperLib.MeasureTheory.IdempotentMeasure.diracEval_mono`,
  `PaperLib.MeasureTheory.IdempotentMeasure.upperSemicontinuous_diracEval`,
  `PaperLib.MeasureTheory.IdempotentMeasure.diracEval_eq_add_zero`,
  `PaperLib.MeasureTheory.IdempotentMeasure.coe_apply_eq_iSup_diracEval`.
- **Kolokol'tsov–Maslov isomorphism**:
  `PaperLib.MeasureTheory.IdempotentMeasure.isMaslovDensity_density`,
  `PaperLib.MeasureTheory.IdempotentMeasure.coe_apply_eq_idempotentFunctional`,
  `PaperLib.MeasureTheory.IdempotentMeasure.maslovMeasureOfDensity_density`,
  `PaperLib.MeasureTheory.IdempotentMeasure.density_maslovMeasureOfDensity`,
  `PaperLib.MeasureTheory.IdempotentMeasure.existsUnique_density`,
  `PaperLib.MeasureTheory.IdempotentMeasure.density_diracIdempotentMeasure`,
  `PaperLib.MeasureTheory.maslovDensityEquiv_sup`,
  `PaperLib.MeasureTheory.maslovDensityEquiv_constAdd`,
  `PaperLib.MeasureTheory.IdempotentMeasure.density_le_map_zero`,
  `PaperLib.MeasureTheory.IdempotentMeasure.sSup_range_density`,
  `PaperLib.MeasureTheory.IdempotentMeasure.map_zero_eq_zero_iff_sSup_density`,
  `PaperLib.MeasureTheory.IdempotentProb.isNormalizedMaslovDensity_density`,
  `PaperLib.MeasureTheory.IdempotentProb.density_le_zero`,
  `PaperLib.MeasureTheory.IdempotentProb.exists_density_eq_zero`,
  `PaperLib.MeasureTheory.IdempotentProb.coe_apply_eq_idempotentFunctional`,
  `PaperLib.MeasureTheory.IdempotentProb.maslovProbOfDensity_density`,
  `PaperLib.MeasureTheory.IdempotentProb.density_maslovProbOfDensity`,
  `PaperLib.MeasureTheory.IdempotentProb.existsUnique_density`,
  `PaperLib.MeasureTheory.IdempotentProb.density_diracIdempotentProb`,
  `PaperLib.MeasureTheory.maslovProbDensityEquiv_sup`.
- **Supremal formula & pointwise topology**:
  `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension_eq_iSup`,
  `PaperLib.MeasureTheory.IdempotentProb.tendsto_pointwiseTopology_iff`,
  `PaperLib.MeasureTheory.IdempotentProb.isOpen_pointwiseBasic`,
  `PaperLib.MeasureTheory.IdempotentProb.mem_nhds_pointwiseTopology_iff`,
  `PaperLib.MeasureTheory.IdempotentProb.isOpen_pointwiseTopology_iff`,
  `PaperLib.MeasureTheory.IdempotentProb.hasBasis_nhds_pointwiseTopology`,
  `PaperLib.MeasureTheory.IdempotentProb.t2Space_pointwiseTopology`.

## References

- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis as a tool of control theory and optimal
  synthesis. I*, Functional Analysis and Its Applications (1989), `doi:10.1007/bf01078568`.
- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis and its applications*, Kluwer Academic
  Publishers, Dordrecht (1997), ISBN `0-7923-4500-2`.
- V. P. Maslov and S. N. Samborskiĭ, *Idempotent Analysis*, American Mathematical Society,
  Providence (1992), `doi:10.1090/advsov/013`.
- M. Akian, *Densities of idempotent measures and large deviations*, Transactions of the American
  Mathematical Society (1999), `doi:10.1090/s0002-9947-99-02153-4`.
- G. L. Litvinov, *Maslov dequantization, idempotent and tropical mathematics: A brief
  introduction*, Journal of Mathematical Sciences (2007), `doi:10.1007/s10958-007-0450-5`.
- L. Bazylevych, D. Repovš, and M. Zarichnyi, *Spaces of idempotent measures of compact metric
  spaces*, Topology and its Applications (2009), `doi:10.1016/j.topol.2009.04.040`.

## Tags

idempotent measure, Maslov measure, idempotent probability, Kolokol'tsov-Maslov representation,
Maslov density, pointwise topology
-/

public section

open Filter Set Topology

namespace PaperLib.MeasureTheory

/-! ### Private Auxiliary Lemmas -/

section PrivateHelpers

private lemma tendsto_idempotentExpDist_zero_iff {u : ℕ → ℝ} {v : WithBot ℝ} :
    Tendsto (fun n ↦ idempotentExpDist (u n) v) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ Real.exp (u n)) atTop (𝓝 (expWithBot v)) := by
  simpa [idempotentExpDist_def, Real.dist_eq] using
    (tendsto_iff_dist_tendsto_zero (f := fun n ↦ Real.exp (u n)) (a := expWithBot v)).symm

private lemma le_of_forall_lt_coe_le {a b : WithBot ℝ}
    (h : ∀ c : ℝ, b < (c : WithBot ℝ) → a ≤ (c : WithBot ℝ)) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe r =>
    cases b with
    | bot =>
      have h1 := h (r - 1) (WithBot.bot_lt_coe _)
      rw [WithBot.coe_le_coe] at h1; linarith
    | coe s =>
      rw [WithBot.coe_le_coe]
      by_contra hlt; push Not at hlt
      have hmid := h ((r + s) / 2) (WithBot.coe_lt_coe.mpr (by linarith))
      rw [WithBot.coe_le_coe] at hmid; linarith

private lemma exists_lt_of_iInf_lt {u : ℕ → WithBot ℝ} {c : WithBot ℝ}
    (h : (⨅ n, u n) < c) : ∃ n, u n < c := by
  by_contra hall; push Not at hall; exact not_le_of_gt h (le_ciInf hall)

private lemma tendsto_idempotentExpDist_iInf_of_antitone {u : ℕ → ℝ} (hu : Antitone u) :
    Tendsto (fun n ↦ idempotentExpDist (u n) (⨅ k, (u k : WithBot ℝ))) atTop (𝓝 0) := by
  rw [tendsto_idempotentExpDist_zero_iff]
  set L : WithBot ℝ := ⨅ k, (u k : WithBot ℝ)
  cases hL : L with
  | bot =>
    rw [expWithBot_bot]
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun B ↦ ?_)
    obtain ⟨N, hN⟩ := exists_lt_of_iInf_lt (hL ▸ WithBot.bot_lt_coe B)
    rw [WithBot.coe_lt_coe] at hN
    filter_upwards [eventually_ge_atTop N] with n hn using (hu hn).trans hN.le
  | coe r =>
    rw [expWithBot_coe]
    refine (Real.continuous_exp.tendsto r).comp (tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
    · filter_upwards with n
      exact ha.trans_le (WithBot.coe_le_coe.mp (hL ▸ ciInf_le (OrderBot.bddBelow _) n))
    · obtain ⟨N, hN⟩ := exists_lt_of_iInf_lt (hL ▸ WithBot.coe_lt_coe.mpr hb)
      rw [WithBot.coe_lt_coe] at hN
      filter_upwards [eventually_ge_atTop N] with n hn using (hu hn).trans_lt hN

private lemma le_of_antitone_tendstoIdempotentPointwise {X : Type*} [TopologicalSpace X]
    {f : ℕ → C(X, ℝ)} {g : X → WithBot ℝ}
    (hf : Antitone f) (hfg : TendstoIdempotentPointwise f g) (n : ℕ) (x : X) :
    g x ≤ (f n x : WithBot ℝ) := by
  cases hgx : g x with
  | bot => exact bot_le
  | coe r =>
    rw [WithBot.coe_le_coe]
    exact le_of_tendsto ((tendstoIdempotentPointwise_iff.mp hfg).1 x r hgx)
      (eventually_atTop.mpr ⟨n, fun k hk ↦ hf hk x⟩)

private lemma tendstoIdempotentPointwise_sup {X : Type*} [TopologicalSpace X]
    {f₁ f₂ : ℕ → C(X, ℝ)} {g₁ g₂ : X → WithBot ℝ}
    (h₁ : TendstoIdempotentPointwise f₁ g₁) (h₂ : TendstoIdempotentPointwise f₂ g₂) :
    TendstoIdempotentPointwise (fun n ↦ f₁ n ⊔ f₂ n) (g₁ ⊔ g₂) := by
  rw [tendstoIdempotentPointwise_def]
  intro x
  rw [tendsto_idempotentExpDist_zero_iff]
  have h1 := tendsto_idempotentExpDist_zero_iff.mp (tendstoIdempotentPointwise_def f₁ g₁ ▸ h₁ <| x)
  have h2 := tendsto_idempotentExpDist_zero_iff.mp (tendstoIdempotentPointwise_def f₂ g₂ ▸ h₂ <| x)
  have hcongr : Tendsto (fun n ↦ Real.exp ((f₁ n ⊔ f₂ n) x)) atTop
      (𝓝 (max (expWithBot (g₁ x)) (expWithBot (g₂ x)))) :=
    (h1.max h2).congr fun n ↦ by
      simp [ContinuousMap.sup_apply, Monotone.map_max Real.exp_monotone]
  simpa [Pi.sup_apply, expWithBot_max] using hcongr

private lemma tendstoIdempotentPointwise_const_add {X : Type*} [TopologicalSpace X]
    {f : ℕ → C(X, ℝ)} {g : X → WithBot ℝ}
    (h : TendstoIdempotentPointwise f g) (a : ℝ) :
    TendstoIdempotentPointwise (fun n ↦ continuousConstAdd a (f n))
      (fun x ↦ (a : WithBot ℝ) + g x) := by
  rw [tendstoIdempotentPointwise_def]
  intro x
  rw [tendsto_idempotentExpDist_zero_iff]
  have h1 := tendsto_idempotentExpDist_zero_iff.mp (tendstoIdempotentPointwise_def f g ▸ h <| x)
  simpa [continuousConstAdd_apply, Real.exp_add, expWithBot_add] using h1.const_mul (Real.exp a)

private lemma max_add_withBot (a b c : WithBot ℝ) :
    max a b + c = max (a + c) (b + c) := by
  cases a with
  | bot => cases b <;> cases c <;> simp
  | coe r =>
    cases b with
    | bot => cases c <;> simp
    | coe s =>
      cases c with
      | bot => simp
      | coe t =>
        simp only [← WithBot.coe_max, ← WithBot.coe_add, max_add_add_right]

end PrivateHelpers

/-! ### Section 1: Antitone Continuous Limits $\overline{C}(X, \mathbb{R})$ -/

section AntitoneContinuousLimits

variable {X : Type*} [TopologicalSpace X]

/-- Predicate characterizing the cone $\overline{C}(X, \mathbb{R})$ of functions
$g : X \to \mathbb{R}_{\max}$ obtainable as pointwise antitone limits (in the exponential metric
on $\mathbb{R}_{\max}$) of continuous real-valued functions $f_n \in C(X, \mathbb{R})$. -/
def AntitoneContinuousLimit (g : X → WithBot ℝ) : Prop :=
  ∃ f : ℕ → C(X, ℝ), Antitone f ∧ TendstoIdempotentPointwise f g

/-- Definitional unfolding of `PaperLib.MeasureTheory.AntitoneContinuousLimit`. -/
lemma antitoneContinuousLimit_def (g : X → WithBot ℝ) :
    AntitoneContinuousLimit g =
      (∃ f : ℕ → C(X, ℝ), Antitone f ∧ TendstoIdempotentPointwise f g) := by rfl

@[grind =]
lemma antitoneContinuousLimit_iff {g : X → WithBot ℝ} :
    AntitoneContinuousLimit g ↔
      ∃ f : ℕ → C(X, ℝ), Antitone f ∧ TendstoIdempotentPointwise f g := by rfl

/-- Every continuous real-valued function $h \in C(X, \mathbb{R})$ lies in
$\overline{C}(X, \mathbb{R})$ via the constant approximating sequence. -/
theorem antitoneContinuousLimit_coe (h : C(X, ℝ)) :
    AntitoneContinuousLimit (fun x ↦ (h x : WithBot ℝ)) :=
  ⟨fun _ ↦ h, antitone_const, by rw [tendstoIdempotentPointwise_def]; intro x; simp⟩

/-- On a metric space $X$, every max-plus Dirac density $g_x^a$ belongs to
$\overline{C}(X, \mathbb{R})$. -/
theorem antitoneContinuousLimit_diracDensity {Y : Type*} [MetricSpace Y] (a : ℝ) (x : Y) :
    AntitoneContinuousLimit (diracDensity a x) :=
  ⟨diracApprox a x, antitone_diracApprox a x, tendstoIdempotentPointwise_diracApprox a x⟩

/-- $\overline{C}(X, \mathbb{R})$ is closed under pointwise binary suprema ($\oplus$). -/
theorem AntitoneContinuousLimit.sup {g₁ g₂ : X → WithBot ℝ}
    (hg₁ : AntitoneContinuousLimit g₁) (hg₂ : AntitoneContinuousLimit g₂) :
    AntitoneContinuousLimit (g₁ ⊔ g₂) := by
  obtain ⟨f₁, hf₁, hlim₁⟩ := antitoneContinuousLimit_iff.mp hg₁
  obtain ⟨f₂, hf₂, hlim₂⟩ := antitoneContinuousLimit_iff.mp hg₂
  exact ⟨fun n ↦ f₁ n ⊔ f₂ n, fun m n hmn x ↦ max_le_max (hf₁ hmn x) (hf₂ hmn x),
    tendstoIdempotentPointwise_sup hlim₁ hlim₂⟩

/-- $\overline{C}(X, \mathbb{R})$ is closed under max-plus scalar shifts $a \odot g$. -/
theorem AntitoneContinuousLimit.const_add {g : X → WithBot ℝ}
    (hg : AntitoneContinuousLimit g) (a : ℝ) :
    AntitoneContinuousLimit (fun x ↦ (a : WithBot ℝ) + g x) := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  exact ⟨fun n ↦ continuousConstAdd a (f n), fun m n hmn x ↦ by
      simp only [ContinuousMap.toFun_eq_coe, continuousConstAdd_apply]
      exact add_le_add_right (hf hmn x) a,
    tendstoIdempotentPointwise_const_add hlim a⟩

/-- Every function in $\overline{C}(X, \mathbb{R})$ is upper semicontinuous into `WithBot ℝ`. -/
theorem AntitoneContinuousLimit.upperSemicontinuous {g : X → WithBot ℝ}
    (hg : AntitoneContinuousLimit g) : UpperSemicontinuous g := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  cases c with
  | bot => convert isOpen_empty; ext x; simp
  | coe r =>
    have heq : g ⁻¹' Iio (r : WithBot ℝ) = ⋃ n : ℕ, (f n) ⁻¹' Iio r := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_iUnion]
      refine ⟨fun hgx ↦ ?_, fun ⟨n, hn⟩ ↦
        (le_of_antitone_tendstoIdempotentPointwise hf hlim n x).trans_lt
          (WithBot.coe_lt_coe.mpr hn)⟩
      cases hval : g x with
      | bot =>
        obtain ⟨n, hn⟩ := (tendsto_atBot.mp ((tendstoIdempotentPointwise_iff.mp hlim).2 x hval)
          (r - 1)).exists
        exact ⟨n, by linarith⟩
      | coe s =>
        rw [hval, WithBot.coe_lt_coe] at hgx
        exact (((tendstoIdempotentPointwise_iff.mp hlim).1 x s hval).eventually
          (Iio_mem_nhds hgx)).exists
    rw [heq]
    exact isOpen_iUnion fun n ↦ isOpen_Iio.preimage (f n).continuous

/-- On a compact space, every function in $\overline{C}(X, \mathbb{R})$ has bounded-above range. -/
theorem AntitoneContinuousLimit.bddAbove [CompactSpace X] {g : X → WithBot ℝ}
    (hg : AntitoneContinuousLimit g) : BddAbove (Set.range g) := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  refine ⟨(‖f 0‖ : WithBot ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_of_antitone_tendstoIdempotentPointwise hf hlim 0 x).trans
    (WithBot.coe_le_coe.mpr (ContinuousMap.apply_le_norm (f 0) x))

end AntitoneContinuousLimits

/-! ### Section 2: Monotone Extension $\tilde{m}$ on $\overline{C}(X, \mathbb{R})$ -/

namespace IdempotentMeasure

section MonotoneExtensionDef

variable {X : Type*} [TopologicalSpace X]

/-- Canonical monotone extension $\tilde{m}(g) = \inf_n m(f_n) \in \mathbb{R}_{\max}$ of an
idempotent measure $m \in C^*(X, \mathbb{R})$ to $g \in \overline{C}(X, \mathbb{R})$ (independent
of the chosen antitone continuous approximating sequence on compact spaces). -/
noncomputable def monotoneExtension (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g) : WithBot ℝ :=
  ⨅ n, (m ((antitoneContinuousLimit_iff.mp hg).choose n) : WithBot ℝ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentMeasure.monotoneExtension`. -/
lemma monotoneExtension_def (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g) :
    m.monotoneExtension hg =
      ⨅ n, (m ((antitoneContinuousLimit_iff.mp hg).choose n) : WithBot ℝ) := by rfl

end MonotoneExtensionDef

section MonotoneExtension

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma iInf_le_iInf_of_antitone_tendsto (m : IdempotentMeasure X)
    {f₁ f₂ : ℕ → C(X, ℝ)} {g₁ g₂ : X → WithBot ℝ}
    (hf₁ : Antitone f₁) (hlim₁ : TendstoIdempotentPointwise f₁ g₁)
    (hf₂ : Antitone f₂) (hlim₂ : TendstoIdempotentPointwise f₂ g₂)
    (hle : g₁ ≤ g₂) :
    (⨅ n, (m (f₁ n) : WithBot ℝ)) ≤ (⨅ n, (m (f₂ n) : WithBot ℝ)) := by
  refine le_ciInf fun k ↦ ?_
  let h : ℕ → C(X, ℝ) := fun n ↦ f₁ n ⊔ f₂ k
  have hh_anti : Antitone h := fun i j hij x ↦ max_le_max (hf₁ hij x) le_rfl
  have hh_pt : ∀ x, Tendsto (fun n ↦ h n x) atTop (𝓝 (f₂ k x)) := by
    intro x
    have hgx_le : g₁ x ≤ (f₂ k x : WithBot ℝ) :=
      (hle x).trans (le_of_antitone_tendstoIdempotentPointwise hf₂ hlim₂ k x)
    cases hgx : g₁ x with
    | bot =>
      have hev : (fun n ↦ h n x) =ᶠ[atTop] (fun _ ↦ f₂ k x) := by
        filter_upwards [tendsto_atBot.mp ((tendstoIdempotentPointwise_iff.mp hlim₁).2 x hgx)
          (f₂ k x)] with n hn using max_eq_right hn
      exact tendsto_const_nhds.congr' hev.symm
    | coe r =>
      rw [hgx, WithBot.coe_le_coe] at hgx_le
      simpa [h, ContinuousMap.sup_apply, max_eq_right hgx_le] using
        ((tendstoIdempotentPointwise_iff.mp hlim₁).1 x r hgx).max
          (tendsto_const_nhds (x := f₂ k x))
  have hm_lim : Tendsto (fun n ↦ m (h n)) atTop (𝓝 (m (f₂ k))) :=
    (m.continuous.tendsto (f₂ k)).comp (tendsto_atTop_of_antitone_tendsto_continuous hh_anti hh_pt)
  set L : WithBot ℝ := ⨅ n, (m (f₁ n) : WithBot ℝ)
  cases hL : L with
  | bot => exact bot_le
  | coe r =>
    rw [WithBot.coe_le_coe]
    refine ge_of_tendsto' hm_lim fun n ↦ ?_
    have h1 : r ≤ m (f₁ n) := WithBot.coe_le_coe.mp (hL ▸ ciInf_le (OrderBot.bddBelow _) n)
    exact h1.trans (m.monotone (le_sup_left : f₁ n ≤ f₁ n ⊔ f₂ k))

/-- Sequence independence of the monotone extension: any two antitone continuous approximations
of $g \in \overline{C}(X, \mathbb{R})$ yield the same infimum in `WithBot ℝ`. -/
theorem iInf_eq_iInf_of_antitone_tendsto (m : IdempotentMeasure X)
    {f f' : ℕ → C(X, ℝ)} {g : X → WithBot ℝ}
    (hf : Antitone f) (hlim : TendstoIdempotentPointwise f g)
    (hf' : Antitone f') (hlim' : TendstoIdempotentPointwise f' g) :
    (⨅ n, (m (f n) : WithBot ℝ)) = (⨅ n, (m (f' n) : WithBot ℝ)) :=
  le_antisymm
    (m.iInf_le_iInf_of_antitone_tendsto hf hlim hf' hlim' le_rfl)
    (m.iInf_le_iInf_of_antitone_tendsto hf' hlim' hf hlim le_rfl)

/-- The monotone extension $\tilde{m}(g)$ equals $\inf_n m(f_n)$ for every antitone sequence
$f : \mathbb{N} \to C(X, \mathbb{R})$ converging pointwise to $g$ in the exponential metric. -/
theorem monotoneExtension_eq_iInf (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g)
    {f : ℕ → C(X, ℝ)} (hf : Antitone f) (hlim : TendstoIdempotentPointwise f g) :
    m.monotoneExtension hg = ⨅ n, (m (f n) : WithBot ℝ) := by
  have hspec := (antitoneContinuousLimit_iff.mp hg).choose_spec
  exact m.iInf_eq_iInf_of_antitone_tendsto hspec.1 hspec.2 hf hlim

/-- For any antitone approximating sequence $f_n \to g$, $m(f_n)$ converges to $\tilde{m}(g)$ in
the exponential metric on $\mathbb{R}_{\max}$. -/
theorem tendsto_monotoneExtension (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g)
    {f : ℕ → C(X, ℝ)} (hf : Antitone f) (hlim : TendstoIdempotentPointwise f g) :
    Tendsto (fun n ↦ idempotentExpDist (m (f n)) (m.monotoneExtension hg)) atTop (𝓝 0) := by
  rw [m.monotoneExtension_eq_iInf hg hf hlim]
  exact tendsto_idempotentExpDist_iInf_of_antitone (fun i j hij ↦ m.monotone (hf hij))

/-- The monotone extension agrees with $m$ on $C(X, \mathbb{R})$. -/
@[simp]
theorem monotoneExtension_coe (m : IdempotentMeasure X) (h : C(X, ℝ)) :
    m.monotoneExtension (antitoneContinuousLimit_coe h) = (m h : WithBot ℝ) := by
  rw [m.monotoneExtension_eq_iInf (antitoneContinuousLimit_coe h)
    (f := fun _ ↦ h) antitone_const (by rw [tendstoIdempotentPointwise_def]; intro x; simp)]
  exact ciInf_const

/-- The monotone extension preserves binary pointwise suprema ($\oplus$) on
$\overline{C}(X, \mathbb{R})$. -/
theorem monotoneExtension_sup (m : IdempotentMeasure X)
    {g₁ g₂ : X → WithBot ℝ} (hg₁ : AntitoneContinuousLimit g₁)
    (hg₂ : AntitoneContinuousLimit g₂) :
    m.monotoneExtension (hg₁.sup hg₂) =
      m.monotoneExtension hg₁ ⊔ m.monotoneExtension hg₂ := by
  obtain ⟨f₁, hf₁, hlim₁⟩ := antitoneContinuousLimit_iff.mp hg₁
  obtain ⟨f₂, hf₂, hlim₂⟩ := antitoneContinuousLimit_iff.mp hg₂
  have hf_anti : Antitone (fun n ↦ f₁ n ⊔ f₂ n) :=
    fun i j hij x ↦ max_le_max (hf₁ hij x) (hf₂ hij x)
  have hL := tendsto_idempotentExpDist_zero_iff.mp
    (m.tendsto_monotoneExtension (hg₁.sup hg₂) hf_anti
      (tendstoIdempotentPointwise_sup hlim₁ hlim₂))
  have h1 := tendsto_idempotentExpDist_zero_iff.mp (m.tendsto_monotoneExtension hg₁ hf₁ hlim₁)
  have h2 := tendsto_idempotentExpDist_zero_iff.mp (m.tendsto_monotoneExtension hg₂ hf₂ hlim₂)
  have hR : Tendsto (fun n ↦ Real.exp (m (f₁ n ⊔ f₂ n))) atTop
      (𝓝 (expWithBot (m.monotoneExtension hg₁ ⊔ m.monotoneExtension hg₂))) := by
    have hcongr : Tendsto (fun n ↦ Real.exp (m (f₁ n ⊔ f₂ n))) atTop
        (𝓝 (max (expWithBot (m.monotoneExtension hg₁))
          (expWithBot (m.monotoneExtension hg₂)))) :=
      (h1.max h2).congr fun n ↦ by simp [m.map_sup, Monotone.map_max Real.exp_monotone]
    simpa [expWithBot_max] using hcongr
  exact expWithBot_injective (tendsto_nhds_unique hL hR)

/-- The monotone extension is max-plus homogeneous on $\overline{C}(X, \mathbb{R})$:
$\tilde{m}(a \odot g) = a \odot \tilde{m}(g)$. -/
theorem monotoneExtension_const_add (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g) (a : ℝ) :
    m.monotoneExtension (hg.const_add a) = (a : WithBot ℝ) + m.monotoneExtension hg := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  have hf_anti : Antitone (fun n ↦ continuousConstAdd a (f n)) := by
    intro i j hij x
    simp only [ContinuousMap.toFun_eq_coe, continuousConstAdd_apply]
    exact add_le_add_right (hf hij x) a
  have hL := tendsto_idempotentExpDist_zero_iff.mp
    (m.tendsto_monotoneExtension (hg.const_add a) hf_anti
      (tendstoIdempotentPointwise_const_add hlim a))
  have h1 := tendsto_idempotentExpDist_zero_iff.mp (m.tendsto_monotoneExtension hg hf hlim)
  have hR : Tendsto (fun n ↦ Real.exp (m (continuousConstAdd a (f n)))) atTop
      (𝓝 (expWithBot ((a : WithBot ℝ) + m.monotoneExtension hg))) := by
    simpa [m.map_const_add, Real.exp_add, expWithBot_add] using h1.const_mul (Real.exp a)
  exact expWithBot_injective (tendsto_nhds_unique hL hR)

/-- Order preservation of the monotone extension on $\overline{C}(X, \mathbb{R})$. -/
theorem monotoneExtension_mono (m : IdempotentMeasure X)
    {g₁ g₂ : X → WithBot ℝ} (hg₁ : AntitoneContinuousLimit g₁)
    (hg₂ : AntitoneContinuousLimit g₂) (hle : g₁ ≤ g₂) :
    m.monotoneExtension hg₁ ≤ m.monotoneExtension hg₂ := by
  obtain ⟨f₁, hf₁, hlim₁⟩ := antitoneContinuousLimit_iff.mp hg₁
  obtain ⟨f₂, hf₂, hlim₂⟩ := antitoneContinuousLimit_iff.mp hg₂
  rw [m.monotoneExtension_eq_iInf hg₁ hf₁ hlim₁, m.monotoneExtension_eq_iInf hg₂ hf₂ hlim₂]
  exact m.iInf_le_iInf_of_antitone_tendsto hf₁ hlim₁ hf₂ hlim₂ hle

/-- Maximality of the monotone extension $\tilde{m}$: any max-plus additive functional $\bar{m}$
defined on a set $C \supseteq C(X, \mathbb{R})$ extending $m$ on $C(X, \mathbb{R})$ satisfies
$\bar{m}(g) \le \tilde{m}(g)$ for every $g \in C \cap \overline{C}(X, \mathbb{R})$. -/
theorem le_monotoneExtension_of_extends (m : IdempotentMeasure X)
    {C : Set (X → WithBot ℝ)} {mBar : (X → WithBot ℝ) → WithBot ℝ}
    (hC_coe : ∀ h : C(X, ℝ), (fun x ↦ (h x : WithBot ℝ)) ∈ C)
    (hmBar_coe : ∀ h : C(X, ℝ), mBar (fun x ↦ (h x : WithBot ℝ)) = (m h : WithBot ℝ))
    (hmBar_sup : ∀ g₁ ∈ C, ∀ g₂ ∈ C, mBar (g₁ ⊔ g₂) = mBar g₁ ⊔ mBar g₂)
    {g : X → WithBot ℝ} (hgC : g ∈ C) (hg : AntitoneContinuousLimit g) :
    mBar g ≤ m.monotoneExtension hg := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  rw [m.monotoneExtension_eq_iInf hg hf hlim]
  refine le_ciInf fun n ↦ ?_
  have hsup : g ⊔ (fun x ↦ (f n x : WithBot ℝ)) = fun x ↦ (f n x : WithBot ℝ) :=
    sup_eq_right.mpr fun x ↦ le_of_antitone_tendstoIdempotentPointwise hf hlim n x
  calc
    mBar g ≤ mBar g ⊔ mBar (fun x ↦ (f n x : WithBot ℝ)) := le_sup_left
    _ = mBar (g ⊔ fun x ↦ (f n x : WithBot ℝ)) := (hmBar_sup g hgC _ (hC_coe (f n))).symm
    _ = (m (f n) : WithBot ℝ) := by rw [hsup, hmBar_coe]

end MonotoneExtension

/-! ### Section 3: Dirac Evaluation $F(a, x) = \tilde{m}(g_x^a)$ and Supremal Representation -/

section DiracEvalDef

variable {X : Type*} [MetricSpace X]

/-- Dirac evaluation $F(a, x) = \tilde{m}(g_x^a) \in \mathbb{R}_{\max}$ of an idempotent measure
$m \in C^*(X, \mathbb{R})$ on the max-plus Dirac density $g_x^a$. -/
noncomputable def diracEval (m : IdempotentMeasure X) (a : ℝ) (x : X) : WithBot ℝ :=
  m.monotoneExtension (antitoneContinuousLimit_diracDensity a x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentMeasure.diracEval`. -/
lemma diracEval_def (m : IdempotentMeasure X) (a : ℝ) (x : X) :
    m.diracEval a x = m.monotoneExtension (antitoneContinuousLimit_diracDensity a x) := by rfl

end DiracEvalDef

section DiracEval

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Expression of `diracEval` as the infimum over the standard continuous Dirac approximations. -/
lemma diracEval_eq_iInf (m : IdempotentMeasure X) (a : ℝ) (x : X) :
    m.diracEval a x = ⨅ n, (m (diracApprox a x n) : WithBot ℝ) :=
  m.monotoneExtension_eq_iInf (antitoneContinuousLimit_diracDensity a x)
    (antitone_diracApprox a x) (tendstoIdempotentPointwise_diracApprox a x)

/-- For fixed $x \in X$, $a \mapsto F(a, x) = \tilde{m}(g_x^a)$ is monotone nondecreasing. -/
theorem diracEval_mono (m : IdempotentMeasure X) (x : X) :
    Monotone (fun a ↦ m.diracEval a x) := by
  intro a b hab
  dsimp only
  rw [diracEval_def, diracEval_def]
  refine m.monotoneExtension_mono _ _ fun y ↦ ?_
  classical
  by_cases hy : y = x
  · subst hy; simpa [diracDensity_self] using hab
  · simp [diracDensity_of_ne _ hy]

/-- Max-plus homogeneity of Dirac evaluation: $F(a, x) = a \odot F(0, x)$. -/
theorem diracEval_eq_add_zero (m : IdempotentMeasure X) (a : ℝ) (x : X) :
    m.diracEval a x = (a : WithBot ℝ) + m.diracEval 0 x := by
  have hfun : diracDensity a x = fun y ↦ (a : WithBot ℝ) + diracDensity 0 x y :=
    funext (diracDensity_eq_add_zero a x)
  have h1 : m.diracEval a x =
      m.monotoneExtension ((antitoneContinuousLimit_diracDensity 0 x).const_add a) := by
    simp only [diracEval_def, hfun]
  rw [h1, m.monotoneExtension_const_add, diracEval_def]

/-- For every $a \in \mathbb{R}$, $x \mapsto F(a, x) = \tilde{m}(g_x^a)$ is upper semicontinuous
on $X$. -/
theorem upperSemicontinuous_diracEval (m : IdempotentMeasure X) (a : ℝ) :
    UpperSemicontinuous (fun x ↦ m.diracEval a x) := by
  intro x₀ c hc
  dsimp only at hc
  rw [m.diracEval_eq_iInf] at hc
  obtain ⟨n, hn⟩ := exists_lt_of_iInf_lt hc
  filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] with y hy
  have hle : diracDensity a y ≤ fun z ↦ (diracApprox a x₀ n z : WithBot ℝ) := by
    intro z; classical
    dsimp only
    by_cases hz : z = y
    · subst hz; rw [diracDensity_self, diracApprox_eq_of_dist_le a (Metric.mem_ball.mp hy).le]
    · rw [diracDensity_of_ne a hz]; exact bot_le
  have hbound : m.diracEval a y ≤ (m (diracApprox a x₀ n) : WithBot ℝ) := by
    rw [diracEval_def, ← m.monotoneExtension_coe (diracApprox a x₀ n)]
    exact m.monotoneExtension_mono _ _ hle
  exact hbound.trans_lt hn

/-- Supremal representation via Dirac evaluation: for every $h \in C(X, \mathbb{R})$,
$m(h) = \bigoplus_{x \in X} \tilde{m}(g_x^{h(x)})$. -/
theorem coe_apply_eq_iSup_diracEval (m : IdempotentMeasure X) (h : C(X, ℝ)) :
    (m h : WithBot ℝ) = ⨆ x : X, m.diracEval (h x) x := by
  have : Nonempty X := m.nonempty
  have hpoint : ∀ x : X, m.diracEval (h x) x ≤ (m h : WithBot ℝ) := by
    intro x
    have hle : diracDensity (h x) x ≤ fun y ↦ (h y : WithBot ℝ) := by
      intro y; classical
      by_cases hy : y = x
      · subst hy; simp
      · rw [diracDensity_of_ne _ hy]; exact bot_le
    rw [diracEval_def, ← m.monotoneExtension_coe h]
    exact m.monotoneExtension_mono _ _ hle
  have hbdd : BddAbove (Set.range fun x : X ↦ m.diracEval (h x) x) :=
    ⟨(m h : WithBot ℝ), by rintro _ ⟨x, rfl⟩; exact hpoint x⟩
  refine le_antisymm (le_of_forall_lt_coe_le fun c hc ↦ ?_) (ciSup_le hpoint)
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      (⨆ x : X, m.diracEval (h x) x) < ((c - ε : ℝ) : WithBot ℝ) := by
    cases hS : (⨆ x : X, m.diracEval (h x) x) with
    | bot => exact ⟨1, zero_lt_one, WithBot.bot_lt_coe _⟩
    | coe s =>
      rw [hS, WithBot.coe_lt_coe] at hc
      exact ⟨(c - s) / 2, by linarith, WithBot.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨ε, hε, hSlt⟩ := hex_eps
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  have hchoice : ∀ x : X, ∃ N : ℕ, 1 / (N + 1 : ℝ) < δ ∧
      m (diracApprox (h x) x N) < c - ε := by
    intro x
    have hxlt : m.diracEval (h x) x < ((c - ε : ℝ) : WithBot ℝ) :=
      (le_ciSup hbdd x).trans_lt hSlt
    rw [m.diracEval_eq_iInf] at hxlt
    obtain ⟨n, hn⟩ := exists_lt_of_iInf_lt hxlt
    rw [WithBot.coe_lt_coe] at hn
    refine ⟨max n N₀, ?_,
      (m.monotone (antitone_diracApprox (h x) x (le_max_left n N₀))).trans_lt hn⟩
    have hN₀_le : (N₀ : ℝ) < (max n N₀ : ℕ) + 1 := by
      have h1 : (N₀ : ℝ) ≤ (max n N₀ : ℕ) := Nat.cast_le.mpr (le_max_right n N₀)
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (max n N₀ : ℕ) + 1)]
    have hmul : 1 < δ * (N₀ : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hN₀]
    nlinarith
  choose N hN_rad hN_val using hchoice
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (1 / (N x + 1 : ℝ))) (fun _ ↦ Metric.isOpen_ball)
    fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by positivity)⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨y₀⟩ := m.nonempty
    obtain ⟨x, hx, _⟩ := by simpa only [mem_iUnion] using ht_cover (mem_univ y₀)
    exact ⟨x, hx⟩
  let φ : X → C(X, ℝ) := fun x ↦ continuousConstAdd ε (diracApprox (h x) x (N x))
  have hh_le : h ≤ t.sup' ht_ne φ := by
    intro y
    obtain ⟨x, hx, hyx⟩ := by simpa only [mem_iUnion] using ht_cover (mem_univ y)
    have habs : |h y - h x| < ε := by
      simpa [Real.dist_eq] using hδ_bound ((Metric.mem_ball.mp hyx).trans (hN_rad x))
    have hφx : h y ≤ φ x y := by
      dsimp only [φ]
      rw [continuousConstAdd_apply, diracApprox_eq_of_dist_le (h x) (Metric.mem_ball.mp hyx).le]
      linarith [(abs_lt.mp habs).2]
    exact hφx.trans ((Finset.le_sup' φ hx) y)
  refine WithBot.coe_le_coe.mpr (calc
    m h ≤ m (t.sup' ht_ne φ) := m.monotone hh_le
    _ = t.sup' ht_ne (fun x ↦ m (φ x)) := m.map_finset_sup' ht_ne φ
    _ ≤ c := Finset.sup'_le ht_ne _ fun x _ ↦ by
      dsimp only [φ]
      rw [m.map_const_add]
      linarith [hN_val x])

end DiracEval

end IdempotentMeasure

/-! ### Section 4: Max-Plus Semimodule Operations, Density Spaces, and Representation -/

namespace IdempotentMeasure

section SemimoduleOps

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise max-plus sum $(m_1 \oplus m_2)(h) = \max(m_1(h), m_2(h))$ of idempotent measures. -/
def sup (m₁ m₂ : IdempotentMeasure X) : IdempotentMeasure X where
  toFun h := max (m₁ h) (m₂ h)
  map_const_add' a f := by simp [add_max]
  map_sup' f g := by simp [max_max_max_comm]

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentMeasure.sup`. -/
lemma sup_def (m₁ m₂ : IdempotentMeasure X) :
    (m₁.sup m₂ : C(X, ℝ) → ℝ) = fun h ↦ max (m₁ h) (m₂ h) := by rfl

/-- `Max` (pointwise max-plus addition $\oplus$) on `IdempotentMeasure X`. -/
instance instMax : Max (IdempotentMeasure X) where
  max := IdempotentMeasure.sup

@[simp, grind =]
lemma sup_apply (m₁ m₂ : IdempotentMeasure X) (h : C(X, ℝ)) :
    (m₁ ⊔ m₂) h = max (m₁ h) (m₂ h) := by rfl

/-- Max-plus scalar multiplication $(a \odot m)(h) = a + m(h)$ on `IdempotentMeasure X`. -/
def constAdd (a : ℝ) (m : IdempotentMeasure X) : IdempotentMeasure X where
  toFun h := a + m h
  map_const_add' b f := by simp [add_left_comm]
  map_sup' f g := by simp [add_max]

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentMeasure.constAdd`. -/
lemma constAdd_def (a : ℝ) (m : IdempotentMeasure X) :
    (constAdd a m : C(X, ℝ) → ℝ) = fun h ↦ a + m h := by rfl

@[simp, grind =]
lemma constAdd_apply (a : ℝ) (m : IdempotentMeasure X) (h : C(X, ℝ)) :
    constAdd a m h = a + m h := by rfl

end SemimoduleOps

end IdempotentMeasure

namespace IdempotentProb

section SemimoduleOps

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise max-plus sum $(\mu_1 \oplus \mu_2)(h) = \max(\mu_1(h), \mu_2(h))$ of idempotent
probabilities. -/
def sup (μ₁ μ₂ : IdempotentProb X) : IdempotentProb X where
  toIdempotentMeasure := μ₁.toIdempotentMeasure ⊔ μ₂.toIdempotentMeasure
  map_zero' := by change max (μ₁ 0) (μ₂ 0) = 0; simp

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentProb.sup`. -/
lemma sup_def (μ₁ μ₂ : IdempotentProb X) :
    (μ₁.sup μ₂ : C(X, ℝ) → ℝ) = fun h ↦ max (μ₁ h) (μ₂ h) := by rfl

/-- `Max` (pointwise max-plus addition $\oplus$) on `IdempotentProb X`. -/
instance instMax : Max (IdempotentProb X) where
  max := IdempotentProb.sup

@[simp, grind =]
lemma toIdempotentMeasure_sup (μ₁ μ₂ : IdempotentProb X) :
    (μ₁ ⊔ μ₂).toIdempotentMeasure = μ₁.toIdempotentMeasure ⊔ μ₂.toIdempotentMeasure := by rfl

@[simp, grind =]
lemma sup_apply (μ₁ μ₂ : IdempotentProb X) (h : C(X, ℝ)) :
    (μ₁ ⊔ μ₂) h = max (μ₁ h) (μ₂ h) := by rfl

end SemimoduleOps

end IdempotentProb

section MaslovDensityTypes

/-- Bundled Maslov density $\lambda \in U(X, \mathbb{R}_{\max})$ on a topological space $X$: an
upper semicontinuous function $X \to \mathbb{R}_{\max}$ with nonempty idempotent support. -/
structure MaslovDensity (X : Type*) [TopologicalSpace X] where
  /-- Underlying density function $X \to \mathbb{R}_{\max}$. -/
  toFun : X → WithBot ℝ
  /-- Upper semicontinuity and nonempty idempotent support. -/
  isMaslovDensity' : IsMaslovDensity toFun

/-- Bundled normalized Maslov density $\lambda \in U_0(X, \mathbb{R}_{\max})$ on a topological
space $X$: a Maslov density satisfying $\bigoplus_{x \in X} \lambda(x) = 0$. -/
structure NormalizedMaslovDensity (X : Type*) [TopologicalSpace X] extends MaslovDensity X where
  /-- Normalization $\bigoplus_{x \in X} \lambda(x) = 0$. -/
  sSup_range_eq_zero' : sSup (Set.range toFun) = 0

end MaslovDensityTypes

namespace MaslovDensity

section BasicAPI

variable {X : Type*} [TopologicalSpace X]

/-- Function-like coercion instance for `MaslovDensity`. -/
instance instFunLike : FunLike (MaslovDensity X) X (WithBot ℝ) where
  coe := MaslovDensity.toFun
  coe_injective lam₁ lam₂ h := by cases lam₁; cases lam₂; congr

@[simp, grind =]
lemma toFun_eq_coe (lam : MaslovDensity X) : lam.toFun = ⇑lam := by rfl

@[simp, grind =]
lemma coe_mk (f : X → WithBot ℝ) (hf : IsMaslovDensity f) :
    ⇑(⟨f, hf⟩ : MaslovDensity X) = f := by rfl

/-- Two Maslov densities are equal if and only if they agree pointwise on $X$. -/
@[ext]
lemma ext {lam₁ lam₂ : MaslovDensity X} (h : ∀ x : X, lam₁ x = lam₂ x) : lam₁ = lam₂ :=
  DFunLike.ext lam₁ lam₂ h

/-- Every bundled `MaslovDensity` satisfies `IsMaslovDensity`. -/
lemma isMaslovDensity (lam : MaslovDensity X) : IsMaslovDensity (lam : X → WithBot ℝ) :=
  lam.isMaslovDensity'

/-- Pointwise max-plus sum $(\lambda_1 \oplus \lambda_2)(x) = \max(\lambda_1(x), \lambda_2(x))$
in $U(X, \mathbb{R}_{\max})$. -/
def sup (lam₁ lam₂ : MaslovDensity X) : MaslovDensity X where
  toFun x := max (lam₁ x) (lam₂ x)
  isMaslovDensity' := isMaslovDensity_iff.mpr <| by
    refine ⟨fun x₀ c hc ↦ ?_, ?_⟩
    · dsimp only at hc ⊢
      rw [max_lt_iff] at hc
      filter_upwards [lam₁.isMaslovDensity'.upperSemicontinuous x₀ c hc.1,
        lam₂.isMaslovDensity'.upperSemicontinuous x₀ c hc.2] with x hx₁ hx₂ using
        max_lt hx₁ hx₂
    · obtain ⟨x₀, hx₀⟩ := lam₁.isMaslovDensity'.nonempty_idempotentSupport
      rw [mem_idempotentSupport] at hx₀
      refine ⟨x₀, mem_idempotentSupport.mpr fun hbot ↦ ?_⟩
      exact hx₀ (le_bot_iff.mp (hbot ▸ le_max_left (lam₁ x₀) (lam₂ x₀)))

/-- Definitional unfolding of `PaperLib.MeasureTheory.MaslovDensity.sup`. -/
lemma sup_def (lam₁ lam₂ : MaslovDensity X) :
    (lam₁.sup lam₂ : X → WithBot ℝ) = fun x ↦ max (lam₁ x) (lam₂ x) := by rfl

/-- `Max` (pointwise max-plus addition $\oplus$) on `MaslovDensity X`. -/
instance instMax : Max (MaslovDensity X) where
  max := MaslovDensity.sup

@[simp, grind =]
lemma sup_apply (lam₁ lam₂ : MaslovDensity X) (x : X) :
    (lam₁ ⊔ lam₂) x = max (lam₁ x) (lam₂ x) := by rfl

/-- Max-plus scalar multiplication $(a \odot \lambda)(x) = a + \lambda(x)$ on
`MaslovDensity X`. -/
def constAdd (a : ℝ) (lam : MaslovDensity X) : MaslovDensity X where
  toFun x := (a : WithBot ℝ) + lam x
  isMaslovDensity' := isMaslovDensity_iff.mpr <| by
    refine ⟨?_, ?_⟩
    · simpa [add_comm] using upperSemicontinuous_add_continuous_coe
        lam.isMaslovDensity'.upperSemicontinuous (continuous_const (y := a))
    obtain ⟨x₀, hx₀⟩ := lam.isMaslovDensity'.nonempty_idempotentSupport
    rw [mem_idempotentSupport] at hx₀
    exact ⟨x₀, mem_idempotentSupport.mpr (WithBot.add_ne_bot.mpr ⟨WithBot.coe_ne_bot, hx₀⟩)⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.MaslovDensity.constAdd`. -/
lemma constAdd_def (a : ℝ) (lam : MaslovDensity X) :
    (constAdd a lam : X → WithBot ℝ) = fun x ↦ (a : WithBot ℝ) + lam x := by rfl

@[simp, grind =]
lemma constAdd_apply (a : ℝ) (lam : MaslovDensity X) (x : X) :
    constAdd a lam x = (a : WithBot ℝ) + lam x := by rfl

end BasicAPI

end MaslovDensity

namespace NormalizedMaslovDensity

section BasicAPI

variable {X : Type*} [TopologicalSpace X]

/-- Function-like coercion instance for `NormalizedMaslovDensity`. -/
instance instFunLike : FunLike (NormalizedMaslovDensity X) X (WithBot ℝ) where
  coe lam := lam.toFun
  coe_injective lam₁ lam₂ h := by
    cases lam₁ with | mk m₁ h₁ =>
    cases lam₂ with | mk m₂ h₂ =>
    congr; exact DFunLike.coe_injective h

@[simp]
lemma coe_toMaslovDensity (lam : NormalizedMaslovDensity X) :
    ⇑lam.toMaslovDensity = (lam : X → WithBot ℝ) := by rfl

@[grind =]
lemma toMaslovDensity_apply (lam : NormalizedMaslovDensity X) (x : X) :
    lam.toMaslovDensity x = lam x := by rfl

@[simp, grind =]
lemma coe_mk (lam : MaslovDensity X) (h₀ : sSup (Set.range lam) = 0) :
    ⇑(⟨lam, h₀⟩ : NormalizedMaslovDensity X) = ⇑lam := by rfl

/-- Two normalized Maslov densities are equal if and only if they agree pointwise on $X$. -/
@[ext]
lemma ext {lam₁ lam₂ : NormalizedMaslovDensity X} (h : ∀ x : X, lam₁ x = lam₂ x) :
    lam₁ = lam₂ := DFunLike.ext lam₁ lam₂ h

/-- The forgetful projection from `NormalizedMaslovDensity X` to `MaslovDensity X` is
injective. -/
lemma toMaslovDensity_injective :
    Function.Injective (NormalizedMaslovDensity.toMaslovDensity (X := X)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Every bundled `NormalizedMaslovDensity` satisfies `IsNormalizedMaslovDensity`. -/
lemma isNormalizedMaslovDensity (lam : NormalizedMaslovDensity X) :
    IsNormalizedMaslovDensity (lam : X → WithBot ℝ) :=
  isNormalizedMaslovDensity_iff.mpr ⟨lam.toMaslovDensity.isMaslovDensity, lam.sSup_range_eq_zero'⟩

/-- Construct a bundled `NormalizedMaslovDensity X` from a proof of `IsNormalizedMaslovDensity`. -/
def ofIsNormalized {lam : X → WithBot ℝ} (hlam : IsNormalizedMaslovDensity lam) :
    NormalizedMaslovDensity X :=
  ⟨⟨lam, hlam.isMaslovDensity⟩, hlam.sSup_range_eq_zero⟩

@[simp, grind =]
lemma ofIsNormalized_apply {lam : X → WithBot ℝ} (hlam : IsNormalizedMaslovDensity lam) (x : X) :
    ofIsNormalized hlam x = lam x := by rfl

/-- Pointwise max-plus sum $(\lambda_1 \oplus \lambda_2)(x) = \max(\lambda_1(x), \lambda_2(x))$
of normalized Maslov densities on a compact space. -/
def sup [CompactSpace X] (lam₁ lam₂ : NormalizedMaslovDensity X) :
    NormalizedMaslovDensity X where
  toMaslovDensity := lam₁.toMaslovDensity ⊔ lam₂.toMaslovDensity
  sSup_range_eq_zero' := by
    have hle₁ : ∀ x : X, lam₁ x ≤ 0 := fun x ↦ lam₁.sSup_range_eq_zero' ▸
      le_csSup
        (bddAbove_range_withBot_of_upperSemicontinuous
          lam₁.toMaslovDensity.isMaslovDensity'.upperSemicontinuous)
        (Set.mem_range_self x)
    have hle₂ : ∀ x : X, lam₂ x ≤ 0 := fun x ↦ lam₂.sSup_range_eq_zero' ▸
      le_csSup
        (bddAbove_range_withBot_of_upperSemicontinuous
          lam₂.toMaslovDensity.isMaslovDensity'.upperSemicontinuous)
        (Set.mem_range_self x)
    have hbdd : BddAbove (Set.range fun x : X ↦ max (lam₁ x) (lam₂ x)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact max_le (hle₁ x) (hle₂ x)⟩
    refine le_antisymm (csSup_le' fun _ ⟨x, hx⟩ ↦ hx ▸ max_le (hle₁ x) (hle₂ x)) ?_
    rw [← lam₁.sSup_range_eq_zero']
    exact csSup_le' fun _ ⟨x, hx⟩ ↦ hx ▸ (le_max_left (lam₁ x) (lam₂ x)).trans
      (le_csSup hbdd (Set.mem_range_self x))

/-- `Max` (pointwise max-plus addition $\oplus$) on `NormalizedMaslovDensity X` for compact $X$. -/
instance instMax [CompactSpace X] : Max (NormalizedMaslovDensity X) where
  max := NormalizedMaslovDensity.sup

@[simp, grind =]
lemma toMaslovDensity_sup [CompactSpace X] (lam₁ lam₂ : NormalizedMaslovDensity X) :
    (lam₁ ⊔ lam₂).toMaslovDensity = lam₁.toMaslovDensity ⊔ lam₂.toMaslovDensity := by rfl

@[simp, grind =]
lemma sup_apply [CompactSpace X] (lam₁ lam₂ : NormalizedMaslovDensity X) (x : X) :
    (lam₁ ⊔ lam₂) x = max (lam₁ x) (lam₂ x) := by rfl

end BasicAPI

end NormalizedMaslovDensity

namespace IdempotentMeasure

section DensityDef

variable {X : Type*} [MetricSpace X]

/-- The canonical Maslov density $\lambda_m(x) = \tilde{m}(g_x^0) \in \mathbb{R}_{\max}$
associated to an idempotent measure $m \in C^*(X, \mathbb{R})$ on a compact metric space. -/
noncomputable def density (m : IdempotentMeasure X) : X → WithBot ℝ :=
  fun x ↦ m.diracEval 0 x

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentMeasure.density`. -/
lemma density_def (m : IdempotentMeasure X) :
    m.density = fun x ↦ m.diracEval 0 x := by rfl

@[grind =]
lemma density_apply (m : IdempotentMeasure X) (x : X) :
    m.density x = m.diracEval 0 x := by rfl

end DensityDef

section KolokoltsovMaslov

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Kolokol'tsov–Maslov representation formula**: every idempotent measure
$m \in C^*(X, \mathbb{R})$ on a compact metric space is represented by the supremal pairing with
its Maslov density $\lambda_m$: $m(h) = \bigoplus_{x \in X} \lambda_m(x) \odot h(x)$. -/
theorem coe_apply_eq_idempotentFunctional (m : IdempotentMeasure X) (h : C(X, ℝ)) :
    (m h : WithBot ℝ) = idempotentFunctional m.density h := by
  rw [m.coe_apply_eq_iSup_diracEval h, idempotentFunctional_def]
  change (sSup (Set.range fun x : X ↦ m.diracEval (h x) x)) =
    sSup (Set.range fun x : X ↦ m.density x + (h x : WithBot ℝ))
  exact congrArg (sSup ∘ Set.range) (funext fun x ↦ by
    rw [diracEval_eq_add_zero, density_apply, add_comm])

/-- The canonical density $\lambda_m$ of every idempotent measure $m \in C^*(X, \mathbb{R})$ is a
Maslov density in $U(X, \mathbb{R}_{\max})$. -/
theorem isMaslovDensity_density (m : IdempotentMeasure X) :
    IsMaslovDensity m.density := by
  rw [isMaslovDensity_iff]
  refine ⟨m.upperSemicontinuous_diracEval 0, ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hbot : ∀ x : X, m.density x = ⊥ := fun x ↦ by
    have hx : x ∉ idempotentSupport m.density := by simp [hemp]
    simpa [mem_idempotentSupport] using hx
  have : Nonempty X := m.nonempty
  have h0 := m.coe_apply_eq_idempotentFunctional 0
  have hrange : (Set.range fun x : X ↦ m.density x + (((0 : C(X, ℝ)) x : ℝ) : WithBot ℝ)) =
      {⊥} := Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨Set.range_nonempty _, fun _ ⟨x, hx⟩ ↦ hx ▸ by simp [hbot x]⟩
  rw [idempotentFunctional_def, hrange, csSup_singleton] at h0
  exact WithBot.coe_ne_bot h0

/-- Reconstructing an idempotent measure from its canonical density recovers $m$. -/
theorem maslovMeasureOfDensity_density (m : IdempotentMeasure X) :
    maslovMeasureOfDensity m.isMaslovDensity_density = m := by
  ext h
  exact WithBot.coe_inj.mp
    (by rw [coe_maslovMeasureOfDensity_apply, ← m.coe_apply_eq_idempotentFunctional h])

/-- Extracting the density of the idempotent measure induced by a Maslov density $\lambda$
recovers $\lambda$. -/
theorem density_maslovMeasureOfDensity {lam : X → WithBot ℝ} (hlam : IsMaslovDensity lam) :
    (maslovMeasureOfDensity hlam).density = lam := by
  ext x
  set m := maslovMeasureOfDensity hlam
  refine le_antisymm (le_of_forall_lt_coe_le fun c hc ↦ ?_) ?_
  · obtain ⟨r, hr, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hlam.upperSemicontinuous x (c : WithBot ℝ) hc)
    obtain ⟨b, hb⟩ := bddAbove_range_withBot_of_upperSemicontinuous hlam.upperSemicontinuous
    let M : ℝ := b.unbotD 0
    have hlamM : ∀ y : X, lam y ≤ (M : WithBot ℝ) := fun y ↦
      (hb (Set.mem_range_self y)).trans (by cases b <;> simp [M])
    obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / r) (M - c))
    have hn_r : 2 / (n + 1 : ℝ) ≤ r := by
      have h1 : 2 / r < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn.trans (lt_add_one _))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [(div_lt_iff₀ hr).mp h1]
    have hn_M : M - ((n : ℝ) + 1) ≤ c := by
      have h1 : M - c < (n : ℝ) + 1 := (le_max_right _ _).trans_lt (hn.trans (lt_add_one _))
      linarith
    have hm_le : (m (diracApprox 0 x n) : WithBot ℝ) ≤ (c : WithBot ℝ) := by
      rw [coe_maslovMeasureOfDensity_apply, idempotentFunctional_def]
      refine csSup_le' fun _ ⟨y, hy⟩ ↦ ?_
      rw [← hy]; dsimp only
      rcases lt_or_ge (dist y x) r with hlt | hge
      · simpa using add_le_add (hball hlt).le (WithBot.coe_le_coe.mpr (diracApprox_le 0 x n y))
      · rw [diracApprox_eq_of_two_div_le 0 (hn_r.trans hge)]
        refine (add_le_add_left (hlamM y) _).trans ?_
        rw [← WithBot.coe_add, WithBot.coe_le_coe]; linarith
    rw [density_apply, m.diracEval_eq_iInf]
    exact (ciInf_le (OrderBot.bddBelow _) n).trans hm_le
  · rw [density_apply, m.diracEval_eq_iInf]
    refine le_ciInf fun n ↦ ?_
    rw [coe_maslovMeasureOfDensity_apply, idempotentFunctional_def]
    have hbdd_n := bddAbove_range_withBot_of_upperSemicontinuous
      (upperSemicontinuous_add_continuous_coe hlam.upperSemicontinuous
        (diracApprox 0 x n).continuous)
    have hx_eq : lam x + (diracApprox 0 x n x : WithBot ℝ) = lam x := by
      rw [diracApprox_self]; simp
    exact hx_eq ▸ le_csSup hbdd_n (Set.mem_range_self x)

/-- Uniqueness of the representing Maslov density: for every idempotent measure $m$ on a compact
metric space, there exists a unique Maslov density $\lambda \in U(X, \mathbb{R}_{\max})$ such that
$m(h) = \bigoplus_{x \in X} \lambda(x) \odot h(x)$ for all $h \in C(X, \mathbb{R})$. -/
theorem existsUnique_density (m : IdempotentMeasure X) :
    ∃! lam : X → WithBot ℝ,
      IsMaslovDensity lam ∧ ∀ h : C(X, ℝ), (m h : WithBot ℝ) = idempotentFunctional lam h := by
  refine ⟨m.density, ⟨m.isMaslovDensity_density, m.coe_apply_eq_idempotentFunctional⟩, ?_⟩
  rintro lam ⟨hlam, hrep⟩
  have hmeq : maslovMeasureOfDensity hlam = m := by
    ext h; exact WithBot.coe_inj.mp (by rw [coe_maslovMeasureOfDensity_apply, ← hrep h])
  rw [← density_maslovMeasureOfDensity hlam, hmeq]

/-- Pointwise upper bound $\lambda_m(x) \le m(0)$ for the Maslov density of an idempotent
measure. -/
theorem density_le_map_zero (m : IdempotentMeasure X) (x : X) :
    m.density x ≤ (m 0 : WithBot ℝ) := by
  have hle : diracDensity 0 x ≤ fun y ↦ (((0 : C(X, ℝ)) y : ℝ) : WithBot ℝ) := by
    intro y; classical
    by_cases hy : y = x
    · subst hy; simp
    · rw [diracDensity_of_ne 0 hy]; exact bot_le
  rw [density_apply, diracEval_def, ← m.monotoneExtension_coe 0]
  exact m.monotoneExtension_mono _ _ hle

/-- The global supremum of the Maslov density $\lambda_m$ equals $m(0)$. -/
theorem sSup_range_density (m : IdempotentMeasure X) :
    sSup (Set.range m.density) = (m 0 : WithBot ℝ) := by
  have h0 := m.coe_apply_eq_idempotentFunctional 0
  rw [idempotentFunctional_def] at h0
  simpa using h0.symm

/-- An idempotent measure $m \in C^*(X, \mathbb{R})$ is normalized ($m(0) = 0$) if and only if
its Maslov density satisfies $\bigoplus_{x \in X} \lambda_m(x) = 0$. -/
theorem map_zero_eq_zero_iff_sSup_density (m : IdempotentMeasure X) :
    m 0 = 0 ↔ sSup (Set.range m.density) = 0 := by
  rw [m.sSup_range_density, ← WithBot.coe_zero, WithBot.coe_inj]

/-- On a compact metric space, the canonical Maslov density of the Dirac idempotent measure
$\delta_x$ is the normalized Dirac density $g_x^0$. -/
@[simp]
theorem density_diracIdempotentMeasure (x : X) :
    (diracIdempotentMeasure x).density = diracDensity 0 x := by
  have : Nonempty X := ⟨x⟩
  have hmeq := congrArg IdempotentProb.toIdempotentMeasure (maslovProbOfDensity_diracDensity_zero x)
  rw [toIdempotentMeasure_maslovProbOfDensity, toIdempotentMeasure_diracIdempotentProb] at hmeq
  rw [← hmeq, density_maslovMeasureOfDensity]

end KolokoltsovMaslov

end IdempotentMeasure

section MaslovDensityEquiv

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Kolokol'tsov–Maslov bijection**: canonical equivalence
$U(X, \mathbb{R}_{\max}) \simeq C^*(X, \mathbb{R})$ between Maslov densities and idempotent
measures on a compact metric space. -/
noncomputable def maslovDensityEquiv : MaslovDensity X ≃ IdempotentMeasure X where
  toFun lam := maslovMeasureOfDensity lam.isMaslovDensity
  invFun m := ⟨m.density, m.isMaslovDensity_density⟩
  left_inv lam := by
    ext x; exact congrFun (IdempotentMeasure.density_maslovMeasureOfDensity lam.isMaslovDensity) x
  right_inv m := m.maslovMeasureOfDensity_density

@[simp, grind =]
lemma maslovDensityEquiv_apply (lam : MaslovDensity X) :
    maslovDensityEquiv lam = maslovMeasureOfDensity lam.isMaslovDensity := by rfl

@[simp, grind =]
lemma maslovDensityEquiv_symm_apply (m : IdempotentMeasure X) :
    maslovDensityEquiv.symm m = ⟨m.density, m.isMaslovDensity_density⟩ := by rfl

/-- The Kolokol'tsov–Maslov equivalence preserves max-plus addition ($\oplus$). -/
theorem maslovDensityEquiv_sup (lam₁ lam₂ : MaslovDensity X) :
    maslovDensityEquiv (lam₁ ⊔ lam₂) = maslovDensityEquiv lam₁ ⊔ maslovDensityEquiv lam₂ := by
  ext h
  apply WithBot.coe_inj.mp
  rw [maslovDensityEquiv_apply, coe_maslovMeasureOfDensity_apply, IdempotentMeasure.sup_apply,
    (WithBot.coe_mono (α := ℝ)).map_max, maslovDensityEquiv_apply, maslovDensityEquiv_apply,
    coe_maslovMeasureOfDensity_apply, coe_maslovMeasureOfDensity_apply]
  have hbdd₁ := bddAbove_range_withBot_of_upperSemicontinuous
    (upperSemicontinuous_add_continuous_coe lam₁.isMaslovDensity.upperSemicontinuous h.continuous)
  have hbdd₂ := bddAbove_range_withBot_of_upperSemicontinuous
    (upperSemicontinuous_add_continuous_coe lam₂.isMaslovDensity.upperSemicontinuous h.continuous)
  have hbdd₁₂ := bddAbove_range_withBot_of_upperSemicontinuous
    (upperSemicontinuous_add_continuous_coe
      (lam₁ ⊔ lam₂).isMaslovDensity.upperSemicontinuous h.continuous)
  simp only [idempotentFunctional_def]
  refine le_antisymm (csSup_le' fun _ ⟨x, hx⟩ ↦ ?_)
    (max_le (csSup_le' fun _ ⟨x, hx⟩ ↦ ?_) (csSup_le' fun _ ⟨x, hx⟩ ↦ ?_))
  · rw [← hx]; dsimp only
    rw [MaslovDensity.sup_apply, max_add_withBot]
    exact max_le_max (le_csSup hbdd₁ (Set.mem_range_self x))
      (le_csSup hbdd₂ (Set.mem_range_self x))
  · exact hx ▸ (add_le_add_left (le_max_left (lam₁ x) (lam₂ x)) (h x : WithBot ℝ)).trans
      (le_csSup hbdd₁₂ (Set.mem_range_self x))
  · exact hx ▸ (add_le_add_left (le_max_right (lam₁ x) (lam₂ x)) (h x : WithBot ℝ)).trans
      (le_csSup hbdd₁₂ (Set.mem_range_self x))

/-- The Kolokol'tsov–Maslov equivalence preserves max-plus scalar multiplication ($\odot$). -/
theorem maslovDensityEquiv_constAdd (a : ℝ) (lam : MaslovDensity X) :
    maslovDensityEquiv (MaslovDensity.constAdd a lam) =
      IdempotentMeasure.constAdd a (maslovDensityEquiv lam) := by
  ext h
  apply WithBot.coe_inj.mp
  rw [maslovDensityEquiv_apply, coe_maslovMeasureOfDensity_apply,
    IdempotentMeasure.constAdd_apply, WithBot.coe_add, maslovDensityEquiv_apply,
    coe_maslovMeasureOfDensity_apply,
    ← idempotentFunctional_const_add
      (bddAbove_range_withBot_of_upperSemicontinuous lam.isMaslovDensity.upperSemicontinuous) a h,
    idempotentFunctional_def, idempotentFunctional_def]
  refine congrArg (sSup ∘ Set.range) (funext fun x ↦ ?_)
  rw [MaslovDensity.constAdd_apply]
  cases lam x with
  | bot => simp
  | coe r => simp only [continuousConstAdd_apply, ← WithBot.coe_add]; congr 1; ring

end MaslovDensityEquiv

namespace IdempotentProb

section DensityDef

variable {X : Type*} [MetricSpace X]

/-- The canonical normalized Maslov density $\lambda_\mu : X \to \mathbb{R}_{\max}$ of an
idempotent probability $\mu \in I(X)$ on a compact metric space. -/
noncomputable def density (μ : IdempotentProb X) : X → WithBot ℝ :=
  μ.toIdempotentMeasure.density

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentProb.density`. -/
lemma density_def (μ : IdempotentProb X) :
    μ.density = μ.toIdempotentMeasure.density := by rfl

@[grind =]
lemma density_apply (μ : IdempotentProb X) (x : X) :
    μ.density x = μ.toIdempotentMeasure.density x := by rfl

end DensityDef

section Representation

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The canonical density of an idempotent probability is a normalized Maslov density. -/
theorem isNormalizedMaslovDensity_density (μ : IdempotentProb X) :
    IsNormalizedMaslovDensity μ.density :=
  isNormalizedMaslovDensity_iff.mpr
    ⟨μ.toIdempotentMeasure.isMaslovDensity_density,
      (μ.toIdempotentMeasure.map_zero_eq_zero_iff_sSup_density).mp μ.map_zero⟩

/-- The canonical density of an idempotent probability is nonpositive everywhere on $X$. -/
theorem density_le_zero (μ : IdempotentProb X) (x : X) : μ.density x ≤ 0 := by
  simpa [density_apply, μ.map_zero] using μ.toIdempotentMeasure.density_le_map_zero x

/-- On a compact metric space, the normalized Maslov density of every idempotent probability
attains its maximum value $0$ at some point $x \in X$. -/
theorem exists_density_eq_zero (μ : IdempotentProb X) : ∃ x : X, μ.density x = 0 := by
  obtain ⟨x₀, -, hx₀⟩ :=
    μ.toIdempotentMeasure.isMaslovDensity_density.exists_isMax_add_continuous
      (continuous_const (y := (0 : ℝ)))
  refine ⟨x₀, le_antisymm (μ.density_le_zero x₀) ?_⟩
  rw [← μ.isNormalizedMaslovDensity_density.sSup_range_eq_zero]
  exact csSup_le' fun _ ⟨y, hy⟩ ↦ hy ▸ by simpa [density_apply] using hx₀ (Set.mem_univ y)

/-- Supremal representation of an idempotent probability $\mu \in I(X)$ via its canonical
normalized Maslov density. -/
theorem coe_apply_eq_idempotentFunctional (μ : IdempotentProb X) (h : C(X, ℝ)) :
    (μ h : WithBot ℝ) = idempotentFunctional μ.density h :=
  μ.toIdempotentMeasure.coe_apply_eq_idempotentFunctional h

/-- Reconstructing an idempotent probability from its canonical density recovers $\mu$. -/
theorem maslovProbOfDensity_density [Nonempty X] (μ : IdempotentProb X) :
    maslovProbOfDensity μ.isNormalizedMaslovDensity_density = μ :=
  IdempotentProb.toIdempotentMeasure_injective
    (by simpa [density_def] using μ.toIdempotentMeasure.maslovMeasureOfDensity_density)

/-- Extracting the density of the idempotent probability induced by a normalized Maslov density
recovers $\lambda$. -/
theorem density_maslovProbOfDensity [Nonempty X] {lam : X → WithBot ℝ}
    (hlam : IsNormalizedMaslovDensity lam) :
    (maslovProbOfDensity hlam).density = lam := by
  rw [density_def, toIdempotentMeasure_maslovProbOfDensity,
    IdempotentMeasure.density_maslovMeasureOfDensity hlam.isMaslovDensity]

/-- Uniqueness of the representing normalized Maslov density for an idempotent probability on a
compact metric space. -/
theorem existsUnique_density (μ : IdempotentProb X) :
    ∃! lam : X → WithBot ℝ,
      IsNormalizedMaslovDensity lam ∧
        ∀ h : C(X, ℝ), (μ h : WithBot ℝ) = idempotentFunctional lam h := by
  refine ⟨μ.density, ⟨μ.isNormalizedMaslovDensity_density, μ.coe_apply_eq_idempotentFunctional⟩,
    fun lam ⟨hlam, hrep⟩ ↦ ?_⟩
  exact μ.toIdempotentMeasure.existsUnique_density.unique ⟨hlam.isMaslovDensity, hrep⟩
    ⟨μ.toIdempotentMeasure.isMaslovDensity_density,
      μ.toIdempotentMeasure.coe_apply_eq_idempotentFunctional⟩

/-- On a compact metric space, the canonical normalized Maslov density of the Dirac idempotent
probability $\delta_x$ is `diracDensity 0 x`. -/
@[simp]
theorem density_diracIdempotentProb (x : X) :
    (diracIdempotentProb x).density = diracDensity 0 x := by
  rw [density_def, toIdempotentMeasure_diracIdempotentProb,
    IdempotentMeasure.density_diracIdempotentMeasure]

end Representation

end IdempotentProb

section MaslovProbDensityEquiv

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Kolokol'tsov–Maslov bijection for idempotent probabilities**: canonical equivalence
$U_0(X, \mathbb{R}_{\max}) \simeq I(X)$ between normalized Maslov densities and idempotent
probabilities on a compact metric space. -/
noncomputable def maslovProbDensityEquiv : NormalizedMaslovDensity X ≃ IdempotentProb X where
  toFun lam :=
    have : Nonempty X := ⟨lam.toMaslovDensity.isMaslovDensity.nonempty_idempotentSupport.choose⟩
    maslovProbOfDensity lam.isNormalizedMaslovDensity
  invFun μ := NormalizedMaslovDensity.ofIsNormalized μ.isNormalizedMaslovDensity_density
  left_inv lam := by
    have : Nonempty X := ⟨lam.toMaslovDensity.isMaslovDensity.nonempty_idempotentSupport.choose⟩
    ext x
    exact congrFun (IdempotentProb.density_maslovProbOfDensity lam.isNormalizedMaslovDensity) x
  right_inv μ := by
    have : Nonempty X := μ.nonempty
    exact IdempotentProb.maslovProbOfDensity_density μ

@[simp, grind =]
lemma maslovProbDensityEquiv_apply [Nonempty X] (lam : NormalizedMaslovDensity X) :
    maslovProbDensityEquiv lam = maslovProbOfDensity lam.isNormalizedMaslovDensity := by
  dsimp [maslovProbDensityEquiv]; congr

@[simp, grind =]
lemma maslovProbDensityEquiv_symm_apply (μ : IdempotentProb X) :
    maslovProbDensityEquiv.symm μ =
      NormalizedMaslovDensity.ofIsNormalized μ.isNormalizedMaslovDensity_density := by rfl

/-- Evaluation formula for `maslovProbDensityEquiv` without an explicit `[Nonempty X]` binder. -/
lemma coe_maslovProbDensityEquiv_apply (lam : NormalizedMaslovDensity X) (h : C(X, ℝ)) :
    ((maslovProbDensityEquiv lam h : ℝ) : WithBot ℝ) = idempotentFunctional lam h := by
  have : Nonempty X := ⟨lam.toMaslovDensity.isMaslovDensity.nonempty_idempotentSupport.choose⟩
  rw [maslovProbDensityEquiv_apply, coe_maslovProbOfDensity_apply]

/-- The Kolokol'tsov–Maslov bijection on idempotent probabilities preserves max-plus addition
($\oplus$). -/
theorem maslovProbDensityEquiv_sup (lam₁ lam₂ : NormalizedMaslovDensity X) :
    maslovProbDensityEquiv (lam₁ ⊔ lam₂) =
      maslovProbDensityEquiv lam₁ ⊔ maslovProbDensityEquiv lam₂ := by
  ext h
  have h1 := DFunLike.congr_fun
    (maslovDensityEquiv_sup lam₁.toMaslovDensity lam₂.toMaslovDensity) h
  have h2 : maslovProbDensityEquiv lam₁ h = maslovDensityEquiv lam₁.toMaslovDensity h :=
    WithBot.coe_inj.mp (by
      rw [coe_maslovProbDensityEquiv_apply, maslovDensityEquiv_apply,
        coe_maslovMeasureOfDensity_apply, NormalizedMaslovDensity.coe_toMaslovDensity])
  have h3 : maslovProbDensityEquiv lam₂ h = maslovDensityEquiv lam₂.toMaslovDensity h :=
    WithBot.coe_inj.mp (by
      rw [coe_maslovProbDensityEquiv_apply, maslovDensityEquiv_apply,
        coe_maslovMeasureOfDensity_apply, NormalizedMaslovDensity.coe_toMaslovDensity])
  apply WithBot.coe_inj.mp
  rw [coe_maslovProbDensityEquiv_apply, IdempotentProb.sup_apply, h2, h3,
    ← IdempotentMeasure.sup_apply, ← h1, maslovDensityEquiv_apply,
    coe_maslovMeasureOfDensity_apply, ← NormalizedMaslovDensity.toMaslovDensity_sup,
    NormalizedMaslovDensity.coe_toMaslovDensity]

end MaslovProbDensityEquiv

/-! ### Section 5: Supremal Formula for the Monotone Extension on $\overline{C}(X, \mathbb{R})$ -/

namespace IdempotentMeasure

section ExtensionFormula

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Supremal formula for the monotone extension**: for every idempotent measure
$m \in C^*(X, \mathbb{R})$ on a compact metric space and every $g \in \overline{C}(X, \mathbb{R})$,
$\tilde{m}(g) = \bigoplus_{x \in X} (\lambda_m(x) \odot g(x))$. -/
theorem monotoneExtension_eq_iSup (m : IdempotentMeasure X)
    {g : X → WithBot ℝ} (hg : AntitoneContinuousLimit g) :
    m.monotoneExtension hg = ⨆ x : X, m.density x + g x := by
  obtain ⟨f, hf, hlim⟩ := antitoneContinuousLimit_iff.mp hg
  have hge : (⨆ x : X, m.density x + g x) ≤ m.monotoneExtension hg := by
    rw [m.monotoneExtension_eq_iInf hg hf hlim]
    refine le_ciInf fun n ↦ ?_
    rw [m.coe_apply_eq_idempotentFunctional (f n), idempotentFunctional_def]
    have hbdd_n := bddAbove_range_withBot_of_upperSemicontinuous
      (upperSemicontinuous_add_continuous_coe
        m.isMaslovDensity_density.upperSemicontinuous (f n).continuous)
    refine csSup_le' fun _ ⟨x, hx⟩ ↦ hx ▸ ?_
    exact (add_le_add_right (le_of_antitone_tendstoIdempotentPointwise hf hlim n x)
      (m.density x)).trans (le_csSup hbdd_n (Set.mem_range_self x))
  have hbdd : BddAbove (Set.range fun x : X ↦ m.density x + g x) := by
    refine ⟨(m (f 0) : WithBot ℝ), fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    have hbdd_0 := bddAbove_range_withBot_of_upperSemicontinuous
      (upperSemicontinuous_add_continuous_coe
        m.isMaslovDensity_density.upperSemicontinuous (f 0).continuous)
    rw [m.coe_apply_eq_idempotentFunctional (f 0), idempotentFunctional_def]
    exact (add_le_add_right (le_of_antitone_tendstoIdempotentPointwise hf hlim 0 x)
      (m.density x)).trans (le_csSup hbdd_0 (Set.mem_range_self x))
  refine le_antisymm (le_of_forall_lt_coe_le fun c hc ↦ ?_) hge
  let U : ℕ → Set X := fun n ↦ {y : X | m.density y + (f n y : WithBot ℝ) < (c : WithBot ℝ)}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    upperSemicontinuous_iff_isOpen_preimage.mp
      (upperSemicontinuous_add_continuous_coe
        m.isMaslovDensity_density.upperSemicontinuous (f n).continuous)
      (c : WithBot ℝ)
  have hU_cover : (Set.univ : Set X) ⊆ ⋃ n : ℕ, U n := by
    intro y _
    have hylt : m.density y + g y < (c : WithBot ℝ) := (le_ciSup hbdd y).trans_lt hc
    simp only [mem_iUnion, U, mem_ofPred_eq]
    cases hdy : m.density y with
    | bot => exact ⟨0, by simp⟩
    | coe d =>
      cases hgy : g y with
      | bot =>
        obtain ⟨n, hn⟩ := (tendsto_atBot.mp ((tendstoIdempotentPointwise_iff.mp hlim).2 y hgy)
          (c - d - 1)).exists
        exact ⟨n, by rw [← WithBot.coe_add, WithBot.coe_lt_coe]; linarith⟩
      | coe r =>
        rw [hdy, hgy, ← WithBot.coe_add, WithBot.coe_lt_coe] at hylt
        obtain ⟨n, hn⟩ := (((tendstoIdempotentPointwise_iff.mp hlim).1 y r hgy).eventually
          (Iio_mem_nhds (by linarith : r < c - d))).exists
        exact ⟨n, by rw [← WithBot.coe_add, WithBot.coe_lt_coe]; linarith⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let N : ℕ := t.sup id
  have hmN : (m (f N) : WithBot ℝ) ≤ (c : WithBot ℝ) := by
    rw [m.coe_apply_eq_idempotentFunctional (f N), idempotentFunctional_def]
    refine csSup_le' fun _ ⟨y, hy⟩ ↦ hy ▸ ?_
    obtain ⟨n, hn_mem, hyn⟩ := by simpa only [mem_iUnion, U, mem_ofPred_eq] using ht (mem_univ y)
    have hle : m.density y + (f N y : WithBot ℝ) ≤ m.density y + (f n y : WithBot ℝ) :=
      add_le_add_right (WithBot.coe_le_coe.mpr (hf (Finset.le_sup (f := id) hn_mem) y))
        (m.density y)
    exact hle.trans hyn.le
  rw [m.monotoneExtension_eq_iInf hg hf hlim]
  exact (ciInf_le (OrderBot.bddBelow _) N).trans hmN

end ExtensionFormula

end IdempotentMeasure

/-! ### Section 6: Pointwise Convergence Topology $\tau_p$ on $I(X)$ -/

namespace IdempotentProb

section PointwiseTopology

/-- The pointwise convergence topology $\tau_p$ on the space $I(X)$ of idempotent probabilities,
induced by the coercion $I(X) \hookrightarrow \mathbb{R}^{C(X, \mathbb{R})}$. Kept as an explicit
`def` rather than a global `TopologicalSpace` instance so metric and other topologies on $I(X)$
coexist without instance diamonds. -/
@[instance_reducible]
def pointwiseTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (IdempotentProb X) :=
  TopologicalSpace.induced (fun μ : IdempotentProb X ↦ (μ : C(X, ℝ) → ℝ)) Pi.topologicalSpace

/-- Definitional unfolding of `PaperLib.MeasureTheory.IdempotentProb.pointwiseTopology`. -/
lemma pointwiseTopology_def (X : Type*) [TopologicalSpace X] :
    pointwiseTopology X =
      TopologicalSpace.induced (fun μ : IdempotentProb X ↦ (μ : C(X, ℝ) → ℝ))
        Pi.topologicalSpace := by rfl

variable {X : Type*} [TopologicalSpace X]

/-- Convergence of a filter or net of idempotent probabilities in $\tau_p$ is equivalent to
pointwise convergence $\mu_i(\psi) \to \mu(\psi)$ for every $\psi \in C(X, \mathbb{R})$. -/
theorem tendsto_pointwiseTopology_iff {ι : Type*} {l : Filter ι}
    {μs : ι → IdempotentProb X} {μ : IdempotentProb X} :
    Tendsto μs l (@nhds _ (pointwiseTopology X) μ) ↔
      ∀ ψ : C(X, ℝ), Tendsto (fun i ↦ μs i ψ) l (𝓝 (μ ψ)) := by
  rw [pointwiseTopology, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; rfl

/-- Every basic pointwise neighborhood
$\{\mu \in I(X) \mid \forall i \in F,\; |\mu(\varphi_i) - \mu_0(\varphi_i)| < \varepsilon\}$
is open in the pointwise convergence topology $\tau_p$. -/
theorem isOpen_pointwiseBasic {ι : Type*} (F : Finset ι) (φ : ι → C(X, ℝ))
    (μ₀ : IdempotentProb X) (ε : ℝ) :
    @IsOpen _ (pointwiseTopology X)
      {μ : IdempotentProb X | ∀ i ∈ F, |μ (φ i) - μ₀ (φ i)| < ε} := by
  rw [pointwiseTopology, isOpen_induced_iff]
  refine ⟨⋂ i ∈ F, (fun g : C(X, ℝ) → ℝ ↦ g (φ i)) ⁻¹' Metric.ball (μ₀ (φ i)) ε, ?_, ?_⟩
  · exact isOpen_biInter_finset fun i _ ↦ Metric.isOpen_ball.preimage (continuous_apply (φ i))
  · ext μ; simp [Metric.mem_ball, Real.dist_eq]

/-- Neighborhood characterization of the pointwise convergence topology $\tau_p$ at $\mu_0 \in
I(X)$. -/
theorem mem_nhds_pointwiseTopology_iff {μ₀ : IdempotentProb X} {s : Set (IdempotentProb X)} :
    s ∈ @nhds _ (pointwiseTopology X) μ₀ ↔
      ∃ (F : Finset C(X, ℝ)) (ε : ℝ), 0 < ε ∧
        {μ : IdempotentProb X | ∀ φ ∈ F, |μ φ - μ₀ φ| < ε} ⊆ s := by
  constructor
  · intro hs
    rw [pointwiseTopology, nhds_induced, mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [nhds_pi, Filter.mem_pi'] at ht
    obtain ⟨F, u, hu, hFt⟩ := ht
    have hδ : ∀ φ : C(X, ℝ), ∃ δ : ℝ, 0 < δ ∧
        (φ ∈ F → Metric.ball (μ₀ φ) δ ⊆ u φ) := by
      intro φ; classical
      by_cases hφ : φ ∈ F
      · obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hu φ)
        exact ⟨δ, hδ_pos, fun _ ↦ hball⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hφ⟩
    choose δ hδ_pos hδ_sub using hδ
    let ε : ℝ := if hF : F.Nonempty then F.inf' hF δ else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hF
      · exact (Finset.lt_inf'_iff hF).mpr fun φ _ ↦ hδ_pos φ
      · exact zero_lt_one
    refine ⟨F, ε, hε_pos, fun μ hμ ↦ hts (hFt fun φ hφ ↦ ?_)⟩
    have hε_le : ε ≤ δ φ := by
      dsimp only [ε]; rw [dite_eq_left ⟨φ, hφ⟩]; exact Finset.inf'_le δ hφ
    exact hδ_sub φ hφ (by rw [Metric.mem_ball, Real.dist_eq]; exact (hμ φ hφ).trans_le hε_le)
  · rintro ⟨F, ε, hε, hsub⟩
    let _ : TopologicalSpace (IdempotentProb X) := pointwiseTopology X
    exact Filter.mem_of_superset
      ((isOpen_pointwiseBasic F id μ₀ ε).mem_nhds fun φ _ ↦ by simpa using hε) hsub

/-- Open-set characterization of the pointwise convergence topology $\tau_p$ on $I(X)$. -/
theorem isOpen_pointwiseTopology_iff {U : Set (IdempotentProb X)} :
    @IsOpen _ (pointwiseTopology X) U ↔
      ∀ μ₀ ∈ U, ∃ (F : Finset C(X, ℝ)) (ε : ℝ), 0 < ε ∧
        {μ : IdempotentProb X | ∀ φ ∈ F, |μ φ - μ₀ φ| < ε} ⊆ U := by
  let _ : TopologicalSpace (IdempotentProb X) := pointwiseTopology X
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun _ _ ↦ mem_nhds_pointwiseTopology_iff

/-- Explicit neighborhood basis for the pointwise convergence topology $\tau_p$ at $\mu_0 \in
I(X)$. -/
theorem hasBasis_nhds_pointwiseTopology (μ₀ : IdempotentProb X) :
    (@nhds _ (pointwiseTopology X) μ₀).HasBasis
      (fun p : Finset C(X, ℝ) × ℝ ↦ 0 < p.2)
      (fun p ↦ {μ : IdempotentProb X | ∀ φ ∈ p.1, |μ φ - μ₀ φ| < p.2}) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [mem_nhds_pointwiseTopology_iff]
  exact ⟨fun ⟨F, ε, hε, hsub⟩ ↦ ⟨(F, ε), hε, hsub⟩,
    fun ⟨⟨F, ε⟩, hε, hsub⟩ ↦ ⟨F, ε, hε, hsub⟩⟩

/-- The pointwise convergence topology $\tau_p$ on $I(X)$ is Hausdorff ($T_2$). -/
theorem t2Space_pointwiseTopology :
    @T2Space (IdempotentProb X) (pointwiseTopology X) := by
  let _ : TopologicalSpace (IdempotentProb X) := pointwiseTopology X
  refine ⟨fun μ₁ μ₂ hne ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C(X, ℝ), μ₁ ψ ≠ μ₂ ψ :=
    Function.ne_iff.mp fun h ↦ hne (DFunLike.coe_injective h)
  obtain ⟨u, v, hu, hv, h1, h2, hdisj⟩ := t2_separation hψ
  have hev : Continuous (fun μ : IdempotentProb X ↦ μ ψ) :=
    (continuous_apply ψ).comp continuous_induced_dom
  exact ⟨_, _, hu.preimage hev, hv.preimage hev, h1, h2, hdisj.preimage _⟩

end PointwiseTopology

end IdempotentProb

end PaperLib.MeasureTheory
