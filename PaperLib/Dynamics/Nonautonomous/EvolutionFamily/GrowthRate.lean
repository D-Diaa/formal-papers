module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth Rates for Evolution Families

This module develops open rays $(a_0, \infty)$ for $a_0 \in \mathbb{R} \cup \{-\infty\}$
(`WithBot ℝ`), growth rates $h : (a_0, \infty) \to (0, \infty)$ (strictly increasing bijections),
their induced order isomorphisms and homeomorphisms onto $(0, \infty)$ and $\mathbb{R}$ via
logarithmic conjugation $t \mapsto \log h(t)$, and the exponential time-rescaling inverse
$s \mapsto h^{-1}(e^s)$ that converts $h$-dichotomies and $h$-bounded growth/decay of evolution
families into classical exponential ones.

## Main declarations

- `PaperLib.Dynamics.openRay`: the open ray $(a_0, \infty) \subseteq \mathbb{R}$ for $a_0 \in
  \mathrm{WithBot}\;\mathbb{R}$, with `PaperLib.Dynamics.openRay_def`,
  `PaperLib.Dynamics.mem_openRay`, `PaperLib.Dynamics.openRay_bot`, `PaperLib.Dynamics.openRay_coe`,
  `PaperLib.Dynamics.isOpen_openRay`, `PaperLib.Dynamics.ordConnected_openRay`,
  `PaperLib.Dynamics.mem_openRay_of_le`, and `PaperLib.Dynamics.Ici_subset_openRay`.
- `PaperLib.Dynamics.IsGrowthRate`: predicate characterizing a growth rate $h$ on `openRay a₀` as a
  strictly monotone bijection onto $(0, \infty)$, with `PaperLib.Dynamics.isGrowthRate_def`,
  `PaperLib.Dynamics.isGrowthRate_iff`, `PaperLib.Dynamics.IsGrowthRate.congr`,
  `PaperLib.Dynamics.IsGrowthRate.const_mul`, and `PaperLib.Dynamics.IsGrowthRate.tendsto_atTop`.
- `PaperLib.Dynamics.IsGrowthRate.orderIso`, `PaperLib.Dynamics.IsGrowthRate.homeomorph`,
  `PaperLib.Dynamics.IsGrowthRate.continuousOn`: the induced order isomorphism and homeomorphism
  $(a_0, \infty) \simeq_o (0, \infty)$ and $(a_0, \infty) \simeq_t (0, \infty)$, together with
  continuity of $h$ on $(a_0, \infty)$.
- `PaperLib.Dynamics.IsGrowthRate.logOrderIso`, `PaperLib.Dynamics.IsGrowthRate.logHomeomorph`,
  `PaperLib.Dynamics.IsGrowthRate.invExp`: logarithmic conjugation $t \mapsto \log h(t)$ and its
  inverse $s \mapsto h^{-1}(e^s)$, with monotonicity, continuity, range, and half-line image
  characterizations (`PaperLib.Dynamics.IsGrowthRate.image_invExp_Ici`,
  `PaperLib.Dynamics.IsGrowthRate.invExp_mem_Ici_iff`,
  `PaperLib.Dynamics.IsGrowthRate.log_mem_Ici_iff`).
- `PaperLib.Dynamics.isGrowthRate_exp`, `PaperLib.Dynamics.invExp_exp`,
  `PaperLib.Dynamics.isGrowthRate_sub_const`, `PaperLib.Dynamics.isGrowthRate_sq_zero`,
  `PaperLib.Dynamics.not_isGrowthRate_const`, `PaperLib.Dynamics.not_isGrowthRate_neg_exp`:
  canonical exponential growth rate and positive/negative witnesses on $\mathbb{R}$.
-/

public section

namespace PaperLib.Dynamics

/-! ### Open rays `(a₀, ∞)` for `a₀ ∈ ℝ ∪ {-∞}` -/

section OpenRay

/-- The open ray $(a_0, \infty) \subseteq \mathbb{R}$ for $a_0 \in \mathbb{R} \cup \{-\infty\}$,
represented by `a₀ : WithBot ℝ`. For `a₀ = ⊥` this is `Set.univ`; for `a₀ = (a : WithBot ℝ)`
this is `Set.Ioi a`. -/
def openRay (a₀ : WithBot ℝ) : Set ℝ :=
  {t : ℝ | a₀ < (t : WithBot ℝ)}

/-- Definitional characterization of `openRay`. -/
theorem openRay_def (a₀ : WithBot ℝ) :
    openRay a₀ = {t : ℝ | a₀ < (t : WithBot ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_openRay {a₀ : WithBot ℝ} {t : ℝ} :
    t ∈ openRay a₀ ↔ a₀ < (t : WithBot ℝ) :=
  Iff.rfl

@[simp]
theorem openRay_bot : openRay ⊥ = Set.univ := by
  ext t
  simp

@[simp]
theorem openRay_coe (a : ℝ) : openRay (a : WithBot ℝ) = Set.Ioi a := by
  ext t
  simp

/-- Every open ray `openRay a₀` is an open subset of `ℝ`. -/
theorem isOpen_openRay (a₀ : WithBot ℝ) : IsOpen (openRay a₀) := by
  cases a₀ with
  | bot => simp
  | coe a => simp [isOpen_Ioi]

/-- Every open ray `openRay a₀` is order-connected in `ℝ`, so its subspace topology coincides with
its order topology. -/
instance ordConnected_openRay (a₀ : WithBot ℝ) : (openRay a₀).OrdConnected := by
  cases a₀ with
  | bot =>
    rw [openRay_bot]
    exact Set.ordConnected_univ
  | coe a =>
    rw [openRay_coe]
    exact Set.ordConnected_Ioi

/-- Every open ray `openRay a₀` is nonempty. -/
theorem nonempty_openRay (a₀ : WithBot ℝ) : (openRay a₀).Nonempty := by
  cases a₀ with
  | bot => exact ⟨0, by simp⟩
  | coe a => exact ⟨a + 1, by simp⟩

/-- Open rays are upward-closed: if `s ∈ openRay a₀` and `s ≤ t`, then `t ∈ openRay a₀`. -/
theorem mem_openRay_of_le {a₀ : WithBot ℝ} {s t : ℝ} (hs : s ∈ openRay a₀) (hst : s ≤ t) :
    t ∈ openRay a₀ :=
  lt_of_lt_of_le hs (WithBot.coe_le_coe.mpr hst)

/-- Every closed ray `[a, ∞)` based at a point `a ∈ openRay a₀` lies inside `openRay a₀`. -/
theorem Ici_subset_openRay {a₀ : WithBot ℝ} {a : ℝ} (ha : a ∈ openRay a₀) :
    Set.Ici a ⊆ openRay a₀ :=
  fun _ ht ↦ mem_openRay_of_le ha ht

/-- Smaller lower endpoints yield larger open rays. -/
theorem openRay_subset_openRay_of_le {a₀ b₀ : WithBot ℝ} (h : b₀ ≤ a₀) :
    openRay a₀ ⊆ openRay b₀ :=
  fun _ ht ↦ lt_of_le_of_lt h ht

end OpenRay

/-! ### Growth rates -/

section GrowthRate

/-- A function `h : ℝ → ℝ` is a *growth rate* on $(a_0, \infty)$ if it is strictly increasing on
`openRay a₀` and maps `openRay a₀` bijectively onto $(0, \infty)$. -/
def IsGrowthRate (a₀ : WithBot ℝ) (h : ℝ → ℝ) : Prop :=
  StrictMonoOn h (openRay a₀) ∧ Set.BijOn h (openRay a₀) (Set.Ioi 0)

/-- Definitional characterization of `IsGrowthRate`. -/
theorem isGrowthRate_def (a₀ : WithBot ℝ) (h : ℝ → ℝ) :
    IsGrowthRate a₀ h ↔
      StrictMonoOn h (openRay a₀) ∧ Set.BijOn h (openRay a₀) (Set.Ioi 0) :=
  Iff.rfl

@[simp, grind =]
theorem isGrowthRate_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ} :
    IsGrowthRate a₀ h ↔
      StrictMonoOn h (openRay a₀) ∧ Set.BijOn h (openRay a₀) (Set.Ioi 0) :=
  Iff.rfl

namespace IsGrowthRate

variable {a₀ : WithBot ℝ} {h : ℝ → ℝ}

/-- A growth rate is strictly monotone on `openRay a₀`. -/
theorem strictMonoOn (hh : IsGrowthRate a₀ h) : StrictMonoOn h (openRay a₀) :=
  hh.1

/-- A growth rate maps `openRay a₀` bijectively onto `(0, ∞)`. -/
theorem bijOn (hh : IsGrowthRate a₀ h) : Set.BijOn h (openRay a₀) (Set.Ioi 0) :=
  hh.2

/-- A growth rate maps `openRay a₀` into `(0, ∞)`. -/
theorem mapsTo (hh : IsGrowthRate a₀ h) : Set.MapsTo h (openRay a₀) (Set.Ioi 0) :=
  hh.bijOn.mapsTo

/-- A growth rate is injective on `openRay a₀`. -/
theorem injOn (hh : IsGrowthRate a₀ h) : Set.InjOn h (openRay a₀) :=
  hh.bijOn.injOn

/-- A growth rate maps `openRay a₀` surjectively onto `(0, ∞)`. -/
theorem surjOn (hh : IsGrowthRate a₀ h) : Set.SurjOn h (openRay a₀) (Set.Ioi 0) :=
  hh.bijOn.surjOn

/-- The image of `openRay a₀` under a growth rate is `(0, ∞)`. -/
theorem image_openRay (hh : IsGrowthRate a₀ h) : h '' openRay a₀ = Set.Ioi 0 :=
  hh.bijOn.image_eq

/-- A growth rate is strictly positive on `openRay a₀`. -/
theorem pos_of_mem (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) : 0 < h t :=
  hh.bijOn.mapsTo ht

/-- A growth rate is nonzero on `openRay a₀`. -/
theorem ne_zero_of_mem (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) : h t ≠ 0 :=
  (hh.pos_of_mem ht).ne'

/-- A growth rate preserves and reflects strict order on `openRay a₀`. -/
theorem lt_iff_lt (hh : IsGrowthRate a₀ h) {s t : ℝ} (hs : s ∈ openRay a₀)
    (ht : t ∈ openRay a₀) : h s < h t ↔ s < t :=
  hh.strictMonoOn.lt_iff_lt hs ht

/-- A growth rate preserves and reflects non-strict order on `openRay a₀`. -/
theorem le_iff_le (hh : IsGrowthRate a₀ h) {s t : ℝ} (hs : s ∈ openRay a₀)
    (ht : t ∈ openRay a₀) : h s ≤ h t ↔ s ≤ t :=
  hh.strictMonoOn.le_iff_le hs ht

/-- Two functions agreeing on `openRay a₀` are simultaneously growth rates on `openRay a₀`. -/
theorem congr {h₁ h₂ : ℝ → ℝ} (heq : Set.EqOn h₁ h₂ (openRay a₀)) :
    IsGrowthRate a₀ h₁ ↔ IsGrowthRate a₀ h₂ := by
  simp only [isGrowthRate_iff]
  constructor
  · rintro ⟨hm, hb⟩
    exact ⟨hm.congr heq, hb.congr heq⟩
  · rintro ⟨hm, hb⟩
    exact ⟨hm.congr heq.symm, hb.congr heq.symm⟩

/-- Scaling a growth rate by a positive constant yields a growth rate on the same open ray. -/
theorem const_mul (hh : IsGrowthRate a₀ h) {c : ℝ} (hc : 0 < c) :
    IsGrowthRate a₀ (fun t ↦ c * h t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact mul_lt_mul_of_pos_left (hh.strictMonoOn hs ht hst) hc
  · intro t ht
    exact mul_pos hc (hh.pos_of_mem ht)
  · intro s hs t ht hst
    exact hh.injOn hs ht (mul_left_cancel₀ hc.ne' hst)
  · intro y hy
    have hyc : y / c ∈ Set.Ioi (0 : ℝ) := div_pos hy hc
    rcases hh.surjOn hyc with ⟨t, ht, hht⟩
    exact ⟨t, ht, by simp [hht, mul_div_cancel₀ _ hc.ne']⟩

/-- Every growth rate tends to `+∞` as `t → +∞`. -/
theorem tendsto_atTop (hh : IsGrowthRate a₀ h) :
    Filter.Tendsto h Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hM : max M 1 ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rcases hh.surjOn hM with ⟨t₀, ht₀, hht₀⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le ht₀ ht
  calc
    M ≤ max M 1 := le_max_left M 1
    _ = h t₀ := hht₀.symm
    _ ≤ h t := (hh.le_iff_le ht₀ ht_ray).mpr ht

/-! ### Order isomorphism, homeomorphism, and logarithmic conjugation -/

/-- The order isomorphism `openRay a₀ ≃o Set.Ioi (0 : ℝ)` induced by a growth rate `h`. -/
noncomputable def orderIso (hh : IsGrowthRate a₀ h) : openRay a₀ ≃o Set.Ioi (0 : ℝ) where
  toEquiv := hh.bijOn.equiv h
  map_rel_iff' := by
    intro s t
    exact hh.le_iff_le s.2 t.2

@[simp]
theorem coe_orderIso_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    (hh.orderIso t : ℝ) = h t := by
  rfl

/-- Evaluating `h` at `hh.orderIso.symm y` recovers `y`. -/
theorem apply_coe_orderIso_symm (hh : IsGrowthRate a₀ h) (y : Set.Ioi (0 : ℝ)) :
    h (hh.orderIso.symm y : ℝ) = y := by
  have h1 := congrArg Subtype.val (hh.orderIso.apply_symm_apply y)
  simpa only [coe_orderIso_apply] using h1

/-- Evaluating `hh.orderIso.symm` at `⟨h t, _⟩` recovers `t` for any `t ∈ openRay a₀`. -/
theorem orderIso_symm_apply_of_mem (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    (hh.orderIso.symm ⟨h t, hh.pos_of_mem ht⟩ : ℝ) = t :=
  congrArg Subtype.val (hh.orderIso.symm_apply_apply ⟨t, ht⟩)

/-- The homeomorphism `openRay a₀ ≃ₜ Set.Ioi (0 : ℝ)` induced by a growth rate `h`, obtained from
`hh.orderIso` because both `openRay a₀` and `Set.Ioi (0 : ℝ)` carry the order topology. -/
noncomputable def homeomorph (hh : IsGrowthRate a₀ h) : openRay a₀ ≃ₜ Set.Ioi (0 : ℝ) :=
  hh.orderIso.toHomeomorph

/-- Evaluation formula for `hh.homeomorph`. -/
theorem homeomorph_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    hh.homeomorph t = hh.orderIso t := by
  rfl

/-- Evaluation formula for `hh.homeomorph.symm`. -/
theorem homeomorph_symm_apply (hh : IsGrowthRate a₀ h) (y : Set.Ioi (0 : ℝ)) :
    hh.homeomorph.symm y = hh.orderIso.symm y := by
  rfl

@[simp]
theorem coe_homeomorph_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    (hh.homeomorph t : ℝ) = h t := by
  rfl

/-- Every growth rate is continuous on `openRay a₀`. -/
theorem continuousOn (hh : IsGrowthRate a₀ h) : ContinuousOn h (openRay a₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hh.homeomorph.continuous

/-- The logarithmic order isomorphism `openRay a₀ ≃o ℝ` mapping `t ↦ Real.log (h t)`, with inverse
`s ↦ hh.orderIso.symm ⟨Real.exp s, Real.exp_pos s⟩`. -/
noncomputable def logOrderIso (hh : IsGrowthRate a₀ h) : openRay a₀ ≃o ℝ :=
  hh.orderIso.trans Real.expOrderIso.symm

@[simp]
theorem logOrderIso_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    hh.logOrderIso t = Real.log (h t) :=
  (Real.log_of_pos (hh.pos_of_mem t.2)).symm

/-- Explicit formula for the inverse of `hh.logOrderIso`. -/
theorem logOrderIso_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    hh.logOrderIso.symm s = hh.orderIso.symm ⟨Real.exp s, Real.exp_pos s⟩ := by
  rfl

/-- The logarithmic homeomorphism `openRay a₀ ≃ₜ ℝ` mapping `t ↦ Real.log (h t)`. -/
noncomputable def logHomeomorph (hh : IsGrowthRate a₀ h) : openRay a₀ ≃ₜ ℝ :=
  hh.logOrderIso.toHomeomorph

@[simp]
theorem logHomeomorph_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    hh.logHomeomorph t = Real.log (h t) :=
  hh.logOrderIso_apply t

/-- Evaluation formula for `hh.logHomeomorph.symm`. -/
theorem logHomeomorph_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    hh.logHomeomorph.symm s = hh.logOrderIso.symm s := by
  rfl

/-- The composition `t ↦ Real.log (h t)` is strictly monotone on `openRay a₀`. -/
theorem log_strictMonoOn (hh : IsGrowthRate a₀ h) :
    StrictMonoOn (fun t ↦ Real.log (h t)) (openRay a₀) :=
  fun _ hs _ ht hst ↦ Real.log_lt_log (hh.pos_of_mem hs) (hh.strictMonoOn hs ht hst)

/-- The composition `t ↦ Real.log (h t)` is continuous on `openRay a₀`. -/
theorem log_continuousOn (hh : IsGrowthRate a₀ h) :
    ContinuousOn (fun t ↦ Real.log (h t)) (openRay a₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (openRay a₀).domRestrict (fun t ↦ Real.log (h t)) = hh.logHomeomorph := by
    ext t
    exact (hh.logHomeomorph_apply t).symm
  rw [hfun]
  exact hh.logHomeomorph.continuous

/-! ### Exponential time-rescaling inverse `invExp` -/

/-- The exponential time-rescaling inverse $s \mapsto h^{-1}(e^s)$ of a growth rate `h`, mapping
$\mathbb{R}$ bijectively, strictly increasingly, and homeomorphically onto `openRay a₀`. -/
noncomputable def invExp (hh : IsGrowthRate a₀ h) (s : ℝ) : ℝ :=
  (hh.logOrderIso.symm s : ℝ)

/-- Definitional characterization of `IsGrowthRate.invExp`. -/
theorem invExp_def (hh : IsGrowthRate a₀ h) (s : ℝ) :
    hh.invExp s = (hh.logOrderIso.symm s : ℝ) := by
  rfl

@[simp]
theorem coe_logOrderIso_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    (hh.logOrderIso.symm s : ℝ) = hh.invExp s := by
  rfl

@[simp]
theorem coe_logHomeomorph_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    (hh.logHomeomorph.symm s : ℝ) = hh.invExp s := by
  rfl

/-- Every value `hh.invExp s` lies in `openRay a₀`. -/
theorem invExp_mem (hh : IsGrowthRate a₀ h) (s : ℝ) : hh.invExp s ∈ openRay a₀ :=
  (hh.logOrderIso.symm s).2

/-- Evaluating `h` at `hh.invExp s` yields `Real.exp s`. -/
theorem apply_invExp (hh : IsGrowthRate a₀ h) (s : ℝ) :
    h (hh.invExp s) = Real.exp s := by
  rw [invExp_def, hh.logOrderIso_symm_apply, hh.apply_coe_orderIso_symm]

@[simp]
theorem log_apply_invExp (hh : IsGrowthRate a₀ h) (s : ℝ) :
    Real.log (h (hh.invExp s)) = s := by
  rw [hh.apply_invExp, Real.log_exp]

/-- The ratio `h (hh.invExp t) / h (hh.invExp s)` equals `Real.exp (t - s)`. -/
theorem apply_invExp_div_apply_invExp (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    h (hh.invExp t) / h (hh.invExp s) = Real.exp (t - s) := by
  rw [hh.apply_invExp, hh.apply_invExp, ← Real.exp_sub]

/-- Composing `hh.invExp` with `Real.log ∘ h` yields the identity on `openRay a₀`. -/
theorem invExp_log (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    hh.invExp (Real.log (h t)) = t := by
  have h1 := congrArg Subtype.val (hh.logOrderIso.symm_apply_apply ⟨t, ht⟩)
  simpa only [coe_logOrderIso_symm_apply, logOrderIso_apply] using h1

/-- The time-rescaling inverse `hh.invExp` is strictly increasing on `ℝ`. -/
theorem invExp_strictMono (hh : IsGrowthRate a₀ h) : StrictMono hh.invExp :=
  fun _ _ hst ↦ Subtype.coe_lt_coe.mpr (hh.logOrderIso.symm.strictMono hst)

/-- The time-rescaling inverse `hh.invExp` is injective on `ℝ`. -/
theorem invExp_injective (hh : IsGrowthRate a₀ h) : Function.Injective hh.invExp :=
  hh.invExp_strictMono.injective

@[simp]
theorem invExp_le_invExp (hh : IsGrowthRate a₀ h) {s t : ℝ} :
    hh.invExp s ≤ hh.invExp t ↔ s ≤ t :=
  hh.invExp_strictMono.le_iff_le

@[simp]
theorem invExp_lt_invExp (hh : IsGrowthRate a₀ h) {s t : ℝ} :
    hh.invExp s < hh.invExp t ↔ s < t :=
  hh.invExp_strictMono.lt_iff_lt

/-- The time-rescaling inverse `hh.invExp` is continuous on `ℝ`. -/
theorem invExp_continuous (hh : IsGrowthRate a₀ h) : Continuous hh.invExp :=
  continuous_subtype_val.comp hh.logHomeomorph.symm.continuous

/-- The range of `hh.invExp` is precisely `openRay a₀`. -/
theorem invExp_surjective_openRay (hh : IsGrowthRate a₀ h) :
    Set.range hh.invExp = openRay a₀ := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact hh.invExp_mem s
  · intro ht
    exact ⟨Real.log (h t), hh.invExp_log ht⟩

/-- Under `hh.invExp`, the half-line `[Real.log (h a), ∞)` maps onto `[a, ∞)`. -/
theorem image_invExp_Ici (hh : IsGrowthRate a₀ h) {a : ℝ} (ha : a ∈ openRay a₀) :
    hh.invExp '' Set.Ici (Real.log (h a)) = Set.Ici a := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [Set.mem_Ici, hh.invExp_log ha] using hh.invExp_le_invExp.mpr hs
  · intro ht
    have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le ha ht
    refine ⟨Real.log (h t), ?_, hh.invExp_log ht_ray⟩
    exact Real.log_le_log (hh.pos_of_mem ha) ((hh.le_iff_le ha ht_ray).mpr ht)

/-- Membership of `hh.invExp t` in `[a, ∞)` is equivalent to `Real.log (h a) ≤ t`. -/
theorem invExp_mem_Ici_iff (hh : IsGrowthRate a₀ h) {a t : ℝ} (ha : a ∈ openRay a₀) :
    hh.invExp t ∈ Set.Ici a ↔ Real.log (h a) ≤ t := by
  rw [Set.mem_Ici]
  conv_lhs => rw [← hh.invExp_log ha]
  exact hh.invExp_le_invExp

/-- Membership of `Real.log (h t)` in `[Real.log (h a), ∞)` is equivalent to `a ≤ t`. -/
theorem log_mem_Ici_iff (hh : IsGrowthRate a₀ h) {a t : ℝ} (ha : a ∈ openRay a₀)
    (ht : t ∈ openRay a₀) :
    Real.log (h t) ∈ Set.Ici (Real.log (h a)) ↔ a ≤ t := by
  rw [Set.mem_Ici, Real.log_le_log_iff (hh.pos_of_mem ha) (hh.pos_of_mem ht),
    hh.le_iff_le ha ht]

end IsGrowthRate

/-! ### Canonical exponential growth rate and non-vacuity witnesses -/

/-- The exponential function `Real.exp` is a growth rate on `openRay ⊥ = Set.univ`. -/
theorem isGrowthRate_exp : IsGrowthRate ⊥ Real.exp := by
  refine ⟨Real.exp_strictMono.strictMonoOn _, ?_, Real.exp_injective.injOn, ?_⟩
  · intro t _
    exact Real.exp_pos t
  · intro y hy
    exact ⟨Real.log y, by simp, Real.exp_log hy⟩

@[simp]
theorem invExp_exp (s : ℝ) : isGrowthRate_exp.invExp s = s :=
  Real.exp_injective (isGrowthRate_exp.apply_invExp s)

/-- For any finite `a : ℝ`, the linear translation `t ↦ t - a` is a growth rate on `(a, ∞)`. -/
theorem isGrowthRate_sub_const (a : ℝ) :
    IsGrowthRate (a : WithBot ℝ) (fun t ↦ t - a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s _ t _ hst
    exact sub_lt_sub_right hst a
  · intro t ht
    rw [openRay_coe, Set.mem_Ioi] at ht
    exact sub_pos.mpr ht
  · intro s _ t _ hst
    exact sub_left_inj.mp hst
  · intro y hy
    refine ⟨y + a, ?_, add_sub_cancel_right y a⟩
    rw [openRay_coe, Set.mem_Ioi]
    linarith [Set.mem_Ioi.mp hy]

/-- The quadratic function `t ↦ t ^ 2` is a growth rate on `(0, ∞)`. -/
theorem isGrowthRate_sq_zero : IsGrowthRate (0 : WithBot ℝ) (fun t ↦ t ^ 2) := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ t ^ 2) (openRay (0 : WithBot ℝ)) := by
    intro s hs t ht hst
    have hs' : 0 < s := by simpa [WithBot.coe_zero] using hs
    exact sq_lt_sq' (by linarith) hst
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro t ht
    have ht' : 0 < t := by simpa [WithBot.coe_zero] using ht
    exact sq_pos_of_pos ht'
  · intro y hy
    refine ⟨Real.sqrt y, ?_, Real.sq_sqrt (le_of_lt hy)⟩
    have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    simpa [WithBot.coe_zero] using hsqrt

/-- No constant function is a growth rate on any open ray `openRay a₀`. -/
theorem not_isGrowthRate_const (a₀ : WithBot ℝ) (c : ℝ) :
    ¬ IsGrowthRate a₀ (fun _ ↦ c) := by
  intro hh
  rcases nonempty_openRay a₀ with ⟨t, ht⟩
  have ht1 : t + 1 ∈ openRay a₀ := mem_openRay_of_le ht (by linarith)
  exact lt_irrefl c (hh.strictMonoOn ht ht1 (lt_add_one t))

/-- The negated exponential `t ↦ -Real.exp t` is not a growth rate on `ℝ`. -/
theorem not_isGrowthRate_neg_exp : ¬ IsGrowthRate ⊥ (fun t ↦ -Real.exp t) := by
  intro hh
  have hpos : 0 < -Real.exp 0 := hh.pos_of_mem (by simp)
  linarith [Real.exp_pos 0]

end GrowthRate

end PaperLib.Dynamics
