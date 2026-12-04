module

public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-!
# Error-Correcting Streaming Codes and Arbitrary-Window Random-Erasure Rate Bounds

This module defines additive packet-stream error channels, sliding-window `(a, w)` random erasure
and error patterns, `(a, w, τ)` sliding-window erasure and random-error streaming codes, universal
periodic burst-erasure horizon bounds for arbitrary decoding delay `τ`, and the rate
characterization for `(a, w, τ)` sliding-window erasure streaming codes:

1. **Additive error patterns and support**: `PaperLib.InformationTheory.errorSupport` and support
   laws.
2. **Sliding-window length-`w` random erasure and error patterns**:
   `PaperLib.InformationTheory.IsSWWindowErasure`, `PaperLib.InformationTheory.IsSWWindowError`,
   and equivalence with `(a, a, τ)` DCSW patterns
   (`PaperLib.InformationTheory.isSWWindowErasure_iff_isDCSWChannelPattern`).
3. **Sliding-window erasure and random-error streaming codes**:
   `PaperLib.InformationTheory.IsSWWindowStreamingCode`,
   `PaperLib.InformationTheory.receivedWindowBall`,
   `PaperLib.InformationTheory.IsErrorDelayRecoverable`,
   `PaperLib.InformationTheory.IsRandomErrorStreamingCode`, and
   `PaperLib.InformationTheory.isErrorDelayRecoverable_iff_disjoint_receivedWindowBall`.
4. **Universal periodic horizon bounds and `(a, w, τ)` erasure-code rate characterization**:
   periodic burst-erasure bounds for arbitrary `τ : ℕ`
   (`PaperLib.InformationTheory.mul_le_of_isDelayRecoverable_periodicBurstPattern_finite` and
   `PaperLib.InformationTheory.mul_le_of_isDelayRecoverable_periodicBurstPattern_linear`),
   universal rate upper bounds `PaperLib.InformationTheory.IsSWWindowStreamingCode.rate_le` and
   `PaperLib.InformationTheory.IsSWWindowStreamingCode.linear_rate_le`, MDS diagonal-embedding
   achievability
   `PaperLib.InformationTheory.exists_rateOptimal_swWindowStreamingCode_of_le_enatCard`, and a
   concrete `[3, 1]` repetition witness over `ZMod 3` for `(a, w, τ) = (2, 3, 2)`.

## Main declarations

* `PaperLib.InformationTheory.errorSupport`, `PaperLib.InformationTheory.errorSupport_def`,
  `PaperLib.InformationTheory.mem_errorSupport_iff`, `PaperLib.InformationTheory.errorSupport_zero`,
  `PaperLib.InformationTheory.errorSupport_neg`,
  `PaperLib.InformationTheory.errorSupport_add_subset`,
  `PaperLib.InformationTheory.errorSupport_sub_subset`.
* `PaperLib.InformationTheory.IsSWWindowErasure`,
  `PaperLib.InformationTheory.isSWWindowErasure_def`,
  `PaperLib.InformationTheory.isSWWindowErasure_empty`,
  `PaperLib.InformationTheory.IsSWWindowErasure.mono`,
  `PaperLib.InformationTheory.IsSWWindowErasure.anti_w`,
  `PaperLib.InformationTheory.IsSWWindowErasure.subset`,
  `PaperLib.InformationTheory.isSWWindowErasure_iff_isDCSWChannelPattern`.
* `PaperLib.InformationTheory.IsSWWindowError`, `PaperLib.InformationTheory.isSWWindowError_def`,
  `PaperLib.InformationTheory.isSWWindowError_zero`,
  `PaperLib.InformationTheory.IsSWWindowError.mono`,
  `PaperLib.InformationTheory.IsSWWindowError.neg`,
  `PaperLib.InformationTheory.IsSWWindowError.add`,
  `PaperLib.InformationTheory.IsSWWindowError.sub`.
* `PaperLib.InformationTheory.IsSWWindowStreamingCode`,
  `PaperLib.InformationTheory.isSWWindowStreamingCode_def`,
  `PaperLib.InformationTheory.IsSWWindowStreamingCode.mono_τ`,
  `PaperLib.InformationTheory.isSWWindowStreamingCode_succ_iff_isStreamingCode`,
  `PaperLib.InformationTheory.receivedWindowBall`,
  `PaperLib.InformationTheory.IsErrorDelayRecoverable`,
  `PaperLib.InformationTheory.isErrorDelayRecoverable_iff_disjoint_receivedWindowBall`,
  `PaperLib.InformationTheory.IsRandomErrorStreamingCode`,
  `PaperLib.InformationTheory.isRandomErrorStreamingCode_def`,
  `PaperLib.InformationTheory.IsRandomErrorStreamingCode.mono_τ`.
* `PaperLib.InformationTheory.mul_le_of_isDelayRecoverable_periodicBurstPattern_finite`,
  `PaperLib.InformationTheory.mul_le_of_isDelayRecoverable_periodicBurstPattern_linear`,
  `PaperLib.InformationTheory.isSWWindowErasure_periodicBurstPattern`,
  `PaperLib.InformationTheory.IsSWWindowStreamingCode.mul_le_of_finite`,
  `PaperLib.InformationTheory.IsSWWindowStreamingCode.rate_le`,
  `PaperLib.InformationTheory.IsSWWindowStreamingCode.mul_le_of_linear`,
  `PaperLib.InformationTheory.IsSWWindowStreamingCode.linear_rate_le`,
  `PaperLib.InformationTheory.exists_rateOptimal_swWindowStreamingCode_of_le_enatCard`,
  `PaperLib.InformationTheory.exists_rateOptimal_swWindowStreamingCode_of_le_natCard`,
  `PaperLib.InformationTheory.exists_swWindowStreamingCode_two_three_two_zmod3`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### 1. Additive error patterns and support -/

section ErrorSupport

/-- Active error-time support `{t : ℕ | e t ≠ 0}` of an additive packet error stream `e : ℕ → X`. -/
@[expose] def errorSupport {X : Type*} [Zero X] (e : ℕ → X) : Set ℕ := {t : ℕ | e t ≠ 0}

/-- Explicit unfolding equation for `errorSupport`. -/
theorem errorSupport_def {X : Type*} [Zero X] (e : ℕ → X) :
    errorSupport e = {t : ℕ | e t ≠ 0} := rfl

@[simp]
theorem mem_errorSupport_iff {X : Type*} [Zero X] {e : ℕ → X} {t : ℕ} :
    t ∈ errorSupport e ↔ e t ≠ 0 := Iff.rfl

@[simp]
theorem errorSupport_zero {X : Type*} [Zero X] : errorSupport (0 : ℕ → X) = ∅ := by
  ext t; simp

@[simp]
theorem errorSupport_neg {X : Type*} [SubtractionMonoid X] (e : ℕ → X) :
    errorSupport (-e) = errorSupport e := Function.support_neg e

/-- The error support of `e₁ + e₂` is contained in `errorSupport e₁ ∪ errorSupport e₂`. -/
theorem errorSupport_add_subset {X : Type*} [AddZeroClass X] (e₁ e₂ : ℕ → X) :
    errorSupport (e₁ + e₂) ⊆ errorSupport e₁ ∪ errorSupport e₂ := Function.support_add e₁ e₂

/-- The error support of `e₁ - e₂` is contained in `errorSupport e₁ ∪ errorSupport e₂`. -/
theorem errorSupport_sub_subset {X : Type*} [SubtractionMonoid X] (e₁ e₂ : ℕ → X) :
    errorSupport (e₁ - e₂) ⊆ errorSupport e₁ ∪ errorSupport e₂ := Function.support_sub e₁ e₂

end ErrorSupport

/-! ### 2. Sliding-window length-`w` random erasure and error patterns -/

section SWWindowError

/-- Sliding-window `(a, w)` random erasure condition on `E : Set ℕ`. -/
def IsSWWindowErasure (a w : ℕ) (E : Set ℕ) : Prop :=
  ∀ t : ℕ, (E ∩ Set.Ico t (t + w)).ncard ≤ a

/-- Explicit unfolding equation for `IsSWWindowErasure`. -/
theorem isSWWindowErasure_def (a w : ℕ) (E : Set ℕ) :
    IsSWWindowErasure a w E = ∀ t : ℕ, (E ∩ Set.Ico t (t + w)).ncard ≤ a := by rfl

@[simp]
theorem isSWWindowErasure_empty (a w : ℕ) : IsSWWindowErasure a w ∅ :=
  fun _ ↦ by simp

/-- Monotonicity of `IsSWWindowErasure` in the erasure budget `a`. -/
theorem IsSWWindowErasure.mono {a₁ a₂ w : ℕ} {E : Set ℕ}
    (h : IsSWWindowErasure a₁ w E) (ha : a₁ ≤ a₂) : IsSWWindowErasure a₂ w E :=
  fun t ↦ (h t).trans ha

/-- Antitonicity of `IsSWWindowErasure` in the window length `w`. -/
theorem IsSWWindowErasure.anti_w {a w₁ w₂ : ℕ} {E : Set ℕ}
    (h : IsSWWindowErasure a w₂ E) (hw : w₁ ≤ w₂) : IsSWWindowErasure a w₁ E := fun t ↦
  (Set.ncard_le_ncard
    (Set.inter_subset_inter_right E (Set.Ico_subset_Ico_right (Nat.add_le_add_left hw t)))
    ((Set.finite_Ico t (t + w₂)).subset Set.inter_subset_right)).trans (h t)

/-- Hereditary closure of `IsSWWindowErasure` under subsets of `E`. -/
theorem IsSWWindowErasure.subset {a w : ℕ} {E' E : Set ℕ}
    (h : IsSWWindowErasure a w E) (hsub : E' ⊆ E) : IsSWWindowErasure a w E' :=
  fun t ↦ (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)
    ((Set.finite_Ico t (t + w)).subset Set.inter_subset_right)).trans (h t)

/-- Equivalence of `(a, τ + 1)` sliding-window erasures and `(a, a, τ)` DCSW patterns. -/
theorem isSWWindowErasure_iff_isDCSWChannelPattern {a τ : ℕ} (E : Set ℕ) :
    IsSWWindowErasure a (τ + 1) E ↔ IsDCSWChannelPattern a a τ E := by
  rw [isSWWindowErasure_def, isDCSWChannelPattern_def]
  refine forall_congr' fun t ↦ ?_
  rw [isDCSWWindowPattern_def]
  have hIco : Set.Icc t (t + τ) = Set.Ico t (t + (τ + 1)) := by
    ext x; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  rw [hIco]
  refine ⟨Or.inr, ?_⟩
  rintro (⟨s₀, hs₀⟩ | hcard)
  · have hle := Set.ncard_le_ncard hs₀ (Set.finite_Ico s₀ (s₀ + a))
    rw [← Finset.coe_Ico s₀ (s₀ + a), Set.ncard_coe_finset, Nat.card_Ico] at hle
    omega
  · exact hcard

/-- Sliding-window `(a, w)` random error condition on `e : ℕ → X`. -/
def IsSWWindowError {X : Type*} [Zero X] (a w : ℕ) (e : ℕ → X) : Prop :=
  IsSWWindowErasure a w (errorSupport e)

/-- Explicit unfolding equation for `IsSWWindowError`. -/
theorem isSWWindowError_def {X : Type*} [Zero X] (a w : ℕ) (e : ℕ → X) :
    IsSWWindowError a w e = IsSWWindowErasure a w (errorSupport e) := by rfl

@[simp]
theorem isSWWindowError_zero {X : Type*} [Zero X] (a w : ℕ) :
    IsSWWindowError a w (0 : ℕ → X) := by simp [IsSWWindowError]

/-- Monotonicity of `IsSWWindowError` in the error budget `a`. -/
theorem IsSWWindowError.mono {X : Type*} [Zero X] {a₁ a₂ w : ℕ} {e : ℕ → X}
    (h : IsSWWindowError a₁ w e) (ha : a₁ ≤ a₂) : IsSWWindowError a₂ w e :=
  IsSWWindowErasure.mono h ha

/-- Negation preserves `IsSWWindowError a w`. -/
theorem IsSWWindowError.neg {X : Type*} [SubtractionMonoid X] {a w : ℕ} {e : ℕ → X}
    (h : IsSWWindowError a w e) : IsSWWindowError a w (-e) := by
  rwa [IsSWWindowError, errorSupport_neg]

/-- The sum of two `(a, w)` random error streams is a `(2 * a, w)` random error stream. -/
theorem IsSWWindowError.add {X : Type*} [AddZeroClass X] {a w : ℕ} {e₁ e₂ : ℕ → X}
    (h₁ : IsSWWindowError a w e₁) (h₂ : IsSWWindowError a w e₂) :
    IsSWWindowError (2 * a) w (e₁ + e₂) := by
  intro t
  have hsub : errorSupport (e₁ + e₂) ∩ Set.Ico t (t + w) ⊆
      (errorSupport e₁ ∩ Set.Ico t (t + w)) ∪ (errorSupport e₂ ∩ Set.Ico t (t + w)) := by
    intro s ⟨hs, hst⟩
    rcases errorSupport_add_subset e₁ e₂ hs with hs₁ | hs₂
    · exact Or.inl ⟨hs₁, hst⟩
    · exact Or.inr ⟨hs₂, hst⟩
  have hfin : ((errorSupport e₁ ∩ Set.Ico t (t + w)) ∪
      (errorSupport e₂ ∩ Set.Ico t (t + w))).Finite :=
    ((Set.finite_Ico t (t + w)).subset Set.inter_subset_right).union
      ((Set.finite_Ico t (t + w)).subset Set.inter_subset_right)
  have hle := (Set.ncard_le_ncard hsub hfin).trans
    (Set.ncard_union_le (errorSupport e₁ ∩ Set.Ico t (t + w))
      (errorSupport e₂ ∩ Set.Ico t (t + w)))
  have h1 := h₁ t; have h2 := h₂ t
  omega

/-- The difference `e₁ - e₂` of two `(a, w)` random error streams is `(2 * a, w)` random error. -/
theorem IsSWWindowError.sub {X : Type*} [SubtractionMonoid X] {a w : ℕ} {e₁ e₂ : ℕ → X}
    (h₁ : IsSWWindowError a w e₁) (h₂ : IsSWWindowError a w e₂) :
    IsSWWindowError (2 * a) w (e₁ - e₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

end SWWindowError

/-! ### 3. Sliding-window erasure and random-error streaming codes -/

section RandomErrorCode

/-- An `(a, w, τ)` sliding-window erasure streaming code. -/
def IsSWWindowStreamingCode {M X : Type*} (a w τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧ ∀ E : Set ℕ, IsSWWindowErasure a w E → IsDelayRecoverable τ E enc

/-- Explicit unfolding equation for `IsSWWindowStreamingCode`. -/
theorem isSWWindowStreamingCode_def {M X : Type*} (a w τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) :
    IsSWWindowStreamingCode a w τ enc =
      (IsCausalPacketEncoder enc ∧
        ∀ E : Set ℕ, IsSWWindowErasure a w E → IsDelayRecoverable τ E enc) := by rfl

/-- Monotonicity of `IsSWWindowStreamingCode` in the decoding delay `τ`. -/
theorem IsSWWindowStreamingCode.mono_τ {M X : Type*} {a w τ₁ τ₂ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsSWWindowStreamingCode a w τ₁ enc) (hτ : τ₁ ≤ τ₂) :
    IsSWWindowStreamingCode a w τ₂ enc :=
  ⟨h.1, fun E hE ↦ (h.2 E hE).mono_τ hτ⟩

/-- Equivalence of `(a, τ + 1, τ)` sliding-window erasure streaming codes and `(a, a, τ)` codes. -/
theorem isSWWindowStreamingCode_succ_iff_isStreamingCode {M X : Type*} {a τ : ℕ}
    (enc : (ℕ → M) → (ℕ → X)) :
    IsSWWindowStreamingCode a (τ + 1) τ enc ↔ IsStreamingCode a a τ enc := by
  rw [isSWWindowStreamingCode_def, isStreamingCode_def]
  refine and_congr_right fun _ ↦ forall_congr' fun E ↦ ?_
  rw [isSWWindowErasure_iff_isDCSWChannelPattern]

/-- Received decoding-window ball `B(X)` of length `t + τ + 1` around `enc u` under `P`. -/
def receivedWindowBall {M X : Type*} [Add X] (τ : ℕ) (P : Set (ℕ → X))
    (enc : (ℕ → M) → (ℕ → X)) (u : ℕ → M) (t : ℕ) : Set (Fin (t + τ + 1) → X) :=
  {y | ∃ e ∈ P, ∀ s : Fin (t + τ + 1), y s = enc u s + e s}

/-- Explicit unfolding equation for `receivedWindowBall`. -/
theorem receivedWindowBall_def {M X : Type*} [Add X] (τ : ℕ) (P : Set (ℕ → X))
    (enc : (ℕ → M) → (ℕ → X)) (u : ℕ → M) (t : ℕ) :
    receivedWindowBall τ P enc u t =
      {y | ∃ e ∈ P, ∀ s : Fin (t + τ + 1), y s = enc u s + e s} := by rfl

theorem mem_receivedWindowBall_iff {M X : Type*} [Add X] {τ : ℕ} {P : Set (ℕ → X)}
    {enc : (ℕ → M) → (ℕ → X)} {u : ℕ → M} {t : ℕ} {y : Fin (t + τ + 1) → X} :
    y ∈ receivedWindowBall τ P enc u t ↔
      ∃ e ∈ P, ∀ s : Fin (t + τ + 1), y s = enc u s + e s := by rfl

/-- Delay-`τ` error recoverability against `P : Set (ℕ → X)`. -/
def IsErrorDelayRecoverable {M X : Type*} [Add X] (τ : ℕ) (P : Set (ℕ → X))
    (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  ∀ (t : ℕ) (u₁ u₂ : ℕ → M) (e₁ e₂ : ℕ → X),
    e₁ ∈ P → e₂ ∈ P → (∀ s ≤ t + τ, enc u₁ s + e₁ s = enc u₂ s + e₂ s) → u₁ t = u₂ t

/-- Explicit unfolding equation for `IsErrorDelayRecoverable`. -/
theorem isErrorDelayRecoverable_def {M X : Type*} [Add X] (τ : ℕ) (P : Set (ℕ → X))
    (enc : (ℕ → M) → (ℕ → X)) :
    IsErrorDelayRecoverable τ P enc =
      ∀ (t : ℕ) (u₁ u₂ : ℕ → M) (e₁ e₂ : ℕ → X),
        e₁ ∈ P → e₂ ∈ P →
          (∀ s ≤ t + τ, enc u₁ s + e₁ s = enc u₂ s + e₂ s) → u₁ t = u₂ t := by rfl

/-- Monotonicity of `IsErrorDelayRecoverable` in the decoding delay `τ`. -/
theorem IsErrorDelayRecoverable.mono_τ {M X : Type*} [Add X] {τ₁ τ₂ : ℕ} {P : Set (ℕ → X)}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsErrorDelayRecoverable τ₁ P enc) (hτ : τ₁ ≤ τ₂) :
    IsErrorDelayRecoverable τ₂ P enc :=
  fun t u₁ u₂ e₁ e₂ he₁ he₂ heq ↦
    h t u₁ u₂ e₁ e₂ he₁ he₂ fun s hs ↦ heq s (hs.trans (Nat.add_le_add_left hτ t))

/-- Disjoint-ball characterization of delay-`τ` error recoverability (`B(X) ∩ B(X̃) = ∅`). -/
theorem isErrorDelayRecoverable_iff_disjoint_receivedWindowBall {M X : Type*} [Add X]
    (τ : ℕ) (P : Set (ℕ → X)) (enc : (ℕ → M) → (ℕ → X)) :
    IsErrorDelayRecoverable τ P enc ↔
      ∀ (t : ℕ) (u₁ u₂ : ℕ → M), u₁ t ≠ u₂ t →
        Disjoint (receivedWindowBall τ P enc u₁ t) (receivedWindowBall τ P enc u₂ t) := by
  constructor
  · intro hrec t u₁ u₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨e₁, he₁, hy₁⟩ ⟨e₂, he₂, hy₂⟩
    apply hne
    refine hrec t u₁ u₂ e₁ e₂ he₁ he₂ fun s hs ↦ ?_
    have hs_lt : s < t + τ + 1 := Nat.lt_succ_of_le hs
    rw [← hy₁ ⟨s, hs_lt⟩, ← hy₂ ⟨s, hs_lt⟩]
  · intro hdisj t u₁ u₂ e₁ e₂ he₁ he₂ heq
    by_contra hne
    let y : Fin (t + τ + 1) → X := fun s ↦ enc u₁ s.1 + e₁ s.1
    have hy₁ : y ∈ receivedWindowBall τ P enc u₁ t := ⟨e₁, he₁, fun _ ↦ rfl⟩
    have hy₂ : y ∈ receivedWindowBall τ P enc u₂ t :=
      ⟨e₂, he₂, fun s ↦ heq s.1 (Nat.le_of_lt_succ s.2)⟩
    exact Set.disjoint_left.mp (hdisj t u₁ u₂ hne) hy₁ hy₂

/-- An `(a, w, τ)` random-error-correcting streaming code (`(a, w, τ)-SC_ERR`). -/
def IsRandomErrorStreamingCode {M X : Type*} [AddZeroClass X] (a w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧ IsErrorDelayRecoverable τ {e : ℕ → X | IsSWWindowError a w e} enc

/-- Explicit unfolding equation for `IsRandomErrorStreamingCode`. -/
theorem isRandomErrorStreamingCode_def {M X : Type*} [AddZeroClass X] (a w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) :
    IsRandomErrorStreamingCode a w τ enc =
      (IsCausalPacketEncoder enc ∧
        IsErrorDelayRecoverable τ {e : ℕ → X | IsSWWindowError a w e} enc) := by rfl

/-- Monotonicity of `IsRandomErrorStreamingCode` in the decoding delay `τ`. -/
theorem IsRandomErrorStreamingCode.mono_τ {M X : Type*} [AddZeroClass X] {a w τ₁ τ₂ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsRandomErrorStreamingCode a w τ₁ enc) (hτ : τ₁ ≤ τ₂) :
    IsRandomErrorStreamingCode a w τ₂ enc :=
  ⟨h.1, h.2.mono_τ hτ⟩

end RandomErrorCode

/-! ### 4. Periodic horizon converse and `(a, w, τ)` sliding-window erasure rate bounds -/

section RateBoundAndAchievability

private lemma mul_le_of_forall_horizon_add {K x y : ℕ}
    (h : ∀ M : ℕ, M * x ≤ (M + K) * y) : x ≤ y := by
  by_contra hlt
  have hxy : y + 1 ≤ x := by omega
  have hM := h (K * y + 1)
  have h1 : (K * y + 1) * (y + 1) ≤ (K * y + 1) * x := Nat.mul_le_mul_left _ hxy
  have h2 : (K * y + 1 + K) * y < (K * y + 1) * (y + 1) := by nlinarith
  omega

private lemma windowEval_periodic_injective {A : Type*} {k n P g b τ : ℕ} (a₀ : A)
    (hP : 0 < P) (hg : g ≤ P) (hb : b = P - g)
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hrec : IsDelayRecoverable τ (periodicBurstPattern b g) enc) (M : ℕ) :
    Function.Injective (fun (v : Fin (M * P) → Fin k → A)
      (p : Fin (M + (τ / P + 1)) × Fin g) ↦
      enc (fun t ↦ if h : t < M * P then v ⟨t, h⟩ else fun _ ↦ a₀)
        (p.1.1 * P + b + p.2.1)) := by
  let K := τ / P + 1
  have hτK : τ < K * P := by
    dsimp only [K]; rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_lt τ hP; have hdiv := Nat.div_add_mod' τ P; omega
  have hgb : g + b = P := by omega
  intro v₁ v₂ hEq; ext t i
  let ext₁ : ℕ → Fin k → A := fun s ↦ if h : s < M * P then v₁ ⟨s, h⟩ else fun _ ↦ a₀
  let ext₂ : ℕ → Fin k → A := fun s ↦ if h : s < M * P then v₂ ⟨s, h⟩ else fun _ ↦ a₀
  have ht_eq : ext₁ t.1 = ext₂ t.1 := by
    refine hrec t.1 ext₁ ext₂ fun s hs hsE ↦ ?_
    have hs_bound : s < P * (M + K) := by
      have _ht_lt : t.1 < M * P := t.2
      calc s ≤ t.1 + τ := hs
        _ < M * P + K * P := by omega
        _ = P * (M + K) := by ring
    rw [mem_periodicBurstPattern_iff, hgb] at hsE
    have hs_mod := Nat.mod_lt s hP
    have hval := congr_fun hEq
      (⟨s / P, Nat.div_lt_of_lt_mul hs_bound⟩, ⟨s % P - b, by omega⟩)
    have hslot : (s / P) * P + b + (s % P - b) = s := by
      have hdm := Nat.div_add_mod' s P; omega
    dsimp only at hval; rwa [hslot] at hval
  have ht_lt : t.1 < M * P := t.2
  simp only [ext₁, ext₂, ht_lt, ↓reduceDIte] at ht_eq; exact congr_fun ht_eq i

/-- Periodic burst-erasure horizon bound (finite-alphabet nonlinear form, arbitrary delay `τ`). -/
theorem mul_le_of_isDelayRecoverable_periodicBurstPattern_finite
    {A : Type*} [Finite A] [Nontrivial A] {k n P g b τ : ℕ}
    (hP : 0 < P) (hg : g ≤ P) (hb : b = P - g)
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hrec : IsDelayRecoverable τ (periodicBurstPattern b g) enc) :
    k * P ≤ n * g := by
  cases nonempty_fintype A
  obtain ⟨a₀, _, _⟩ := exists_pair_ne A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  refine mul_le_of_forall_horizon_add (K := τ / P + 1) fun M ↦ ?_
  have hcard := Fintype.card_le_of_injective _ (windowEval_periodic_injective a₀ hP hg hb hrec M)
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, ← pow_mul] at hcard
  have hexp := (Nat.pow_le_pow_iff_right hcardA).mp hcard
  calc M * (k * P) = k * (M * P) := by ring
    _ ≤ n * ((M + (τ / P + 1)) * g) := hexp
    _ = (M + (τ / P + 1)) * (n * g) := by ring

/-- Periodic burst-erasure horizon bound (arbitrary-field linear form, arbitrary delay `τ`). -/
theorem mul_le_of_isDelayRecoverable_periodicBurstPattern_linear
    {F : Type*} [Field F] {k n P g b τ : ℕ}
    (hP : 0 < P) (hg : g ≤ P) (hb : b = P - g)
    {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hrec : IsDelayRecoverable τ (periodicBurstPattern b g) enc) :
    k * P ≤ n * g := by
  refine mul_le_of_forall_horizon_add (K := τ / P + 1) fun M ↦ ?_
  let K := τ / P + 1
  let φ : (Fin (M * P) → Fin k → F) →ₗ[F] (Fin (M + K) × Fin g → Fin n → F) :=
    { toFun := fun v p ↦
        enc (fun t ↦ if h : t < M * P then v ⟨t, h⟩ else 0) (p.1.1 * P + b + p.2.1)
      map_add' := fun v₁ v₂ ↦ by
        ext p j
        rw [show (fun t ↦ if h : t < M * P then (v₁ + v₂) ⟨t, h⟩ else (0 : Fin k → F)) =
            (fun t ↦ if h : t < M * P then v₁ ⟨t, h⟩ else 0) +
              (fun t ↦ if h : t < M * P then v₂ ⟨t, h⟩ else 0) by
          ext t i; by_cases h : t < M * P <;> simp [h], map_add]; rfl
      map_smul' := fun c v ↦ by
        ext p j
        rw [show (fun t ↦ if h : t < M * P then (c • v) ⟨t, h⟩ else (0 : Fin k → F)) =
            c • (fun t ↦ if h : t < M * P then v ⟨t, h⟩ else 0) by
          ext t i; by_cases h : t < M * P <;> simp [h], map_smul]; rfl }
  have hinj : Function.Injective φ := windowEval_periodic_injective (0 : F) hP hg hb hrec M
  have hfinrank : Module.finrank F (Fin (M * P) → Fin k → F) ≤
      Module.finrank F (Fin (M + K) × Fin g → Fin n → F) :=
    (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_le (LinearMap.range φ))
  simp only [Module.finrank_pi_fintype, CommSemiring.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one] at hfinrank
  calc M * (k * P) = M * P * k := by ring
    _ ≤ (M + K) * g * n := hfinrank
    _ = (M + K) * (n * g) := by ring

/-- Every periodic burst pattern `periodicBurstPattern b (w - b)` with `b ≤ a` and `b ≤ w` is an
`(a, w)` sliding-window random erasure pattern. -/
theorem isSWWindowErasure_periodicBurstPattern {a b w : ℕ} (hba : b ≤ a) (hbw : b ≤ w) :
    IsSWWindowErasure a w (periodicBurstPattern b (w - b)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | _hw
  · have hb0 : b = 0 := by omega
    subst hb0; simp
  · intro t
    let S : Finset ℕ := (periodicBurstPattern b (w - b) ∩ Set.Ico t (t + w)).toFinset
    rw [Set.ncard_eq_toFinset_card']
    have hgb : (w - b) + b = w := Nat.sub_add_cancel hbw
    let f : S → Fin b := fun s ↦ ⟨s.1 % w, by
      have hmem := (Set.mem_toFinset.mp s.2).1
      rwa [mem_periodicBurstPattern_iff, hgb] at hmem⟩
    have hinj : Function.Injective f := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
      have hs₁_ico : t ≤ s₁ ∧ s₁ < t + w := (Set.mem_toFinset.mp hs₁).2
      have hs₂_ico : t ≤ s₂ ∧ s₂ < t + w := (Set.mem_toFinset.mp hs₂).2
      have hmod : s₁ % w = s₂ % w := Fin.ext_iff.mp h
      have hdm₁ := Nat.div_add_mod s₁ w; have hdm₂ := Nat.div_add_mod s₂ w
      have hdiv : s₁ / w = s₂ / w := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : w * (s₁ / w + 1) ≤ w * (s₂ / w) := Nat.mul_le_mul_left w hlt
          rw [Nat.mul_succ] at hmul; omega
        · have hmul : w * (s₂ / w + 1) ≤ w * (s₁ / w) := Nat.mul_le_mul_left w hgt
          rw [Nat.mul_succ] at hmul; omega
      rw [hdiv] at hdm₁
      have hs_eq : s₁ = s₂ := by omega
      exact Subtype.ext hs_eq
    have hcard : S.card ≤ b := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    exact hcard.trans hba

private lemma sw_rate_le_of_mul_le {k n a w : ℕ} (haw : a < w) (hn : 0 < n)
    (hmul : k * w ≤ n * (w - a)) :
    (k : ℚ) / (n : ℚ) ≤ (w - a : ℚ) / w := by
  have hw_pos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (by omega : 0 < w)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hcast : ((w - a : ℕ) : ℚ) = (w : ℚ) - (a : ℚ) := Nat.cast_sub haw.le
  rw [div_le_div_iff₀ hn_pos hw_pos, ← hcast, mul_comm _ (n : ℚ)]
  exact_mod_cast hmul

/-- Cross-multiplied finite-field rate bound `k * w ≤ n * (w - a)` for any `(a, w, τ)`
sliding-window erasure streaming code with `a < w`. -/
theorem IsSWWindowStreamingCode.mul_le_of_finite {F : Type*} [Finite F] [Field F]
    {k n a w τ : ℕ} {enc : (ℕ → Fin k → F) → (ℕ → Fin n → F)}
    (hcode : IsSWWindowStreamingCode a w τ enc) (haw : a < w) :
    k * w ≤ n * (w - a) :=
  mul_le_of_isDelayRecoverable_periodicBurstPattern_finite (by omega : 0 < w)
    (Nat.sub_le w a) (by omega : a = w - (w - a))
    (hcode.2 _ (isSWWindowErasure_periodicBurstPattern le_rfl haw.le))

/-- Finite-field rate upper bound `k / n ≤ (w - a : ℚ) / w` for any `(a, w, τ)` sliding-window
erasure streaming code with `a < w` and `0 < n`. -/
theorem IsSWWindowStreamingCode.rate_le {F : Type*} [Finite F] [Field F]
    {k n a w τ : ℕ} {enc : (ℕ → Fin k → F) → (ℕ → Fin n → F)}
    (hcode : IsSWWindowStreamingCode a w τ enc) (haw : a < w) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ (w - a : ℚ) / w :=
  sw_rate_le_of_mul_le haw hn (hcode.mul_le_of_finite haw)

/-- Cross-multiplied arbitrary-field linear rate bound `k * w ≤ n * (w - a)` for any `F`-linear
`(a, w, τ)` sliding-window erasure streaming code with `a < w`. -/
theorem IsSWWindowStreamingCode.mul_le_of_linear {F : Type*} [Field F]
    {k n a w τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsSWWindowStreamingCode a w τ enc) (haw : a < w) :
    k * w ≤ n * (w - a) :=
  mul_le_of_isDelayRecoverable_periodicBurstPattern_linear (by omega : 0 < w)
    (Nat.sub_le w a) (by omega : a = w - (w - a))
    (hcode.2 _ (isSWWindowErasure_periodicBurstPattern le_rfl haw.le))

/-- Arbitrary-field linear rate upper bound `k / n ≤ (w - a : ℚ) / w` for any `F`-linear
`(a, w, τ)` sliding-window erasure streaming code with `a < w` and `0 < n`. -/
theorem IsSWWindowStreamingCode.linear_rate_le {F : Type*} [Field F]
    {k n a w τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsSWWindowStreamingCode a w τ enc) (haw : a < w) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ (w - a : ℚ) / w :=
  sw_rate_le_of_mul_le haw hn (hcode.mul_le_of_linear haw)

private lemma isScalarStreamingRecoverable_of_forall_ncard_le_sw {F : Type*} [Field F]
    {a w : ℕ} (haw : a < w) {C : TauCeti.LinearCode F (Fin w)}
    (hrec : ∀ s : Set (Fin w), s.ncard ≤ a → IsSubsetRecoverableFromCompl C s) :
    IsScalarStreamingRecoverable a a (w - 1) C := by
  rw [isScalarStreamingRecoverable_def, isScalarRecoveryB2_def, isScalarRecoveryR2_def]
  refine ⟨isScalarRecoveryB1_of_le le_rfl C, isScalarRecoveryR1_of_le le_rfl C, ?_,
    fun s _ hs ↦ hrec s hs⟩
  intro t _ _
  refine hrec _ ?_
  let φ : Fin a → Fin w := fun r ↦ ⟨t + r.1, by omega⟩
  have hsub : {i : Fin w | t ≤ i.1 ∧ i.1 < t + a} ⊆ φ '' Set.univ := fun i ⟨hti, hlt⟩ ↦
    ⟨⟨i.1 - t, by omega⟩, Set.mem_univ _, Fin.ext (by dsimp only [φ]; omega)⟩
  simpa using (Set.ncard_le_ncard hsub (Set.finite_univ.image φ)).trans
    (Set.ncard_image_le Set.finite_univ)

private def swErasureParityCheck {F : Type*} [Zero F] [One F] {a w : ℕ} (haw : a < w)
    (M : Matrix (Fin a) (Fin (w - a)) F) : Matrix (Fin a) (Fin w) F :=
  (PaperLib.Matrix.systematicParityCheck M).submatrix id
    (finCongr (by omega : a + (w - a) = w)).symm

private lemma isScalarStreamingRecoverable_swErasureParityCheck {F : Type*} [Field F]
    {a w : ℕ} (haw : a < w) {M : Matrix (Fin a) (Fin (w - a)) F}
    (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsScalarStreamingRecoverable a a (w - 1)
      (swErasureParityCheck haw M).checkedBy := by
  refine isScalarStreamingRecoverable_of_forall_ncard_le_sw haw fun s hs ↦ ?_
  rw [isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  let e : Fin (a + (w - a)) ≃ Fin w := finCongr (by omega)
  exact (PaperLib.Matrix.linearIndepOn_col_systematicParityCheck hM (s := e.symm '' s)
    (by rwa [Set.ncard_image_of_injective s e.symm.injective])).comp_of_image
    e.symm.injective.injOn

private noncomputable def swErasureMDSStreamingEncoder {F : Type*} [Field F]
    {a w : ℕ} (haw : a < w) {M : Matrix (Fin a) (Fin (w - a)) F}
    (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    (ℕ → Fin (w - a) → F) →ₗ[F] (ℕ → Fin w → F) :=
  let H := swErasureParityCheck haw M
  let hrec := isScalarStreamingRecoverable_swErasureParityCheck haw hM
  diagonalEmbed (systematicScalarEncoder (Nat.sub_le w a)
    (by have := sub_le_finrank_checkedBy H; omega)
    (hrec.b2.isSubsetRecoverableFromCompl_ge le_rfl (by omega) (by omega) (by omega)))

private lemma isSWWindowStreamingCode_swErasureMDSStreamingEncoder {F : Type*} [Field F]
    {a w τ : ℕ} (haw : a < w) (hwτ : w - 1 ≤ τ)
    {M : Matrix (Fin a) (Fin (w - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsCausalPacketEncoder (swErasureMDSStreamingEncoder haw hM) ∧
    IsSystematicPacketEncoder (Nat.sub_le w a) (swErasureMDSStreamingEncoder haw hM) ∧
    IsSWWindowStreamingCode a w τ (swErasureMDSStreamingEncoder haw hM) := by
  have hrec := isScalarStreamingRecoverable_swErasureParityCheck haw hM
  have hsc : IsStreamingCode a a (w - 1) (swErasureMDSStreamingEncoder haw hM) :=
    isStreamingCode_diagonalEmbed_systematicScalarEncoder le_rfl (by omega) (by omega) (by omega)
      _ hrec
  have hsw : IsSWWindowStreamingCode a ((w - 1) + 1) (w - 1)
      (swErasureMDSStreamingEncoder haw hM) :=
    (isSWWindowStreamingCode_succ_iff_isStreamingCode _).mpr hsc
  have hsw' : IsSWWindowStreamingCode a w (w - 1)
      (swErasureMDSStreamingEncoder haw hM) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ w)] using hsw
  exact ⟨isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _),
    isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _),
    hsw'.mono_τ hwτ⟩

/-- Rate-optimal MDS diagonal-embedding achievability for `(a, w, τ)` sliding-window erasure
streaming codes: for `a < w`, `w - 1 ≤ τ`, and `((w - 1 : ℕ) : ENat) ≤ ENat.card F`, diagonal
embedding of a `[w, w - a]` systematic MDS code yields an explicit `F`-linear causal systematic
`(a, w, τ)` sliding-window streaming code of rate `(w - a : ℚ) / w`. -/
theorem exists_rateOptimal_swWindowStreamingCode_of_le_enatCard
    {F : Type*} [Field F] {a w τ : ℕ} (haw : a < w) (hwτ : w - 1 ≤ τ)
    (hcard : ((w - 1 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ enc : (ℕ → Fin (w - a) → F) →ₗ[F] (ℕ → Fin w → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.sub_le w a) enc ∧
      IsSWWindowStreamingCode a w τ enc := by
  have hcard' : ((a + (w - a) - 1 : ℕ) : ENat) ≤ ENat.card F := by
    simpa [show a + (w - a) - 1 = w - 1 by omega] using hcard
  obtain ⟨M, hM⟩ := PaperLib.Matrix.exists_isTotallyNonsingular_of_le_enatCard (F := F)
    (r := a) (m := w - a) (by omega) hcard'
  exact ⟨swErasureMDSStreamingEncoder haw hM,
    isSWWindowStreamingCode_swErasureMDSStreamingEncoder haw hwτ hM⟩

/-- Finite-field specialization of `exists_rateOptimal_swWindowStreamingCode_of_le_enatCard`. -/
theorem exists_rateOptimal_swWindowStreamingCode_of_le_natCard
    {F : Type*} [Field F] [Finite F] {a w τ : ℕ} (haw : a < w) (hwτ : w - 1 ≤ τ)
    (hcard : w - 1 ≤ Nat.card F) :
    ∃ enc : (ℕ → Fin (w - a) → F) →ₗ[F] (ℕ → Fin w → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.sub_le w a) enc ∧
      IsSWWindowStreamingCode a w τ enc :=
  exists_rateOptimal_swWindowStreamingCode_of_le_enatCard haw hwτ
    (by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcard)

/-! #### Concrete `ZMod 3` non-vacuity and sharpness witnesses for `(a, w, τ) = (2, 3, 2)` -/

local instance instFactPrimeThreeErrorChannel : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete rate-`1 / 3` witness over `ZMod 3` for `(a, w, τ) = (2, 3, 2)`. -/
theorem exists_swWindowStreamingCode_two_three_two_zmod3 :
    ∃ enc : (ℕ → Fin 1 → ZMod 3) →ₗ[ZMod 3] (ℕ → Fin 3 → ZMod 3),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by decide : 1 ≤ 3) enc ∧
      IsSWWindowStreamingCode 2 3 2 enc ∧
      ((1 : ℚ) / (3 : ℚ) = (3 - 2 : ℚ) / 3) := by
  have hcard : 3 - 1 ≤ Nat.card (ZMod 3) := by rw [Nat.card_zmod 3]; decide
  obtain ⟨enc, hcausal, hsys, hcode⟩ :=
    exists_rateOptimal_swWindowStreamingCode_of_le_natCard (F := ZMod 3)
      (by decide : 2 < 3) (by decide : 3 - 1 ≤ 2) hcard
  exact ⟨enc, hcausal, hsys, hcode, by norm_num⟩

/-- Sharpness over `ZMod 3`: no `(2, 3, τ)` sliding-window erasure streaming code can achieve rate
`2 / 3 > 1 / 3`. -/
theorem not_isSWWindowStreamingCode_two_three_two_three_zmod3 (τ : ℕ)
    (enc : (ℕ → Fin 2 → ZMod 3) → (ℕ → Fin 3 → ZMod 3)) :
    ¬ IsSWWindowStreamingCode 2 3 τ enc := by
  intro h; have hmul := h.mul_le_of_finite (by decide : 2 < 3); omega

end RateBoundAndAchievability
end PaperLib.InformationTheory
