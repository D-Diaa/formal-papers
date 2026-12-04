module

public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Ordinal End-Logarithm and Transfinite Hyperexponentials

This module develops ordinal left subtraction, the end-logarithm $\ell \xi$, the base
hyperexponential $e(\xi) = -1 + \omega^\xi = \omega^\xi - 1$, and the transfinite hyperexponential
hierarchy $\langle e^\zeta \rangle_{\zeta \in \mathrm{On}}$, together with their algebraic,
order-theoretic, and Veblen fixed-point properties.

## Main declarations

- `Ordinal.existsUnique_add_eq_of_lt`, `Ordinal.existsUnique_add_eq_of_le`,
  `Ordinal.sub_lt_sub_of_lt`: existence, uniqueness, and strict left-monotonicity of ordinal left
  subtraction $-\zeta + \xi = \xi - \zeta$ for $\zeta < \xi$ (and $\zeta \le \xi$).
- `Ordinal.exists_eq_add_isPrincipal_of_pos`, `Ordinal.eq_one_or_isSuccLimit_of_isPrincipal`:
  decomposition of any positive ordinal as $\alpha + \Delta$ with $\Delta > 0$ additively principal
  ($1$ or a limit ordinal).
- `Ordinal.endLog`: the end-logarithm $\ell \xi$ of an ordinal $\xi$, giving the unique $\beta$ such
  that $\xi = \alpha + \omega^\beta$ when $\xi > 0$, and $\ell 0 = 0$.
- `Ordinal.exists_add_omega0_opow_endLog`, `Ordinal.existsUnique_endLog`: existence and uniqueness
  of the end-logarithm decomposition $\xi = \alpha + \omega^\beta$ for $\xi > 0$.
- `Ordinal.endLog_add`, `Ordinal.endLog_le_self`, `Ordinal.endLog_pos_iff`,
  `Ordinal.isSuccLimit_iff_endLog_pos`: right-absorption $\ell(\gamma + \delta) = \ell \delta$ for
  $\delta > 0$, bound $\ell \xi \le \xi$, and characterization of successor-limit ordinals via
  $\ell \xi > 0$.
- `Ordinal.baseHyperexp`, `Ordinal.isSuccLimit_of_mem_range_baseHyperexp_of_pos`,
  `Ordinal.isNormal_baseHyperexp`: the base hyperexponential $e(\xi) = -1 + \omega^\xi = \omega^\xi
  - 1$, the limit-ordinal property of positive ordinals in its range, and its normality.
- `Ordinal.hyperexp`: the transfinite hyperexponential $e^\zeta \xi$.
- `Ordinal.IsNormalFamily`, `Ordinal.hyperexp_isNormalFamily`,
  `Ordinal.hyperexp_le_of_isNormalFamily`: predicate for a family of normal ordinal functions
  satisfying $g^1 = e$ and $g^{\alpha + \beta} = g^\alpha \circ g^\beta$, and the pointwise
  minimality of `Ordinal.hyperexp`.
- `Ordinal.isNormal_hyperexp`, `Ordinal.hyperexp_add`, `Ordinal.hyperexp_omega0_opow_add_one`,
  `Ordinal.hyperexp_add_omega0_opow_add_one`: normality, additive index composition
  $e^{\alpha + \beta} = e^\alpha \circ e^\beta$, and limit-index successor identities.
- `Ordinal.hyperexp_natCast_one`, `Ordinal.hyperexp_omega0_one_add`, `Ordinal.hyperexp_omega0_one`,
  `Ordinal.hyperexp_omega0_of_omega0_le`, `Ordinal.isSuccLimit_hyperexp_one`,
  `Ordinal.omega0_add_one_lt_hyperexp_one_add`: evaluation at finite indices and $\omega$ in terms
  of iterated $\omega$-towers and $\varepsilon$-numbers, and limit/growth bounds for $e^\Lambda 1$.
- `Ordinal.mem_range_hyperexp_omega0_opow`, `Ordinal.hyperexp_omega0_opow_succ_eq_deriv`: Veblen
  fixed-point characterization of $\mathrm{range}(e^{\omega^\gamma})$ for $\gamma \ne 0$ and
  derivative enumeration $e^{\omega^{\gamma + 1}} = \mathrm{deriv}(e^{\omega^\gamma})$.
-/

public section

section EndLogarithm

open Order

namespace Ordinal

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

/-- For ordinals $\zeta \le \xi$, there exists a unique ordinal $\eta$ such that
$\zeta + \eta = \xi$, given by left subtraction $\xi - \zeta$. -/
theorem existsUnique_add_eq_of_le {ζ ξ : Ordinal.{u}} (h : ζ ≤ ξ) :
    ∃! η : Ordinal.{u}, ζ + η = ξ := by
  refine ⟨ξ - ζ, Ordinal.add_sub_cancel_of_le h, fun η hη ↦ ?_⟩
  rw [← hη, Ordinal.add_sub_cancel]

/-- For ordinals $\zeta < \xi$, there exists a unique ordinal $\eta$ such that
$\zeta + \eta = \xi$, given by left subtraction $\xi - \zeta$. -/
theorem existsUnique_add_eq_of_lt {ζ ξ : Ordinal.{u}} (h : ζ < ξ) :
    ∃! η : Ordinal.{u}, ζ + η = ξ :=
  existsUnique_add_eq_of_le h.le

/-- Strict monotonicity of ordinal subtraction on the left when the subtracted ordinal is at most
both operands: if $a \le b$ and $b < c$, then $b - a < c - a$. -/
theorem sub_lt_sub_of_lt {a b c : Ordinal.{u}} (hab : a ≤ b) (hbc : b < c) :
    b - a < c - a :=
  lt_of_not_ge fun hle ↦ hbc.not_ge
    ((Ordinal.le_add_sub c a).trans
      ((add_le_add_right hle a).trans_eq (Ordinal.add_sub_cancel_of_le hab)))

/-- The end-logarithm $\ell \xi$ of an ordinal $\xi$: for $\xi > 0$, $\ell \xi$ is the unique
ordinal $\beta$ such that $\xi = \alpha + \omega^\beta$ for some ordinal $\alpha$, and
$\ell 0 = 0$. -/
noncomputable def endLog (ξ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | ∃ α : Ordinal.{u}, ξ = α + ω ^ β}

/-- Unfolding identity for `Ordinal.endLog`. -/
theorem endLog_def (ξ : Ordinal.{u}) :
    endLog ξ = sInf {β : Ordinal.{u} | ∃ α : Ordinal.{u}, ξ = α + ω ^ β} := by
  rw [endLog]

/-- The end-logarithm of $0$ is $0$: $\ell 0 = 0$. -/
@[simp, grind =]
theorem endLog_zero : endLog (0 : Ordinal.{u}) = 0 := by
  have h : {β : Ordinal.{u} | ∃ α : Ordinal.{u}, (0 : Ordinal.{u}) = α + ω ^ β} = ∅ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro α hα
    exact (lt_of_lt_of_le (opow_pos β omega0_pos) (le_add_left le_rfl)).ne hα
  simp [endLog, h]

/-- If $\alpha_1 + \omega^{\beta_1} = \alpha_2 + \omega^{\beta_2}$, then $\beta_1 = \beta_2$. -/
theorem eq_of_add_omega0_opow_eq {α₁ α₂ β₁ β₂ : Ordinal.{u}}
    (h : α₁ + ω ^ β₁ = α₂ + ω ^ β₂) : β₁ = β₂ := by
  wlog hlt : β₁ < β₂ generalizing α₁ α₂ β₁ β₂
  · obtain hle | hgt := le_or_gt β₂ β₁
    · obtain rfl | hlt' := hle.eq_or_lt
      · rfl
      · exact (this h.symm hlt').symm
    · exact absurd hgt hlt
  exfalso
  obtain hα | hα := lt_or_ge α₁ α₂
  · have hsub : α₁ + (α₂ - α₁ + ω ^ β₂) = α₁ + ω ^ β₁ := by
      rw [← add_assoc, Ordinal.add_sub_cancel_of_le hα.le, h]
    have h1 : α₂ - α₁ + ω ^ β₂ = ω ^ β₁ := add_left_cancel hsub
    have h2 : ω ^ β₂ ≤ ω ^ β₁ := (le_add_left le_rfl).trans_eq h1
    exact ((isNormal_opow one_lt_omega0).strictMono hlt).not_ge h2
  · have hsub : α₂ + (α₁ - α₂ + ω ^ β₁) = α₂ + ω ^ β₂ := by
      rw [← add_assoc, Ordinal.add_sub_cancel_of_le hα, h]
    have h1 : α₁ - α₂ + ω ^ β₁ = ω ^ β₂ := add_left_cancel hsub
    have h2 : α₁ - α₂ < ω ^ β₂ := (lt_add_of_pos_right _ (opow_pos β₁ omega0_pos)).trans_eq h1
    have h3 : ω ^ β₁ < ω ^ β₂ := (isNormal_opow one_lt_omega0).strictMono hlt
    exact (isPrincipal_add_omega0_opow β₂ h2 h3).ne h1

/-- Every positive ordinal $\Gamma > 0$ decomposes as $\Gamma = \alpha + \Delta$ for some ordinal
$\alpha$ and some positive additively indecomposable ordinal $\Delta > 0$. -/
theorem exists_eq_add_isPrincipal_of_pos {Γ : Ordinal.{u}} (hΓ : 0 < Γ) :
    ∃ α Δ : Ordinal.{u}, 0 < Δ ∧ IsPrincipal (· + ·) Δ ∧ Γ = α + Δ := by
  induction Γ using WellFoundedLT.induction with
  | ind Γ ih =>
    by_cases hprin : IsPrincipal (· + ·) Γ
    · exact ⟨0, Γ, hΓ, hprin, (zero_add Γ).symm⟩
    · have hex : ∃ a < Γ, ∃ b < Γ, Γ ≤ a + b := by
        by_contra! h
        exact hprin fun a b ha hb ↦ h a ha b hb
      obtain ⟨a, ha, b, hb, hab⟩ := hex
      let c := Γ - a
      have hc_add : a + c = Γ := Ordinal.add_sub_cancel_of_le ha.le
      have hc_pos : 0 < c := pos_iff_ne_zero.2 fun hc0 ↦ by
        rw [hc0, add_zero] at hc_add
        exact ha.ne hc_add
      have hc_lt : c < Γ := by
        have hcb : c ≤ b := (add_le_add_iff_left a).1 (hc_add.symm ▸ hab)
        exact hcb.trans_lt hb
      obtain ⟨α', Δ, hΔ_pos, hΔ_prin, hc_eq⟩ := ih c hc_lt hc_pos
      exact ⟨a + α', Δ, hΔ_pos, hΔ_prin, by rw [add_assoc, ← hc_eq, hc_add]⟩

/-- Every positive additively indecomposable ordinal $\Delta > 0$ is either $1$ or a limit
ordinal. -/
theorem eq_one_or_isSuccLimit_of_isPrincipal {Δ : Ordinal.{u}}
    (hΔ_pos : 0 < Δ) (hΔ_prin : IsPrincipal (· + ·) Δ) :
    Δ = 1 ∨ IsSuccLimit Δ := by
  rcases zero_or_succ_or_isSuccLimit Δ with rfl | ⟨ζ, hζ⟩ | hlim
  · exact (lt_irrefl 0 hΔ_pos).elim
  · rcases eq_zero_or_pos ζ with rfl | hζ_pos
    · left
      rw [← hζ, Order.succ_eq_add_one, zero_add]
    · exfalso
      have h1_le : (1 : Ordinal.{u}) ≤ ζ := Order.one_le_iff_pos.2 hζ_pos
      have hζ_lt : ζ < Δ := hζ ▸ lt_succ ζ
      have h1_lt : (1 : Ordinal.{u}) < Δ := h1_le.trans_lt hζ_lt
      have hadd_lt : ζ + 1 < Δ := hΔ_prin hζ_lt h1_lt
      rw [← succ_eq_add_one, hζ] at hadd_lt
      exact lt_irrefl Δ hadd_lt
  · exact Or.inr hlim

/-- Every positive ordinal $\xi > 0$ can be written in the form $\xi = \alpha + \omega^\beta$ for
some ordinals $\alpha$ and $\beta$. -/
theorem exists_add_omega0_opow {ξ : Ordinal.{u}} (hξ : 0 < ξ) :
    ∃ α β : Ordinal.{u}, ξ = α + ω ^ β := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    obtain ⟨α₁, Δ, hΔ_pos, hΔ_prin, rfl⟩ := exists_eq_add_isPrincipal_of_pos hξ
    rcases eq_one_or_isSuccLimit_of_isPrincipal hΔ_pos hΔ_prin with rfl | hΔ_lim
    · exact ⟨α₁, 0, by rw [opow_zero]⟩
    · have hne : Δ ≠ 0 := hΔ_lim.bot_lt.ne'
      have hdiv : ω ^ log ω Δ * (Δ / ω ^ log ω Δ) + Δ % ω ^ log ω Δ = Δ :=
        div_add_mod Δ (ω ^ log ω Δ)
      obtain hr0 | hrpos := eq_zero_or_pos (Δ % ω ^ log ω Δ)
      · obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt Δ one_lt_omega0)
        have hqpos : 0 < Δ / ω ^ log ω Δ := div_opow_log_pos ω hne
        cases n with
        | zero =>
          rw [hn, Nat.cast_zero] at hqpos
          exact absurd hqpos (lt_irrefl 0)
        | succ n =>
          refine ⟨α₁ + ω ^ log ω Δ * n, log ω Δ, ?_⟩
          rw [add_assoc]
          congr 1
          conv_lhs =>
            rw [← hdiv, hr0, add_zero, hn, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      · have hmod_lt : Δ % ω ^ log ω Δ < α₁ + Δ :=
          (mod_opow_log_lt_self ω hne).trans_le (le_add_left le_rfl)
        obtain ⟨α₀, β, hr⟩ := ih (Δ % ω ^ log ω Δ) hmod_lt hrpos
        exact ⟨α₁ + ω ^ log ω Δ * (Δ / ω ^ log ω Δ) + α₀, β,
          by rw [add_assoc, add_assoc, ← hr, hdiv]⟩

/-- The end-logarithm of $\alpha + \omega^\beta$ is $\beta$. -/
@[simp, grind =]
theorem endLog_add_omega0_opow (α β : Ordinal.{u}) : endLog (α + ω ^ β) = β := by
  have hset : {γ : Ordinal.{u} | ∃ α' : Ordinal.{u}, α + ω ^ β = α' + ω ^ γ} = {β} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨α', h⟩ ↦ (eq_of_add_omega0_opow_eq h).symm, fun h ↦ ⟨α, by rw [h]⟩⟩
  rw [endLog, hset, csInf_singleton]

/-- The end-logarithm of $\omega^\beta$ is $\beta$. -/
@[simp, grind =]
theorem endLog_omega0_opow (β : Ordinal.{u}) : endLog (ω ^ β) = β := by
  simpa using endLog_add_omega0_opow 0 β

/-- The end-logarithm of $1$ is $0$: $\ell 1 = 0$. -/
@[simp, grind =]
theorem endLog_one : endLog (1 : Ordinal.{u}) = 0 := by
  simpa using endLog_omega0_opow (0 : Ordinal.{u})

/-- For every positive ordinal $\xi > 0$, there exists an ordinal $\alpha$ such that
$\xi = \alpha + \omega^{\ell \xi}$. -/
theorem exists_add_omega0_opow_endLog {ξ : Ordinal.{u}} (hξ : 0 < ξ) :
    ∃ α : Ordinal.{u}, ξ = α + ω ^ endLog ξ := by
  obtain ⟨α, β, rfl⟩ := exists_add_omega0_opow hξ
  exact ⟨α, by rw [endLog_add_omega0_opow]⟩

/-- For every positive ordinal $\xi > 0$, $\ell \xi$ is the unique ordinal $\beta$ such that
$\xi = \alpha + \omega^\beta$ for some ordinal $\alpha$. -/
theorem existsUnique_endLog {ξ : Ordinal.{u}} (hξ : 0 < ξ) :
    ∃! β : Ordinal.{u}, ∃ α : Ordinal.{u}, ξ = α + ω ^ β := by
  refine ⟨endLog ξ, exists_add_omega0_opow_endLog hξ, fun β ⟨α, hα⟩ ↦ ?_⟩
  rw [hα, endLog_add_omega0_opow]

/-- For any ordinal $\gamma$ and any positive ordinal $\delta > 0$,
$\ell(\gamma + \delta) = \ell \delta$. -/
theorem endLog_add {γ δ : Ordinal.{u}} (hδ : 0 < δ) : endLog (γ + δ) = endLog δ := by
  obtain ⟨α, hα⟩ := exists_add_omega0_opow_endLog hδ
  conv_lhs => rw [hα, ← add_assoc, endLog_add_omega0_opow]

/-- For every positive ordinal $\xi > 0$, $\omega^{\ell \xi} \le \xi$. -/
theorem omega0_opow_endLog_le {ξ : Ordinal.{u}} (hξ : 0 < ξ) : ω ^ endLog ξ ≤ ξ := by
  obtain ⟨α, hα⟩ := exists_add_omega0_opow_endLog hξ
  conv_rhs => rw [hα]
  exact le_add_left le_rfl

/-- For every ordinal $\xi$, the end-logarithm is bounded above by the base-$\omega$ logarithm:
$\ell \xi \le \log_\omega \xi$. -/
theorem endLog_le_log (ξ : Ordinal.{u}) : endLog ξ ≤ log ω ξ := by
  obtain rfl | hξ := eq_zero_or_pos ξ
  · simp
  · exact (opow_le_iff_le_log one_lt_omega0 hξ.ne').1 (omega0_opow_endLog_le hξ)

/-- For every ordinal $\xi$, the end-logarithm satisfies $\ell \xi \le \xi$. -/
theorem endLog_le_self (ξ : Ordinal.{u}) : endLog ξ ≤ ξ :=
  (endLog_le_log ξ).trans (log_le_self ω ξ)

/-- For any ordinal $\xi$, $\ell \xi > 0$ if and only if $\xi = \alpha + \omega^\beta$ for some
ordinals $\alpha$ and $\beta > 0$. -/
theorem endLog_pos_iff {ξ : Ordinal.{u}} :
    0 < endLog ξ ↔ ∃ α β : Ordinal.{u}, 0 < β ∧ ξ = α + ω ^ β := by
  refine ⟨fun h ↦ ?_, fun ⟨α, β, hβ, hξ⟩ ↦ by simpa [hξ] using hβ⟩
  obtain rfl | hξ := eq_zero_or_pos ξ
  · simp at h
  · exact ⟨_, endLog ξ, h, (exists_add_omega0_opow_endLog hξ).choose_spec⟩

/-- An ordinal $\xi$ is a successor limit ordinal if and only if its end-logarithm $\ell \xi$ is
positive. -/
theorem isSuccLimit_iff_endLog_pos {ξ : Ordinal.{u}} :
    IsSuccLimit ξ ↔ 0 < endLog ξ := by
  obtain rfl | hξ := eq_zero_or_pos ξ
  · simp [not_isSuccLimit_zero]
  · obtain ⟨α, hα⟩ := exists_add_omega0_opow_endLog hξ
    obtain hβ | hβ := eq_zero_or_pos (endLog ξ)
    · conv_lhs => rw [hα, hβ, opow_zero, ← succ_eq_add_one]
      simp [hβ]
    · conv_lhs => rw [hα]
      exact iff_of_true
        (isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 hβ.ne')) hβ

end Ordinal

end EndLogarithm

section Hyperexponentials

open Order

namespace Ordinal

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

/-- The base hyperexponential $e(\xi) = -1 + \omega^\xi = \omega^\xi - 1$. -/
noncomputable def baseHyperexp (ξ : Ordinal.{u}) : Ordinal.{u} := ω ^ ξ - 1

/-- Unfolding identity for `Ordinal.baseHyperexp`. -/
theorem baseHyperexp_def (ξ : Ordinal.{u}) : baseHyperexp ξ = ω ^ ξ - 1 := by
  rw [baseHyperexp]

/-- Left addition by $1$ recovers $\omega^\xi$: $1 + e(\xi) = \omega^\xi$. -/
theorem one_add_baseHyperexp (ξ : Ordinal.{u}) : 1 + baseHyperexp ξ = ω ^ ξ :=
  Ordinal.add_sub_cancel_of_le (one_le_iff_pos.2 (opow_pos ξ omega0_pos))

/-- We have $e(0) = -1 + \omega^0 = 0$. -/
@[simp, grind =]
theorem baseHyperexp_zero : baseHyperexp (0 : Ordinal.{u}) = 0 := by
  simp [baseHyperexp]

/-- For every nonzero ordinal $\xi \ne 0$, $e(\xi) = \omega^\xi$. -/
theorem baseHyperexp_of_ne_zero {ξ : Ordinal.{u}} (hξ : ξ ≠ 0) : baseHyperexp ξ = ω ^ ξ := by
  have h1 : (1 : Ordinal.{u}) < ω ^ (1 : Ordinal.{u}) := by simp [one_lt_omega0]
  have h2 : ω ^ (1 : Ordinal.{u}) ≤ ω ^ ξ :=
    opow_le_opow_right omega0_pos (one_le_iff_ne_zero.2 hξ)
  have h3 : 1 + ω ^ ξ = ω ^ ξ := add_of_omega0_opow_le (h1.trans_le h2) le_rfl
  simpa [baseHyperexp] using congrArg (· - 1) h3.symm |>.trans (Ordinal.add_sub_cancel 1 (ω ^ ξ))

/-- We have $e(1) = -1 + \omega^1 = \omega$. -/
@[simp, grind =]
theorem baseHyperexp_one : baseHyperexp (1 : Ordinal.{u}) = ω := by
  rw [baseHyperexp_of_ne_zero one_ne_zero, opow_one]

/-- Every positive ordinal in the range of `baseHyperexp` is a successor-limit ordinal. -/
theorem isSuccLimit_of_mem_range_baseHyperexp_of_pos {Θ : Ordinal.{u}}
    (hΘ : Θ ∈ Set.range baseHyperexp) (hpos : 0 < Θ) :
    IsSuccLimit Θ := by
  rcases hΘ with ⟨α, rfl⟩
  have hα : α ≠ 0 := by
    rintro rfl
    simp [baseHyperexp_zero] at hpos
  rw [baseHyperexp_of_ne_zero hα]
  exact isSuccLimit_opow_left isSuccLimit_omega0 hα

/-- The base hyperexponential $e(\xi) = -1 + \omega^\xi$ is a normal function. -/
theorem isNormal_baseHyperexp : IsNormal baseHyperexp.{u} := by
  rw [isNormal_iff]
  refine ⟨fun a b hab ↦ ?_, fun o ho a IH ↦ ?_⟩
  · obtain rfl | ha := eq_or_ne a 0
    · rw [baseHyperexp_zero, baseHyperexp_of_ne_zero hab.ne']
      exact opow_pos b omega0_pos
    · rw [baseHyperexp_of_ne_zero ha,
        baseHyperexp_of_ne_zero ((pos_iff_ne_zero.2 ha).trans hab).ne']
      exact (isNormal_opow one_lt_omega0).strictMono hab
  · rw [baseHyperexp_of_ne_zero ho.ne_bot]
    refine ((isNormal_opow one_lt_omega0).le_iff_forall_le ho).2 fun b hb ↦ ?_
    obtain rfl | hb0 := eq_or_ne b 0
    · have h1 : (1 : Ordinal.{u}) < o := by
        simpa [succ_eq_add_one] using ho.succ_lt hb
      have h2 : ω ^ (0 : Ordinal.{u}) ≤ baseHyperexp 1 := by
        rw [opow_zero, baseHyperexp_one]
        exact one_lt_omega0.le
      exact h2.trans (IH 1 h1)
    · rw [← baseHyperexp_of_ne_zero hb0]
      exact IH b hb

/-- Evaluating any Veblen function starting from `baseHyperexp` at $0$ yields $0$. -/
@[simp, grind =]
lemma veblenWith_baseHyperexp_zero (γ : Ordinal.{u}) :
    veblenWith baseHyperexp γ 0 = 0 := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    obtain rfl | hγ := eq_or_ne γ 0
    · simp
    · rw [veblenWith_of_ne_zero _ hγ, derivFamily_zero]
      exact nfpFamily_eq_self fun δ ↦ ih δ.1 δ.2

/-- The transfinite hyperexponential hierarchy $\langle e^\zeta \rangle_{\zeta \in \mathrm{On}}$,
where $e^0$ is the identity, $e^{\omega^\gamma}$ is the $\gamma$-th Veblen function starting with
$e^1 = e$, and $e^{\alpha + \beta} = e^\alpha \circ e^\beta$. -/
noncomputable def hyperexp (ζ ξ : Ordinal.{u}) : Ordinal.{u} :=
  if ζ = 0 then ξ
  else veblenWith baseHyperexp (log ω ζ) (hyperexp (ζ - ω ^ log ω ζ) ξ)
termination_by ζ
decreasing_by
  rename_i hζ
  exact sub_omega0_opow_log_lt hζ

/-- Unfolding identity for `Ordinal.hyperexp`. -/
theorem hyperexp_def (ζ ξ : Ordinal.{u}) :
    hyperexp ζ ξ =
      if ζ = 0 then ξ
      else veblenWith baseHyperexp (log ω ζ) (hyperexp (ζ - ω ^ log ω ζ) ξ) := by
  rw [hyperexp]

/-- The $0$-th hyperexponential $e^0$ is the identity function. -/
@[simp, grind =]
theorem hyperexp_zero (ξ : Ordinal.{u}) : hyperexp 0 ξ = ξ := by
  rw [hyperexp, ite_eq_left rfl]

/-- Recursive unfolding of `hyperexp` at a nonzero index $\zeta \ne 0$. -/
theorem hyperexp_of_ne_zero {ζ : Ordinal.{u}} (hζ : ζ ≠ 0) (ξ : Ordinal.{u}) :
    hyperexp ζ ξ = veblenWith baseHyperexp (log ω ζ) (hyperexp (ζ - ω ^ log ω ζ) ξ) := by
  rw [hyperexp, ite_eq_right hζ]

/-- At an additively indecomposable index $\omega^\gamma$, $e^{\omega^\gamma}$ coincides with the
$\gamma$-th Veblen function starting from `baseHyperexp`. -/
@[simp, grind =]
theorem hyperexp_omega0_opow (γ ξ : Ordinal.{u}) :
    hyperexp (ω ^ γ) ξ = veblenWith baseHyperexp γ ξ := by
  rw [hyperexp_of_ne_zero (opow_ne_zero γ omega0_ne_zero), log_opow one_lt_omega0,
    Ordinal.sub_self, hyperexp_zero]

/-- At index $1$, $e^1$ coincides with the base hyperexponential $e$. -/
@[simp, grind =]
theorem hyperexp_one (ξ : Ordinal.{u}) : hyperexp 1 ξ = baseHyperexp ξ := by
  simpa using hyperexp_omega0_opow 0 ξ

/-- For every ordinal $\zeta$, $e^\zeta 0 = 0$. -/
@[simp, grind =]
theorem hyperexp_zero_right (ζ : Ordinal.{u}) : hyperexp ζ 0 = 0 := by
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    obtain rfl | hζ := eq_or_ne ζ 0
    · simp
    · rw [hyperexp_of_ne_zero hζ, ih _ (sub_omega0_opow_log_lt hζ), veblenWith_baseHyperexp_zero]

/-- For every ordinal $\zeta$, the hyperexponential $e^\zeta$ is a normal function (strictly
increasing and continuous at limit ordinals). -/
theorem isNormal_hyperexp (ζ : Ordinal.{u}) : IsNormal (hyperexp ζ) := by
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    obtain rfl | hζ := eq_or_ne ζ 0
    · have h_eq : hyperexp (0 : Ordinal.{u}) = id := by ext ξ; exact hyperexp_zero ξ
      rw [h_eq]
      exact IsNormal.id
    · have h_eq : hyperexp ζ =
          fun ξ ↦ veblenWith baseHyperexp (log ω ζ) (hyperexp (ζ - ω ^ log ω ζ) ξ) := by
        ext ξ
        exact hyperexp_of_ne_zero hζ ξ
      rw [h_eq]
      exact (isNormal_veblenWith isNormal_baseHyperexp _).comp (ih _ (sub_omega0_opow_log_lt hζ))

/-- For every ordinal $\zeta$, $e^\zeta$ is strictly monotone. -/
theorem hyperexp_right_strictMono (ζ : Ordinal.{u}) : StrictMono (hyperexp ζ) :=
  (isNormal_hyperexp ζ).strictMono

/-- For every ordinal $\zeta$, $e^\zeta$ is monotone. -/
theorem hyperexp_right_monotone (ζ : Ordinal.{u}) : Monotone (hyperexp ζ) :=
  (isNormal_hyperexp ζ).monotone

/-- For every ordinal $\zeta$, $e^\zeta$ is injective. -/
theorem hyperexp_injective (ζ : Ordinal.{u}) : Function.Injective (hyperexp ζ) :=
  (hyperexp_right_strictMono ζ).injective

/-- Strict inequality characterization for `hyperexp ζ`: $e^\zeta a < e^\zeta b \iff a < b$. -/
@[simp, grind =]
theorem hyperexp_lt_hyperexp_iff_right {ζ a b : Ordinal.{u}} :
    hyperexp ζ a < hyperexp ζ b ↔ a < b :=
  (hyperexp_right_strictMono ζ).lt_iff_lt

/-- Weak inequality characterization for `hyperexp ζ`: $e^\zeta a \le e^\zeta b \iff a \le b$. -/
@[simp, grind =]
theorem hyperexp_le_hyperexp_iff_right {ζ a b : Ordinal.{u}} :
    hyperexp ζ a ≤ hyperexp ζ b ↔ a ≤ b :=
  (hyperexp_right_strictMono ζ).le_iff_le

/-- Equality characterization for `hyperexp ζ`: $e^\zeta a = e^\zeta b \iff a = b$. -/
@[simp, grind =]
theorem hyperexp_inj {ζ a b : Ordinal.{u}} :
    hyperexp ζ a = hyperexp ζ b ↔ a = b :=
  (hyperexp_injective ζ).eq_iff

/-- Every hyperexponential $e^\zeta$ is inflationary: $\xi \le e^\zeta \xi$. -/
theorem right_le_hyperexp (ζ ξ : Ordinal.{u}) : ξ ≤ hyperexp ζ ξ :=
  (hyperexp_right_strictMono ζ).le_apply

/-- Positivity characterization for `hyperexp`: $0 < e^\zeta \xi \iff 0 < \xi$. -/
@[simp, grind =]
theorem hyperexp_pos_iff {ζ ξ : Ordinal.{u}} : 0 < hyperexp ζ ξ ↔ 0 < ξ := by
  simpa only [hyperexp_zero_right] using hyperexp_lt_hyperexp_iff_right (ζ := ζ) (a := 0) (b := ξ)

/-- Zero characterization for `hyperexp`: $e^\zeta \xi = 0 \iff \xi = 0$. -/
@[simp, grind =]
theorem hyperexp_eq_zero_iff {ζ ξ : Ordinal.{u}} : hyperexp ζ ξ = 0 ↔ ξ = 0 := by
  simpa only [hyperexp_zero_right] using hyperexp_inj (ζ := ζ) (a := ξ) (b := 0)

/-- For any ordinal $\zeta$ and any limit ordinal $\lambda$,
$e^\zeta \lambda = \sup_{\eta < \lambda} e^\zeta \eta$. -/
theorem hyperexp_apply_of_isSuccLimit (ζ : Ordinal.{u}) {l : Ordinal.{u}} (hl : IsSuccLimit l) :
    hyperexp ζ l = ⨆ η : Set.Iio l, hyperexp ζ η.1 := by
  have : Nonempty (Set.Iio l) := hl.nonempty_Iio.to_subtype
  exact (isNormal_hyperexp ζ).apply_of_isSuccLimit hl

/-- If $\alpha < \omega^\gamma$, then any value of the $\gamma$-th Veblen function starting from
`baseHyperexp` is a fixed point of $e^\alpha$. -/
lemma hyperexp_veblenWith_of_lt {α γ : Ordinal.{u}} (hα : α < ω ^ γ) (ξ : Ordinal.{u}) :
    hyperexp α (veblenWith baseHyperexp γ ξ) = veblenWith baseHyperexp γ ξ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    obtain rfl | hα0 := eq_or_ne α 0
    · simp
    · have hlog : log ω α < γ := (lt_opow_iff_log_lt one_lt_omega0 hα0).1 hα
      have hsub : α - ω ^ log ω α < α := sub_omega0_opow_log_lt hα0
      rw [hyperexp_of_ne_zero hα0, ih _ hsub (hsub.trans hα),
        veblenWith_veblenWith_of_lt isNormal_baseHyperexp hlog]

/-- If $\beta \ne 0$ and $\alpha < \omega^{\log_\omega \beta}$, then $e^\alpha(e^\beta \xi) =
e^\beta \xi$. -/
lemma hyperexp_of_lt_omega0_opow_log {α β : Ordinal.{u}} (hβ : β ≠ 0)
    (hα : α < ω ^ log ω β) (ξ : Ordinal.{u}) :
    hyperexp α (hyperexp β ξ) = hyperexp β ξ := by
  rw [hyperexp_of_ne_zero hβ, hyperexp_veblenWith_of_lt hα]

/-- If $\alpha \ne 0$ and $\log_\omega \alpha = \log_\omega(\alpha + \beta)$, then subtracting the
leading $\omega$-power from $\alpha + \beta$ shifts to the left summand:
$(\alpha + \beta) - \omega^{\log_\omega(\alpha + \beta)} =
(\alpha - \omega^{\log_\omega \alpha}) + \beta$. -/
theorem sub_omega0_opow_log_add_of_log_eq {α β : Ordinal.{u}} (hα : α ≠ 0)
    (hlog : log ω α = log ω (α + β)) :
    (α + β) - ω ^ log ω (α + β) = (α - ω ^ log ω α) + β := by
  rw [← hlog]
  conv_lhs =>
    enter [1, 1]
    rw [← Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hα)]
  rw [add_assoc, Ordinal.add_sub_cancel]

/-- If $\log_\omega \alpha < \log_\omega(\alpha + \beta)$, then
$\alpha < \omega^{\log_\omega \beta}$. -/
theorem lt_omega0_opow_log_of_log_lt {α β : Ordinal.{u}} (hlog : log ω α < log ω (α + β)) :
    α < ω ^ log ω β := by
  obtain rfl | hα := eq_or_ne α 0
  · exact opow_pos _ omega0_pos
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hlog
  have hαβ : α + β ≠ 0 := ((pos_iff_ne_zero.2 hα).trans_le le_self_add).ne'
  have hα_lt : α < ω ^ log ω (α + β) :=
    (lt_opow_succ_log_self one_lt_omega0 α).trans_le
      (opow_le_opow_right omega0_pos (succ_le_of_lt hlog))
  have hβ_ge : ω ^ log ω (α + β) ≤ β := by
    by_contra! hβ_lt
    exact (isPrincipal_add_omega0_opow (log ω (α + β)) hα_lt hβ_lt).not_ge
      (opow_log_le_self ω hαβ)
  exact hα_lt.trans_le
    (opow_le_opow_right omega0_pos ((opow_le_iff_le_log one_lt_omega0 hβ).1 hβ_ge))

/-- If $\log_\omega \alpha < \log_\omega(\alpha + \beta)$, then $\alpha + \beta = \beta$. -/
theorem add_eq_of_log_lt {α β : Ordinal.{u}} (hlog : log ω α < log ω (α + β)) :
    α + β = β := by
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hlog
  exact add_of_omega0_opow_le (lt_omega0_opow_log_of_log_lt hlog) (opow_log_le_self ω hβ)

/-- For all ordinals $\alpha, \beta, \xi$, $e^{\alpha + \beta} \xi = e^\alpha (e^\beta \xi)$. -/
theorem hyperexp_add (α β ξ : Ordinal.{u}) :
    hyperexp (α + β) ξ = hyperexp α (hyperexp β ξ) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    obtain rfl | hα := eq_or_ne α 0
    · simp
    obtain rfl | hβ := eq_or_ne β 0
    · simp
    have hαβ : α + β ≠ 0 := ((pos_iff_ne_zero.2 hα).trans_le le_self_add).ne'
    obtain hlog_eq | hlog_lt := (log_mono_right ω (le_self_add : α ≤ α + β)).eq_or_lt
    · rw [hyperexp_of_ne_zero hαβ, sub_omega0_opow_log_add_of_log_eq hα hlog_eq, ← hlog_eq,
        ih _ (sub_omega0_opow_log_lt hα), ← hyperexp_of_ne_zero hα]
    · rw [add_eq_of_log_lt hlog_lt,
        hyperexp_of_lt_omega0_opow_log hβ (lt_omega0_opow_log_of_log_lt hlog_lt)]

/-- For any nonzero ordinal $\gamma \ne 0$, an ordinal $\xi$ lies in the range of
$e^{\omega^\gamma}$ if and only if for all $\delta < \gamma$, $e^{\omega^\delta} \xi = \xi$. -/
theorem mem_range_hyperexp_omega0_opow {γ : Ordinal.{u}} (hγ : γ ≠ 0) (ξ : Ordinal.{u}) :
    ξ ∈ Set.range (hyperexp (ω ^ γ)) ↔ ∀ δ < γ, hyperexp (ω ^ δ) ξ = ξ := by
  have h1 : hyperexp (ω ^ γ) = veblenWith baseHyperexp γ := by
    ext x
    exact hyperexp_omega0_opow γ x
  rw [h1]
  simp_rw [hyperexp_omega0_opow]
  exact mem_range_veblenWith isNormal_baseHyperexp hγ

/-- At $\gamma = 0$, the ordinal $1$ does not lie in the range of $e^{\omega^0} = e^1 = e$. -/
theorem one_notMem_range_hyperexp_omega0_opow_zero :
    (1 : Ordinal.{u}) ∉ Set.range (hyperexp (ω ^ (0 : Ordinal.{u}))) := by
  rintro ⟨x, hx⟩
  rw [opow_zero, hyperexp_one] at hx
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [baseHyperexp_zero] at hx
    exact zero_ne_one hx
  · rw [baseHyperexp_of_ne_zero hx0] at hx
    have hge : ω ≤ ω ^ x := by
      simpa using opow_le_opow_right omega0_pos (one_le_iff_ne_zero.2 hx0)
    exact (one_lt_omega0.trans_le hge).ne' hx

/-- At $\gamma = 0$ and $\xi = 1$, the condition $\forall \delta < 0, e^{\omega^\delta} 1 = 1$ holds
vacuously while $1 \notin \mathrm{range}(e^{\omega^0})$, showing that $\gamma \ne 0$ is required in
`mem_range_hyperexp_omega0_opow`. -/
theorem not_mem_range_hyperexp_omega0_opow_zero_iff :
    ¬ ((1 : Ordinal.{u}) ∈ Set.range (hyperexp (ω ^ (0 : Ordinal.{u}))) ↔
        ∀ δ < (0 : Ordinal.{u}), hyperexp (ω ^ δ) 1 = 1) := by
  intro hiff
  exact one_notMem_range_hyperexp_omega0_opow_zero
    (hiff.2 fun _ hδ ↦ (not_lt_zero hδ).elim)

/-- In particular, $e^{\omega^{\gamma + 1}}$ enumerates the fixed points of $e^{\omega^\gamma}$. -/
theorem hyperexp_omega0_opow_succ_eq_deriv (γ : Ordinal.{u}) :
    hyperexp (ω ^ (γ + 1)) = deriv (hyperexp (ω ^ γ)) := by
  have h1 : hyperexp (ω ^ γ) = veblenWith baseHyperexp γ := by
    ext x
    exact hyperexp_omega0_opow γ x
  ext ξ
  rw [hyperexp_omega0_opow, veblenWith_add_one isNormal_baseHyperexp, h1]

/-- Predicate characterizing families $\langle g^\zeta \rangle_{\zeta \in \mathrm{On}}$ of normal
functions satisfying $g^1 = e$ and $g^{\alpha + \beta} = g^\alpha \circ g^\beta$. -/
def IsNormalFamily (g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) : Prop :=
  (∀ ζ, IsNormal (g ζ)) ∧ (∀ ξ, g 1 ξ = baseHyperexp ξ) ∧
    ∀ α β ξ, g (α + β) ξ = g α (g β ξ)

/-- Unfolding characterization of `IsNormalFamily`. -/
@[simp, grind =]
theorem isNormalFamily_iff {g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} :
    IsNormalFamily g ↔
      (∀ ζ, IsNormal (g ζ)) ∧ (∀ ξ, g 1 ξ = baseHyperexp ξ) ∧
        ∀ α β ξ, g (α + β) ξ = g α (g β ξ) :=
  Iff.rfl

/-- The hyperexponential family $\langle e^\zeta \rangle_{\zeta \in \mathrm{On}}$ satisfies
`IsNormalFamily`. -/
theorem hyperexp_isNormalFamily : IsNormalFamily hyperexp.{u} :=
  ⟨isNormal_hyperexp, hyperexp_one, hyperexp_add⟩

/-- Witness that `IsNormalFamily` is satisfiable. -/
lemma exists_isNormalFamily :
    ∃ g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}, IsNormalFamily g :=
  ⟨hyperexp, hyperexp_isNormalFamily⟩

/-- Witness that `IsNormalFamily` is non-tautological: the constant-zero family is not a normal
hyperexponential family. -/
theorem not_isNormalFamily_const_zero :
    ¬ IsNormalFamily (fun _ _ : Ordinal.{u} ↦ (0 : Ordinal.{u})) := by
  intro ⟨_, h1, _⟩
  have := h1 1
  rw [baseHyperexp_one] at this
  exact omega0_ne_zero this.symm

/-- Existential witness that `IsNormalFamily` is non-tautological. -/
lemma exists_not_isNormalFamily :
    ∃ g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}, ¬ IsNormalFamily g :=
  ⟨fun _ _ ↦ 0, not_isNormalFamily_const_zero⟩

/-- Any normal hyperexponential family $g$ bounds `veblenWith baseHyperexp γ` from above at index
$\omega^\gamma$. -/
lemma veblenWith_baseHyperexp_le_of_isNormalFamily
    {g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} (hg : IsNormalFamily g)
    (γ ξ : Ordinal.{u}) :
    veblenWith baseHyperexp γ ξ ≤ g (ω ^ γ) ξ := by
  rcases hg with ⟨hnorm, h1, hadd⟩
  induction γ using WellFoundedLT.induction generalizing ξ with
  | ind γ ihγ =>
    obtain rfl | hγ := eq_or_ne γ 0
    · simp [h1]
    · rw [veblenWith_of_ne_zero _ hγ]
      have hfp : ∀ (y : Ordinal.{u}) (δ : Set.Iio γ),
          veblenWith baseHyperexp δ.1 (g (ω ^ γ) y) ≤ g (ω ^ γ) y := by
        intro y δ
        have h_abs : ω ^ δ.1 + ω ^ γ = ω ^ γ := by
          refine add_of_omega0_opow_le ?_ le_rfl
          simpa [log_opow one_lt_omega0] using (isNormal_opow one_lt_omega0).strictMono δ.2
        calc veblenWith baseHyperexp δ.1 (g (ω ^ γ) y)
            ≤ g (ω ^ δ.1) (g (ω ^ γ) y) := ihγ δ.1 δ.2 (g (ω ^ γ) y)
          _ = g (ω ^ δ.1 + ω ^ γ) y := (hadd _ _ _).symm
          _ = g (ω ^ γ) y := by rw [h_abs]
      have hmono : ∀ δ : Set.Iio γ, Monotone (veblenWith baseHyperexp δ.1) :=
        fun δ ↦ (isNormal_veblenWith isNormal_baseHyperexp δ.1).monotone
      induction ξ using limitRecOn with
      | zero =>
        rw [derivFamily_zero]
        exact nfpFamily_le_fp hmono zero_le (hfp 0)
      | add_one ϑ ihξ =>
        rw [derivFamily_add_one]
        have hlt : derivFamily (fun x : Set.Iio γ ↦ veblenWith baseHyperexp x.1) ϑ <
            g (ω ^ γ) (ϑ + 1) :=
          ihξ.trans_lt ((hnorm (ω ^ γ)).strictMono (lt_add_one ϑ))
        exact nfpFamily_le_fp hmono (add_one_le_iff.2 hlt) (hfp (ϑ + 1))
      | limit ξ hξ ihξ =>
        rw [derivFamily_limit _ hξ]
        exact Ordinal.iSup_le fun a ↦
          (ihξ a.1 a.2).trans ((hnorm (ω ^ γ)).monotone a.2.le)

/-- Pointwise minimality of $\langle e^\zeta \rangle_{\zeta \in \mathrm{On}}$ among all families of
normal functions satisfying $g^1 = e$ and $g^{\alpha + \beta} = g^\alpha \circ g^\beta$. -/
theorem hyperexp_le_of_isNormalFamily
    {g : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} (hg : IsNormalFamily g)
    (ζ ξ : Ordinal.{u}) :
    hyperexp ζ ξ ≤ g ζ ξ := by
  induction ζ using WellFoundedLT.induction generalizing ξ with
  | ind ζ ih =>
    obtain rfl | hζ := eq_or_ne ζ 0
    · rw [hyperexp_zero]
      exact (hg.1 0).strictMono.le_apply
    · rw [hyperexp_of_ne_zero hζ]
      calc veblenWith baseHyperexp (log ω ζ) (hyperexp (ζ - ω ^ log ω ζ) ξ)
          ≤ veblenWith baseHyperexp (log ω ζ) (g (ζ - ω ^ log ω ζ) ξ) :=
            (isNormal_veblenWith isNormal_baseHyperexp _).monotone
              (ih _ (sub_omega0_opow_log_lt hζ) ξ)
        _ ≤ g (ω ^ log ω ζ) (g (ζ - ω ^ log ω ζ) ξ) :=
            veblenWith_baseHyperexp_le_of_isNormalFamily hg _ _
        _ = g (ω ^ log ω ζ + (ζ - ω ^ log ω ζ)) ξ := (hg.2.2 _ _ _).symm
        _ = g ζ ξ := by rw [Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hζ)]

/-- Any finite composition of Veblen functions `veblenWith baseHyperexp δ` with $\delta < \beta$
is represented by `hyperexp η` for some $\eta < \omega^\beta$. -/
lemma exists_lt_omega0_opow_foldr_veblenWith {β : Ordinal.{u}}
    (a : Ordinal.{u}) (l : List (Set.Iio β)) :
    ∃ η : Set.Iio (ω ^ β),
      List.foldr (fun x : Set.Iio β ↦ veblenWith baseHyperexp x.1) a l = hyperexp η.1 a := by
  induction l with
  | nil => exact ⟨⟨0, opow_pos β omega0_pos⟩, by simp⟩
  | cons δ l ih =>
    obtain ⟨η, hη⟩ := ih
    refine ⟨⟨ω ^ δ.1 + η.1,
      isPrincipal_add_omega0_opow β ((isNormal_opow one_lt_omega0).strictMono δ.2) η.2⟩, ?_⟩
    simp [hη, hyperexp_add]

/-- For any positive ordinal $\beta > 0$ and any ordinal $\vartheta$,
$e^{\omega^\beta}(\vartheta + 1) =
\sup_{\eta < \omega^\beta} e^\eta(e^{\omega^\beta} \vartheta + 1)$. -/
theorem hyperexp_omega0_opow_add_one {β : Ordinal.{u}} (hβ : 0 < β) (ϑ : Ordinal.{u}) :
    hyperexp (ω ^ β) (ϑ + 1) = ⨆ η : Set.Iio (ω ^ β), hyperexp η.1 (hyperexp (ω ^ β) ϑ + 1) := by
  apply le_antisymm
  · rw [hyperexp_omega0_opow, veblenWith_of_ne_zero _ hβ.ne', derivFamily_add_one,
      ← veblenWith_of_ne_zero _ hβ.ne', ← hyperexp_omega0_opow]
    refine nfpFamily_le fun l ↦ ?_
    obtain ⟨η, hη⟩ := exists_lt_omega0_opow_foldr_veblenWith (hyperexp (ω ^ β) ϑ + 1) l
    rw [hη]
    exact Ordinal.le_iSup (fun x : Set.Iio (ω ^ β) ↦ hyperexp x.1 (hyperexp (ω ^ β) ϑ + 1)) η
  · refine Ordinal.iSup_le fun η ↦ ?_
    have hle : hyperexp (ω ^ β) ϑ + 1 ≤ hyperexp (ω ^ β) (ϑ + 1) :=
      add_one_le_iff.2 ((isNormal_hyperexp (ω ^ β)).strictMono (lt_add_one ϑ))
    calc hyperexp η.1 (hyperexp (ω ^ β) ϑ + 1)
        ≤ hyperexp η.1 (hyperexp (ω ^ β) (ϑ + 1)) := (isNormal_hyperexp η.1).monotone hle
      _ = hyperexp (ω ^ β) (ϑ + 1) := by
          rw [hyperexp_omega0_opow]
          exact hyperexp_veblenWith_of_lt η.2 (ϑ + 1)

/-- For any ordinal $\alpha$, any positive ordinal $\beta > 0$, and any ordinal $\vartheta$,
$e^{\alpha + \omega^\beta}(\vartheta + 1) =
\sup_{\eta < \omega^\beta} e^{\alpha + \eta}(e^{\omega^\beta} \vartheta + 1)$. -/
theorem hyperexp_add_omega0_opow_add_one (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β)
    (ϑ : Ordinal.{u}) :
    hyperexp (α + ω ^ β) (ϑ + 1) =
      ⨆ η : Set.Iio (ω ^ β), hyperexp (α + η.1) (hyperexp (ω ^ β) ϑ + 1) := by
  have : Nonempty (Set.Iio (ω ^ β)) := ⟨⟨0, opow_pos β omega0_pos⟩⟩
  rw [hyperexp_add, hyperexp_omega0_opow_add_one hβ,
    (isNormal_hyperexp α).leftOrdContinuous.map_ciSup bddAbove_of_small]
  simp_rw [hyperexp_add]

/-- At the decomposable limit ordinal $\lambda = \omega + \omega$ and $\vartheta = 1$,
$e^{\omega + \omega}(1 + 1) < \sup_{\eta < \omega + \omega} e^\eta(e^{\omega + \omega} 1 + 1)$,
showing that the limit-index successor identity $e^\lambda(\vartheta + 1) =
\sup_{\eta < \lambda} e^\eta(e^\lambda \vartheta + 1)$ requires $\lambda = \omega^\beta$ to be an
additively indecomposable limit ordinal when $\vartheta > 0$. -/
theorem hyperexp_omega0_add_omega0_one_add_one_lt_iSup :
    hyperexp (ω + ω) (1 + 1) <
      ⨆ η : Set.Iio ((ω : Ordinal.{u}) + ω),
        hyperexp η.1 (hyperexp (ω + ω) 1 + 1) := by
  have h2_le_ω : (1 : Ordinal.{u}) + 1 ≤ ω := by
    simpa [one_add_one_eq_two] using (natCast_lt_omega0 2).le
  have hω_le : (ω : Ordinal.{u}) ≤ hyperexp ω 1 := by
    have hfix : hyperexp 1 (hyperexp (ω : Ordinal.{u}) 1) = hyperexp ω 1 := by
      rw [← hyperexp_add, one_add_omega0]
    calc (ω : Ordinal.{u}) = hyperexp 1 1 := by rw [hyperexp_one, baseHyperexp_one]
      _ ≤ hyperexp 1 (hyperexp ω 1) :=
        hyperexp_le_hyperexp_iff_right.2 (right_le_hyperexp ω 1)
      _ = hyperexp ω 1 := hfix
  have hle : hyperexp (ω : Ordinal.{u}) (1 + 1) ≤ hyperexp (ω + ω) 1 := by
    rw [hyperexp_add, hyperexp_le_hyperexp_iff_right]
    exact h2_le_ω.trans hω_le
  have hlt : hyperexp (ω + ω) (1 + 1) < hyperexp (ω : Ordinal.{u}) (hyperexp (ω + ω) 1 + 1) := by
    rw [hyperexp_add, hyperexp_lt_hyperexp_iff_right]
    exact hle.trans_lt (lt_add_one _)
  exact hlt.trans_le
    (Ordinal.le_iSup (fun η : Set.Iio ((ω : Ordinal.{u}) + ω) ↦
      hyperexp η.1 (hyperexp (ω + ω) 1 + 1)) ⟨ω, lt_add_of_pos_right ω omega0_pos⟩)

/-- For any positive ordinal $a > 0$, the $n$-fold iterate of `baseHyperexp` coincides with the
$n$-fold iterate of $x \mapsto \omega^x$. -/
lemma iterate_baseHyperexp_of_pos {a : Ordinal.{u}} (ha : 0 < a) (n : ℕ) :
    baseHyperexp^[n] a = (fun x : Ordinal.{u} ↦ ω ^ x)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      baseHyperexp_of_ne_zero ha.ne', ih (opow_pos a omega0_pos)]

/-- For any positive ordinal $a > 0$, the least fixed point of `baseHyperexp` above $a$ coincides
with the least fixed point of $x \mapsto \omega^x$ above $a$. -/
lemma nfp_baseHyperexp_of_pos {a : Ordinal.{u}} (ha : 0 < a) :
    nfp baseHyperexp a = nfp (fun x : Ordinal.{u} ↦ ω ^ x) a := by
  simp_rw [nfp, nfpFamily, List.foldr_const, iterate_baseHyperexp_of_pos ha]

/-- For every natural number $n$, $e^n 1$ is the $n$-fold iterated exponential tower of $\omega$
starting at $1$. -/
theorem hyperexp_natCast_one (n : ℕ) :
    hyperexp (n : Ordinal.{u}) 1 = (fun x : Ordinal.{u} ↦ ω ^ x)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_add : ((n + 1 : ℕ) : Ordinal.{u}) = 1 + (n : Ordinal.{u}) := by
      rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]
    rw [h_add, hyperexp_add, ih, hyperexp_one,
      ← iterate_baseHyperexp_of_pos zero_lt_one n,
      ← Function.iterate_succ_apply' baseHyperexp n 1,
      iterate_baseHyperexp_of_pos zero_lt_one (n + 1)]

/-- For every ordinal $\xi$, $e^\omega(1 + \xi) = \varepsilon_\xi$. -/
theorem hyperexp_omega0_one_add (ξ : Ordinal.{u}) :
    hyperexp ω (1 + ξ) = ε_ ξ := by
  have h1 : hyperexp ω = veblenWith baseHyperexp 1 := by
    ext x
    simpa using hyperexp_omega0_opow 1 x
  have hF : IsNormal (fun x : Ordinal.{u} ↦ veblenWith baseHyperexp 1 (1 + x)) :=
    (isNormal_veblenWith isNormal_baseHyperexp 1).comp (isNormal_add_right 1)
  have hG : IsNormal (fun x : Ordinal.{u} ↦ ε_ x) := isNormal_veblen 1
  rw [h1]
  induction ξ using limitRecOn with
  | zero =>
    have h0 : veblenWith baseHyperexp 1 (1 + (0 : Ordinal.{u})) =
        nfp baseHyperexp 1 := by
      rw [add_zero, veblenWith_one isNormal_baseHyperexp, ← zero_add (1 : Ordinal.{u}),
        deriv_add_one, zero_add, deriv_zero_right, nfp_eq_self baseHyperexp_zero, zero_add]
    rw [h0, nfp_baseHyperexp_of_pos zero_lt_one]
    apply le_antisymm
    · exact nfp_le_fp (fun _ _ ↦ (opow_le_opow_iff_right one_lt_omega0).2)
        (one_le_iff_pos.2 (epsilon_pos 0)) (omega0_opow_epsilon 0).le
    · rw [epsilon_zero_eq_nfp]
      exact nfp_monotone (isNormal_opow one_lt_omega0).monotone zero_le
  | add_one ϑ ih =>
    rw [← add_assoc, veblenWith_one isNormal_baseHyperexp, deriv_add_one,
      ← veblenWith_one isNormal_baseHyperexp, ih,
      nfp_baseHyperexp_of_pos (add_pos_of_right zero_lt_one _), epsilon_add_one_eq_nfp]
  | limit ξ hξ ih =>
    have : Nonempty (Set.Iio ξ) := hξ.nonempty_Iio.to_subtype
    rw [hF.apply_of_isSuccLimit hξ, hG.apply_of_isSuccLimit hξ]
    exact iSup_congr fun a ↦ ih a.1 a.2

/-- In particular, $e^\omega 1 = \varepsilon_0$. -/
@[simp, grind =]
theorem hyperexp_omega0_one : hyperexp ω (1 : Ordinal.{u}) = ε₀ := by
  simpa using hyperexp_omega0_one_add (0 : Ordinal.{u})

/-- For every ordinal $\xi \ge \omega$, $e^\omega \xi = \varepsilon_\xi$. -/
theorem hyperexp_omega0_of_omega0_le {ξ : Ordinal.{u}} (hξ : ω ≤ ξ) :
    hyperexp ω ξ = ε_ ξ := by
  have h1 : 1 + ξ = ξ :=
    add_of_omega0_opow_le (b := 1) (by rw [opow_one]; exact one_lt_omega0) (by rwa [opow_one])
  rw [← hyperexp_omega0_one_add ξ, h1]

/-- For every positive ordinal $\Lambda > 0$, $e^\Lambda 1$ (`hyperexp Λ 1`) is a successor-limit
ordinal. -/
theorem isSuccLimit_hyperexp_one {Λ : Ordinal.{u}} (hΛ : 0 < Λ) :
    IsSuccLimit (hyperexp Λ 1) := by
  have h1Λ : 1 ≤ Λ := Order.one_le_iff_pos.mpr hΛ
  have h_pos : (0 : Ordinal.{u}) < hyperexp (Λ - 1) 1 :=
    zero_lt_one.trans_le (right_le_hyperexp (Λ - 1) 1)
  rw [← Ordinal.add_sub_cancel_of_le h1Λ, hyperexp_add, hyperexp_one,
    baseHyperexp_of_ne_zero h_pos.ne']
  exact isSuccLimit_opow_left isSuccLimit_omega0 h_pos.ne'

/-- For every positive ordinal $\Lambda > 0$, $\omega + 1 < e^{1 + \Lambda} 1$. -/
theorem omega0_add_one_lt_hyperexp_one_add {Λ : Ordinal.{u}} (hΛ : 0 < Λ) :
    (ω : Ordinal.{u}) + 1 < hyperexp (1 + Λ) 1 := by
  have h1Λ : 1 ≤ Λ := Order.one_le_iff_ne_zero.mpr hΛ.ne'
  have hpos : (0 : Ordinal.{u}) < hyperexp Λ 1 := hyperexp_pos_iff.mpr zero_lt_one
  have hpos_sub : (0 : Ordinal.{u}) < hyperexp (Λ - 1) 1 := hyperexp_pos_iff.mpr zero_lt_one
  have h1_lt : (1 : Ordinal.{u}) < hyperexp Λ 1 := by
    have h_exp : hyperexp Λ 1 = ω ^ hyperexp (Λ - 1) 1 := by
      conv_lhs =>
        rw [← Ordinal.add_sub_cancel_of_le h1Λ, hyperexp_add, hyperexp_one,
          baseHyperexp_of_ne_zero hpos_sub.ne']
    rw [h_exp]
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr hpos_sub).trans_le' (by simp)
  rw [hyperexp_add, hyperexp_one, baseHyperexp_of_ne_zero hpos.ne']
  refine (isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne').add_one_lt ?_
  simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr h1_lt

end Ordinal

end Hyperexponentials
