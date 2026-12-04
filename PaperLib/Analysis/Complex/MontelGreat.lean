module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import PaperLib.Dynamics.Complex.FatouJulia

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree

/-!
# Montel's Great Normality Theorem

This module proves **Montel's Great Normality Theorem** under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), combining Zalcman's rescaling lemma
(`Complex.zalcman_lemma_at`), Hurwitz's theorem and the identity principle
(`Complex.hurwitz_forall_ne_or_forall_eq`,
`Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn`), and Picard's Little Theorem
(`Complex.subsingleton_compl_range_of_differentiable`).

## Main declarations

* `Complex.isNormalFamilyAt_of_ne_of_ne`, `Complex.isNormalFamilyOn_of_ne_of_ne`: Montel's Great
  Normality Theorem in local form at `ζ₀ ∈ U` and domain form on open preconnected `U ⊆ ℂ`: any
  sequence of holomorphic functions on `U` omitting two distinct complex values `a ≠ b` is normal.
* `Complex.subsingleton_omitted_of_not_isNormalFamilyAt`,
  `Complex.subsingleton_omitted_of_not_isNormalFamilyOn`: Picard--Montel omitted-value bounds
  showing that at any point or on any connected open domain of non-normality, a holomorphic sequence
  omits at most one complex value.
* `Dynamics.isExtendedNormalOn_of_ne_of_ne`, `Dynamics.isExtendedNormalAt_of_ne_of_ne`,
  `Dynamics.subsingleton_omitted_of_not_isExtendedNormalAt`,
  `Dynamics.subsingleton_omitted_iterate_of_mem_juliaSet`: extended-normality versions for sets
  `ℱ : Set (ℂ → ℂ)` and Montel's blowing-up property on neighborhoods of points in the Julia set.
* `Complex.exists_not_isNormalFamilyAt_exp_omitting_zero`,
  `Complex.exists_isNormalFamilyOn_monomial_ball`: sharpness witness
  `fun n z ↦ Complex.exp ((n + 1 : ℂ) * z)` omitting `0` on `Set.univ` without being normal at
  `0`, and base-case witness `fun n z ↦ z ^ (n + 1)` omitting `2` and `3` on `Metric.ball 0 1`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

section MontelGreat

/-- **Montel's Great Normality Theorem (local form)**: if a sequence `f : ℕ → ℂ → ℂ` of
holomorphic functions on an open set `U ⊆ ℂ` omits two distinct complex values `a ≠ b` everywhere
on `U`, then `f` is a normal family at every point `ζ₀ ∈ U`. -/
theorem isNormalFamilyAt_of_ne_of_ne {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ n, ∀ z ∈ U, f n z ≠ a) (hb : ∀ n, ∀ z ∈ U, f n z ≠ b)
    {ζ₀ : ℂ} (hz₀ : ζ₀ ∈ U) :
    IsNormalFamilyAt f U ζ₀ := by
  by_contra hnot
  obtain ⟨φ, ζ, ρ, g, _, _, _, _, hmaps, hg_diff, hg_nc, hconv, _, _⟩ :=
    zalcman_lemma_at hU hz₀ hf hnot
  let G : ℕ → ℂ → ℂ := fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)
  have h_omits : ∀ v : ℂ, (∀ n, ∀ z ∈ U, f n z ≠ v) → ∀ w : ℂ, g w ≠ v := by
    intro v hv w
    let R : ℝ := ‖w‖ + 1
    have hR : 0 < R := by positivity
    let Ω : Set ℂ := ball (0 : ℂ) R
    have hwΩ : w ∈ Ω := mem_ball_zero_iff.mpr (by linarith)
    have hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) Ω := by
      filter_upwards [hmaps R hR] with k hk z hz
      have hzU : ζ k + (ρ k : ℂ) • z ∈ U := hk z hz
      have hf_at : DifferentiableAt ℂ (f (φ k)) (ζ k + (ρ k : ℂ) • z) :=
        (hf (φ k) _ hzU).differentiableAt (hU.mem_nhds hzU)
      have haff : DifferentiableAt ℂ (fun y : ℂ ↦ ζ k + (ρ k : ℂ) • y) z :=
        (differentiableAt_id.const_smul (ρ k : ℂ)).const_add (ζ k)
      exact (hf_at.comp z haff).differentiableWithinAt
    have hev_ne : ∀ᶠ k in atTop, ∀ z ∈ Ω, G k z ≠ v := by
      filter_upwards [hmaps R hR] with k hk z hz
      exact hv (φ k) _ (hk z hz)
    rcases hurwitz_forall_ne_or_forall_eq isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
        hG_diff (hconv.mono (subset_univ Ω)) hev_ne.frequently with havoid | hconst
    · exact havoid w hwΩ
    · have hev_eq : g =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
        mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hR)) hconst
      have hall := forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ
        isPreconnected_univ hg_diff.differentiableOn (mem_univ (0 : ℂ)) hev_eq
      exact False.elim (hg_nc ⟨v, fun z ↦ hall z (mem_univ z)⟩)
  have ha_compl : a ∈ (Set.range g)ᶜ := by
    rintro ⟨w, hw⟩
    exact h_omits a ha w hw
  have hb_compl : b ∈ (Set.range g)ᶜ := by
    rintro ⟨w, hw⟩
    exact h_omits b hb w hw
  have hnc : ∃ z w : ℂ, g z ≠ g w := by
    by_contra h
    push Not at h
    exact hg_nc ⟨g 0, fun z ↦ h z 0⟩
  have hsub : (Set.range g)ᶜ.Subsingleton :=
    subsingleton_compl_range_of_differentiable hg_diff hnc
  exact hab (hsub ha_compl hb_compl)

/-- **Montel's Great Normality Theorem (domain form)**: if a sequence `f : ℕ → ℂ → ℂ` of
holomorphic functions on an open preconnected set `U ⊆ ℂ` omits two distinct complex values
`a ≠ b` everywhere on `U`, then `f` is a normal family on `U`. -/
theorem isNormalFamilyOn_of_ne_of_ne {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ n, ∀ z ∈ U, f n z ≠ a) (hb : ∀ n, ∀ z ∈ U, f n z ≠ b) :
    IsNormalFamilyOn f U :=
  (isNormalFamilyOn_iff_forall_isNormalFamilyAt hU hconn hf).mpr
    fun _ hz₀ ↦ isNormalFamilyAt_of_ne_of_ne hU hf hab ha hb hz₀

/-- **Picard--Montel omitted-value bound at a point of non-normality**: if `f : ℕ → ℂ → ℂ` is a
sequence of holomorphic functions on an open set `U ⊆ ℂ` that fails to be normal at `ζ₀ ∈ U`, then
the set `{w : ℂ | ∀ n, ∀ z ∈ U, f n z ≠ w}` of values omitted by all `f n` on `U` contains at
most one complex number. -/
theorem subsingleton_omitted_of_not_isNormalFamilyAt {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {ζ₀ : ℂ} (hz₀ : ζ₀ ∈ U)
    (hnot : ¬ IsNormalFamilyAt f U ζ₀) :
    {w : ℂ | ∀ n, ∀ z ∈ U, f n z ≠ w}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hnot (isNormalFamilyAt_of_ne_of_ne hU hf hab ha hb hz₀)

/-- **Picard--Montel omitted-value bound on a domain**: if `f : ℕ → ℂ → ℂ` is a sequence of
holomorphic functions on an open preconnected set `U ⊆ ℂ` that fails to be normal on `U`, then
the set `{w : ℂ | ∀ n, ∀ z ∈ U, f n z ≠ w}` of values omitted by all `f n` on `U` contains at
most one complex number. -/
theorem subsingleton_omitted_of_not_isNormalFamilyOn {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hnot : ¬ IsNormalFamilyOn f U) :
    {w : ℂ | ∀ n, ∀ z ∈ U, f n z ≠ w}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hnot (isNormalFamilyOn_of_ne_of_ne hU hconn hf hab ha hb)

end MontelGreat

end Complex

namespace Dynamics

section MontelGreat

/-- **Montel's Great Normality Theorem for function families (domain form)**: if a family
`ℱ : Set (ℂ → ℂ)` of holomorphic functions on an open preconnected set `U ⊆ ℂ` omits two distinct
complex values `a ≠ b` everywhere on `U`, then `ℱ` is extended-normal on `U`. -/
theorem isExtendedNormalOn_of_ne_of_ne {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {ℱ : Set (ℂ → ℂ)} (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f U) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ a) (hb : ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ b) :
    IsExtendedNormalOn ℱ U := by
  intro g hg
  have hnorm : Complex.IsNormalFamilyOn g U :=
    Complex.isNormalFamilyOn_of_ne_of_ne hU hconn (fun n ↦ hℱ (g n) (hg n)) hab
      (fun n z hz ↦ ha (g n) (hg n) z hz) (fun n z hz ↦ hb (g n) (hg n) z hz)
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ :=
    (Complex.isNormalFamilyOn_iff g U).mp hnorm id strictMono_id
  · exact ⟨φ, hφ, Or.inl ⟨h, hh_diff, hh_conv⟩⟩
  · exact ⟨φ, hφ, Or.inr fun K hKU hK M ↦ hdiv M K hKU hK⟩

/-- **Montel's Great Normality Theorem for function families (local form)**: if a family
`ℱ : Set (ℂ → ℂ)` of holomorphic functions on an open set `U ⊆ ℂ` omits two distinct complex values
`a ≠ b` everywhere on `U`, then `ℱ` is extended-normal at every point `ζ₀ ∈ U`. -/
theorem isExtendedNormalAt_of_ne_of_ne {U : Set ℂ} (hU : IsOpen U)
    {ℱ : Set (ℂ → ℂ)} (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f U) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ a) (hb : ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ b)
    {ζ₀ : ℂ} (hz₀ : ζ₀ ∈ U) :
    IsExtendedNormalAt ℱ ζ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ζ₀ hz₀
  refine ⟨Metric.ball ζ₀ r, Metric.isOpen_ball,
    (convex_ball ζ₀ r).isConnected ⟨ζ₀, Metric.mem_ball_self hr⟩, Metric.mem_ball_self hr, ?_⟩
  exact isExtendedNormalOn_of_ne_of_ne Metric.isOpen_ball (convex_ball ζ₀ r).isPreconnected
    (fun f hf ↦ (hℱ f hf).mono hball) hab (fun f hf z hz ↦ ha f hf z (hball hz))
    (fun f hf z hz ↦ hb f hf z (hball hz))

/-- **Picard--Montel omitted-value bound for function families**: if a family `ℱ : Set (ℂ → ℂ)`
of holomorphic functions on an open set `U ⊆ ℂ` fails to be extended-normal at `ζ₀ ∈ U`, then
the set `{w : ℂ | ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ w}` of complex values omitted by all members of `ℱ` on
`U` contains at most one point. -/
theorem subsingleton_omitted_of_not_isExtendedNormalAt {U : Set ℂ} (hU : IsOpen U)
    {ℱ : Set (ℂ → ℂ)} (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f U) {ζ₀ : ℂ} (hz₀ : ζ₀ ∈ U)
    (hnot : ¬ IsExtendedNormalAt ℱ ζ₀) :
    {w : ℂ | ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ w}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hnot (isExtendedNormalAt_of_ne_of_ne hU hℱ hab ha hb hz₀)

/-- **Montel's blowing-up property on the Julia set**: if `f : ℂ → ℂ` is entire and
`z₀ ∈ Dynamics.juliaSet f`, then on every open neighborhood `U` of `z₀`, the iterates `f^[n]`
(`n : ℕ`) omit at most one complex value. -/
theorem subsingleton_omitted_iterate_of_mem_juliaSet {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ juliaSet f) {U : Set ℂ} (hU : IsOpen U) (hz₀U : z₀ ∈ U) :
    {w : ℂ | ∀ n : ℕ, ∀ z ∈ U, f^[n] z ≠ w}.Subsingleton := by
  have hnot : ¬ IsExtendedNormalAt (Set.range fun n : ℕ ↦ f^[n]) z₀ := by
    simpa [juliaSet_def, fatouSet_def] using hz₀
  have hℱ : ∀ g ∈ Set.range fun n : ℕ ↦ f^[n], DifferentiableOn ℂ g U := by
    rintro _ ⟨n, rfl⟩
    exact (hf.iterate n).differentiableOn
  have hsub := subsingleton_omitted_of_not_isExtendedNormalAt hU hℱ hz₀U hnot
  intro a ha b hb
  exact hsub (by rintro _ ⟨n, rfl⟩; exact ha n) (by rintro _ ⟨n, rfl⟩; exact hb n)

end MontelGreat

end Dynamics

namespace Complex

section Witnesses

/-- **Sharpness of omitting two values**: the entire sequence
`f n z = Complex.exp ((n + 1 : ℂ) * z)` omits `0` everywhere on `Set.univ`, yet fails to be a
normal family at `0` (and hence on `Set.univ`). -/
theorem exists_not_isNormalFamilyAt_exp_omitting_zero :
    let f : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp ((n + 1 : ℂ) * z)
    (∀ n, DifferentiableOn ℂ (f n) Set.univ) ∧
      (∀ n, ∀ z ∈ (Set.univ : Set ℂ), f n z ≠ 0) ∧
      ¬ IsNormalFamilyAt f Set.univ 0 := by
  let f : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp ((n + 1 : ℂ) * z)
  refine ⟨fun n ↦ (Complex.differentiable_exp.comp
    (differentiable_id.const_mul ((n : ℂ) + 1))).differentiableOn,
    fun n z _ ↦ Complex.exp_ne_zero _, ?_⟩
  intro hnorm
  obtain ⟨r, hr, _, hnorm_ball⟩ := (isNormalFamilyAt_iff f Set.univ 0).mp hnorm
  obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ :=
    (isNormalFamilyOn_iff f (ball (0 : ℂ) r)).mp hnorm_ball id strictMono_id
  · let z₁ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hz₁ : z₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hnorm_eq : (fun k ↦ ‖f (φ k) z₁‖) = fun k ↦ Real.exp (((φ k : ℝ) + 1) * (r / 2)) := by
      ext k
      have harg : (((φ k : ℂ) + 1) * z₁) = ((((φ k : ℝ) + 1) * (r / 2) : ℝ) : ℂ) := by
        dsimp only [z₁]
        push_cast
        ring
      dsimp only [f]
      rw [harg, Complex.norm_exp_ofReal]
    have hr2 : 0 < r / 2 := half_pos hr
    have hlin : Tendsto (fun k ↦ ((φ k : ℝ) + 1) * (r / 2)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
        tendsto_const_nhds).atTop_mul_const hr2
    have hunb : Tendsto (fun k ↦ ‖f (φ k) z₁‖) atTop atTop := by
      rw [hnorm_eq]
      exact Real.tendsto_exp_atTop.comp hlin
    exact not_tendsto_nhds_of_tendsto_atTop hunb ‖g z₁‖ (hconv.tendsto_at hz₁).norm
  · obtain ⟨k, hk⟩ := eventually_atTop.mp <|
      hdiv 2 {(0 : ℂ)} (singleton_subset_iff.mpr (mem_ball_self hr)) isCompact_singleton
    have h0 := hk k le_rfl 0 (mem_singleton 0)
    have hf0 : f (id (φ k)) 0 = 1 := by simp [f]
    rw [hf0, norm_one] at h0
    linarith

/-- **Base-case normality witness**: the monomial sequence `f n z = z ^ (n + 1)` on the open
unit disc `Metric.ball 0 1` is holomorphic on `Metric.ball 0 1`, omits both `2` and `3` on
`Metric.ball 0 1`, and is a normal family on `Metric.ball 0 1`. -/
theorem exists_isNormalFamilyOn_monomial_ball :
    let f : ℕ → ℂ → ℂ := fun n z ↦ z ^ (n + 1)
    (∀ n, DifferentiableOn ℂ (f n) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ n, ∀ z ∈ Metric.ball (0 : ℂ) 1, f n z ≠ 2 ∧ f n z ≠ 3) ∧
      IsNormalFamilyOn f (Metric.ball (0 : ℂ) 1) := by
  let f : ℕ → ℂ → ℂ := fun n z ↦ z ^ (n + 1)
  have hf_diff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1) :=
    fun n ↦ (differentiable_id.pow (n + 1)).differentiableOn
  have hlt1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖f n z‖ < 1 := by
    intro n z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp only [f]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero n)
  have ha : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, f n z ≠ 2 := fun n z hz h2 ↦ by
    have hlt := hlt1 n z hz
    rw [h2, norm_ofNat] at hlt
    linarith
  have hb : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, f n z ≠ 3 := fun n z hz h3 ↦ by
    have hlt := hlt1 n z hz
    rw [h3, norm_ofNat] at hlt
    linarith
  exact ⟨hf_diff, fun n z hz ↦ ⟨ha n z hz, hb n z hz⟩,
    isNormalFamilyOn_of_ne_of_ne isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      hf_diff (by norm_num) ha hb⟩

end Witnesses

end Complex
