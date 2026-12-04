module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.LFunctions.SimplePole
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# Matsumoto's Mellin--Barnes Integral, Decay, Joint Holomorphy, and Vertical Contour Shift

Defines the Mellin--Barnes integrand, vertical-line integral, convergence domains $D_{M, \eta}$,
and singular hyperplane locus $\mathcal{S}_{\mathrm{MT}}$ for the double Mordell--Tornheim zeta
function, and establishes topology of $\mathbb{C}^3 \setminus \mathcal{S}_{\mathrm{MT}}$,
exponential vertical-line decay, Lebesgue integrability, joint holomorphy on $D_{M, \eta}$, and
the single-pole vertical contour shift lemma.

## Main declarations

* `MultipleZeta.mordellTornheimMBIntegrand`, `MultipleZeta.mordellTornheimMBIntegral`,
  `MultipleZeta.mordellTornheimMBDomain`, `MultipleZeta.mordellTornheimSingularSet`: integrand,
  vertical-line integral $I(s_1, s_2, s_3; c)$, domains $D_{M, \eta}$, and singular locus
  $\mathcal{S}_{\mathrm{MT}}$.
* `MultipleZeta.isOpen_compl_mordellTornheimSingularSet`,
  `MultipleZeta.isPreconnected_compl_mordellTornheimSingularSet`: openness and path-connectedness
  of $\mathbb{C}^3 \setminus \mathcal{S}_{\mathrm{MT}}$.
* `MultipleZeta.integrable_mordellTornheimMBIntegrand`,
  `MultipleZeta.integrable_mordellTornheimMBIntegrand_of_poleFree`,
  `MultipleZeta.tendstoUniformlyOn_mordellTornheimMBIntegrand`,
  `MultipleZeta.differentiableOn_mordellTornheimMBIntegral`: vertical-line decay, integrability,
  and joint holomorphy of $I(s_1, s_2, s_3; M - \eta)$ on $D_{M, \eta}$.
* `MultipleZeta.integral_vertical_shift_simple_pole`: single-pole vertical contour shift lemma.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace MultipleZeta

/-! ### Definitions, Domains, and Singular Hyperplane Locus -/

section Definitions

/-- The Mellin--Barnes integrand `Γ(s₃ + z) * Γ(-z) * ζ(s₁ + s₃ + z) * ζ(s₂ - z)`. -/
noncomputable def mordellTornheimMBIntegrand (s₁ s₂ s₃ z : ℂ) : ℂ :=
  Complex.Gamma (s₃ + z) * Complex.Gamma (-z) * riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z)

/-- Unfolding identity for `MultipleZeta.mordellTornheimMBIntegrand`. -/
theorem mordellTornheimMBIntegrand_def : mordellTornheimMBIntegrand = fun s₁ s₂ s₃ z ↦
    Complex.Gamma (s₃ + z) * Complex.Gamma (-z) *
      riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z) := rfl

/-- Pointwise evaluation of `MultipleZeta.mordellTornheimMBIntegrand`. -/
@[simp, grind =]
theorem mordellTornheimMBIntegrand_apply (s₁ s₂ s₃ z : ℂ) :
    mordellTornheimMBIntegrand s₁ s₂ s₃ z = Complex.Gamma (s₃ + z) * Complex.Gamma (-z) *
      riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z) := rfl

/-- Matsumoto's vertical-line Mellin--Barnes integral along `Re z = c`. -/
noncomputable def mordellTornheimMBIntegral (s₁ s₂ s₃ : ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) *
    ∫ t : ℝ, mordellTornheimMBIntegrand s₁ s₂ s₃ ((c : ℂ) + (t : ℂ) * Complex.I)

/-- Unfolding identity for `MultipleZeta.mordellTornheimMBIntegral`. -/
theorem mordellTornheimMBIntegral_def (s₁ s₂ s₃ : ℂ) (c : ℝ) :
    mordellTornheimMBIntegral s₁ s₂ s₃ c = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, mordellTornheimMBIntegrand s₁ s₂ s₃ ((c : ℂ) + (t : ℂ) * Complex.I) := rfl

/-- Open convex convergence domain `D_{M, η} ⊆ ℂ³` for `Re z = M - η`. -/
def mordellTornheimMBDomain (M : ℕ) (η : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {s | -(M : ℝ) + η < s.2.2.re ∧ 1 - (M : ℝ) + η < (s.1 + s.2.2).re ∧
    s.2.1.re < 1 + (M : ℝ) - η}

/-- Unfolding identity for `MultipleZeta.mordellTornheimMBDomain`. -/
theorem mordellTornheimMBDomain_def (M : ℕ) (η : ℝ) :
    mordellTornheimMBDomain M η = {s : ℂ × ℂ × ℂ | -(M : ℝ) + η < s.2.2.re ∧
      1 - (M : ℝ) + η < (s.1 + s.2.2).re ∧ s.2.1.re < 1 + (M : ℝ) - η} := rfl

/-- Membership characterization for `MultipleZeta.mordellTornheimMBDomain`. -/
@[simp, grind =]
theorem mem_mordellTornheimMBDomain_iff {M : ℕ} {η : ℝ} {s : ℂ × ℂ × ℂ} :
    s ∈ mordellTornheimMBDomain M η ↔ -(M : ℝ) + η < s.2.2.re ∧
      1 - (M : ℝ) + η < (s.1 + s.2.2).re ∧ s.2.1.re < 1 + (M : ℝ) - η := Iff.rfl

/-- Each Mellin--Barnes domain `mordellTornheimMBDomain M η` is open in `ℂ³`. -/
theorem isOpen_mordellTornheimMBDomain (M : ℕ) (η : ℝ) :
    IsOpen (mordellTornheimMBDomain M η) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_snd.comp continuous_snd))).inter <|
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_fst.add (continuous_snd.comp continuous_snd)))).inter
    (isOpen_lt (Complex.continuous_re.comp (continuous_fst.comp continuous_snd)) continuous_const)

private lemma convex_comb_lt {c x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]; exact hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)

/-- Each Mellin--Barnes domain `mordellTornheimMBDomain M η` is convex in `ℂ³`. -/
theorem convex_mordellTornheimMBDomain (M : ℕ) (η : ℝ) :
    Convex ℝ (mordellTornheimMBDomain M η) := fun x hx y hy a b ha hb hab ↦ by
  simp only [mem_mordellTornheimMBDomain_iff] at hx hy ⊢
  refine ⟨by simpa using convex_comb_lt ha hb hab hx.1 hy.1, ?_, ?_⟩
  · have h2 : ((a • x + b • y).1 + (a • x + b • y).2.2).re =
        a * (x.1 + x.2.2).re + b * (y.1 + y.2.2).re := by simp; ring
    exact h2 ▸ convex_comb_lt ha hb hab hx.2.1 hy.2.1
  · have h3 : (a • x + b • y).2.1.re = a * x.2.1.re + b * y.2.1.re := by simp
    rw [h3]; linarith [convex_comb_lt (c := -(1 + (M : ℝ) - η)) ha hb hab
      (neg_lt_neg hx.2.2) (neg_lt_neg hy.2.2)]

/-- The singular hyperplane locus `S_MT ⊆ ℂ³` of the double Mordell--Tornheim zeta function. -/
def mordellTornheimSingularSet : Set (ℂ × ℂ × ℂ) :=
  {s | s.1 + s.2.1 + s.2.2 = 2 ∨
    (∃ l : ℕ, s.1 + s.2.2 = 1 - (l : ℂ)) ∨ (∃ l : ℕ, s.2.1 + s.2.2 = 1 - (l : ℂ))}

/-- Unfolding identity for `MultipleZeta.mordellTornheimSingularSet`. -/
theorem mordellTornheimSingularSet_def : mordellTornheimSingularSet =
    {s : ℂ × ℂ × ℂ | s.1 + s.2.1 + s.2.2 = 2 ∨
      (∃ l : ℕ, s.1 + s.2.2 = 1 - (l : ℂ)) ∨ (∃ l : ℕ, s.2.1 + s.2.2 = 1 - (l : ℂ))} := rfl

/-- Membership characterization for `MultipleZeta.mordellTornheimSingularSet`. -/
@[simp, grind =]
theorem mem_mordellTornheimSingularSet_iff {s : ℂ × ℂ × ℂ} :
    s ∈ mordellTornheimSingularSet ↔ s.1 + s.2.1 + s.2.2 = 2 ∨
      (∃ l : ℕ, s.1 + s.2.2 = 1 - (l : ℂ)) ∨ (∃ l : ℕ, s.2.1 + s.2.2 = 1 - (l : ℂ)) := Iff.rfl

/-- Swap invariance of `MultipleZeta.mordellTornheimSingularSet` under exchanging `s₁` and `s₂`. -/
theorem mordellTornheimSingularSet_swap_iff (s₁ s₂ s₃ : ℂ) :
    (s₁, s₂, s₃) ∈ mordellTornheimSingularSet ↔ (s₂, s₁, s₃) ∈ mordellTornheimSingularSet := by
  simp only [mem_mordellTornheimSingularSet_iff, add_comm s₁ s₂,
    or_comm (a := ∃ l : ℕ, s₁ + s₃ = 1 - (l : ℂ))]

end Definitions

/-! ### Openness and Path-Connectedness of the Regular Locus -/

section RegularLocus

/-- The complement of `mordellTornheimSingularSet` in `ℂ³` is open. -/
theorem isOpen_compl_mordellTornheimSingularSet :
    IsOpen mordellTornheimSingularSetᶜ := by
  rw [Metric.isOpen_iff]; intro s hs
  let N : ℕ := Nat.ceil (‖s.1 + s.2.2‖ + ‖s.2.1 + s.2.2‖) + 4
  let H0 : Set (ℂ × ℂ × ℂ) := {w | w.1 + w.2.1 + w.2.2 = 2}
  let H1 : ℕ → Set (ℂ × ℂ × ℂ) := fun l ↦ {w | w.1 + w.2.2 = 1 - (l : ℂ)}
  let H2 : ℕ → Set (ℂ × ℂ × ℂ) := fun l ↦ {w | w.2.1 + w.2.2 = 1 - (l : ℂ)}
  let K : Set (ℂ × ℂ × ℂ) := H0 ∪ (⋃ l ∈ Finset.range N, H1 l) ∪ (⋃ l ∈ Finset.range N, H2 l)
  have hK_closed : IsClosed K := ((isClosed_eq (by fun_prop) continuous_const).union
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_eq (by fun_prop) continuous_const)).union
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_eq (by fun_prop) continuous_const)
  have hs_notK : s ∉ K := by
    simp only [K, mem_union, mem_iUnion, exists_prop, H0, H1, H2, mem_ofPred_eq]
    simp only [mem_compl_iff, mem_mordellTornheimSingularSet_iff] at hs
    push Not at hs ⊢; exact ⟨⟨hs.1, fun l _ ↦ hs.2.1 l⟩, fun l _ ↦ hs.2.2 l⟩
  obtain ⟨r, hr0, hrK⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl s hs_notK
  refine ⟨min r 1, lt_min hr0 one_pos, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hwK : w ∉ K := hrK (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hw (min_le_left _ _))
  have hw1 : ‖w - s‖ < 1 := lt_of_lt_of_le hw (min_le_right _ _)
  have hltN : ∀ (z : ℂ) (l : ℕ), ‖z‖ ≤ ‖s.1 + s.2.2‖ + ‖s.2.1 + s.2.2‖ + 2 →
      z = 1 - (l : ℂ) → l < N := fun z l hzn hzl ↦ by
    have hre := congrArg Complex.re hzl; simp only [sub_re, one_re, natCast_re] at hre
    have hceil := Nat.le_ceil (‖s.1 + s.2.2‖ + ‖s.2.1 + s.2.2‖)
    exact_mod_cast (by dsimp [N]; push_cast; linarith [neg_abs_le z.re,
      Complex.abs_re_le_norm z] : (l : ℝ) < N)
  simp only [K, mem_union, mem_iUnion, exists_prop, H0, H1, H2, mem_ofPred_eq] at hwK
  push Not at hwK; simp only [mem_compl_iff, mem_mordellTornheimSingularSet_iff]; push Not
  have h11 : ‖w.1 - s.1‖ < 1 := lt_of_le_of_lt (norm_fst_le (w - s)) hw1
  have h12 : ‖w.2.1 - s.2.1‖ < 1 :=
    lt_of_le_of_lt ((norm_fst_le (w.2 - s.2)).trans (norm_snd_le (w - s))) hw1
  have h13 : ‖w.2.2 - s.2.2‖ < 1 :=
    lt_of_le_of_lt ((norm_snd_le (w.2 - s.2)).trans (norm_snd_le (w - s))) hw1
  refine ⟨hwK.1.1, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have hbd : ‖w.1 + w.2.2‖ ≤ ‖s.1 + s.2.2‖ + 2 := by
      rw [show w.1 + w.2.2 = (s.1 + s.2.2) + ((w.1 - s.1) + (w.2.2 - s.2.2)) by ring]
      linarith [norm_add_le (s.1 + s.2.2) ((w.1 - s.1) + (w.2.2 - s.2.2)),
        norm_add_le (w.1 - s.1) (w.2.2 - s.2.2)]
    exact hwK.1.2 l (Finset.mem_range.mpr
      (hltN _ l (by linarith [norm_nonneg (s.2.1 + s.2.2)]) hl)) hl
  · have hbd : ‖w.2.1 + w.2.2‖ ≤ ‖s.2.1 + s.2.2‖ + 2 := by
      rw [show w.2.1 + w.2.2 = (s.2.1 + s.2.2) + ((w.2.1 - s.2.1) + (w.2.2 - s.2.2)) by ring]
      linarith [norm_add_le (s.2.1 + s.2.2) ((w.2.1 - s.2.1) + (w.2.2 - s.2.2)),
        norm_add_le (w.2.1 - s.2.1) (w.2.2 - s.2.2)]
    exact hwK.2 l (Finset.mem_range.mpr
      (hltN _ l (by linarith [norm_nonneg (s.1 + s.2.2)]) hl)) hl

private lemma countable_line_hits_singularSet (p q : ℂ × ℂ × ℂ)
    (hp : p ∈ mordellTornheimSingularSetᶜ) :
    Set.Countable {lam : ℂ | p + lam • (q - p) ∈ mordellTornheimSingularSet} := by
  have hline : ∀ (a b c : ℂ), a ≠ c → Set.Subsingleton {lam : ℂ | a + lam * b = c} :=
    fun a b c hac lam₁ h₁ lam₂ h₂ ↦ by
      simp only [mem_ofPred_eq] at h₁ h₂
      by_cases hb : b = 0
      · exact absurd (by simpa [hb] using h₁) hac
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h₁ - h₂)).resolve_right hb)
  simp only [mem_compl_iff, mem_mordellTornheimSingularSet_iff] at hp; push Not at hp
  let S0 : Set ℂ :=
    {lam | (p.1 + p.2.1 + p.2.2) + lam * ((q.1 - p.1) + (q.2.1 - p.2.1) + (q.2.2 - p.2.2)) = 2}
  let S1 : ℕ → Set ℂ := fun l ↦
    {lam | (p.1 + p.2.2) + lam * ((q.1 - p.1) + (q.2.2 - p.2.2)) = 1 - (l : ℂ)}
  let S2 : ℕ → Set ℂ := fun l ↦
    {lam | (p.2.1 + p.2.2) + lam * ((q.2.1 - p.2.1) + (q.2.2 - p.2.2)) = 1 - (l : ℂ)}
  refine Set.Countable.mono (fun lam hlam ↦ ?_)
    ((((hline _ _ _ hp.1).countable : S0.Countable).union
      (Set.countable_iUnion fun l ↦ ((hline _ _ _ (hp.2.1 l)).countable : (S1 l).Countable))).union
      (Set.countable_iUnion fun l ↦ ((hline _ _ _ (hp.2.2 l)).countable : (S2 l).Countable)))
  simp only [mem_ofPred_eq, mem_mordellTornheimSingularSet_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hlam
  rcases hlam with h0 | ⟨l, hl⟩ | ⟨l, hl⟩
  · exact Or.inl (Or.inl (by change _ = (2 : ℂ); linear_combination h0))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by change _ = 1 - (l : ℂ); linear_combination hl⟩))
  · exact Or.inr (mem_iUnion.mpr ⟨l, by change _ = 1 - (l : ℂ); linear_combination hl⟩)

/-- The complement of `mordellTornheimSingularSet` in `ℂ³` is path-connected (hence
preconnected). -/
theorem isPreconnected_compl_mordellTornheimSingularSet :
    IsPreconnected mordellTornheimSingularSetᶜ := by
  have hp : (0, 0, (3 : ℂ)) ∈ mordellTornheimSingularSetᶜ := by
    simp only [mem_compl_iff, mem_mordellTornheimSingularSet_iff]; push Not
    refine ⟨by norm_num, fun l hl ↦ ?_, fun l hl ↦ ?_⟩ <;>
      · have hre := congrArg Complex.re hl; simp only [zero_add, sub_re, one_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) l, show ((3 : ℂ)).re = 3 from rfl]
  refine (IsPathConnected.isConnected ⟨(0, 0, 3), hp, fun q hq ↦ ?_⟩).isPreconnected
  let p : ℂ × ℂ × ℂ := (0, 0, 3)
  let B : Set ℂ := {lam : ℂ | p + lam • (q - p) ∈ mordellTornheimSingularSet}
  let proj : ℂ → ℝ := fun lam ↦ lam.im / (lam.re * (1 - lam.re))
  have hne_univ : proj '' B ≠ Set.univ := fun h ↦
    Cardinal.not_countable_real (h ▸ (countable_line_hits_singularSet p q hp).image proj)
  obtain ⟨θ, hθ⟩ := show ∃ θ : ℝ, θ ∉ proj '' B by
    by_contra h; push Not at h; exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  let arc : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (θ : ℂ) * ((t : ℂ) * (1 - (t : ℂ)))
  refine ⟨⟨⟨fun t : unitInterval ↦ p + arc (t : ℝ) • (q - p),
    (by fun_prop : Continuous fun x : ℝ ↦ p + arc x • (q - p)).comp continuous_subtype_val⟩,
    by simp [arc, p], by simp [arc, p]⟩, fun t ↦ ?_⟩
  simp only [Path.coe_mk_mk, mem_compl_iff]; intro hmem
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · rw [show arc (t : ℝ) = 0 by simp [arc, ← ht0], zero_smul, add_zero] at hmem; exact hp hmem
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · rw [show arc (t : ℝ) = 1 by simp [arc, ht1], one_smul, add_sub_cancel] at hmem; exact hq hmem
    · have hre : (arc (t : ℝ)).re = (t : ℝ) := by simp [arc]
      have him : (arc (t : ℝ)).im = θ * ((t : ℝ) * (1 - (t : ℝ))) := by simp [arc]
      exact hθ ⟨arc (t : ℝ), hmem, by dsimp [proj]; rw [hre, him, mul_div_cancel_right₀ _
        (mul_ne_zero ht0.ne' (sub_pos.mpr ht1).ne')]⟩

end RegularLocus

/-! ### Vertical-Strip Decay, Integrability, and Joint Holomorphy -/

section HolomorphyAndDecay

private theorem norm_evenKernel_zero_sub_one_le {u : ℝ} (hu : 1 < u) :
    ‖(HurwitzZeta.evenKernel 0 u : ℂ) - 1‖ ≤ 4 * Real.exp (-Real.pi * u ^ (1 : ℝ)) := by
  have hsum := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) (zero_lt_one.trans hu)
  simp only [QuotientAddGroup.mk_zero, ↓reduceIte, add_zero] at hsum
  let f : ℤ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (n : ℝ) ^ 2 * u)
  have hf_sum : HasSum f (HurwitzZeta.evenKernel 0 u - 1) :=
    hsum.congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [f, hn]
  have hsum_pos : Summable fun k : ℕ ↦ Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) :=
    (hf_sum.summable.comp_injective fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by
      omega).congr fun k ↦ by
        have hk : ((k : ℤ) + 1) ≠ 0 := by omega
        simp [f, Nat.cast_add, Nat.cast_one, hk]
  have hr : Real.exp (-Real.pi * u) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-Real.pi * u) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-Real.pi * u))).congr fun k ↦ by rw [pow_succ']
  have hsplit : HurwitzZeta.evenKernel 0 u - 1 =
      2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) := by
    rw [← hf_sum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ by simp [f])
      hf_sum.summable]
    simp only [f, ↓reduceIte, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
    congr 1; rw [← Equiv.pnatEquivNat.symm.tsum_eq]; refine tsum_congr fun k ↦ ?_
    have hk : ((k : ℤ) + 1) ≠ 0 := by omega
    simp [Nat.cast_add, Nat.cast_one, hk]
  have hterm_le (k : ℕ) :
      Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) ≤ Real.exp (-Real.pi * u) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hpu : 0 ≤ Real.pi * u := by positivity
    push_cast; nlinarith [Real.pi_pos]
  have hexp_half : Real.exp (-Real.pi * u) ≤ 1 / 2 := by
    have hpu : Real.pi * u + 1 ≤ Real.exp (Real.pi * u) := Real.add_one_le_exp (Real.pi * u)
    rw [show -Real.pi * u = -(Real.pi * u) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by nlinarith [Real.pi_gt_three])
  have hnorm_eq : ‖(HurwitzZeta.evenKernel 0 u : ℂ) - 1‖ = HurwitzZeta.evenKernel 0 u - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hsplit ▸ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))]
  have hgeom_val : ∑' k : ℕ, Real.exp (-Real.pi * u) ^ (k + 1) =
      Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹ := by
    rw [show (fun k : ℕ ↦ Real.exp (-Real.pi * u) ^ (k + 1)) =
        fun k ↦ Real.exp (-Real.pi * u) * Real.exp (-Real.pi * u) ^ k from
          funext fun k ↦ pow_succ' _ _,
      tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  rw [hnorm_eq, hsplit, Real.rpow_one]
  calc 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u)
      ≤ 2 * ∑' k : ℕ, Real.exp (-Real.pi * u) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (hsum_pos.tsum_le_tsum hterm_le hgeom) zero_le_two
    _ = 2 * (Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹) := by rw [hgeom_val]
    _ ≤ 2 * (Real.exp (-Real.pi * u) * 2) := by
        have hinv : (1 - Real.exp (-Real.pi * u))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        gcongr
    _ = 4 * Real.exp (-Real.pi * u) := by ring

private lemma riemannZetaData_isFiniteOrder :
    TauCeti.LFunctions.riemannZetaData.IsFiniteOrder := by
  have hΛ₀_fe : TauCeti.OrderLE (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ 1 :=
    (HurwitzZeta.hurwitzEvenFEPair 0).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
      (C₁ := 4) (c₁ := Real.pi) (α₁ := 1) (C₂ := 4) (c₂ := Real.pi) (α₂ := 1)
      (by norm_num) Real.pi_pos zero_lt_one (by norm_num) Real.pi_pos zero_lt_one
      (fun _ hu ↦ by simpa [HurwitzZeta.hurwitzEvenFEPair] using norm_evenKernel_zero_sub_one_le hu)
      (fun _ hu ↦ by
        simpa [HurwitzZeta.hurwitzEvenFEPair, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] using
          norm_evenKernel_zero_sub_one_le hu)
  have hΛ₀ : TauCeti.OrderLE completedRiemannZeta₀ 1 := by
    rw [show completedRiemannZeta₀ = fun s : ℂ ↦
        (2 : ℂ)⁻¹ * (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((2 : ℂ)⁻¹ * s + 0) from funext fun s ↦ by
      rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, add_zero, div_eq_inv_mul,
        div_eq_inv_mul]]
    exact (hΛ₀_fe.comp_mul_add (2 : ℂ)⁻¹ 0).const_mul (2 : ℂ)⁻¹
  have hpoly : TauCeti.OrderLE (fun s : ℂ ↦ s * (s - 1)) 1 := by
    have hp := (Polynomial.orderLE_eval
      (Polynomial.X * (Polynomial.X - 1 : Polynomial ℂ))).mono zero_le_one
    rwa [show (fun x ↦ Polynomial.eval x (Polynomial.X * (Polynomial.X - 1 : Polynomial ℂ))) =
      fun s : ℂ ↦ s * (s - 1) from funext fun s ↦ by simp] at hp
  rw [TauCeti.LFunctions.AnalyticLFunctionData.isFiniteOrder_def,
    TauCeti.LFunctions.riemannZetaData_entireCompletion,
    show TauCeti.LFunctions.zetaEntireCompletion =
      fun s : ℂ ↦ (s * (s - 1)) * completedRiemannZeta₀ s + 1 from
        funext TauCeti.LFunctions.zetaEntireCompletion_def]
  exact ⟨1, (hpoly.mul hΛ₀).add (TauCeti.orderLE_const 1 1)⟩

private lemma exists_riemannZeta_verticalStrip_bound {a b : ℝ} (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ w : ℂ, w.re ∈ Icc a b → T₀ ≤ |w.im| → ‖riemannZeta w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ :=
    (TauCeti.LFunctions.riemannZetaData_hasAtMostSimplePoleAtOne.hasVerticalStripGrowth_lFunction
      TauCeti.LFunctions.riemannZetaData_hasAverageCoefficientGrowth
      TauCeti.LFunctions.riemannZetaData_hasDirichletAgreement
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
      TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation
      riemannZetaData_isFiniteOrder).exists_bound hab
  refine ⟨C, hC, A, hA, max T₀ 1, le_max_right _ _, fun w hw ht ↦ ?_⟩
  have ht1 : 1 ≤ |w.im| := (le_max_right T₀ 1).trans ht
  rw [← PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one
    (fun h ↦ by rw [h, one_im, abs_zero] at ht1; linarith)]
  exact hbd w hw ((le_max_left T₀ 1).trans ht)

private lemma abs_add_real_bounds {y K t T : ℝ} (hy : |y| ≤ K) (hT : 1 ≤ T)
    (ht : 2 * T + 2 * K + 2 ≤ |t|) : T ≤ |y + t| ∧ |y + t| ≤ 2 * (1 + |t|) := by
  have h1 := abs_sub_abs_le_abs_sub t (-y)
  rw [sub_neg_eq_add, abs_neg, add_comm t y] at h1
  have hy0 := abs_nonneg y
  exact ⟨by linarith, (abs_add_le y t).trans (by linarith)⟩

private lemma exists_shifted_Gamma_vertical_bound {a b K : ℝ} (_hab : a ≤ b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ K → ∀ t : ℝ, T₀ ≤ |t| →
        ‖Complex.Gamma (z + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ B * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨_, c₂, _, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds a b
  let B : ℝ := max (b - 1 / 2) 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨c₂ * (2 : ℝ) ^ B * Real.exp (Real.pi * K / 2), by positivity, B, hB,
    2 * 1 + 2 * K + 2, by linarith, fun z hz hzim t ht ↦ ?_⟩
  obtain ⟨him_lo, him_hi⟩ := abs_add_real_bounds hzim le_rfl ht
  have heq : z + (t : ℂ) * Complex.I = (z.re : ℂ) + ((z.im + t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [add_comm]
  have hg := (hstrip z.re hz (z.im + t) him_lo).2
  rw [← heq] at hg
  have hpow : |z.im + t| ^ (z.re - 1 / 2) ≤ (2 : ℝ) ^ B * (1 + |t|) ^ B :=
    (Real.rpow_le_rpow_of_exponent_le him_lo
      ((sub_le_sub_right hz.2 _).trans (le_max_left _ _))).trans
      ((Real.rpow_le_rpow (by linarith) him_hi hB).trans_eq
        (Real.mul_rpow zero_le_two (by positivity)))
  have hexp : Real.exp (-Real.pi * |z.im + t| / 2) ≤
      Real.exp (Real.pi * K / 2) * Real.exp (-Real.pi * |t| / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := abs_sub_abs_le_abs_sub t (-z.im)
    rw [sub_neg_eq_add, abs_neg, add_comm t z.im] at h1
    nlinarith [Real.pi_pos]
  calc ‖Complex.Gamma (z + (t : ℂ) * Complex.I)‖
      ≤ c₂ * |z.im + t| ^ (z.re - 1 / 2) * Real.exp (-Real.pi * |z.im + t| / 2) := hg
    _ ≤ c₂ * ((2 : ℝ) ^ B * (1 + |t|) ^ B) *
          (Real.exp (Real.pi * K / 2) * Real.exp (-Real.pi * |t| / 2)) := by gcongr
    _ = c₂ * (2 : ℝ) ^ B * Real.exp (Real.pi * K / 2) * (1 + |t|) ^ B *
          Real.exp (-Real.pi * |t| / 2) := by ring

private lemma rpow_mul_exp_neg_pi_le {A t : ℝ} (_hA : 0 ≤ A) :
    (1 + |t|) ^ A * Real.exp (-Real.pi * |t|) ≤
      ((Nat.ceil A).factorial : ℝ) * Real.exp 1 * Real.exp (-|t|) := by
  let N : ℕ := Nat.ceil A
  have hpow : (1 + |t|) ^ A ≤ (1 + |t|) ^ N :=
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t))
      (Nat.le_ceil A)).trans_eq (Real.rpow_natCast _ N)
  have hfac : (1 + |t|) ^ N ≤ (N.factorial : ℝ) * Real.exp 1 * Real.exp |t| := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)).mp
      (Real.pow_div_factorial_le_exp (x := 1 + |t|) (by positivity) N)
    rw [Real.exp_add] at hmul; nlinarith [Real.exp_pos 1, Real.exp_pos |t|]
  have hexp : Real.exp |t| * Real.exp (-Real.pi * |t|) ≤ Real.exp (-|t|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t, Real.pi_gt_three])
  calc (1 + |t|) ^ A * Real.exp (-Real.pi * |t|)
      ≤ ((N.factorial : ℝ) * Real.exp 1 * Real.exp |t|) * Real.exp (-Real.pi * |t|) := by
        gcongr; exact hpow.trans hfac
    _ = (N.factorial : ℝ) * Real.exp 1 * (Real.exp |t| * Real.exp (-Real.pi * |t|)) := by ring
    _ ≤ (N.factorial : ℝ) * Real.exp 1 * Real.exp (-|t|) := by gcongr

private lemma exists_shifted_riemannZeta_vertical_bound {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ K → ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta (z + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ A := by
  obtain ⟨C, hC, A, hA, T_ζ, hTζ, hbd⟩ := exists_riemannZeta_verticalStrip_bound hab
  refine ⟨C * (2 : ℝ) ^ A, by positivity, A, hA, 2 * T_ζ + 2 * K + 2, by linarith,
    fun z hz hzim t ht ↦ ?_⟩
  obtain ⟨him_lo, him_hi⟩ := abs_add_real_bounds hzim hTζ ht
  have him_im : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
  calc ‖riemannZeta (z + (t : ℂ) * Complex.I)‖
      ≤ C * (1 + |(z + (t : ℂ) * Complex.I).im|) ^ A :=
        hbd (z + (t : ℂ) * Complex.I) (by simpa using hz) (by rwa [him_im])
    _ ≤ C * (2 * (1 + |t|)) ^ A := by
        rw [him_im]; gcongr; linarith [abs_add_le z.im t]
    _ = C * (2 : ℝ) ^ A * (1 + |t|) ^ A := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring

private lemma exists_mbIntegrand_tail_bound {a₀ a₁ c₀ c₁ d₀ d₁ σ₀ σ₁ K : ℝ}
    (ha : a₀ ≤ a₁) (hc : c₀ ≤ c₁) (hd : d₀ ≤ d₁) (hσ : σ₀ ≤ σ₁) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ s₁ s₂ s₃ : ℂ, s₃.re ∈ Icc a₀ a₁ → (s₁ + s₃).re ∈ Icc c₀ c₁ → s₂.re ∈ Icc d₀ d₁ →
        |s₁.im| ≤ K → |s₂.im| ≤ K → |s₃.im| ≤ K →
        ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, T₀ ≤ |t| →
          ‖mordellTornheimMBIntegrand s₁ s₂ s₃ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-|t|) := by
  obtain ⟨C₁, _, B₁, _, T₁, hT₁, hb₁⟩ :=
    exists_shifted_Gamma_vertical_bound (a := a₀ + σ₀) (b := a₁ + σ₁) (K := K) (by linarith) hK
  obtain ⟨C₂, _, B₂, _, T₂, _, hb₂⟩ :=
    exists_shifted_Gamma_vertical_bound (a := -σ₁) (b := -σ₀) (K := 0) (by linarith) le_rfl
  obtain ⟨C₃, _, A₃, _, T₃, _, hb₃⟩ :=
    exists_shifted_riemannZeta_vertical_bound (a := c₀ + σ₀) (b := c₁ + σ₁) (K := 2 * K)
      (by linarith) (by positivity)
  obtain ⟨C₄, _, A₄, _, T₄, _, hb₄⟩ :=
    exists_shifted_riemannZeta_vertical_bound (a := d₀ - σ₁) (b := d₁ - σ₀) (K := K)
      (by linarith) hK
  let E : ℝ := B₁ + B₂ + A₃ + A₄; have hE : 0 ≤ E := by positivity
  refine ⟨C₁ * C₂ * C₃ * C₄ * ((Nat.ceil E).factorial : ℝ) * Real.exp 1, by positivity,
    max (max T₁ T₂) (max T₃ T₄), le_trans hT₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun s₁ s₂ s₃ hs₃ hs₁₃ hs₂ him₁ him₂ him₃ σ hσab t ht ↦ ?_⟩
  have h1 := hb₁ (s₃ + (σ : ℂ)) ⟨by simp; linarith [hs₃.1, hσab.1],
    by simp; linarith [hs₃.2, hσab.2]⟩ (by simpa using him₃) t
    ((le_trans (le_max_left _ _) (le_max_left _ _)).trans ht)
  have h2 := hb₂ (-(σ : ℂ)) ⟨by simp; linarith [hσab.2], by simp; linarith [hσab.1]⟩ (by simp)
    (-t) (by simpa [abs_neg] using (le_trans (le_max_right _ _) (le_max_left _ _)).trans ht)
  rw [abs_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  have hadd : (s₁ + s₃).re = s₁.re + s₃.re := rfl
  have h3 := hb₃ (s₁ + s₃ + (σ : ℂ)) ⟨by
      simp only [add_re, ofReal_re]; linarith [hs₁₃.1, hσab.1, hadd],
    by simp only [add_re, ofReal_re]; linarith [hs₁₃.2, hσab.2, hadd]⟩
    (by simp only [add_im, ofReal_im, add_zero]; exact (abs_add_le _ _).trans (by linarith)) t
    ((le_trans (le_max_left _ _) (le_max_right _ _)).trans ht)
  have h4 := hb₄ (s₂ - (σ : ℂ)) ⟨by simp; linarith [hs₂.1, hσab.2],
    by simp; linarith [hs₂.2, hσab.1]⟩ (by simpa using him₂) (-t)
    (by simpa [abs_neg] using (le_trans (le_max_right _ _) (le_max_right _ _)).trans ht)
  rw [abs_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg] at h4
  rw [mordellTornheimMBIntegrand_apply,
    show s₃ + ((σ : ℂ) + (t : ℂ) * Complex.I) = s₃ + (σ : ℂ) + (t : ℂ) * Complex.I by ring,
    show -((σ : ℂ) + (t : ℂ) * Complex.I) = -(σ : ℂ) - (t : ℂ) * Complex.I by ring,
    show s₁ + s₃ + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      s₁ + s₃ + (σ : ℂ) + (t : ℂ) * Complex.I by ring,
    show s₂ - ((σ : ℂ) + (t : ℂ) * Complex.I) = s₂ - (σ : ℂ) - (t : ℂ) * Complex.I by ring,
    norm_mul, norm_mul, norm_mul]
  have hexp_eq : Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) =
      Real.exp (-Real.pi * |t|) := by rw [← Real.exp_add]; congr 1; ring
  have hrpow_eq : (1 + |t|) ^ B₁ * (1 + |t|) ^ B₂ * (1 + |t|) ^ A₃ * (1 + |t|) ^ A₄ =
      (1 + |t|) ^ E := by
    dsimp [E]; rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_add (by positivity)]
  have hprod : ‖Complex.Gamma (s₃ + (σ : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖Complex.Gamma (-(σ : ℂ) - (t : ℂ) * Complex.I)‖ *
      ‖riemannZeta (s₁ + s₃ + (σ : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖riemannZeta (s₂ - (σ : ℂ) - (t : ℂ) * Complex.I)‖ ≤
      (C₁ * C₂ * C₃ * C₄) * ((1 + |t|) ^ E * Real.exp (-Real.pi * |t|)) :=
    (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity)).trans_eq
      (by rw [← hrpow_eq, ← hexp_eq]; ring)
  exact hprod.trans <| (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_pi_le hE)
    (by positivity)).trans_eq (by ring)

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_Iic 0).congr_fun (fun _ ht ↦ by simp [abs_of_nonpos ht])
      measurableSet_Iic,
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun _ ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi⟩

private lemma exists_global_exp_neg_abs_bound {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsCompact S) (hSne : S.Nonempty) {F : α → ℝ → ℂ} {Ctail T₀ : ℝ}
    (hCtail : 0 < Ctail) (hT₀ : 0 ≤ T₀)
    (hcont : ContinuousOn (fun p : α × ℝ ↦ F p.1 p.2) (S ×ˢ Icc (-T₀) T₀))
    (htail : ∀ s ∈ S, ∀ t : ℝ, T₀ ≤ |t| → ‖F s t‖ ≤ Ctail * Real.exp (-|t|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ S, ∀ t : ℝ, ‖F s t‖ ≤ C * Real.exp (-|t|) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨p_max, _, hp_max⟩ := (hS.prod isCompact_Icc).exists_isMaxOn
    ⟨(s₀, 0), hs₀, ⟨by linarith, by linarith⟩⟩ hcont.norm
  let Ccpt : ℝ := max ‖F p_max.1 p_max.2‖ 0
  refine ⟨Ctail + Ccpt * Real.exp T₀, by positivity, fun s hs t ↦ ?_⟩
  rcases le_or_gt T₀ |t| with ht | ht
  · exact (htail s hs t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · have hm : (fun x : α × ℝ ↦ ‖F x.1 x.2‖) (s, t) ≤
        (fun x : α × ℝ ↦ ‖F x.1 x.2‖) p_max := hp_max ⟨hs, abs_le.mp ht.le⟩
    have hexp : 1 ≤ Real.exp T₀ * Real.exp (-|t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖F s t‖ ≤ Ccpt * (Real.exp T₀ * Real.exp (-|t|)) :=
          (hm.trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _) hexp)
      _ = (Ccpt * Real.exp T₀) * Real.exp (-|t|) := by ring
      _ ≤ (Ctail + Ccpt * Real.exp T₀) * Real.exp (-|t|) := by gcongr; linarith

private lemma continuousAt_mbIntegrand_of_poleFree {s₁ s₂ s₃ z : ℂ}
    (h1 : ∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) (h2 : ∀ n : ℕ, -z ≠ -(n : ℂ))
    (h3 : s₁ + s₃ + z ≠ 1) (h4 : s₂ - z ≠ 1) :
    ContinuousAt (fun w : (ℂ × ℂ × ℂ) × ℂ ↦
      mordellTornheimMBIntegrand w.1.1 w.1.2.1 w.1.2.2 w.2) ((s₁, s₂, s₃), z) := by
  have hc1 : ContinuousAt (fun w : (ℂ × ℂ × ℂ) × ℂ ↦ Complex.Gamma (w.1.2.2 + w.2))
      ((s₁, s₂, s₃), z) :=
    (Complex.differentiableAt_Gamma _ h1).continuousAt.comp_of_eq (by fun_prop) rfl
  have hc2 : ContinuousAt (fun w : (ℂ × ℂ × ℂ) × ℂ ↦ Complex.Gamma (-w.2))
      ((s₁, s₂, s₃), z) :=
    (Complex.differentiableAt_Gamma _ h2).continuousAt.comp_of_eq (by fun_prop) rfl
  have hc3 : ContinuousAt (fun w : (ℂ × ℂ × ℂ) × ℂ ↦ riemannZeta (w.1.1 + w.1.2.2 + w.2))
      ((s₁, s₂, s₃), z) :=
    (differentiableAt_riemannZeta h3).continuousAt.comp_of_eq (by fun_prop) rfl
  have hc4 : ContinuousAt (fun w : (ℂ × ℂ × ℂ) × ℂ ↦ riemannZeta (w.1.2.1 - w.2))
      ((s₁, s₂, s₃), z) :=
    (differentiableAt_riemannZeta h4).continuousAt.comp_of_eq (by fun_prop) rfl
  simpa [mordellTornheimMBIntegrand_def, Pi.mul_def] using ((hc1.mul hc2).mul hc3).mul hc4

/-- Vertical-line Lebesgue integrability of `mordellTornheimMBIntegrand s₁ s₂ s₃ (c + i t)`
whenever the line `Re z = c` avoids all poles of the integrand. -/
theorem integrable_mordellTornheimMBIntegrand_of_poleFree {s₁ s₂ s₃ : ℂ} {c : ℝ}
    (hpole : ∀ t : ℝ, let z := (c : ℂ) + (t : ℂ) * Complex.I
      (∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
      s₁ + s₃ + z ≠ 1 ∧ s₂ - z ≠ 1) :
    Integrable
      (fun t : ℝ ↦ mordellTornheimMBIntegrand s₁ s₂ s₃ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hcont : Continuous
      (fun t : ℝ ↦ mordellTornheimMBIntegrand s₁ s₂ s₃ ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hpole t
      exact (continuousAt_mbIntegrand_of_poleFree h1 h2 h3 h4).comp_of_eq
        (by fun_prop : Continuous fun x : ℝ ↦ ((s₁, s₂, s₃), (c : ℂ) + (x : ℂ) * Complex.I)
          ).continuousAt rfl
  let K : ℝ := max (max |s₁.im| |s₂.im|) |s₃.im|
  obtain ⟨Ctail, hCtail, T₀, _, htail⟩ := exists_mbIntegrand_tail_bound
    (a₀ := s₃.re) (a₁ := s₃.re) (c₀ := (s₁ + s₃).re) (c₁ := (s₁ + s₃).re)
    (d₀ := s₂.re) (d₁ := s₂.re) (σ₀ := c) (σ₁ := c) (K := K)
    le_rfl le_rfl le_rfl le_rfl (by positivity)
  obtain ⟨C, _, hC⟩ := exists_global_exp_neg_abs_bound (S := {()}) isCompact_singleton
    (singleton_nonempty ()) (F := fun _ t ↦ mordellTornheimMBIntegrand s₁ s₂ s₃
      ((c : ℂ) + (t : ℂ) * Complex.I)) hCtail (by linarith)
    (hcont.comp continuous_snd).continuousOn fun _ _ t ht ↦
      htail s₁ s₂ s₃ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
        (le_max_right _ _) c ⟨le_rfl, le_rfl⟩ t ht
  exact (integrable_exp_neg_abs.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ hC () (mem_singleton ()) t)

/-- Uniform exponential vertical-strip decay `F(σ ± i T) → 0` on `σ ∈ [a, b]` as `T → +∞`. -/
theorem tendstoUniformlyOn_mordellTornheimMBIntegrand (s₁ s₂ s₃ : ℂ) {a b : ℝ} (hab : a ≤ b) :
    TendstoUniformlyOn
      (fun (T : ℝ) (σ : ℝ) ↦ mordellTornheimMBIntegrand s₁ s₂ s₃ ((σ : ℂ) + (T : ℂ) * Complex.I))
      (fun _ ↦ 0) atTop (Set.Icc a b) ∧
    TendstoUniformlyOn
      (fun (T : ℝ) (σ : ℝ) ↦ mordellTornheimMBIntegrand s₁ s₂ s₃ ((σ : ℂ) - (T : ℂ) * Complex.I))
      (fun _ ↦ 0) atTop (Set.Icc a b) := by
  let K : ℝ := max (max |s₁.im| |s₂.im|) |s₃.im|
  obtain ⟨C, _, T₀, _, htail⟩ := exists_mbIntegrand_tail_bound
    (a₀ := s₃.re) (a₁ := s₃.re) (c₀ := (s₁ + s₃).re) (c₁ := (s₁ + s₃).re)
    (d₀ := s₂.re) (d₁ := s₂.re) (σ₀ := a) (σ₁ := b) (K := K)
    le_rfl le_rfl le_rfl hab (by positivity)
  have hmain : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      TendstoUniformlyOn (fun (T : ℝ) (σ : ℝ) ↦
        mordellTornheimMBIntegrand s₁ s₂ s₃ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        (fun _ ↦ 0) atTop (Set.Icc a b) := fun sgn hsgn ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hexp_lim : Tendsto (fun T : ℝ ↦ C * Real.exp (-T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (0 : ℝ),
      hexp_lim.eventually (gt_mem_nhds hε)] with T hT0 hTpos hTε σ hσ
    have hT_abs : |sgn * T| = T := by
      rw [abs_mul, abs_of_nonneg hTpos]; rcases hsgn with rfl | rfl <;> simp
    have hbd := htail s₁ s₂ s₃ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      (le_max_right _ _) σ hσ (sgn * T) (by rwa [hT_abs])
    rw [hT_abs] at hbd; simpa [dist_zero_left] using lt_of_le_of_lt hbd hTε
  exact ⟨by simpa using hmain 1 (Or.inl rfl),
    by simpa only [ofReal_neg, ofReal_one, neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using
      hmain (-1) (Or.inr rfl)⟩

private lemma domain_mb_poleFree {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {s : ℂ × ℂ × ℂ} (hs : s ∈ mordellTornheimMBDomain M η) (t : ℝ) :
    let z := (((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I
    (∀ n : ℕ, s.2.2 + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
      s.1 + s.2.2 + z ≠ 1 ∧ s.2.1 - z ≠ 1 := by
  simp only [mem_mordellTornheimMBDomain_iff] at hs
  refine ⟨fun n h ↦ ?_, fun n h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re h; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n, hs.1]
  · have hre := congrArg Complex.re h; simp only [neg_add, add_re, neg_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, neg_zero, add_zero, natCast_re] at hre
    have hn1 : n < M := by exact_mod_cast (by linarith : (n : ℝ) < M)
    have hn2 : M - 1 < n := by
      exact_mod_cast (by rw [Nat.cast_sub hM, Nat.cast_one]; linarith : ((M - 1 : ℕ) : ℝ) < n)
    omega
  · have hre := congrArg Complex.re h; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, one_re] at hre
    linarith [hs.2.1, show (s.1 + s.2.2).re = s.1.re + s.2.2.re from rfl]
  · have hre := congrArg Complex.re h; simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, one_re] at hre
    linarith [hs.2.2]

/-- Vertical-line Lebesgue integrability of the Mellin--Barnes integrand along `Re z = M - η`
for every `(s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η`. -/
theorem integrable_mordellTornheimMBIntegrand {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) {s₁ s₂ s₃ : ℂ} (hs : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η) :
    Integrable (fun t : ℝ ↦
      mordellTornheimMBIntegrand s₁ s₂ s₃ (((M : ℝ) - η : ℝ) + (t : ℂ) * Complex.I)) :=
  integrable_mordellTornheimMBIntegrand_of_poleFree (domain_mb_poleFree hM hη0 hη1 hs)

private lemma hasDerivAt_mbIntegrand_dir {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) {s : ℂ × ℂ × ℂ} (hs : s ∈ mordellTornheimMBDomain M η) (t : ℝ) :
    DifferentiableAt ℂ (fun w : ℂ × ℂ × ℂ ↦
      mordellTornheimMBIntegrand w.1 w.2.1 w.2.2
        ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) s := by
  obtain ⟨h1, _, h3, h4⟩ := domain_mb_poleFree hM hη0 hη1 hs t
  have hd1 : DifferentiableAt ℂ (fun w : ℂ × ℂ × ℂ ↦
      Complex.Gamma (w.2.2 + ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) s :=
    DifferentiableAt.comp s (Complex.differentiableAt_Gamma _ h1) (by fun_prop)
  have hd3 : DifferentiableAt ℂ (fun w : ℂ × ℂ × ℂ ↦
      riemannZeta (w.1 + w.2.2 + ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) s :=
    DifferentiableAt.comp s (differentiableAt_riemannZeta h3) (by fun_prop)
  have hd4 : DifferentiableAt ℂ (fun w : ℂ × ℂ × ℂ ↦
      riemannZeta (w.2.1 - ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) s :=
    DifferentiableAt.comp s (differentiableAt_riemannZeta h4) (by fun_prop)
  exact ((hd1.mul_const _).fun_mul hd3).fun_mul hd4

private lemma exists_ball_mbIntegrand_dom {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) {s₀ : ℂ × ℂ × ℂ} (hs₀ : s₀ ∈ mordellTornheimMBDomain M η) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall s₀ (2 * δ) ⊆ mordellTornheimMBDomain M η ∧
      ∃ Cdom : ℝ, 0 < Cdom ∧ ∀ s ∈ closedBall s₀ (2 * δ), ∀ t : ℝ,
        ‖mordellTornheimMBIntegrand s.1 s.2.1 s.2.2
          ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cdom * Real.exp (-|t|) := by
  obtain ⟨r, _, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_mordellTornheimMBDomain M η) s₀ hs₀
  let δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have hcb : closedBall s₀ (2 * δ) ⊆ mordellTornheimMBDomain M η := fun w hw ↦
    hrsub (lt_of_le_of_lt (mem_closedBall.mp hw) (by dsimp [δ]; linarith))
  let F : (ℂ × ℂ × ℂ) → ℝ → ℂ := fun s t ↦
    mordellTornheimMBIntegrand s.1 s.2.1 s.2.2 ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let K : ℝ := ‖s₀‖ + 2 * δ
  obtain ⟨Ctail, hCtail, T₀, _, htail⟩ := exists_mbIntegrand_tail_bound
    (a₀ := s₀.2.2.re - 2 * δ) (a₁ := s₀.2.2.re + 2 * δ)
    (c₀ := (s₀.1 + s₀.2.2).re - 4 * δ) (c₁ := (s₀.1 + s₀.2.2).re + 4 * δ)
    (d₀ := s₀.2.1.re - 2 * δ) (d₁ := s₀.2.1.re + 2 * δ)
    (σ₀ := (M : ℝ) - η) (σ₁ := (M : ℝ) - η) (K := K) (by linarith) (by linarith) (by linarith)
    le_rfl (by positivity)
  have hF_cont : ContinuousOn (fun p : (ℂ × ℂ × ℂ) × ℝ ↦ F p.1 p.2)
      (closedBall s₀ (2 * δ) ×ˢ Icc (-T₀) T₀) :=
    continuousOn_of_forall_continuousAt fun p hp ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := domain_mb_poleFree hM hη0 hη1 (hcb hp.1) p.2
      exact (continuousAt_mbIntegrand_of_poleFree h1 h2 h3 h4).comp_of_eq
        (continuous_fst.prodMk (continuous_const.add (continuous_ofReal.mul continuous_const)
          |>.comp continuous_snd) |>.continuousAt) rfl
  obtain ⟨Cdom, hCdom, hdom⟩ := exists_global_exp_neg_abs_bound
    (isCompact_closedBall s₀ (2 * δ)) ⟨s₀, mem_closedBall_self (by positivity)⟩
    hCtail (by linarith) hF_cont fun s hs t ht ↦ by
      have hdist : ‖s - s₀‖ ≤ 2 * δ := mem_closedBall_iff_norm.mp hs
      have hnorm_s : ‖s‖ ≤ K := by
        calc ‖s‖ = ‖s₀ + (s - s₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_add_le _ _
          _ ≤ K := by dsimp [K]; linarith
      have hre1 : |(s.1 - s₀.1).re| ≤ 2 * δ :=
        (Complex.abs_re_le_norm _).trans ((norm_fst_le (s - s₀)).trans hdist)
      have hre2 : |(s.2.1 - s₀.2.1).re| ≤ 2 * δ := (Complex.abs_re_le_norm _).trans
        (((norm_fst_le (s.2 - s₀.2)).trans (norm_snd_le (s - s₀))).trans hdist)
      have hre3 : |(s.2.2 - s₀.2.2).re| ≤ 2 * δ := (Complex.abs_re_le_norm _).trans
        (((norm_snd_le (s.2 - s₀.2)).trans (norm_snd_le (s - s₀))).trans hdist)
      simp only [sub_re] at hre1 hre2 hre3
      exact htail s.1 s.2.1 s.2.2
        ⟨by linarith [(abs_le.mp hre3).1], by linarith [(abs_le.mp hre3).2]⟩
        ⟨by simp only [add_re]; linarith [(abs_le.mp hre1).1, (abs_le.mp hre3).1],
         by simp only [add_re]; linarith [(abs_le.mp hre1).2, (abs_le.mp hre3).2]⟩
        ⟨by linarith [(abs_le.mp hre2).1], by linarith [(abs_le.mp hre2).2]⟩
        ((Complex.abs_im_le_norm _).trans ((norm_fst_le s).trans hnorm_s))
        ((Complex.abs_im_le_norm _).trans (((norm_fst_le s.2).trans (norm_snd_le s)).trans hnorm_s))
        ((Complex.abs_im_le_norm _).trans (((norm_snd_le s.2).trans (norm_snd_le s)).trans hnorm_s))
        ((M : ℝ) - η) ⟨le_rfl, le_rfl⟩ t ht
  exact ⟨δ, hδ, hcb, Cdom, hCdom, hdom⟩

private lemma differentiableAt_integral_slice {g : ℂ → ℝ → ℂ} {w₀ : ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (_hC : 0 < C) (hcont_t : ∀ w ∈ closedBall w₀ (2 * δ), Continuous (g w))
    (hdom : ∀ w ∈ closedBall w₀ (2 * δ), ∀ t : ℝ, ‖g w t‖ ≤ C * Real.exp (-|t|))
    (hdiff : ∀ (t : ℝ), ∀ w ∈ closedBall w₀ (2 * δ), DifferentiableAt ℂ (fun u ↦ g u t) w) :
    DifferentiableAt ℂ (fun w ↦ ∫ t : ℝ, g w t) w₀ := by
  have hg_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (g w) volume := fun w hw ↦
    (hcont_t w (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).aestronglyMeasurable
  have hg_int : Integrable (g w₀) volume := (integrable_exp_neg_abs.const_mul C).mono'
    (hcont_t w₀ (mem_closedBall_self (by positivity))).aestronglyMeasurable
    (Filter.Eventually.of_forall (hdom w₀ (mem_closedBall_self (by positivity))))
  have hg'_bound : ∀ (t : ℝ), ∀ w ∈ ball w₀ δ,
      ‖deriv (fun u ↦ g u t) w‖ ≤ (C / δ) * Real.exp (-|t|) := fun t w hw ↦ by
    have hsub : closedBall w δ ⊆ closedBall w₀ (2 * δ) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z w w₀, mem_ball.mp hw]
    simpa [mul_div_right_comm] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (DifferentiableOn.diffContOnCl fun z hz ↦
        (hdiff t z (hsub (by rwa [closure_ball w hδ.ne'] at hz))).differentiableWithinAt)
      fun z hz ↦ hdom z (hsub (sphere_subset_closedBall hz)) t
  have hg'_meas : AEStronglyMeasurable (fun t : ℝ ↦ deriv (fun u ↦ g u t) w₀) volume := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
    let seq : ℕ → ℝ → ℂ := fun n t ↦
      (((n + N₀ + 1 : ℕ) : ℝ) : ℂ) *
        (g (w₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) t - g w₀ t)
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := fun n ↦ by
      have hsmall : w₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ∈ ball w₀ δ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have h1 : (N₀ : ℝ) ≤ ((n + N₀ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N₀ ≤ n + N₀ + 1)
        have hinv_lt : (((n + N₀ + 1 : ℕ) : ℝ)⁻¹) < δ / 2 := by
          rw [inv_lt_comm₀ (by positivity) (by positivity)]
          simpa [div_div] using hN₀.trans_le h1
        linarith
      exact continuous_const.aestronglyMeasurable.mul
        ((hg_meas _ hsmall).sub (hg_meas _ (mem_ball_self hδ)))
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp
      (hdiff t w₀ (mem_closedBall_self (by positivity))).hasDerivAt
    have hinv : Tendsto (fun n : ℕ ↦ ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        simpa only [Function.comp_def, ofReal_zero, Nat.cast_add, Nat.cast_one, add_assoc] using
          (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1)))))
        (Filter.Eventually.of_forall fun n ↦
          ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
    refine (hslope.comp hinv).congr fun n ↦ ?_
    simp only [seq, Function.comp_apply, smul_eq_mul, ← ofReal_inv, inv_inv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hδ)
    (Filter.eventually_of_mem (ball_mem_nhds w₀ hδ) hg_meas) hg_int hg'_meas
    (Filter.Eventually.of_forall hg'_bound) (integrable_exp_neg_abs.const_mul (C / δ))
    (Filter.Eventually.of_forall fun t w hw ↦
      (hdiff t w (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).hasDerivAt)
    ).2.differentiableAt

/-- Joint holomorphy of `mordellTornheimMBIntegral s₁ s₂ s₃ (M - η)` on
`mordellTornheimMBDomain M η`. -/
theorem differentiableOn_mordellTornheimMBIntegral {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    DifferentiableOn ℂ
      (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral s.1 s.2.1 s.2.2 ((M : ℝ) - η))
      (mordellTornheimMBDomain M η) := by
  let F : (ℂ × ℂ × ℂ) → ℝ → ℂ := fun s t ↦
    mordellTornheimMBIntegrand s.1 s.2.1 s.2.2 ((((M : ℝ) - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let Ival : (ℂ × ℂ × ℂ) → ℂ := fun s ↦ ∫ t : ℝ, F s t
  have hF_cont_t : ∀ s ∈ mordellTornheimMBDomain M η, Continuous (F s) := fun s hs ↦
    continuous_iff_continuousAt.mpr fun t ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := domain_mb_poleFree hM hη0 hη1 hs t
      exact (continuousAt_mbIntegrand_of_poleFree h1 h2 h3 h4).comp_of_eq
        (by fun_prop : Continuous fun x : ℝ ↦
          (s, (((M : ℝ) - η : ℝ) : ℂ) + (x : ℂ) * Complex.I)).continuousAt rfl
  have hIval_cont : ContinuousOn Ival (mordellTornheimMBDomain M η) := fun s₀ hs₀ ↦ by
    obtain ⟨δ, _, hcb, Cdom, _, hdom⟩ := exists_ball_mbIntegrand_dom hM hη0 hη1 hs₀
    exact (continuousAt_of_dominated (bound := fun t : ℝ ↦ Cdom * Real.exp (-|t|))
      (Filter.eventually_of_mem (ball_mem_nhds s₀ (by linarith : 0 < 2 * δ))
        fun s hs ↦ (hF_cont_t s (hcb (ball_subset_closedBall hs))).aestronglyMeasurable)
      (Filter.eventually_of_mem (ball_mem_nhds s₀ (by linarith : 0 < 2 * δ))
        fun s hs ↦ Filter.Eventually.of_forall (hdom s (ball_subset_closedBall hs)))
      (integrable_exp_neg_abs.const_mul Cdom)
      (Filter.Eventually.of_forall fun t ↦
        (hasDerivAt_mbIntegrand_dir hM hη0 hη1 hs₀ t).continuousAt)).continuousWithinAt
  let toProd : (Fin 3 → ℂ) → ℂ × ℂ × ℂ := fun y ↦ (y 0, y 1, y 2)
  let fromProd : ℂ × ℂ × ℂ → (Fin 3 → ℂ) := fun s i ↦
    match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2
  have hI_an : AnalyticOnNhd ℂ (Ival ∘ toProd) (toProd ⁻¹' mordellTornheimMBDomain M η) := by
    refine ContinuousOn.analyticOnNhd_of_differentiableAt_update
      (hIval_cont.comp (by fun_prop : Continuous toProd).continuousOn (mapsTo_preimage _ _))
      ((isOpen_mordellTornheimMBDomain M η).preimage (by fun_prop)) fun y hy i ↦ ?_
    obtain ⟨δ, hδ, hcb, Cdom, hCdom, hdom⟩ := exists_ball_mbIntegrand_dom hM hη0 hη1 hy
    have hball : ∀ w ∈ closedBall (y i) (2 * δ),
        toProd (Function.update y i w) ∈ closedBall (toProd y) (2 * δ) := fun w hw ↦ by
      rw [mem_closedBall_iff_norm] at hw ⊢
      exact (show ‖toProd (Function.update y i w) - toProd y‖ ≤ ‖w - y i‖ from by
        fin_cases i <;> simp [toProd]).trans hw
    refine differentiableAt_integral_slice hδ hCdom (fun w hw ↦ hF_cont_t _ (hcb (hball w hw)))
      (fun w hw t ↦ hdom _ (hball w hw) t) (fun t w hw ↦ ?_)
    have hdir := hasDerivAt_mbIntegrand_dir hM hη0 hη1 (hcb (hball w hw)) t
    have hupd : DifferentiableAt ℂ (fun u ↦ toProd (Function.update y i u)) w := by
      fin_cases i <;> dsimp
      · rw [show (fun u ↦ toProd (Function.update y 0 u)) = fun u ↦ (u, y 1, y 2) from
          funext fun u ↦ by simp [toProd]]; fun_prop
      · rw [show (fun u ↦ toProd (Function.update y 1 u)) = fun u ↦ (y 0, u, y 2) from
          funext fun u ↦ by simp [toProd]]; fun_prop
      · rw [show (fun u ↦ toProd (Function.update y 2 u)) = fun u ↦ (y 0, y 1, u) from
          funext fun u ↦ by simp [toProd]]; fun_prop
    exact hdir.comp w hupd
  have hfrom_diff : Differentiable ℂ fromProd :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> dsimp [fromProd] <;> fun_prop
  have hIval_an : AnalyticOnNhd ℂ Ival (mordellTornheimMBDomain M η) := fun s hs ↦
    ((hI_an (fromProd s) (by simpa [toProd, fromProd] using hs)).comp
      ((hfrom_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ) s
        (Set.mem_univ s))).congr (Filter.Eventually.of_forall fun w ↦ by simp [toProd, fromProd])
  rw [show (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral s.1 s.2.1 s.2.2 ((M : ℝ) - η)) =
      fun s ↦ (1 / (2 * Real.pi)) * Ival s from
    funext fun s ↦ mordellTornheimMBIntegral_def s.1 s.2.1 s.2.2 ((M : ℝ) - η)]
  exact (differentiableOn_const _).mul hIval_an.differentiableOn

end HolomorphyAndDecay

/-! ### Single-Pole Vertical Contour Shift -/

section ContourShift

private lemma integral_inv_vertical_segment {u y₀ T : ℝ} (hu : u ≠ 0) :
    (∫ t : ℝ in (-T)..T, ((u : ℂ) + ((t - y₀ : ℝ) : ℂ) * Complex.I)⁻¹) =
      ((Real.arctan ((T - y₀) / u) - Real.arctan ((-T - y₀) / u) : ℝ) : ℂ) -
        Complex.I * (((1 / 2 : ℝ) * Real.log (u ^ 2 + (T - y₀) ^ 2) -
          (1 / 2 : ℝ) * Real.log (u ^ 2 + (-T - y₀) ^ 2) : ℝ) : ℂ) := by
  let φ₁ : ℝ → ℝ := fun t ↦ Real.arctan ((t - y₀) / u)
  let φ₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (u ^ 2 + (t - y₀) ^ 2)
  have hden : ∀ t : ℝ, 0 < u ^ 2 + (t - y₀) ^ 2 := fun t ↦ by positivity
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun t ↦ (φ₁ t : ℂ) - Complex.I * (φ₂ t : ℂ))
        (((u : ℂ) + ((t - y₀ : ℝ) : ℂ) * Complex.I)⁻¹) t := fun t _ ↦ by
    have hd1 : HasDerivAt φ₁ (u / (u ^ 2 + (t - y₀) ^ 2)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x - y₀) / u) (1 / u) t :=
        ((hasDerivAt_id t).sub_const y₀).div_const u
      refine hlin.arctan.congr_deriv ?_
      field_simp [hu, (hden t).ne']
    have hd2 : HasDerivAt φ₂ ((t - y₀) / (u ^ 2 + (t - y₀) ^ 2)) t := by
      have hs : HasDerivAt (fun x : ℝ ↦ u ^ 2 + (x - y₀) ^ 2) (2 * (t - y₀)) t :=
        ((((hasDerivAt_id t).sub_const y₀).fun_pow 2).const_add (u ^ 2)).congr_deriv (by norm_num)
      refine ((hs.log (hden t).ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      field_simp [(hden t).ne']
    have hΦ := hd1.ofReal_comp.sub ((hasDerivAt_const t Complex.I).mul hd2.ofReal_comp)
    simp only [zero_mul, zero_add] at hΦ
    refine hΦ.congr_deriv (eq_inv_of_mul_eq_one_left ?_)
    have hden_c : (u : ℂ) ^ 2 + ((t : ℂ) - y₀) ^ 2 ≠ 0 := by exact_mod_cast (hden t).ne'
    push_cast
    calc (((u : ℂ) / ((u : ℂ) ^ 2 + ((t : ℂ) - y₀) ^ 2)) - Complex.I *
          (((t : ℂ) - y₀) / ((u : ℂ) ^ 2 + ((t : ℂ) - y₀) ^ 2))) *
          ((u : ℂ) + ((t : ℂ) - y₀) * Complex.I)
        = (((u : ℂ) ^ 2 - Complex.I ^ 2 * ((t : ℂ) - y₀) ^ 2)) /
            ((u : ℂ) ^ 2 + ((t : ℂ) - y₀) ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; field_simp [hden_c]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ ((u : ℂ) + ((t - y₀ : ℝ) : ℂ) * Complex.I)⁻¹)
      (Set.uIcc (-T) T) := Continuous.continuousOn <| (Continuous.inv₀ (by fun_prop)) fun t h ↦
    hu <| by have hre := congrArg Complex.re h; simpa using hre
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [φ₁, φ₂]; push_cast; ring

private lemma tendsto_integral_inv_vertical_segment {u y₀ : ℝ} (hu : u ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ in (-T)..T, ((u : ℂ) + ((t - y₀ : ℝ) : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 (if 0 < u then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
  rw [show (fun T : ℝ ↦ ∫ t : ℝ in (-T)..T, ((u : ℂ) + ((t - y₀ : ℝ) : ℂ) * Complex.I)⁻¹) = _ from
    funext fun _ ↦ integral_inv_vertical_segment hu]
  have hdiv_norm : ∀ a : ℝ, Tendsto (fun T : ℝ ↦ (u ^ 2 + (a * T - y₀) ^ 2) / T ^ 2)
      atTop (𝓝 (a ^ 2)) := fun a ↦ by
    have heq : (fun T : ℝ ↦ (u ^ 2 + (a * T - y₀) ^ 2) / T ^ 2) =ᶠ[atTop]
        fun T : ℝ ↦ (u / T) ^ 2 + (a - y₀ / T) ^ 2 := by
      filter_upwards [eventually_ne_atTop 0] with T hT; field_simp [hT]
    refine Tendsto.congr' heq.symm ?_
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add
      (((tendsto_const_nhds (x := a)).sub (tendsto_const_nhds.div_atTop tendsto_id)).pow 2)
  have hratio : Tendsto (fun T : ℝ ↦ (u ^ 2 + (T - y₀) ^ 2) / (u ^ 2 + (-T - y₀) ^ 2))
      atTop (𝓝 1) := by
    have h1 := by simpa using hdiv_norm 1
    have h2 := by simpa using hdiv_norm (-1)
    refine (by simpa using h1.div h2 one_ne_zero : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with T hT
    have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
    have hden0 : u ^ 2 + (-T - y₀) ^ 2 ≠ 0 := by positivity
    simp only [Pi.div_apply]; field_simp [hT2, hden0]
  have hlog : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * Real.log (u ^ 2 + (T - y₀) ^ 2) -
      (1 / 2 : ℝ) * Real.log (u ^ 2 + (-T - y₀) ^ 2)) atTop (𝓝 0) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio; rw [Real.log_one] at hl
    refine (by simpa using hl.const_mul (1 / 2 : ℝ) : Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards with T; rw [Real.log_div (by positivity) (by positivity)]; ring
  have hsub_id : Tendsto (fun T : ℝ ↦ T - y₀) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -y₀))).congr
      (f₂ := fun x : ℝ ↦ x - y₀) fun x ↦ (sub_eq_add_neg x y₀).symm
  have hadd_id : Tendsto (fun T : ℝ ↦ T + y₀) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := y₀))
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have h2 : Tendsto (fun T : ℝ ↦ (-T - y₀) / u) atTop atTop := by
      rw [show (fun T : ℝ ↦ (-T - y₀) / u) = fun T : ℝ ↦ (T + y₀) / (-u) from by ext; ring]
      exact hadd_id.atTop_div_const (neg_pos.mpr hneg)
    have ha : Tendsto (fun T : ℝ ↦ Real.arctan ((T - y₀) / u) - Real.arctan ((-T - y₀) / u))
        atTop (𝓝 (-Real.pi)) := by
      simpa only [Function.comp_apply, show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] using
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (hsub_id.atTop_div_const_of_neg hneg)).sub
          ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2)
    simpa [not_lt.mpr hneg.le] using ((Complex.continuous_ofReal.tendsto _).comp ha).sub
      ((tendsto_const_nhds (x := Complex.I)).mul ((Complex.continuous_ofReal.tendsto 0).comp hlog))
  · have h2 : Tendsto (fun T : ℝ ↦ (-T - y₀) / u) atTop atBot := by
      rw [show (fun T : ℝ ↦ (-T - y₀) / u) = fun T : ℝ ↦ (T + y₀) / (-u) from by ext; ring]
      exact hadd_id.atTop_div_const_of_neg (neg_neg_iff_pos.mpr hpos)
    have ha : Tendsto (fun T : ℝ ↦ Real.arctan ((T - y₀) / u) - Real.arctan ((-T - y₀) / u))
        atTop (𝓝 Real.pi) := by
      simpa [sub_neg_eq_add] using
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (hsub_id.atTop_div_const hpos)).sub
          ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)
    simpa [hpos] using ((Complex.continuous_ofReal.tendsto _).comp ha).sub
      ((tendsto_const_nhds (x := Complex.I)).mul ((Complex.continuous_ofReal.tendsto 0).comp hlog))

/-- **Single-pole vertical contour shift**: if `F(z) - R / (z - z₀)` extends to a holomorphic
function `G` on an open strip `{z | a - δ < z.re < b + δ}` containing `a < z₀.re < b`, the
vertical integrals along `Re z = a` and `Re z = b` converge absolutely, and `F(σ ± i T) → 0`
uniformly on `σ ∈ [a, b]` as `T → +∞`, then
`(1 / (2 * π)) * ∫ F(a + i t) dt = (1 / (2 * π)) * ∫ F(b + i t) dt - R`. -/
theorem integral_vertical_shift_simple_pole {a b δ : ℝ} (hab : a < b) (_hδ : 0 < δ)
    {z₀ R : ℂ} (hz₀a : a < z₀.re) (hz₀b : z₀.re < b) {F G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {z : ℂ | a - δ < z.re ∧ z.re < b + δ})
    (hFG : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ z₀ → G z = F z - R / (z - z₀))
    (hFa : Integrable (fun t : ℝ ↦ F ((a : ℂ) + (t : ℂ) * Complex.I)))
    (hFb : Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hhoriz_pos : TendstoUniformlyOn
      (fun (T : ℝ) (σ : ℝ) ↦ F ((σ : ℂ) + (T : ℂ) * Complex.I)) (fun _ ↦ 0) atTop (Set.Icc a b))
    (hhoriz_neg : TendstoUniformlyOn
      (fun (T : ℝ) (σ : ℝ) ↦ F ((σ : ℂ) - (T : ℂ) * Complex.I)) (fun _ ↦ 0) atTop (Set.Icc a b)) :
    (1 / (2 * Real.pi)) * (∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi)) * (∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * Complex.I)) - R := by
  have hcauchy : ∀ T : ℝ, (∫ σ : ℝ in a..b, G ((σ : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ σ : ℝ in a..b, G ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I)) = 0 := fun T ↦ by
    have hrect : Set.uIcc ((a : ℂ) - (T : ℂ) * Complex.I).re ((b : ℂ) + (T : ℂ) * Complex.I).re ×ℂ
        Set.uIcc ((a : ℂ) - (T : ℂ) * Complex.I).im ((b : ℂ) + (T : ℂ) * Complex.I).im ⊆
        {z : ℂ | a - δ < z.re ∧ z.re < b + δ} := fun z hz ↦ by
      rw [Complex.mem_reProdIm] at hz; have hre := hz.1
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, sub_zero, add_zero, uIcc_of_le hab.le] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a : ℂ) - (T : ℂ) * Complex.I) ((b : ℂ) + (T : ℂ) * Complex.I) (hG_diff.mono hrect)
    rw [show ((a : ℂ) - (T : ℂ) * Complex.I).re = a by simp,
      show ((b : ℂ) + (T : ℂ) * Complex.I).re = b by simp,
      show ((a : ℂ) - (T : ℂ) * Complex.I).im = -T by simp,
      show ((b : ℂ) + (T : ℂ) * Complex.I).im = T by simp] at hc
    simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul] using hc
  have hG_horiz : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → Tendsto (fun T : ℝ ↦
      ∫ σ : ℝ in a..b, G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) :=
    fun sgn hsgn ↦ by
    have hF_unif : TendstoUniformlyOn (fun (T : ℝ) (σ : ℝ) ↦
        F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) (fun _ ↦ 0) atTop (Set.Icc a b) := by
      rcases hsgn with rfl | rfl
      · simpa using hhoriz_pos
      · simpa [sub_eq_add_neg] using hhoriz_neg
    have hT_abs : ∀ T : ℝ, 0 < T → |sgn * T| = T := fun T hT ↦ by
      rw [abs_mul, abs_of_pos hT]; rcases hsgn with rfl | rfl <;> simp
    have hpole_unif : TendstoUniformlyOn (fun (T : ℝ) (σ : ℝ) ↦
        R / ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - z₀)) (fun _ ↦ 0) atTop (Set.Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [eventually_gt_atTop (|z₀.im| + 1),
        eventually_gt_atTop (|z₀.im| + ‖R‖ / ε)] with T hT1 hT2 σ _
      have him : T - |z₀.im| ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - z₀‖ := by
        have h1 := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - z₀)
        rw [show ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - z₀).im = sgn * T - z₀.im by
          simp] at h1
        have h3 := abs_sub_abs_le_abs_sub (sgn * T) z₀.im
        rw [hT_abs T (by linarith [abs_nonneg z₀.im])] at h3; linarith
      have hT_pos : 0 < T - |z₀.im| := by linarith
      have hR_lt' : ‖R‖ < ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - z₀‖ * ε :=
        lt_of_lt_of_le ((div_lt_iff₀ hε).mp (by linarith)) (mul_le_mul_of_nonneg_right him hε.le)
      rw [dist_zero_left, norm_div, div_lt_iff₀ (lt_of_lt_of_le hT_pos him)]; linarith
    have hG_unif : TendstoUniformlyOn (fun (T : ℝ) (σ : ℝ) ↦
        G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) (fun _ ↦ 0) atTop (Set.Icc a b) := by
      have hdiff := hF_unif.sub hpole_unif; rw [Metric.tendstoUniformlyOn_iff] at hdiff ⊢
      intro ε hε
      filter_upwards [hdiff ε hε, eventually_gt_atTop (|z₀.im| + 1)] with T hT hT1 σ hσ
      have hne : (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I ≠ z₀ := fun heq ↦ by
        have him := congrArg Complex.im heq
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
          add_zero, zero_add] at him
        have h4 := hT_abs T (by linarith [abs_nonneg z₀.im]); linarith [congrArg abs him]
      have hT' := hT σ hσ; simp only [Pi.sub_apply, sub_zero, dist_zero_left] at hT'
      rw [hFG _ (by simpa using hσ.1) (by simpa using hσ.2) hne, dist_zero_left]; exact hT'
    rw [← uIcc_of_le hab.le] at hG_unif; exact hG_unif.tendsto_intervalIntegral_nhds_zero
  have hG_vert : Tendsto (fun T : ℝ ↦ (∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun T : ℝ ↦ ∫ σ : ℝ in a..b, G ((σ : ℂ) - (T : ℂ) * Complex.I))
        atTop (𝓝 0) := by simpa [sub_eq_add_neg] using hG_horiz (-1) (Or.inr rfl)
    have htop : Tendsto (fun T : ℝ ↦ ∫ σ : ℝ in a..b, G ((σ : ℂ) + (T : ℂ) * Complex.I))
        atTop (𝓝 0) := by simpa using hG_horiz 1 (Or.inl rfl)
    refine (by simpa using (hbot.sub htop).const_mul Complex.I :
        Tendsto _ atTop (𝓝 (0 : ℂ))).congr fun T ↦ ?_
    have hc := hcauchy T
    have heq : (∫ σ : ℝ in a..b, G ((σ : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ σ : ℝ in a..b, G ((σ : ℂ) + (T : ℂ) * Complex.I)) =
        -(Complex.I * ((∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I)))) := by linear_combination hc
    rw [heq]; set dV : ℂ := (∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I))
    calc Complex.I * -(Complex.I * dV) = -(Complex.I * Complex.I) * dV := by ring
      _ = dV := by rw [Complex.I_mul_I]; ring
  have hG_split : ∀ (c : ℝ) (hc_a : a ≤ c) (hc_b : c ≤ b) (hc_ne : c ≠ z₀.re)
      (_hFc : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) (T : ℝ),
      (∫ t : ℝ in (-T)..T, G ((c : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T)..T, F ((c : ℂ) + (t : ℂ) * Complex.I)) -
          R * ∫ t : ℝ in (-T)..T,
            (((c - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
    intro c ha hb hne hFc T
    have hc_eq : ∀ t : ℝ, G ((c : ℂ) + (t : ℂ) * Complex.I) = F ((c : ℂ) + (t : ℂ) * Complex.I) -
        R * (((c - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I)⁻¹ := fun t ↦ by
      rw [hFG _ (by simpa using ha) (by simpa using hb)
          (fun h ↦ hne (by simpa using congrArg Complex.re h)),
        div_eq_mul_inv, show (c : ℂ) + (t : ℂ) * Complex.I - z₀ =
          ((c - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp]
    simp_rw [hc_eq]
    have hinv : Continuous (fun t : ℝ ↦
        R * (((c - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I)⁻¹) :=
      continuous_const.mul ((Continuous.inv₀ (by fun_prop)) fun t h ↦
        hne <| sub_eq_zero.mp <| by have hre := congrArg Complex.re h; simpa using hre)
    rw [intervalIntegral.integral_sub hFc.intervalIntegrable (hinv.intervalIntegrable (-T) T),
      intervalIntegral.integral_const_mul]
  have hIa := tendsto_integral_inv_vertical_segment (u := a - z₀.re) (y₀ := z₀.im) (by linarith)
  have hIb := tendsto_integral_inv_vertical_segment (u := b - z₀.re) (y₀ := z₀.im) (by linarith)
  simp only [not_lt.mpr (by linarith : a - z₀.re ≤ 0), ↓reduceIte] at hIa
  simp only [show 0 < b - z₀.re by linarith, ↓reduceIte] at hIb
  have hlim_rhs : Tendsto (fun T : ℝ ↦ (∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (((∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * Complex.I)) - R * (Real.pi : ℂ)) -
        ((∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * Complex.I)) - R * (-(Real.pi : ℂ))))) := by
    rw [show (fun T : ℝ ↦ (∫ t : ℝ in (-T)..T, G ((b : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ in (-T)..T, G ((a : ℂ) + (t : ℂ) * Complex.I))) = fun T : ℝ ↦
          ((∫ t : ℝ in (-T)..T, F ((b : ℂ) + (t : ℂ) * Complex.I)) - R * ∫ t : ℝ in (-T)..T,
            (((b - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I)⁻¹) -
          ((∫ t : ℝ in (-T)..T, F ((a : ℂ) + (t : ℂ) * Complex.I)) - R * ∫ t : ℝ in (-T)..T,
            (((a - z₀.re : ℝ) : ℂ) + ((t - z₀.im : ℝ) : ℂ) * Complex.I)⁻¹) from
        funext fun T ↦ by
          rw [hG_split b hab.le le_rfl hz₀b.ne' hFb T, hG_split a le_rfl hab.le hz₀a.ne hFa T]]
    exact ((intervalIntegral_tendsto_integral hFb tendsto_neg_atTop_atBot tendsto_id).sub
      (hIb.const_mul R)).sub ((intervalIntegral_tendsto_integral hFa tendsto_neg_atTop_atBot
        tendsto_id).sub (hIa.const_mul R))
  have hba : (∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * Complex.I)) - 2 * (Real.pi : ℂ) * R := by
    linear_combination -(tendsto_nhds_unique hlim_rhs hG_vert)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hba, mul_sub]; congr 1; field_simp [hpi]

end ContourShift

end MultipleZeta
