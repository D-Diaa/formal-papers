module

public import PaperLib.Analysis.RotationalWaterWaves.HurStripElliptic
public import PaperLib.Analysis.RotationalWaterWaves.StripHolder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sub-Strip Elliptic Maximum Principles, Quantitative Hopf Barriers, and Translate-Limit Relations

Extensions of `HurStripElliptic` and `StripHolder` on $\overline{S} = \mathbb{R} \times [0, 1]$
and sub-strips $\mathbb{R} \times [0, p_*]$ ($0 < p_* \le 1$): algebraic identities, elliptic and
Hopf duals, constant-level rectangle comparisons, sub-strip weak maximum principles via vertical
rescaling, quantitative vertical exponential Hopf barriers at $p = 0$, and translate-limit
transitivity / mutual equivalence.

## Main declarations

- `stripEllipticOp_const`, `stripEllipticOp_neg`, `stripEllipticOp_sub`.
- `strip_rect_nonpos_of_elliptic_ge_zero`, `strip_nonpos_of_elliptic_ge_zero`,
  `strip_strong_max_principle`, `strip_hopf_top_max`, `strip_hopf_bot_max`,
  `strip_rect_ge_of_elliptic_le_zero`, `strip_rect_le_of_elliptic_ge_zero`.
- `substrip_nonneg_of_elliptic_le_zero`, `substrip_nonpos_of_elliptic_ge_zero`.
- `substrip_quant_hopf_bot`, `substrip_quant_hopf_bot_pos`,
  `substrip_sSup_derivP_zero_neg`, `substrip_sInf_derivP_zero_pos`.
- `IsStripTranslateLimit.trans`, `IsMutualStripTranslateLimit` (`_def`, `_iff`, `refl`, `symm`,
  `comm`, `trans`, `isMutualStripTranslateLimit_self`, `isMutualStripTranslateLimit_snd`,
  `not_isMutualStripTranslateLimit_add_one`).
-/

@[expose] public section
namespace WaterWave
open Filter Metric Set Topology

/-! ### Algebraic identities for `stripEllipticOp` -/

section StripEllipticAlgebra

private lemma derivWithin_neg_Icc {f : ℝ → ℝ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun p' ↦ -f p') (Icc (0 : ℝ) 1) p = -derivWithin f (Icc (0 : ℝ) 1) p := by
  by_cases h : DifferentiableWithinAt ℝ f (Icc (0 : ℝ) 1) p
  · exact (h.hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  · have hn : ¬DifferentiableWithinAt ℝ (fun p' ↦ -f p') (Icc (0 : ℝ) 1) p :=
      fun hd ↦ h (by simpa using hd.neg)
    rw [derivWithin_zero_of_not_differentiableWithinAt h,
      derivWithin_zero_of_not_differentiableWithinAt hn, neg_zero]

private lemma stripDerivP_neg (u : ℝ → ℝ → ℝ) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP (fun q' p' ↦ -u q' p') q p = -stripDerivP u q p := derivWithin_neg_Icc hp

private lemma stripEllipticOp_snd {a₁₁ a₁₂ a₂₂ b₁ b₂ : ℝ → ℝ → ℝ} {g g' g'' : ℝ → ℝ}
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hg' : ∀ p' ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' p') (Icc (0 : ℝ) 1) p')
    (hg'' : HasDerivWithinAt g' (g'' p) (Icc (0 : ℝ) 1) p) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun _ p' ↦ g p') q p = a₂₂ q p * g'' p + b₂ q p * g' p := by
  have hQ : ∀ q' : ℝ, stripDerivQ (fun _ p' ↦ g p') q' p = 0 := fun q' ↦ deriv_const q' _
  have hP : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1, stripDerivP (fun _ p'' ↦ g p'') q' p' = g' p' :=
    fun _ p' hp' ↦ (hg' p' hp').derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')
  have hQQ : stripDerivQQ (fun _ p' ↦ g p') q p = 0 := by
    rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ (fun _ p' ↦ g p') q' p) = fun _ ↦ 0 from
      funext hQ, deriv_const]
  have hQP : stripDerivQP (fun _ p' ↦ g p') q p = 0 := by
    rw [stripDerivQP_apply, show (fun q' ↦ stripDerivP (fun _ p' ↦ g p') q' p) = fun _ ↦ g' p from
      funext fun q' ↦ hP q' p hp, deriv_const]
  have hPP : stripDerivPP (fun _ p' ↦ g p') q p = g'' p := by
    rw [stripDerivPP_apply, derivWithin_congr (fun _ hp' ↦ hP q _ hp') (hP q p hp)]
    exact hg''.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  rw [stripEllipticOp_apply, hQ q, hP q p hp, hQQ, hQP, hPP]; ring

/-- Negation identity for `stripEllipticOp` at every point $p \in [0, 1]$. -/
theorem stripEllipticOp_neg (a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ) (q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun q' p' ↦ -u q' p') q p =
      -stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p := by
  have hQ : ∀ q' : ℝ, stripDerivQ (fun x y ↦ -u x y) q' p = -stripDerivQ u q' p := fun _ ↦ deriv.neg
  have hQQ : stripDerivQQ (fun x y ↦ -u x y) q p = -stripDerivQQ u q p := by
    rw [stripDerivQQ_apply, stripDerivQQ_apply, show (fun q' ↦ stripDerivQ (fun x y ↦ -u x y) q' p)
      = fun q' ↦ -stripDerivQ u q' p from funext hQ]; exact deriv.neg
  have hQP : stripDerivQP (fun x y ↦ -u x y) q p = -stripDerivQP u q p := by
    rw [stripDerivQP_apply, stripDerivQP_apply, show (fun q' ↦ stripDerivP (fun x y ↦ -u x y) q' p)
      = fun q' ↦ -stripDerivP u q' p from funext fun q' ↦ stripDerivP_neg u q' hp]; exact deriv.neg
  have hPP : stripDerivPP (fun x y ↦ -u x y) q p = -stripDerivPP u q p := by
    rw [stripDerivPP_apply, derivWithin_congr (fun _ hp' ↦ stripDerivP_neg u q hp')
      (stripDerivP_neg u q hp), derivWithin_neg_Icc hp, ← stripDerivPP_apply]
  rw [stripEllipticOp_apply, stripEllipticOp_apply, hQ q, stripDerivP_neg u q hp, hQQ, hQP, hPP]
  ring

/-- `stripEllipticOp` annihilates every constant function on the closed unit strip. -/
theorem stripEllipticOp_const (a₁₁ a₁₂ a₂₂ b₁ b₂ : ℝ → ℝ → ℝ) (c q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun _ _ ↦ c) q p = 0 := by
  rw [stripEllipticOp_snd (g := fun _ ↦ c) (g' := fun _ ↦ 0) (g'' := fun _ ↦ 0) hp
    (fun p' _ ↦ hasDerivWithinAt_const p' _ c) (hasDerivWithinAt_const p _ 0)]; ring

/-- Subtraction identity for `stripEllipticOp` on interior points for $C^2(\overline{S})$. -/
theorem stripEllipticOp_sub {a₁₁ a₁₂ a₂₂ b₁ b₂ f g : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) closedUnitStrip)
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) closedUnitStrip) {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun q' p' ↦ f q' p' - g q' p') q p =
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ f q p - stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ g q p := by
  rw [show (fun q' p' ↦ f q' p' - g q' p') = fun q' p' ↦ f q' p' + (-1 : ℝ) * g q' p' by
    ext; ring, stripEllipticOp_add_smul (-1) hf hg hp]; ring

private lemma stripEllipticOp_neg_le_zero {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (h : 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun x y ↦ -u x y) q p ≤ 0 := by
  rw [stripEllipticOp_neg _ _ _ _ _ _ _ hp]; exact neg_nonpos.mpr h

private lemma stripEllipticOp_sub_const {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) (c q : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun x y ↦ u x y - c) q p =
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p := by
  rw [stripEllipticOp_sub hu contDiffOn_const hp,
    stripEllipticOp_const _ _ _ _ _ c q (Ioo_subset_Icc_self hp), sub_zero]
end StripEllipticAlgebra

/-! ### Maximum-principle, Hopf, and comparison duals on the unit strip -/

section StripRectDuals
variable {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {q₁ q₂ lam β : ℝ} (hq : q₁ ≤ q₂) (hlam : 0 < lam)
variable (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
variable (hell : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
  lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
variable (hb : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
include hq hlam hu hell hb
/-- **Compact-rectangle weak maximum principle** on $[q_1, q_2] \times [0, 1]$. -/
theorem strip_rect_nonpos_of_elliptic_ge_zero
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
    (hbot : ∀ q ∈ Icc q₁ q₂, u q 0 ≤ 0) (htop : ∀ q ∈ Icc q₁ q₂, u q 1 ≤ 0)
    (hleft : ∀ p ∈ Icc (0 : ℝ) 1, u q₁ p ≤ 0) (hright : ∀ p ∈ Icc (0 : ℝ) 1, u q₂ p ≤ 0)
    {q p : ℝ} (hqm : q ∈ Icc q₁ q₂) (hpm : p ∈ Icc (0 : ℝ) 1) : u q p ≤ 0 :=
  neg_nonneg.mp <| strip_rect_nonneg_of_elliptic_le_zero (u := fun x y ↦ -u x y) hq hlam hu.neg
    hell hb (fun _ hq' _ hp' ↦
      stripEllipticOp_neg_le_zero (Ioo_subset_Icc_self hp') (hL _ hq' _ hp'))
    (fun _ h ↦ neg_nonneg.mpr (hbot _ h)) (fun _ h ↦ neg_nonneg.mpr (htop _ h))
    (fun _ h ↦ neg_nonneg.mpr (hleft _ h)) (fun _ h ↦ neg_nonneg.mpr (hright _ h)) hqm hpm

/-- **Compact-rectangle minimum comparison** on $[q_1, q_2] \times [0, 1]$ against constant $c$. -/
theorem strip_rect_ge_of_elliptic_le_zero {c : ℝ}
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hbot : ∀ q ∈ Icc q₁ q₂, c ≤ u q 0) (htop : ∀ q ∈ Icc q₁ q₂, c ≤ u q 1)
    (hleft : ∀ p ∈ Icc (0 : ℝ) 1, c ≤ u q₁ p) (hright : ∀ p ∈ Icc (0 : ℝ) 1, c ≤ u q₂ p)
    {q p : ℝ} (hqm : q ∈ Icc q₁ q₂) (hpm : p ∈ Icc (0 : ℝ) 1) : c ≤ u q p :=
  sub_nonneg.mp <| strip_rect_nonneg_of_elliptic_le_zero (u := fun x y ↦ u x y - c) hq hlam
    (hu.sub contDiffOn_const) hell hb
    (fun q' hq' _ hp' ↦ by rw [stripEllipticOp_sub_const hu c q' hp']; exact hL q' hq' _ hp')
    (fun _ h ↦ sub_nonneg.mpr (hbot _ h)) (fun _ h ↦ sub_nonneg.mpr (htop _ h))
    (fun _ h ↦ sub_nonneg.mpr (hleft _ h)) (fun _ h ↦ sub_nonneg.mpr (hright _ h)) hqm hpm

/-- **Compact-rectangle maximum comparison** on $[q_1, q_2] \times [0, 1]$ against constant $c$. -/
theorem strip_rect_le_of_elliptic_ge_zero {c : ℝ}
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
    (hbot : ∀ q ∈ Icc q₁ q₂, u q 0 ≤ c) (htop : ∀ q ∈ Icc q₁ q₂, u q 1 ≤ c)
    (hleft : ∀ p ∈ Icc (0 : ℝ) 1, u q₁ p ≤ c) (hright : ∀ p ∈ Icc (0 : ℝ) 1, u q₂ p ≤ c)
    {q p : ℝ} (hqm : q ∈ Icc q₁ q₂) (hpm : p ∈ Icc (0 : ℝ) 1) : u q p ≤ c :=
  sub_nonpos.mp <| strip_rect_nonpos_of_elliptic_ge_zero (u := fun x y ↦ u x y - c) hq hlam
    (hu.sub contDiffOn_const) hell hb
    (fun q' hq' _ hp' ↦ by rw [stripEllipticOp_sub_const hu c q' hp']; exact hL q' hq' _ hp')
    (fun _ h ↦ sub_nonpos.mpr (hbot _ h)) (fun _ h ↦ sub_nonpos.mpr (htop _ h))
    (fun _ h ↦ sub_nonpos.mpr (hleft _ h)) (fun _ h ↦ sub_nonpos.mpr (hright _ h)) hqm hpm
end StripRectDuals

section StripWholeDuals
variable {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {lam Λ β : ℝ} (hlam : 0 < lam)
variable (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
variable (hell : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
  lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
variable (hb : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
variable (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
include hlam hu hell hb hL
/-- **Phragmén–Lindelöf weak maximum principle** on $\overline{S}$. -/
theorem strip_nonpos_of_elliptic_ge_zero {M : ℝ}
    (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u q p ≤ M)
    (ha_bdd : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, |a₁₁ q p| ≤ Λ ∧ |a₁₂ q p| ≤ Λ)
    (hbot : ∀ q : ℝ, u q 0 ≤ 0) (htop : ∀ q : ℝ, u q 1 ≤ 0)
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : u q p ≤ 0 :=
  neg_nonneg.mp <| strip_nonneg_of_elliptic_le_zero (u := fun x y ↦ -u x y) (M := M) (q := q)
    hlam hu.neg (fun _ _ h ↦ neg_le_neg (hbdd _ _ h)) hell ha_bdd hb
    (fun _ _ h ↦ stripEllipticOp_neg_le_zero (Ioo_subset_Icc_self h) (hL _ _ h))
    (fun _ ↦ neg_nonneg.mpr (hbot _)) (fun _ ↦ neg_nonneg.mpr (htop _)) hp

/-- **Strong maximum principle** on $\overline{S}$: a nonpositive subsolution attaining $0$ at an
interior point $(q_0, p_0) \in S$ vanishes identically on $\overline{S}$. -/
theorem strip_strong_max_principle {q₀ p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (htr : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, a₁₁ q p + a₂₂ q p ≤ Λ)
    (hnonpos : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u q p ≤ 0) (hzero : u q₀ p₀ = 0) :
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u q p = 0 := fun q p hp ↦
  neg_eq_zero.mp <| strip_strong_min_principle (u := fun x y ↦ -u x y) (q₀ := q₀) hp₀ hlam hu.neg
    hell htr hb (fun _ _ h ↦ stripEllipticOp_neg_le_zero (Ioo_subset_Icc_self h) (hL _ _ h))
    (fun _ _ h ↦ neg_nonneg.mpr (hnonpos _ _ h)) (neg_eq_zero.mpr hzero) q p hp
end StripWholeDuals

section StripHopfDuals
variable {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {q₁ q₂ q₀ lam Λ β : ℝ}
variable (hq₀ : q₀ ∈ Ioo q₁ q₂) (hlam : 0 < lam)
variable (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
variable (hell : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
  lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
variable (htr : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, a₁₁ q p + a₂₂ q p ≤ Λ)
variable (hb : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
variable (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
variable (hneg : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, u q p < 0)
include hq₀ hlam hu hell htr hb hL hneg
/-- **Hopf boundary-point lemma (maximum version) at $p = 1$**: $u_p(q_0, 1) > 0$. -/
theorem strip_hopf_top_max (hzero : u q₀ 1 = 0) : 0 < stripDerivP u q₀ 1 := by
  have h := strip_hopf_top (u := fun x y ↦ -u x y) hq₀ hlam hu.neg hell htr hb
    (fun _ hq' _ hp' ↦ stripEllipticOp_neg_le_zero (Ioo_subset_Icc_self hp') (hL _ hq' _ hp'))
    (fun _ hq' _ hp' ↦ neg_pos.mpr (hneg _ hq' _ hp')) (neg_eq_zero.mpr hzero)
  rw [stripDerivP_neg u q₀ (right_mem_Icc.mpr zero_le_one)] at h; linarith

/-- **Hopf boundary-point lemma (maximum version) at $p = 0$**: $u_p(q_0, 0) < 0$. -/
theorem strip_hopf_bot_max (hzero : u q₀ 0 = 0) : stripDerivP u q₀ 0 < 0 := by
  have h := strip_hopf_bot (u := fun x y ↦ -u x y) hq₀ hlam hu.neg hell htr hb
    (fun _ hq' _ hp' ↦ stripEllipticOp_neg_le_zero (Ioo_subset_Icc_self hp') (hL _ hq' _ hp'))
    (fun _ hq' _ hp' ↦ neg_pos.mpr (hneg _ hq' _ hp')) (neg_eq_zero.mpr hzero)
  rw [stripDerivP_neg u q₀ (left_mem_Icc.mpr zero_le_one)] at h; linarith
end StripHopfDuals

/-! ### Sub-strip weak maximum principles and quantitative Hopf barriers -/

section SubstripTheory

private lemma hasDerivAt_stripDerivP_open {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) closedUnitStrip) {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p' ↦ f q p') (stripDerivP f q p) p := by
  have h := (hasDerivWithinAt_stripDerivP_of_contDiffOn_one hf (q := q)
    (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
  rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hf (Ioo_subset_Icc_self hp)] at h

private lemma stripEllipticOp_vertScale {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {pStar : ℝ}
    (hp₀ : 0 < pStar) (hp₁ : pStar ≤ 1)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {q t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    stripEllipticOp (fun q' t' ↦ a₁₁ q' (pStar * t')) (fun q' t' ↦ a₁₂ q' (pStar * t') / pStar)
      (fun q' t' ↦ a₂₂ q' (pStar * t') / pStar ^ 2) (fun q' t' ↦ b₁ q' (pStar * t'))
      (fun q' t' ↦ b₂ q' (pStar * t') / pStar) (fun q' t' ↦ u q' (pStar * t')) q t =
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q (pStar * t) := by
  let v : ℝ → ℝ → ℝ := fun q' t' ↦ u q' (pStar * t')
  have hpt_oo : ∀ t' ∈ Ioo (0 : ℝ) 1, pStar * t' ∈ Ioo (0 : ℝ) 1 := fun _ ht' ↦
    ⟨mul_pos hp₀ ht'.1, (mul_lt_mul_of_pos_left ht'.2 hp₀).trans_le (by linarith)⟩
  have hmul : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ pStar * s) pStar x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul pStar
  have hP : ∀ q' : ℝ, ∀ t' ∈ Ioo (0 : ℝ) 1, stripDerivP v q' t' =
      pStar * stripDerivP u q' (pStar * t') := fun _ t' ht' ↦
    (((hasDerivAt_stripDerivP_open (hu.of_le one_le_two) (hpt_oo t' ht')).comp t'
      (hmul t')).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t' (Ioo_subset_Icc_self ht'))
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hu
  have hpt := hpt_oo t ht
  have hQP : stripDerivQP v q t = pStar * stripDerivQP u q (pStar * t) := by
    rw [stripDerivQP_apply, show (fun q' ↦ stripDerivP v q' t) =
      fun q' ↦ pStar * stripDerivP u q' (pStar * t) from funext fun q' ↦ hP q' t ht]
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) (Ioo_subset_Icc_self hpt)
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 (Ioo_subset_Icc_self hpt)] at hd
    exact (hd.const_mul pStar).deriv
  have hPP : stripDerivPP v q t = pStar ^ 2 * stripDerivPP u q (pStar * t) := by
    have hev : (fun t' ↦ stripDerivP v q t') =ᶠ[𝓝 t]
        fun t' ↦ pStar * stripDerivP u q (pStar * t') :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ ht' ↦ hP q _ ht'
    rw [stripDerivPP_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hev.deriv_eq]
    exact ((((hasDerivAt_stripDerivP_open hP1 hpt).comp t (hmul t)).const_mul pStar).congr_deriv
      (by rw [stripDerivP_apply, ← stripDerivPP_apply]; ring)).deriv
  change stripEllipticOp _ _ _ _ _ v q t = _
  rw [stripEllipticOp_apply, stripEllipticOp_apply, hP q t ht, hQP, hPP,
    show stripDerivQ v q t = stripDerivQ u q (pStar * t) from rfl,
    show stripDerivQQ v q t = stripDerivQQ u q (pStar * t) from rfl]
  field_simp

private lemma derivWithin_le_of_linear_upper_Ioc {f : ℝ → ℝ} {pStar d s : ℝ}
    (hp₀ : 0 < pStar) (hd : HasDerivWithinAt f d (Icc (0 : ℝ) 1) 0) (hf0 : f 0 = 0)
    (hle : ∀ p ∈ Ioc (0 : ℝ) pStar, f p ≤ s * p) : d ≤ s := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 := nhdsWithin_le_iff.mpr <|
    mem_nhdsWithin.mpr ⟨Iio (1 : ℝ), isOpen_Iio, zero_lt_one,
      fun _ hx ↦ ⟨⟨hx.2.le, hx.1.le⟩, ne_of_gt hx.2⟩⟩
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hsub) ?_
  filter_upwards [Ioc_mem_nhdsGT hp₀] with p hp
  rw [slope_def_field, hf0, sub_zero, sub_zero]; exact (div_le_iff₀ hp.1).mpr (hle p hp)

variable {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ} {pStar lam Λ β M : ℝ}
variable (hp₀ : 0 < pStar) (hp₁ : pStar ≤ 1) (hlam : 0 < lam)
variable (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
variable (hell : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, ∀ ξ₁ ξ₂ : ℝ,
  lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
variable (ha_bdd : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, |a₁₁ q p| ≤ Λ ∧ |a₁₂ q p| ≤ Λ)
variable (hb : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
include hp₀ hp₁ hlam hu hell ha_bdd hb

/-- **Sub-strip weak minimum principle** on $\mathbb{R} \times [0, p_*]$ ($0 < p_* \le 1$). -/
theorem substrip_nonneg_of_elliptic_le_zero
    (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) pStar, -M ≤ u q p)
    (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hbot : ∀ q : ℝ, 0 ≤ u q 0) (htop : ∀ q : ℝ, 0 ≤ u q pStar)
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) pStar) : 0 ≤ u q p := by
  have hbdd' : ∀ {x y B : ℝ}, |x| ≤ B → |y| ≤ B → |x| ≤ B / pStar ∧ |y / pStar| ≤ B / pStar :=
    fun {x _ _} h1 h2 ↦ ⟨h1.trans ((le_div_iff₀ hp₀).mpr (by nlinarith [abs_nonneg x])),
      by rw [abs_div, abs_of_pos hp₀]; exact div_le_div_of_nonneg_right h2 hp₀.le⟩
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry fun q' t ↦ u q' (pStar * t)) closedUnitStrip :=
    hu.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn fun _ hz ↦ by
      have ht := mem_closedUnitStrip_iff.mp hz
      exact ⟨mem_univ _, mul_nonneg hp₀.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hp₀.le).trans (by linarith)⟩
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, pStar * t ∈ Ioo (0 : ℝ) pStar := fun _ ht ↦
    ⟨mul_pos hp₀ ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hp₀⟩
  have hscale := strip_nonneg_of_elliptic_le_zero
    (a₁₁ := fun q' t ↦ a₁₁ q' (pStar * t)) (a₁₂ := fun q' t ↦ a₁₂ q' (pStar * t) / pStar)
    (a₂₂ := fun q' t ↦ a₂₂ q' (pStar * t) / pStar ^ 2) (b₁ := fun q' t ↦ b₁ q' (pStar * t))
    (b₂ := fun q' t ↦ b₂ q' (pStar * t) / pStar) (u := fun q' t ↦ u q' (pStar * t)) (lam := lam)
    (Λ := Λ / pStar) (β := β / pStar) (M := M) (q := q) hlam hv_cd
    (fun q' _ ht ↦ hbdd q' _ ⟨mul_nonneg hp₀.le ht.1,
      by simpa using mul_le_mul_of_nonneg_left ht.2 hp₀.le⟩)
    (fun q' t ht ξ₁ ξ₂ ↦ by
      have hsq : ξ₂ ^ 2 ≤ (ξ₂ / pStar) ^ 2 := by
        have : pStar ^ 2 ≤ 1 := by nlinarith
        rw [div_pow]; exact (le_div_iff₀ (sq_pos_of_pos hp₀)).mpr (by nlinarith [sq_nonneg ξ₂])
      rw [show a₁₁ q' (pStar * t) * ξ₁ ^ 2 + 2 * (a₁₂ q' (pStar * t) / pStar) * ξ₁ * ξ₂ +
          a₂₂ q' (pStar * t) / pStar ^ 2 * ξ₂ ^ 2 = a₁₁ q' (pStar * t) * ξ₁ ^ 2 +
          2 * a₁₂ q' (pStar * t) * ξ₁ * (ξ₂ / pStar) +
          a₂₂ q' (pStar * t) * (ξ₂ / pStar) ^ 2 by field_simp]
      exact (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hlam.le).trans
        (hell q' _ (hpt t ht) ξ₁ (ξ₂ / pStar)))
    (fun q' t ht ↦ let ⟨h1, h2⟩ := ha_bdd q' _ (hpt t ht); hbdd' h1 h2)
    (fun q' t ht ↦ let ⟨h1, h2⟩ := hb q' _ (hpt t ht); hbdd' h1 h2)
    (fun q' t ht ↦ by rw [stripEllipticOp_vertScale hp₀ hp₁ hu ht]; exact hL q' _ (hpt t ht))
    (fun q' ↦ by simpa using hbot q') (fun q' ↦ by simpa using htop q')
    (p := p / pStar) ⟨div_nonneg hp.1 hp₀.le, (div_le_one hp₀).mpr hp.2⟩
  simpa [mul_div_cancel₀ _ hp₀.ne'] using hscale

/-- **Sub-strip weak maximum principle** on $\mathbb{R} \times [0, p_*]$ ($0 < p_* \le 1$). -/
theorem substrip_nonpos_of_elliptic_ge_zero
    (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) pStar, u q p ≤ M)
    (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
    (hbot : ∀ q : ℝ, u q 0 ≤ 0) (htop : ∀ q : ℝ, u q pStar ≤ 0)
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) pStar) : u q p ≤ 0 :=
  neg_nonneg.mp <| substrip_nonneg_of_elliptic_le_zero (u := fun x y ↦ -u x y) (M := M) (q := q)
    hp₀ hp₁ hlam hu.neg hell ha_bdd hb (fun _ _ h ↦ neg_le_neg (hbdd _ _ h))
    (fun _ _ h ↦ stripEllipticOp_neg_le_zero ⟨h.1.le, h.2.le.trans hp₁⟩ (hL _ _ h))
    (fun _ ↦ neg_nonneg.mpr (hbot _)) (fun _ ↦ neg_nonneg.mpr (htop _)) hp

section QuantHopfUpper
variable {m : ℝ} (hm : 0 < m) (hbot : ∀ q : ℝ, u q 0 = 0)
variable (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) pStar, u q p ≤ M)
variable (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, 0 ≤ stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p)
variable (htop : ∀ q : ℝ, u q pStar ≤ -m)
include hm hbot hbdd hL htop

/-- **Quantitative vertical Hopf lemma (upper bound)** on $\mathbb{R} \times [0, p_*]$: if
$L u \ge 0$, $u$ is bounded above, $u(\cdot, 0) = 0$, and $u(\cdot, p_*) \le -m < 0$, then
$\exists c > 0$ with $u_p(q, 0) \le -c$ for all $q$. -/
theorem substrip_quant_hopf_bot : ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, stripDerivP u q 0 ≤ -c := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hb 0 (pStar / 2) ⟨half_pos hp₀, half_lt_self hp₀⟩).1
  let α : ℝ := β / lam + 1; have hα : 0 < α := by positivity
  let D : ℝ := Real.exp (α * pStar) - 1
  have hD : 0 < D := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (mul_pos hα hp₀))
  let k : ℝ := m / D; have hk : 0 < k := div_pos hm hD
  have hkD : k * D = m := div_mul_cancel₀ m hD.ne'
  let ψ : ℝ → ℝ → ℝ := fun _ p ↦ -k * (Real.exp (α * p) - 1)
  have hψ_cd : ContDiffOn ℝ 2 (Function.uncurry ψ) closedUnitStrip :=
    (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).sub
      contDiff_const)).contDiffOn
  have hLψ : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ ψ q p ≤ 0 :=
    fun q p hp ↦ by
      have hde : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (α * Real.exp (α * x)) x :=
        fun x ↦ ((Real.hasDerivAt_exp (α * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul α)).congr_deriv (by ring)
      rw [stripEllipticOp_snd (g := fun p' ↦ -k * (Real.exp (α * p') - 1))
        (g' := fun p' ↦ -k * α * Real.exp (α * p'))
        (g'' := fun p' ↦ -k * α ^ 2 * Real.exp (α * p')) ⟨hp.1.le, hp.2.le.trans hp₁⟩
        (fun p' _ ↦
          ((((hde p').sub_const 1).const_mul (-k)).congr_deriv (by ring)).hasDerivWithinAt)
        ((((hde p).const_mul (-k * α)).congr_deriv (by ring)).hasDerivWithinAt)]
      have hlam_α : lam * α = β + lam := by
        dsimp only [α]; rw [mul_add, mul_div_cancel₀ β hlam.ne', mul_one]
      have hcoef : 0 < a₂₂ q p * α ^ 2 + b₂ q p * α := by
        nlinarith [mul_le_mul_of_nonneg_right (by simpa using hell q p hp 0 1 : lam ≤ a₂₂ q p)
          (sq_nonneg α), mul_le_mul_of_nonneg_right (abs_le.mp (hb q p hp).2).1 hα.le,
          mul_pos hlam hα]
      rw [show a₂₂ q p * (-k * α ^ 2 * Real.exp (α * p)) + b₂ q p * (-k * α * Real.exp (α * p)) =
        -(k * Real.exp (α * p) * (a₂₂ q p * α ^ 2 + b₂ q p * α)) by ring]
      exact neg_nonpos.mpr (by positivity)
  have hle_bar : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) pStar, u q p - ψ q p ≤ 0 := fun q p hp ↦
    substrip_nonpos_of_elliptic_ge_zero (u := fun x y ↦ u x y - ψ x y) (M := M + m)
      hp₀ hp₁ hlam (hu.sub hψ_cd) hell ha_bdd hb
      (fun q' p' hp' ↦ by
        have hexp : Real.exp (α * p') ≤ Real.exp (α * pStar) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp'.2 hα.le)
        have h1 : k * (Real.exp (α * p') - 1) ≤ k * D :=
          mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hk.le
        dsimp only [ψ]; linarith [hbdd q' p' hp'])
      (fun q' p' hp' ↦ by
        rw [stripEllipticOp_sub hu hψ_cd ⟨hp'.1, hp'.2.trans_le hp₁⟩]
        linarith [hL q' p' hp', hLψ q' p' hp'])
      (fun q' ↦ by simp [ψ, hbot q']) (fun q' ↦ by dsimp only [ψ]; linarith [htop q']) hp
  refine ⟨k * α, mul_pos hk hα, fun q ↦ ?_⟩
  have hd0 : HasDerivWithinAt (fun p' ↦ u q p') (stripDerivP u q 0) (Icc (0 : ℝ) 1) 0 := by
    have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hu.of_le one_le_two) (q := q)
      (left_mem_Icc.mpr zero_le_one)
    rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (left_mem_Icc.mpr zero_le_one)] at hd
  refine derivWithin_le_of_linear_upper_Ioc hp₀ hd0 (hbot q) fun p hp ↦ ?_
  have hu_le : u q p ≤ ψ q p := sub_nonpos.mp (hle_bar q p ⟨hp.1.le, hp.2⟩)
  dsimp only [ψ] at hu_le; nlinarith [Real.add_one_le_exp (α * p)]

/-- Supremum corollary of `substrip_quant_hopf_bot`: $\sup_{q \in \mathbb{R}} u_p(q, 0) < 0$. -/
theorem substrip_sSup_derivP_zero_neg : sSup (range fun q ↦ stripDerivP u q 0) < 0 := by
  obtain ⟨c, hc, hle⟩ := substrip_quant_hopf_bot hp₀ hp₁ hlam hu hell ha_bdd hb hm hbot hbdd hL htop
  exact (csSup_le (range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact hle q)).trans_lt (by linarith)
end QuantHopfUpper

section QuantHopfLower
variable {m : ℝ} (hm : 0 < m) (hbot : ∀ q : ℝ, u q 0 = 0)
variable (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) pStar, -M ≤ u q p)
variable (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) pStar, stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
variable (htop : ∀ q : ℝ, m ≤ u q pStar)
include hm hbot hbdd hL htop

/-- **Quantitative vertical Hopf lemma (lower bound)** on $\mathbb{R} \times [0, p_*]$: dual of
`substrip_quant_hopf_bot` for supersolutions $L u \le 0$ with $u(\cdot, p_*) \ge m > 0$. -/
theorem substrip_quant_hopf_bot_pos : ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, c ≤ stripDerivP u q 0 := by
  obtain ⟨c, hc, hle⟩ := substrip_quant_hopf_bot (u := fun x y ↦ -u x y) (M := M)
    hp₀ hp₁ hlam hu.neg hell ha_bdd hb hm (fun q' ↦ by simp [hbot q'])
    (fun q' p' h ↦ by linarith [hbdd q' p' h])
    (fun q' p' h ↦ by
      rw [stripEllipticOp_neg _ _ _ _ _ _ _ ⟨h.1.le, h.2.le.trans hp₁⟩]
      exact neg_nonneg.mpr (hL q' p' h))
    (fun q' ↦ neg_le_neg (htop q'))
  exact ⟨c, hc, fun q ↦ by
    have hq := hle q; rw [stripDerivP_neg u q (left_mem_Icc.mpr zero_le_one)] at hq; linarith⟩

/-- Infimum corollary of `substrip_quant_hopf_bot_pos`: $0 < \inf_{q \in \mathbb{R}} u_p(q, 0)$. -/
theorem substrip_sInf_derivP_zero_pos : 0 < sInf (range fun q ↦ stripDerivP u q 0) := by
  obtain ⟨c, hc, hge⟩ :=
    substrip_quant_hopf_bot_pos hp₀ hp₁ hlam hu hell ha_bdd hb hm hbot hbdd hL htop
  exact hc.trans_le (le_csInf (range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact hge q))
end QuantHopfLower
end SubstripTheory

/-! ### Transitivity and mutual equivalence of horizontal translate limits -/

section TranslateLimitRelations
private lemma abs_sub_le_holder_of_le_exp {α : Type*} [PseudoMetricSpace α] {g : α → ℝ}
    {δ γ' γ₁ : ℝ} (hδ : 0 ≤ δ) (hγ' : 0 < γ') (hle : γ' ≤ γ₁) {x y : α}
    (hx : |g x| ≤ δ) (hy : |g y| ≤ δ) (hhold : |g x - g y| ≤ δ * dist x y ^ γ₁) :
    |g x - g y| ≤ (2 * δ) * dist x y ^ γ' := by
  by_cases hd0 : dist x y = 0
  · rw [hd0, Real.zero_rpow (hγ'.trans_le hle).ne', mul_zero] at hhold
    rw [hd0, Real.zero_rpow hγ'.ne', mul_zero]; exact hhold
  · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    by_cases hd1 : dist x y ≤ 1
    · exact hhold.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hle)
        hδ).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg γ')))
    · push Not at hd1
      exact ((abs_sub _ _).trans (by linarith : |g x| + |g y| ≤ (2 * δ) * 1)).trans
        (mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1.le hγ'.le) (by linarith))

private lemma abs_sub_tri {a b c δ : ℝ} (h1 : |a - b| ≤ δ) (h2 : |b - c| ≤ δ) :
    |a - c| ≤ 2 * δ := by
  rw [show a - c = (a - b) + (b - c) by ring]; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_sub_tri4 {a₁ a₂ b₁ b₂ c₁ c₂ B : ℝ}
    (h1 : |(a₁ - b₁) - (a₂ - b₂)| ≤ B) (h2 : |(b₁ - c₁) - (b₂ - c₂)| ≤ B) :
    |(a₁ - c₁) - (a₂ - c₂)| ≤ 2 * B := by
  rw [show (a₁ - c₁) - (a₂ - c₂) = ((a₁ - b₁) - (a₂ - b₂)) + ((b₁ - c₁) - (b₂ - c₂)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Transitivity of `IsStripTranslateLimit`**: if $v$ is a horizontal translate limit of $u$ and
$w$ is a horizontal translate limit of $v$ in $C^{2,\gamma}(\overline{S})$, then $w$ is a
horizontal translate limit of $u$. -/
theorem IsStripTranslateLimit.trans {γ : ℝ} {u v w : ℝ → ℝ → ℝ}
    (h1 : IsStripTranslateLimit γ u v) (h2 : IsStripTranslateLimit γ v w) :
    IsStripTranslateLimit γ u w := by
  obtain ⟨q₁, _, hc1⟩ := (isStripTranslateLimit_iff γ u v).mp h1
  obtain ⟨q₂, hw, hc2⟩ := (isStripTranslateLimit_iff γ v w).mp h2
  let Kbox : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) 1
  let γSeq : ℕ → ℝ := fun n ↦ γ * (1 - 1 / ((n : ℝ) + 2))
  let δSeq : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 1))
  have hγ_m : ∀ n : ℕ, γSeq n ∈ Ioo (0 : ℝ) γ := fun n ↦
    ⟨mul_pos hw.gamma_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))),
      by nlinarith [hw.gamma_pos, show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hstep : ∀ n : ℕ, ∃ r : ℝ, let f := horizShift r u; let d := 2 * δSeq n
      let e (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (z : ℝ × ℝ) := D f z.1 z.2 - D w z.1 z.2
      (∀ z ∈ Kbox n, |e id z| ≤ d ∧ |e stripDerivQ z| ≤ d ∧ |e stripDerivP z| ≤ d ∧
        |e stripDerivQQ z| ≤ d ∧ |e stripDerivQP z| ≤ d ∧ |e stripDerivPP z| ≤ d) ∧
      (∀ z₁ ∈ Kbox n, ∀ z₂ ∈ Kbox n,
        |e stripDerivQQ z₁ - e stripDerivQQ z₂| ≤ d * dist z₁ z₂ ^ γSeq n ∧
        |e stripDerivQP z₁ - e stripDerivQP z₂| ≤ d * dist z₁ z₂ ^ γSeq n ∧
        |e stripDerivPP z₁ - e stripDerivPP z₂| ≤ d * dist z₁ z₂ ^ γSeq n) := fun n ↦ by
    have hKc : IsCompact (Kbox n) := isCompact_Icc.prod isCompact_Icc
    have hδp : 0 < δSeq n := by positivity
    obtain ⟨N₂, hN₂⟩ := hc2 _ hKc (fun _ hz ↦ ⟨mem_univ _, hz.2⟩) _ (hγ_m n) (δSeq n) hδp
    set s := q₂ N₂; obtain ⟨h2c, h2h⟩ := hN₂ N₂ le_rfl
    let sh : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 + s, z.2)
    obtain ⟨N₁, hN₁⟩ := hc1 (sh '' Kbox n)
      (hKc.image ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (by rintro _ ⟨_, hz, rfl⟩; exact ⟨mem_univ _, hz.2⟩) _ (hγ_m n) (δSeq n) hδp
    set t := q₁ N₁; obtain ⟨h1c, h1h⟩ := hN₁ N₁ le_rfl
    refine ⟨s + t, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · obtain ⟨a0, aQ, aP, aQQ, aQP, aPP⟩ := h1c (sh z) ⟨z, hz, rfl⟩
      obtain ⟨b0, bQ, bP, bQQ, bQP, bPP⟩ := h2c z hz
      simp only [sh, id_eq, horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
        stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift] at *
      rw [show z.1 + (s + t) = z.1 + s + t by ring]
      exact ⟨abs_sub_tri a0 b0, abs_sub_tri aQ bQ, abs_sub_tri aP bP,
        abs_sub_tri aQQ bQQ, abs_sub_tri aQP bQP, abs_sub_tri aPP bPP⟩
    · obtain ⟨aQQ, aQP, aPP⟩ := h1h (sh z₁) ⟨z₁, hz₁, rfl⟩ (sh z₂) ⟨z₂, hz₂, rfl⟩
      obtain ⟨bQQ, bQP, bPP⟩ := h2h z₁ hz₁ z₂ hz₂
      rw [show dist (sh z₁) (sh z₂) = dist z₁ z₂ by simp [sh, Prod.dist_eq, Real.dist_eq]]
        at aQQ aQP aPP
      simp only [sh, horizShift_apply, stripDerivQQ_horizShift, stripDerivQP_horizShift,
        stripDerivPP_horizShift] at *
      rw [show z₁.1 + (s + t) = z₁.1 + s + t by ring, show z₂.1 + (s + t) = z₂.1 + s + t by ring]
      exact ⟨by simpa [mul_assoc] using abs_sub_tri4 aQQ bQQ,
        by simpa [mul_assoc] using abs_sub_tri4 aQP bQP,
        by simpa [mul_assoc] using abs_sub_tri4 aPP bPP⟩
  choose rSeq hr using hstep
  refine (isStripTranslateLimit_iff γ u w).mpr ⟨rSeq, hw, fun K hKc hKs γ' hγ' ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hKc.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge C; obtain ⟨N₁, hN₁⟩ := exists_nat_ge (γ / (γ - γ'))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / ε)
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hK_in : K ⊆ Kbox n := fun z hz ↦ by
    have hmz : |z.1| ≤ C := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hC ⟨z, hz, rfl⟩)
    have hcc := abs_le.mp <| hmz.trans (hN₀.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
    exact ⟨⟨by linarith, by linarith⟩, mem_closedUnitStrip_iff.mp (hKs hz)⟩
  have hγ_le : γ' ≤ γSeq n := by
    have hn1 : (N₁ : ℝ) ≤ n :=
      Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    have hmul : γ ≤ ((n : ℝ) + 2) * (γ - γ') :=
      (div_le_iff₀ (sub_pos.mpr hγ'.2)).mp (hN₁.trans (by linarith))
    have hdiv : γ / ((n : ℝ) + 2) ≤ γ - γ' := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [γSeq]; linarith [show γ * (1 - 1 / ((n : ℝ) + 2)) = γ - γ / ((n : ℝ) + 2) by ring]
  have h4δ : 4 * δSeq n ≤ ε := by
    have hn2 : (N₂ : ℝ) ≤ n :=
      Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have h1 : 1 ≤ ((n : ℝ) + 1) * ε := (div_le_iff₀ hε).mp (hN₂.trans (by linarith))
    dsimp only [δSeq]; rw [show 4 * (1 / (4 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by field_simp]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2δ : 2 * δSeq n ≤ ε := by linarith [show 0 < δSeq n by positivity]
  obtain ⟨hrc, hrh⟩ := hr n
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · obtain ⟨c0, cQ, cP, cQQ, cQP, cPP⟩ := hrc z (hK_in hz)
    exact ⟨c0.trans h2δ, cQ.trans h2δ, cP.trans h2δ, cQQ.trans h2δ, cQP.trans h2δ, cPP.trans h2δ⟩
  · obtain ⟨_, _, _, cQQ₁, cQP₁, cPP₁⟩ := hrc z₁ (hK_in hz₁)
    obtain ⟨_, _, _, cQQ₂, cQP₂, cPP₂⟩ := hrc z₂ (hK_in hz₂)
    obtain ⟨hQQ, hQP, hPP⟩ := hrh z₁ (hK_in hz₁) z₂ (hK_in hz₂)
    have hlift (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) :
        let g : ℝ × ℝ → ℝ := fun z ↦ D (horizShift (rSeq n) u) z.1 z.2 - D w z.1 z.2
        |g z₁| ≤ 2 * δSeq n → |g z₂| ≤ 2 * δSeq n →
        |g z₁ - g z₂| ≤ (2 * δSeq n) * dist z₁ z₂ ^ γSeq n →
        |g z₁ - g z₂| ≤ ε * dist z₁ z₂ ^ γ' := fun h₁ h₂ hh ↦
      let g : ℝ × ℝ → ℝ := fun z ↦ D (horizShift (rSeq n) u) z.1 z.2 - D w z.1 z.2
      (abs_sub_le_holder_of_le_exp (g := g) (by positivity) hγ'.1 hγ_le h₁ h₂ hh).trans <|
        mul_le_mul_of_nonneg_right (by linarith : 2 * (2 * δSeq n) ≤ ε)
          (Real.rpow_nonneg dist_nonneg γ')
    exact ⟨hlift stripDerivQQ cQQ₁ cQQ₂ hQQ, hlift stripDerivQP cQP₁ cQP₂ hQP,
      hlift stripDerivPP cPP₁ cPP₂ hPP⟩

/-- Mutual (two-way) horizontal translate-limit equivalence on $C^{2,\gamma}(\overline{S})$. -/
def IsMutualStripTranslateLimit (γ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsStripTranslateLimit γ u v ∧ IsStripTranslateLimit γ v u

/-- Definitional equality for `IsMutualStripTranslateLimit`. -/
lemma isMutualStripTranslateLimit_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsMutualStripTranslateLimit γ u v =
      (IsStripTranslateLimit γ u v ∧ IsStripTranslateLimit γ v u) := rfl

/-- Characterization of `IsMutualStripTranslateLimit` as a conjunction of one-way limits. -/
@[simp, grind =] lemma isMutualStripTranslateLimit_iff (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsMutualStripTranslateLimit γ u v ↔
      IsStripTranslateLimit γ u v ∧ IsStripTranslateLimit γ v u := Iff.rfl

/-- Reflexivity of `IsMutualStripTranslateLimit` on $C^{2,\gamma}(\overline{S})$. -/
theorem IsMutualStripTranslateLimit.refl {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    IsMutualStripTranslateLimit γ u u :=
  ⟨isStripTranslateLimit_self hu, isStripTranslateLimit_self hu⟩

/-- Symmetry of `IsMutualStripTranslateLimit`. -/
theorem IsMutualStripTranslateLimit.symm {γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsMutualStripTranslateLimit γ u v) : IsMutualStripTranslateLimit γ v u := ⟨h.2, h.1⟩

/-- Commutativity equivalence for `IsMutualStripTranslateLimit`. -/
theorem isMutualStripTranslateLimit_comm (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsMutualStripTranslateLimit γ u v ↔ IsMutualStripTranslateLimit γ v u := and_comm

/-- Transitivity of `IsMutualStripTranslateLimit`. -/
theorem IsMutualStripTranslateLimit.trans {γ : ℝ} {u v w : ℝ → ℝ → ℝ}
    (h1 : IsMutualStripTranslateLimit γ u v) (h2 : IsMutualStripTranslateLimit γ v w) :
    IsMutualStripTranslateLimit γ u w := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Positive witness: every $C^{2,\gamma}(\overline{S})$ function is mutually self-equivalent. -/
theorem isMutualStripTranslateLimit_self {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    IsMutualStripTranslateLimit γ u u := IsMutualStripTranslateLimit.refl hu

/-- Concrete positive witness: $(q, p) \mapsto p$ for every $\gamma \in (0, 1)$. -/
theorem isMutualStripTranslateLimit_snd {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    IsMutualStripTranslateLimit γ (fun _ p ↦ p) (fun _ p ↦ p) :=
  IsMutualStripTranslateLimit.refl (memStripC2Holder_snd hγ₀ hγ₁)

/-- Negative witness: no function $u$ is mutually translate-limit equivalent to $u + 1$. -/
theorem not_isMutualStripTranslateLimit_add_one (γ : ℝ) (u : ℝ → ℝ → ℝ) :
    ¬ IsMutualStripTranslateLimit γ u (fun q p ↦ u q p + 1) :=
  fun h ↦ not_isStripTranslateLimit_add_one γ u h.1

end TranslateLimitRelations

end WaterWave
