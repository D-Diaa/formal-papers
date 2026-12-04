module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Moreau Upper Addition on Extended Real Numbers

Moreau's upper addition (`PaperLib.EReal.upperAdd`, Rockafellar's inf-addition) on `EReal` is
defined by `PaperLib.EReal.upperAdd x y := -((-x) + (-y))`. Whereas Mathlib's ordinary `EReal`
addition (`+`, lower addition) makes `⊥` absorbing (`⊥ + ⊤ = ⊥`), upper addition makes `⊤`
absorbing (`⊤ + ⊥ = ⊤`) and agrees with `+` whenever neither operand is `⊥` (and in particular
whenever both are finite reals or at least one is a real number).

Because `⊤` is the top element of the complete lattice `EReal` and absorbs `⊥`,
`(EReal, upperAdd, 0)` forms a commutative monoid distributing unconditionally over arbitrary
(including empty) infima `⨅`, turning `EReal` into a complete min-plus quantale for
inf-multiplication of convex bifunctions.

## Main definitions

- `PaperLib.EReal.upperAdd`: Moreau's upper addition `-((-x) + (-y))`.

## Main results

- `PaperLib.EReal.top_upperAdd`, `PaperLib.EReal.upperAdd_top`,
  `PaperLib.EReal.bot_upperAdd_of_ne_top`, `PaperLib.EReal.upperAdd_bot_of_ne_top`,
  `PaperLib.EReal.zero_upperAdd`, `PaperLib.EReal.upperAdd_zero`, `PaperLib.EReal.coe_upperAdd`,
  `PaperLib.EReal.upperAdd_coe`, `PaperLib.EReal.coe_upperAdd_coe`,
  `PaperLib.EReal.upperAdd_eq_add_of_ne_bot`, `PaperLib.EReal.upperAdd_eq_top_iff`,
  `PaperLib.EReal.upperAdd_eq_bot_iff`: evaluation and characterization rules.
- `PaperLib.EReal.upperAdd_comm`, `PaperLib.EReal.upperAdd_assoc`,
  `PaperLib.EReal.upperAdd_left_comm`, `PaperLib.EReal.upperAdd_right_comm`,
  `PaperLib.EReal.upperAdd_mono`, `PaperLib.EReal.coe_mul_upperAdd_of_pos`,
  `PaperLib.EReal.add_le_upperAdd`: algebraic, order, and positive scaling laws.
- `PaperLib.EReal.upperAdd_iInf`, `PaperLib.EReal.iInf_upperAdd`,
  `PaperLib.EReal.upperAdd_iInf_upperAdd`: unconditional distributivity over arbitrary infima
  (min-plus quantale laws).
- `PaperLib.EReal.convex_epigraph_upperAdd`, `PaperLib.EReal.convex_epigraph_iInf_snd`:
  preservation of joint epigraphical convexity under upper addition and partial infimization.
- `PaperLib.EReal.exists_add_iInf_ne`: counterexample showing ordinary lower addition fails to
  distribute over countable infima.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  `doi:10.1515/9781400873173`
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998.
  `doi:10.1007/978-3-642-02431-3`
- C. Lemaréchal and C. A. Sagastizábal, "Practical Aspects of the Moreau--Yosida Regularization:
  Theoretical Preliminaries", *SIAM Journal on Optimization* (1997).
  `doi:10.1137/s1052623494267127`
- R. T. Rockafellar, "Directionally Lipschitzian Functions and Subdifferential Calculus",
  *Proceedings of the London Mathematical Society* (1979). `doi:10.1112/plms/s3-39.2.331`
-/

public section

namespace PaperLib.EReal

open _root_.EReal

private lemma exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) : ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩

/-- Moreau's upper addition on extended real numbers (inf-addition where `⊤` absorbs `⊥`):
`upperAdd x y := -((-x) + (-y))`. -/
noncomputable def upperAdd (x y : EReal) : EReal := -((-x) + (-y))

/-- Definitional unfolding of `EReal.upperAdd`. -/
theorem upperAdd_def (x y : EReal) : upperAdd x y = -((-x) + (-y)) := (rfl)

/-- `⊤` is a left absorbing element for upper addition (`⊤ ⨥ x = ⊤`). -/
@[simp, grind =] theorem top_upperAdd (x : EReal) : upperAdd ⊤ x = ⊤ := by
  simp [upperAdd]

/-- `⊤` is a right absorbing element for upper addition (`x ⨥ ⊤ = ⊤`). -/
@[simp, grind =] theorem upperAdd_top (x : EReal) : upperAdd x ⊤ = ⊤ := by
  simp [upperAdd]

/-- `⊥` acts as left absorber for upper addition whenever the right operand is not `⊤`. -/
@[simp, grind =] theorem bot_upperAdd_of_ne_top {x : EReal} (hx : x ≠ ⊤) :
    upperAdd ⊥ x = ⊥ := by
  have hneg : -x ≠ ⊥ := by
    intro h
    exact hx (by simpa using congrArg Neg.neg h)
  simp [upperAdd, hneg]

/-- `⊥` acts as right absorber for upper addition whenever the left operand is not `⊤`. -/
@[simp, grind =] theorem upperAdd_bot_of_ne_top {x : EReal} (hx : x ≠ ⊤) :
    upperAdd x ⊥ = ⊥ := by
  have hneg : -x ≠ ⊥ := by
    intro h
    exact hx (by simpa using congrArg Neg.neg h)
  simp [upperAdd, hneg]

/-- `0` is a left identity for upper addition. -/
@[simp, grind =] theorem zero_upperAdd (x : EReal) : upperAdd 0 x = x := by
  simp [upperAdd]

/-- `0` is a right identity for upper addition. -/
@[simp, grind =] theorem upperAdd_zero (x : EReal) : upperAdd x 0 = x := by
  simp [upperAdd]

/-- Upper addition with a real left operand agrees with ordinary extended-real addition. -/
@[simp, grind =] theorem coe_upperAdd (r : ℝ) (y : EReal) :
    upperAdd (r : EReal) y = (r : EReal) + y := by
  induction y with
  | bot => simp
  | coe s => simp [upperAdd, ← EReal.coe_neg, ← EReal.coe_add, add_comm]
  | top => simp

/-- Upper addition with a real right operand agrees with ordinary extended-real addition. -/
@[simp, grind =] theorem upperAdd_coe (x : EReal) (r : ℝ) :
    upperAdd x (r : EReal) = x + (r : EReal) := by
  induction x with
  | bot => simp
  | coe s => simp [upperAdd, ← EReal.coe_neg, ← EReal.coe_add, add_comm]
  | top => simp

/-- Upper addition of two real numbers is the coercion of their real sum. -/
theorem coe_upperAdd_coe (r s : ℝ) :
    upperAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := by
  simp [EReal.coe_add]

/-- Upper addition agrees with ordinary extended-real addition whenever neither operand is `⊥`. -/
theorem upperAdd_eq_add_of_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    upperAdd x y = x + y := by
  rcases eq_or_ne x ⊤ with rfl | hx_top
  · simp [hy]
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [hx]
  obtain ⟨r, rfl⟩ := exists_coe_eq hx hx_top
  obtain ⟨s, rfl⟩ := exists_coe_eq hy hy_top
  simp

/-- Characterization of when `upperAdd x y = ⊤`: at least one operand is `⊤`. -/
@[simp, grind =] theorem upperAdd_eq_top_iff {x y : EReal} :
    upperAdd x y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  induction x <;> induction y <;> simp [← EReal.coe_add]

/-- Characterization of when `upperAdd x y = ⊥`: one operand is `⊥` and the other is not `⊤`. -/
@[simp, grind =] theorem upperAdd_eq_bot_iff {x y : EReal} :
    upperAdd x y = ⊥ ↔ (x = ⊥ ∧ y ≠ ⊤) ∨ (y = ⊥ ∧ x ≠ ⊤) := by
  induction x <;> induction y <;> simp [← EReal.coe_add]

/-- Upper addition on `EReal` is commutative. -/
theorem upperAdd_comm (x y : EReal) : upperAdd x y = upperAdd y x := by
  simp [upperAdd, add_comm]

/-- Upper addition on `EReal` is associative. -/
theorem upperAdd_assoc (x y z : EReal) :
    upperAdd (upperAdd x y) z = upperAdd x (upperAdd y z) := by
  simp [upperAdd, add_assoc]

/-- Left commutativity of upper addition. -/
theorem upperAdd_left_comm (x y z : EReal) :
    upperAdd x (upperAdd y z) = upperAdd y (upperAdd x z) := by
  rw [← upperAdd_assoc, upperAdd_comm x y, upperAdd_assoc]

/-- Right commutativity of upper addition. -/
theorem upperAdd_right_comm (x y z : EReal) :
    upperAdd (upperAdd x y) z = upperAdd (upperAdd x z) y := by
  rw [upperAdd_assoc, upperAdd_comm y z, ← upperAdd_assoc]

/-- Upper addition is monotone in both arguments. -/
@[gcongr] theorem upperAdd_mono {a b c d : EReal} (hab : a ≤ b) (hcd : c ≤ d) :
    upperAdd a c ≤ upperAdd b d := by
  simp only [upperAdd]
  exact EReal.neg_le_neg_iff.mpr (add_le_add (EReal.neg_le_neg_iff.mpr hab)
    (EReal.neg_le_neg_iff.mpr hcd))

/-- Ordinary lower addition is always bounded above by upper addition. -/
theorem add_le_upperAdd (x y : EReal) : x + y ≤ upperAdd x y := by
  induction x <;> induction y <;> simp [← EReal.coe_add]

/-- Positive real scaling distributes over upper addition. -/
theorem coe_mul_upperAdd_of_pos {c : ℝ} (hc : 0 < c) (x y : EReal) :
    (c : EReal) * upperAdd x y = upperAdd ((c : EReal) * x) ((c : EReal) * y) := by
  induction x with
  | bot =>
    induction y with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | coe s =>
      simp only [bot_upperAdd_of_ne_top (EReal.coe_ne_top s), EReal.coe_mul_bot_of_pos hc,
        ← EReal.coe_mul]
      exact (bot_upperAdd_of_ne_top (EReal.coe_ne_top (c * s))).symm
    | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r =>
    induction y with
    | bot =>
      simp only [upperAdd_bot_of_ne_top (EReal.coe_ne_top r), EReal.coe_mul_bot_of_pos hc,
        ← EReal.coe_mul]
      exact (upperAdd_bot_of_ne_top (EReal.coe_ne_top (c * r))).symm
    | coe s => simp [← EReal.coe_mul, ← EReal.coe_add, mul_add]
    | top => simp [EReal.coe_mul_top_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]

/-- **Left quantale distributivity**: upper addition by any extended real distributes over
arbitrary (possibly empty) infima in `EReal`. -/
theorem upperAdd_iInf {ι : Sort*} (a : EReal) (f : ι → EReal) :
    upperAdd a (⨅ i, f i) = ⨅ i, upperAdd a (f i) := by
  induction a with
  | bot =>
    by_cases h : ∀ i, f i = ⊤
    · simp [h]
    · push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      have hinf : (⨅ i, f i) ≠ ⊤ := fun htop ↦
        hi₀ (top_unique (htop ▸ iInf_le f i₀))
      rw [bot_upperAdd_of_ne_top hinf]
      symm
      rw [eq_bot_iff]
      exact (iInf_le (fun i ↦ upperAdd ⊥ (f i)) i₀).trans_eq (bot_upperAdd_of_ne_top hi₀)
  | coe r =>
    have hshift : ∀ y : EReal, upperAdd (r : EReal) y = y - ((-r : ℝ) : EReal) := fun y ↦ by
      rw [coe_upperAdd, add_comm, sub_eq_add_neg, EReal.coe_neg, neg_neg]
    simp_rw [hshift]
    exact (EReal.iInf_sub_coe f (-r)).symm
  | top => simp

/-- **Right quantale distributivity**: upper addition by any extended real on the right
distributes over arbitrary (possibly empty) infima in `EReal`. -/
theorem iInf_upperAdd {ι : Sort*} (f : ι → EReal) (b : EReal) :
    upperAdd (⨅ i, f i) b = ⨅ i, upperAdd (f i) b := by
  simpa only [upperAdd_comm] using upperAdd_iInf b f

/-- **Bivariate quantale distributivity**: upper addition of two arbitrary infima distributes into
the double infimum of pairwise upper sums. -/
theorem upperAdd_iInf_upperAdd {ι : Sort*} {κ : Sort*} (f : ι → EReal) (g : κ → EReal) :
    upperAdd (⨅ i, f i) (⨅ j, g j) = ⨅ i, ⨅ j, upperAdd (f i) (g j) := by
  rw [iInf_upperAdd]
  exact iInf_congr fun i ↦ upperAdd_iInf (f i) g

private lemma eq_bot_of_convex_epigraph_left {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → EReal} (hh : Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)})
    {x₁ x₂ : E} (hx₁ : h x₁ = ⊥) (hx₂ : h x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    h (a • x₁ + b • x₂) = ⊥ := by
  have hx₁_top : h x₁ ≠ ⊤ := by simp [hx₁]
  have hcomb_top : h (a • x₁ + b • x₂) ≠ ⊤ :=
    TauCeti.convex_setOf_ne_top hh hx₁_top hx₂ ha.le hb hab
  by_contra hne_bot
  set t : ℝ := (h (a • x₁ + b • x₂)).toReal
  set s₂ : ℝ := (h x₂).toReal
  set M : ℝ := (t - 1 - b * s₂) / a
  have hp₁ : (x₁, M) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by simp [hx₁]
  have hp₂ : (x₂, s₂) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
    simpa using EReal.le_coe_toReal hx₂
  have hmem := hh hp₁ hp₂ ha.le hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
  have hcalc : a * M + b * s₂ = t - 1 := by
    dsimp [M]
    field_simp [ha.ne']
    ring
  rw [hcalc, ← EReal.coe_toReal hcomb_top hne_bot, EReal.coe_le_coe_iff] at hmem
  linarith

/-- **Epigraphical convexity under upper addition**: if `f, g : E → EReal` have convex real
epigraphs, then `x ↦ upperAdd (f x) (g x)` also has a convex real epigraph. -/
theorem convex_epigraph_upperAdd {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | upperAdd (f p.1) (g p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hx₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simpa using hx₁
  have hx₁_ne_top : upperAdd (f x₁) (g x₁) ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top r₁ (top_unique (htop.symm.trans_le hx₁))
  have hx₂_ne_top : upperAdd (f x₂) (g x₂) ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top r₂ (top_unique (htop.symm.trans_le hx₂))
  have hfx₁_top : f x₁ ≠ ⊤ := fun h ↦ hx₁_ne_top (by simp [h])
  have hgx₁_top : g x₁ ≠ ⊤ := fun h ↦ hx₁_ne_top (by simp [h])
  have hfx₂_top : f x₂ ≠ ⊤ := fun h ↦ hx₂_ne_top (by simp [h])
  have hgx₂_top : g x₂ ≠ ⊤ := fun h ↦ hx₂_ne_top (by simp [h])
  have hfc_top : f (a • x₁ + b • x₂) ≠ ⊤ :=
    TauCeti.convex_setOf_ne_top hf hfx₁_top hfx₂_top ha hb hab
  have hgc_top : g (a • x₁ + b • x₂) ≠ ⊤ :=
    TauCeti.convex_setOf_ne_top hg hgx₁_top hgx₂_top ha hb hab
  by_cases hfx₁_bot : f x₁ = ⊥
  · have hfc_bot := eq_bot_of_convex_epigraph_left hf hfx₁_bot hfx₂_top ha_pos hb hab
    rw [hfc_bot, bot_upperAdd_of_ne_top hgc_top]
    exact bot_le
  by_cases hfx₂_bot : f x₂ = ⊥
  · have hfc_bot : f (a • x₁ + b • x₂) = ⊥ := by
      rw [add_comm]
      exact eq_bot_of_convex_epigraph_left hf hfx₂_bot hfx₁_top hb_pos ha (by linarith)
    rw [hfc_bot, bot_upperAdd_of_ne_top hgc_top]
    exact bot_le
  by_cases hgx₁_bot : g x₁ = ⊥
  · have hgc_bot := eq_bot_of_convex_epigraph_left hg hgx₁_bot hgx₂_top ha_pos hb hab
    rw [hgc_bot, upperAdd_bot_of_ne_top hfc_top]
    exact bot_le
  by_cases hgx₂_bot : g x₂ = ⊥
  · have hgc_bot : g (a • x₁ + b • x₂) = ⊥ := by
      rw [add_comm]
      exact eq_bot_of_convex_epigraph_left hg hgx₂_bot hgx₁_top hb_pos ha (by linarith)
    rw [hgc_bot, upperAdd_bot_of_ne_top hfc_top]
    exact bot_le
  have hle₁ : (f x₁).toReal + (g x₁).toReal ≤ r₁ := by
    have h₁ := hx₁
    rw [← EReal.coe_toReal hfx₁_top hfx₁_bot, ← EReal.coe_toReal hgx₁_top hgx₁_bot,
      coe_upperAdd_coe, EReal.coe_le_coe_iff] at h₁
    exact h₁
  have hle₂ : (f x₂).toReal + (g x₂).toReal ≤ r₂ := by
    have h₂ := hx₂
    rw [← EReal.coe_toReal hfx₂_top hfx₂_bot, ← EReal.coe_toReal hgx₂_top hgx₂_bot,
      coe_upperAdd_coe, EReal.coe_le_coe_iff] at h₂
    exact h₂
  have hf_comb := TauCeti.le_coe_of_convex_epigraph hf hfx₁_top hfx₂_top ha hb hab
  have hg_comb := TauCeti.le_coe_of_convex_epigraph hg hgx₁_top hgx₂_top ha hb hab
  calc
    upperAdd (f (a • x₁ + b • x₂)) (g (a • x₁ + b • x₂))
      ≤ upperAdd ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal)
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) :=
        upperAdd_mono hf_comb hg_comb
    _ = ((a * (f x₁).toReal + b * (f x₂).toReal +
          (a * (g x₁).toReal + b * (g x₂).toReal) : ℝ) : EReal) := coe_upperAdd_coe _ _
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        nlinarith

/-- **Epigraphical convexity under partial infimization**: if `H : E × F → EReal` has a convex
real epigraph, then `x ↦ ⨅ y : F, H (x, y)` also has a convex real epigraph. -/
theorem convex_epigraph_iInf_snd {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {H : E × F → EReal}
    (hH : Convex ℝ {p : (E × F) × ℝ | H p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (⨅ y : F, H (p.1, y)) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hstep : ∀ {ε : ℝ}, 0 < ε →
      (⨅ y : F, H (a • x₁ + b • x₂, y)) ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨y₁, hy₁⟩ := iInf_lt_iff.mp
      (hx₁.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε)))
    obtain ⟨y₂, hy₂⟩ := iInf_lt_iff.mp
      (hx₂.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₂ hε)))
    have hp₁ : ((x₁, y₁), r₁ + ε) ∈ {p : (E × F) × ℝ | H p.1 ≤ (p.2 : EReal)} := hy₁.le
    have hp₂ : ((x₂, y₂), r₂ + ε) ∈ {p : (E × F) × ℝ | H p.1 ≤ (p.2 : EReal)} := hy₂.le
    have hcomb := hH hp₁ hp₂ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hsum : a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + ε := by
      linear_combination ε * hab
    rw [hsum] at hcomb
    exact (iInf_le (fun y ↦ H (a • x₁ + b • x₂, y)) (a • y₁ + b • y₂)).trans hcomb
  have hne_top : (⨅ y : F, H (a • x₁ + b • x₂, y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hstep zero_lt_one)
  rcases eq_or_ne (⨅ y : F, H (a • x₁ + b • x₂, y)) ⊥ with hbot | hne_bot
  · rw [hbot]
    exact bot_le
  obtain ⟨t, ht⟩ := exists_coe_eq hne_bot hne_top
  rw [← ht, EReal.coe_le_coe_iff]
  by_contra! hgt
  have hmid := hstep (show 0 < (t - (a * r₁ + b * r₂)) / 2 by linarith)
  rw [← ht, EReal.coe_le_coe_iff] at hmid
  linarith

/-- Counterexample showing ordinary extended-real addition (`⊥ + ⊤ = ⊥`) fails to distribute
over countable infima (`⊤ + ⨅ n, (-n) = ⊥ ≠ ⊤ = ⨅ n, (⊤ + (-n))`). -/
theorem exists_add_iInf_ne :
    ∃ (a : EReal) (f : ℕ → EReal), a + (⨅ n, f n) ≠ ⨅ n, (a + f n) := by
  refine ⟨⊤, fun n ↦ (-(n : ℝ) : EReal), ?_⟩
  have hinf : (⨅ n : ℕ, (-(n : ℝ) : EReal)) = ⊥ := by
    by_contra hne_bot
    have hle0 : (⨅ n : ℕ, (-(n : ℝ) : EReal)) ≤ 0 := by
      simpa using iInf_le (fun k : ℕ ↦ (-(k : ℝ) : EReal)) 0
    obtain ⟨r, hr⟩ := exists_coe_eq hne_bot (ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle0)
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hle := iInf_le (fun k : ℕ ↦ (-(k : ℝ) : EReal)) n
    rw [← hr, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle
    linarith
  have htop : (⨅ n : ℕ, ((⊤ : EReal) + (-(n : ℝ) : EReal))) = ⊤ := by
    simp [EReal.top_add_of_ne_bot]
  rw [hinf, EReal.add_bot, htop]
  exact bot_ne_top

end PaperLib.EReal
