module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality
public import PaperLib.Geometry.RealAlgebraic.NashOneDim
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Geometry.RealAlgebraic.NashGerm
import PaperLib.Geometry.SemialgebraicFunction.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Łojasiewicz Comparison Inequality and Semialgebraic Factorization

Establishes the Bochnak–Coste–Roy semialgebraic Łojasiewicz comparison inequality (`|f| ^ N ≤ C *
|g|` and `f ^ N = h * g` for continuous semialgebraic functions on compact semialgebraic sets and
on open balls), together with the semialgebraic-to-definable fiber-supremum helpers.

## Main declarations

- `EuclideanSpace.HasLocalLojasiewiczComparisonAt`,
  `EuclideanSpace.hasLocalLojasiewiczComparisonAt_def`,
  `EuclideanSpace.hasLocalLojasiewiczComparisonAt_iff`,
  `EuclideanSpace.HasLocalLojasiewiczComparisonAt.mono_exp`,
  `EuclideanSpace.not_hasLocalLojasiewiczComparisonAt_zero`: predicate for the local Łojasiewicz
  comparison inequality `|f x| ^ β ≤ C * |g x|` on a ball around `x₀`.
- `EuclideanSpace.lojasiewiczComparisonExponents`,
  `EuclideanSpace.lojasiewiczComparisonExponents_def`,
  `EuclideanSpace.mem_lojasiewiczComparisonExponents_iff`,
  `EuclideanSpace.lojasiewiczGradientExponents`,
  `EuclideanSpace.lojasiewiczGradientExponents_def`,
  `EuclideanSpace.mem_lojasiewiczGradientExponents_iff`: exponent sets for local Łojasiewicz
  comparison and gradient inequalities.
- `Real.OMinimalStructure.isDefinable_semialgebraic_iff`,
  `Real.OMinimalStructure.isDefinableFun_of_isSemialgebraicOn_toLp`,
  `Real.OMinimalStructure.isUnarySemialgebraicOn_of_isDefinableFun`,
  `Real.OMinimalStructure.IsDefinableFun.sSup_append`: semialgebraic-to-definable bridges and
  fiberwise supremum definability.
- `EuclideanSpace.exists_pow_le_mul_abs_of_isCompact_semialgebraic`,
  `EuclideanSpace.exists_pow_eq_continuous_semialgebraic_mul_of_isCompact`,
  `EuclideanSpace.exists_pow_eq_continuous_semialgebraic_mul_of_ball`: compact and open-ball
  semialgebraic Łojasiewicz inequalities and continuous semialgebraic factorizations.
-/

public section

open Filter Set Topology Real
open scoped Gradient RealInnerProductSpace

namespace EuclideanSpace

/-! ### Local Łojasiewicz Comparison and Gradient Exponent Sets -/

section ComparisonPredicates

/-- A pair of real-valued functions `(f, g)` on `EuclideanSpace ℝ (Fin n)` satisfies the
*local Łojasiewicz comparison inequality* at `x₀` with exponent `β ≥ 0` if there exist `r > 0` and
`C > 0` such that `|f x| ^ β ≤ C * |g x|` for all `x ∈ Metric.ball x₀ r`. -/
@[expose] def HasLocalLojasiewiczComparisonAt {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ x ∈ Metric.ball x₀ r, |f x| ^ β ≤ C * |g x|

/-- Definitional unfolding of `EuclideanSpace.HasLocalLojasiewiczComparisonAt`. -/
theorem hasLocalLojasiewiczComparisonAt_def {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    HasLocalLojasiewiczComparisonAt f g x₀ β =
      (0 ≤ β ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ r, |f x| ^ β ≤ C * |g x|) :=
  rfl

/-- Characterization of `EuclideanSpace.HasLocalLojasiewiczComparisonAt`. -/
@[simp, grind =]
theorem hasLocalLojasiewiczComparisonAt_iff {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} :
    HasLocalLojasiewiczComparisonAt f g x₀ β ↔
      0 ≤ β ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ r, |f x| ^ β ≤ C * |g x| :=
  Iff.rfl

/-- Upward closure in the exponent for `HasLocalLojasiewiczComparisonAt` when `f` is continuous at
`x₀` and `f x₀ = 0`. -/
theorem HasLocalLojasiewiczComparisonAt.mono_exp {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ℝ}
    (h : HasLocalLojasiewiczComparisonAt f g x₀ β₁) (hf : ContinuousAt f x₀) (hf0 : f x₀ = 0)
    (hle : β₁ ≤ β₂) :
    HasLocalLojasiewiczComparisonAt f g x₀ β₂ := by
  obtain ⟨hβ₁, r₁, hr₁, C, hC, hbd⟩ := h
  obtain ⟨r₂, hr₂, hsmall⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  refine ⟨hβ₁.trans hle, min r₁ r₂, lt_min hr₁ hr₂, C, hC, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hx₂ : x ∈ Metric.ball x₀ r₂ := Metric.ball_subset_ball (min_le_right _ _) hx
  have habs_le1 : |f x| ≤ 1 := by
    simpa only [Real.dist_eq, hf0, sub_zero] using (hsmall hx₂).le
  by_cases h0 : |f x| = 0
  · by_cases hβ₂0 : β₂ = 0
    · have hβ₁0 : β₁ = 0 := le_antisymm (hle.trans hβ₂0.le) hβ₁
      simpa only [hβ₂0, ← hβ₁0] using hbd x hx₁
    · rw [h0, Real.zero_rpow hβ₂0]
      exact mul_nonneg hC.le (abs_nonneg _)
  · have hpos : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    exact (Real.rpow_le_rpow_of_exponent_ge hpos habs_le1 hle).trans (hbd x hx₁)

/-- When `g x₀ = 0`, `HasLocalLojasiewiczComparisonAt f g x₀ 0` fails (`|f x₀| ^ 0 = 1 > 0`). -/
theorem not_hasLocalLojasiewiczComparisonAt_zero {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hg0 : g x₀ = 0) :
    ¬ HasLocalLojasiewiczComparisonAt f g x₀ 0 := by
  rintro ⟨_, r, hr, C, _, hbd⟩
  have h0 := hbd x₀ (Metric.mem_ball_self hr)
  rw [Real.rpow_zero, hg0, abs_zero, mul_zero] at h0
  linarith

/-- Set of local Łojasiewicz comparison exponents `β ≥ 0` for `(f, g)` at `x₀`. -/
@[expose] def lojasiewiczComparisonExponents {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {β : ℝ | HasLocalLojasiewiczComparisonAt f g x₀ β}

/-- Definitional unfolding of `EuclideanSpace.lojasiewiczComparisonExponents`. -/
theorem lojasiewiczComparisonExponents_def {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    lojasiewiczComparisonExponents f g x₀ = {β : ℝ | HasLocalLojasiewiczComparisonAt f g x₀ β} :=
  rfl

/-- Membership characterization for `EuclideanSpace.lojasiewiczComparisonExponents`. -/
@[simp, grind =]
theorem mem_lojasiewiczComparisonExponents_iff {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} :
    β ∈ lojasiewiczComparisonExponents f g x₀ ↔ HasLocalLojasiewiczComparisonAt f g x₀ β :=
  Iff.rfl

/-- Set of positive local Łojasiewicz gradient exponents `θ > 0` for `f` at `x₀`, i.e., `θ > 0`
admitting `r, C > 0` with `|f x - f x₀| ^ θ ≤ C * ‖∇ f x‖` on `Metric.ball x₀ r`. -/
@[expose] def lojasiewiczGradientExponents {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {θ : ℝ | 0 < θ ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ x ∈ Metric.ball x₀ r, |f x - f x₀| ^ θ ≤ C * ‖∇ f x‖}

/-- Definitional unfolding of `EuclideanSpace.lojasiewiczGradientExponents`. -/
theorem lojasiewiczGradientExponents_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    lojasiewiczGradientExponents f x₀ =
      {θ : ℝ | 0 < θ ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ r, |f x - f x₀| ^ θ ≤ C * ‖∇ f x‖} :=
  rfl

/-- Membership characterization for `EuclideanSpace.lojasiewiczGradientExponents`. -/
@[simp, grind =]
theorem mem_lojasiewiczGradientExponents_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {θ : ℝ} :
    θ ∈ lojasiewiczGradientExponents f x₀ ↔
      0 < θ ∧ ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ r, |f x - f x₀| ^ θ ≤ C * ‖∇ f x‖ :=
  Iff.rfl

end ComparisonPredicates

end EuclideanSpace

/-! ### Semialgebraic Fiber-Supremum Definability and Bridge Lemmas -/

namespace Real.OMinimalStructure

section DefinableSupHelpers

/-- Definability in `Real.semialgebraicOMinimalStructure` coincides with
`TauCeti.IsSemialgebraic`. -/
theorem isDefinable_semialgebraic_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    Real.semialgebraicOMinimalStructure.IsDefinable A ↔ TauCeti.IsSemialgebraic A := by
  rw [isDefinable_iff, Real.mem_semialgebraicOMinimalStructure_definableSets_iff]

private def fin_sumUnit_equiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Lifting a scalar semialgebraic function on `WithLp.toLp 2 ⁻¹' K` to definability in
`Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_of_isSemialgebraicOn_toLp {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun (WithLp.toLp 2 ⁻¹' K)
      (fun y ↦ f (WithLp.toLp 2 y)) := by
  rw [isDefinableFun_iff, isDefinable_semialgebraic_iff]
  have hgr := hf.graph
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) := fin_sumUnit_equiv n
  have heq : {z : Fin (n + 1) → ℝ |
      Fin.init z ∈ (WithLp.toLp 2 ⁻¹' K) ∧ z (Fin.last n) = f (WithLp.toLp 2 (Fin.init z))} =
      (fun w : Fin (n + 1) → ℝ ↦ w ∘ e) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin n) Unit ℝ ⁻¹'
          (WithLp.toLp 2 ⁻¹' K).graphOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))) := by
    ext z
    rw [Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    have hcomp : (z ∘ e) ∘ Sum.inl = Fin.init z := by
      ext i; simp [e, fin_sumUnit_equiv, Fin.init]
    have hlast : (z ∘ e) (Sum.inr ()) = z (Fin.last n) := by
      simp [e, fin_sumUnit_equiv]
    rw [hcomp, hlast]
    exact and_congr_right fun _ ↦ eq_comm
  rw [heq]
  exact (TauCeti.isSemialgebraic_preimage_comp_equiv e).2 hgr

private lemma isSemialgebraicOn_toLp_of_isDefinableFun {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun (WithLp.toLp 2 ⁻¹' K)
      (fun y ↦ f (WithLp.toLp 2 y))) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K) := by
  rw [isDefinableFun_iff, isDefinable_semialgebraic_iff] at hf
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) := fin_sumUnit_equiv n
  refine TauCeti.isSemialgebraicOn_iff_graph.2 ?_
  have heq : Equiv.sumArrowEquivProdArrow (Fin n) Unit ℝ ⁻¹'
      (WithLp.toLp 2 ⁻¹' K).graphOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y)) =
      (fun w : Fin n ⊕ Unit → ℝ ↦ w ∘ e.symm) ⁻¹'
        {z : Fin (n + 1) → ℝ |
          Fin.init z ∈ (WithLp.toLp 2 ⁻¹' K) ∧
          z (Fin.last n) = f (WithLp.toLp 2 (Fin.init z))} := by
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hinit : Fin.init (z ∘ e.symm) = z ∘ Sum.inl := by
      ext i
      change z (e.symm (Fin.castSucc i)) = z (Sum.inl i)
      congr 1
      apply e.injective
      simp [e, fin_sumUnit_equiv]
    have hlast : (z ∘ e.symm) (Fin.last n) = z (Sum.inr ()) := by
      change z (e.symm (Fin.last n)) = z (Sum.inr ())
      congr 1
      apply e.injective
      simp [e, fin_sumUnit_equiv]
    rw [hinit, hlast]
    exact and_congr_right fun _ ↦ eq_comm
  rw [heq]
  exact (TauCeti.isSemialgebraic_preimage_comp_equiv e.symm).2 hf

/-- Converting a univariate definable function in `Real.semialgebraicOMinimalStructure` to
`TauCeti.IsUnarySemialgebraicOn`. -/
theorem isUnarySemialgebraicOn_of_isDefinableFun {D : Set ℝ} {φ : ℝ → ℝ}
    (hφ : Real.semialgebraicOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | u 0 ∈ D} (fun u ↦ φ (u 0))) :
    TauCeti.IsUnarySemialgebraicOn φ D := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 '' {u : Fin 1 → ℝ | u 0 ∈ D}
  have hpre : WithLp.toLp 2 ⁻¹' S = {u : Fin 1 → ℝ | u 0 ∈ D} := by
    ext u
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ (WithLp.toLp_injective 2 hvu) ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  refine TauCeti.isUnarySemialgebraicOn_iff.2 ?_
  rw [← hpre]
  exact isSemialgebraicOn_toLp_of_isDefinableFun
    (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) (by rwa [hpre])

private lemma splitRight_append' {k n : ℕ} (u : Fin k → ℝ) (y : Fin n → ℝ) :
    (fun j : Fin n ↦ Fin.append u y (Fin.natAdd k j)) = y :=
  funext fun j ↦ Fin.append_right u y j

/-- **Fiberwise supremum definability** in any geometric o-minimal structure `D` on `ℝ`: if `A` and
`B` are `D`-definable, `f` is `D`-definable on `B`, and every `u ∈ U₀` has a nonempty bounded-above
fiber of `f` over `{y | Fin.append u y ∈ A}`, then `u ↦ sSup {f y | Fin.append u y ∈ A}` is
`D`-definable on `U₀`. -/
theorem IsDefinableFun.sSup_append {D : OMinimalStructure} {k n : ℕ}
    {A : Set (Fin (k + n) → ℝ)} {B : Set (Fin n → ℝ)} {U₀ : Set (Fin k → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun B f) (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, (fun j : Fin n ↦ w (Fin.natAdd k j)) ∈ B)
    (hU₀ : D.IsDefinable U₀)
    (hne : ∀ u ∈ U₀, (∃ y : Fin n → ℝ, Fin.append u y ∈ A))
    (hbdd : ∀ u ∈ U₀, BddAbove {r : ℝ | ∃ y : Fin n → ℝ, Fin.append u y ∈ A ∧ r = f y}) :
    D.IsDefinableFun U₀
      (fun u ↦ sSup {r : ℝ | ∃ y : Fin n → ℝ, Fin.append u y ∈ A ∧ r = f y}) := by
  let σA₁ : Fin (k + n) → Fin ((k + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castSucc i)) (fun j ↦ Fin.natAdd (k + 1) j)
  let σB₁ : Fin n → Fin ((k + 1) + n) := fun j ↦ Fin.natAdd (k + 1) j
  have hub : D.IsDefinable {z : Fin (k + 1) → ℝ | ∀ y : Fin n → ℝ,
      Fin.append (Fin.init z) y ∈ A → f y ≤ z (Fin.last k)} := by
    let W₁ : Set (Fin ((k + 1) + n) → ℝ) :=
      {w | (fun j : Fin n ↦ w (Fin.natAdd (k + 1) j)) ∈ B}
    have hW₁ : D.IsDefinable W₁ := hB.preimage_coord σB₁
    have hf_W₁ : D.IsDefinableFun W₁ (fun w ↦ f (fun j ↦ w (Fin.natAdd (k + 1) j))) :=
      hf.comp_map ⟨hW₁, fun j ↦ IsDefinableFun.proj hW₁ (Fin.natAdd (k + 1) j)⟩ (fun _ hw ↦ hw)
    have hle_set : D.IsDefinable {w : Fin ((k + 1) + n) → ℝ |
        w ∈ W₁ ∧ f (fun j ↦ w (Fin.natAdd (k + 1) j)) ≤ w (Fin.castAdd n (Fin.last k))} :=
      IsDefinable.le_fun hf_W₁ (IsDefinableFun.proj hW₁ (Fin.castAdd n (Fin.last k)))
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    refine forall_congr' fun y ↦ ?_
    have hσeq : Fin.append z y ∘ σA₁ = Fin.append (Fin.init z) y := by
      ext m
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
      · simp only [Function.comp_apply, σA₁, Fin.addCases_left, Fin.append_left]
        rfl
      · simp only [Function.comp_apply, σA₁, Fin.addCases_right, Fin.append_right]
    have hlast : Fin.append z y (Fin.castAdd n (Fin.last k)) = z (Fin.last k) := Fin.append_left ..
    have hy_right : (fun j : Fin n ↦ Fin.append z y (Fin.natAdd (k + 1) j)) = y :=
      splitRight_append' z y
    rw [hσeq]
    constructor
    · intro h hyA
      rcases h with hnot | ⟨_, hle⟩
      · exact False.elim (hnot hyA)
      · rwa [hlast, hy_right] at hle
    · intro h
      by_cases hyA : Fin.append (Fin.init z) y ∈ A
      · right
        have hyB : y ∈ B := by simpa only [splitRight_append'] using hAB _ hyA
        refine ⟨by simpa only [W₁, Set.mem_ofPred_eq, hy_right] using hyB, ?_⟩
        rw [hlast, hy_right]; exact h hyA
      · left; exact hyA
  let σA₂ : Fin (k + n) → Fin ((k + 2) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n i.castSucc.castSucc) (fun j ↦ Fin.natAdd (k + 2) j)
  let σB₂ : Fin n → Fin ((k + 2) + n) := fun j ↦ Fin.natAdd (k + 2) j
  have hlb : D.IsDefinable {z : Fin (k + 1) → ℝ | ∀ ε > (0 : ℝ), ∃ y : Fin n → ℝ,
      Fin.append (Fin.init z) y ∈ A ∧ z (Fin.last k) - ε < f y} := by
    let W₂ : Set (Fin ((k + 2) + n) → ℝ) :=
      {w | (fun j : Fin n ↦ w (Fin.natAdd (k + 2) j)) ∈ B}
    have hW₂ : D.IsDefinable W₂ := hB.preimage_coord σB₂
    have hf_W₂ : D.IsDefinableFun W₂ (fun w ↦ f (fun j ↦ w (Fin.natAdd (k + 2) j))) :=
      hf.comp_map ⟨hW₂, fun j ↦ IsDefinableFun.proj hW₂ (Fin.natAdd (k + 2) j)⟩ (fun _ hw ↦ hw)
    have hdiff_W₂ : D.IsDefinableFun W₂ (fun w ↦
        w (Fin.castAdd n (Fin.last k).castSucc) - w (Fin.castAdd n (Fin.last (k + 1)))) :=
      (IsDefinableFun.proj hW₂ (Fin.castAdd n (Fin.last k).castSucc)).sub
        (IsDefinableFun.proj hW₂ (Fin.castAdd n (Fin.last (k + 1))))
    have hlt_set : D.IsDefinable {w : Fin ((k + 2) + n) → ℝ |
        w ∈ W₂ ∧ w (Fin.castAdd n (Fin.last k).castSucc) -
          w (Fin.castAdd n (Fin.last (k + 1))) < f (fun j ↦ w (Fin.natAdd (k + 2) j))} :=
      IsDefinable.lt_fun hdiff_W₂ hf_W₂
    have hex_y := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (k + 1))).compl.union hex_y).forall_snoc.of_eq
      (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ y : Fin n → ℝ, Fin.append (Fin.snoc z ε) y ∘ σA₂ ∈ A ∧
        Fin.append (Fin.snoc z ε) y ∈ W₂ ∧
        Fin.append (Fin.snoc z ε) y (Fin.castAdd n (Fin.last k).castSucc) -
          Fin.append (Fin.snoc z ε) y (Fin.castAdd n (Fin.last (k + 1))) <
            f (fun j ↦ Fin.append (Fin.snoc z ε) y (Fin.natAdd (k + 2) j))) ↔
      (∃ y : Fin n → ℝ, Fin.append (Fin.init z) y ∈ A ∧ z (Fin.last k) - ε < f y) := by
      refine exists_congr fun y ↦ ?_
      have hσeq : Fin.append (Fin.snoc z ε) y ∘ σA₂ = Fin.append (Fin.init z) y := by
        ext m
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
        · simp only [Function.comp_apply, σA₂, Fin.addCases_left, Fin.append_left,
            Fin.snoc_castSucc]
          rfl
        · simp only [Function.comp_apply, σA₂, Fin.addCases_right, Fin.append_right]
      have h1 : Fin.append (Fin.snoc z ε) y (Fin.castAdd n (Fin.last k).castSucc) =
          z (Fin.last k) := by
        rw [Fin.append_left, Fin.snoc_castSucc]
      have h2 : Fin.append (Fin.snoc z ε) y (Fin.castAdd n (Fin.last (k + 1))) = ε := by
        rw [Fin.append_left, Fin.snoc_last]
      have hy_right : (fun j : Fin n ↦ Fin.append (Fin.snoc z ε) y (Fin.natAdd (k + 2) j)) = y :=
        splitRight_append' (Fin.snoc z ε) y
      rw [hσeq, h1, h2, hy_right]
      exact ⟨fun ⟨hyA, _, hlt⟩ ↦ ⟨hyA, hlt⟩, fun ⟨hyA, hlt⟩ ↦
        ⟨hyA, by simpa only [W₂, Set.mem_ofPred_eq, hy_right, splitRight_append'] using hAB _ hyA,
          hlt⟩⟩
    rw [hiff]; tauto
  rw [isDefinableFun_iff]
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hub.inter hlb)).of_eq (Set.ext fun z ↦ ?_)
  change (Fin.init z ∈ U₀ ∧
      (∀ y : Fin n → ℝ, Fin.append (Fin.init z) y ∈ A → f y ≤ z (Fin.last k)) ∧
      (∀ ε > (0 : ℝ), ∃ y : Fin n → ℝ,
        Fin.append (Fin.init z) y ∈ A ∧ z (Fin.last k) - ε < f y)) ↔
    (Fin.init z ∈ U₀ ∧
      z (Fin.last k) = sSup {r : ℝ | ∃ y : Fin n → ℝ, Fin.append (Fin.init z) y ∈ A ∧ r = f y})
  refine and_congr_right fun hz0 ↦ ?_
  have hne_z : ({r : ℝ | ∃ y : Fin n → ℝ, Fin.append (Fin.init z) y ∈ A ∧ r = f y}).Nonempty := by
    obtain ⟨y, hy⟩ := hne (Fin.init z) hz0; exact ⟨f y, y, hy, rfl⟩
  have hbdd_z := hbdd (Fin.init z) hz0
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (csSup_le hne_z (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hlt⟩ := h2 ε hε
    linarith [le_csSup hbdd_z ⟨y, hy, rfl⟩]
  · intro heq; rw [heq]
    refine ⟨fun y hy ↦ le_csSup hbdd_z ⟨y, hy, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne_z (sub_lt_self _ hε)
    exact ⟨y, hy, hlt⟩

end DefinableSupHelpers

end Real.OMinimalStructure

namespace EuclideanSpace

/-! ### Compact and Open-Ball Semialgebraic Łojasiewicz Comparison Theorems -/

section SemialgebraicComparison

open Real.OMinimalStructure

/-- **Compact Semialgebraic Łojasiewicz Comparison Inequality**: if `K ⊆ EuclideanSpace ℝ (Fin n)`
is compact and semialgebraic, `f, g` are continuous and semialgebraic on `K`, and every zero of `g`
in `K` is a zero of `f`, then there exist `N : ℕ`, `0 < N`, and `C > 0` such that
`|f x| ^ N ≤ C * |g x|` for all `x ∈ K`. -/
theorem exists_pow_le_mul_abs_of_isCompact_semialgebraic {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K))
    (hg_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ g (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K))
    (hz : ∀ x ∈ K, g x = 0 → f x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ C > (0 : ℝ), ∀ x ∈ K, |f x| ^ N ≤ C * |g x| := by
  by_cases hK_ne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨1, one_pos, 1, one_pos, fun _ hx ↦ False.elim hx⟩
  obtain ⟨M_f, hM_f⟩ := hKc.exists_bound_of_continuousOn hf_cont
  let M₀ : ℝ := max M_f 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M_f 1)
  have hf_bd : ∀ x ∈ K, |f x| ≤ M₀ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hM_f x hx).trans (le_max_left M_f 1)
  by_cases hgz : ({x ∈ K | g x = 0}).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hgz
    obtain ⟨x_min, hx_min, hmin⟩ := hKc.exists_isMinOn hK_ne hg_cont.abs
    have hg_pos : 0 < |g x_min| := abs_pos.2 fun h0 ↦ by
      have : x_min ∈ {x ∈ K | g x = 0} := ⟨hx_min, h0⟩
      rw [hgz] at this; exact this
    refine ⟨1, one_pos, M₀ / |g x_min|, div_pos hM₀ hg_pos, fun x hx ↦ ?_⟩
    rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hg_pos]
    calc |f x| * |g x_min|
        ≤ M₀ * |g x_min| := mul_le_mul_of_nonneg_right (hf_bd x hx) (abs_nonneg _)
      _ ≤ M₀ * |g x| := mul_le_mul_of_nonneg_left (hmin hx) hM₀.le
  · let D := Real.semialgebraicOMinimalStructure
    let K' : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' K
    have hK'_def : D.IsDefinable K' :=
      Real.OMinimalStructure.isDefinable_semialgebraic_iff.2 hf_sa.isSemialgebraic
    have hf_def : D.IsDefinableFun K' (fun y ↦ |f (WithLp.toLp 2 y)|) :=
      (Real.OMinimalStructure.isDefinableFun_of_isSemialgebraicOn_toLp hf_sa).abs
    have hg_def : D.IsDefinableFun K' (fun y ↦ |g (WithLp.toLp 2 y)|) :=
      (Real.OMinimalStructure.isDefinableFun_of_isSemialgebraicOn_toLp hg_sa).abs
    let A : Set (Fin (1 + n) → ℝ) :=
      {w | 0 < w 0 ∧ (fun j : Fin n ↦ w (Fin.natAdd 1 j)) ∈ K' ∧
        |g (WithLp.toLp 2 (fun j : Fin n ↦ w (Fin.natAdd 1 j)))| ≤ w 0}
    have hA_def : D.IsDefinable A := by
      let W : Set (Fin (1 + n) → ℝ) := {w | (fun j : Fin n ↦ w (Fin.natAdd 1 j)) ∈ K'}
      have hW_def : D.IsDefinable W := hK'_def.preimage_coord (fun j ↦ Fin.natAdd 1 j)
      have hg_W : D.IsDefinableFun W (fun w ↦ |g (WithLp.toLp 2 (fun j ↦ w (Fin.natAdd 1 j)))|) :=
        hg_def.comp_map ⟨hW_def, fun j ↦ IsDefinableFun.proj hW_def (Fin.natAdd 1 j)⟩
          (fun _ hw ↦ hw)
      exact ((IsDefinable.const_lt_coord D 0 (0 : Fin (1 + n))).inter
        (IsDefinable.le_fun hg_W (IsDefinableFun.proj hW_def 0))).of_eq
        (Set.ext fun w ↦ by
          simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
    let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0}
    have hU₀_def : D.IsDefinable U₀ := IsDefinable.const_lt_coord D 0 0
    have hA_mem_iff : ∀ (u : Fin 1 → ℝ) (y : Fin n → ℝ),
        Fin.append u y ∈ A ↔ 0 < u 0 ∧ y ∈ K' ∧ |g (WithLp.toLp 2 y)| ≤ u 0 := fun u y ↦ by
      simp only [A, Set.mem_ofPred_eq, Fin.append_right]
      rfl
    have hne_u : ∀ u ∈ U₀, ∃ y : Fin n → ℝ, Fin.append u y ∈ A := fun u hu ↦ by
      obtain ⟨xz, hxK, hxz0⟩ := hgz
      refine ⟨WithLp.ofLp xz, (hA_mem_iff u _).2 ⟨hu, ?_, ?_⟩⟩
      · simpa only [K', Set.mem_preimage, WithLp.toLp_ofLp] using hxK
      · simpa only [WithLp.toLp_ofLp, hxz0, abs_zero] using (hu : 0 < u 0).le
    have hbdd_u : ∀ u ∈ U₀, BddAbove
        {r : ℝ | ∃ y : Fin n → ℝ, Fin.append u y ∈ A ∧ r = |f (WithLp.toLp 2 y)|} :=
      fun _ _ ↦ ⟨M₀, by
        rintro _ ⟨y, hy, rfl⟩
        exact hf_bd _ ((hA_mem_iff _ _).1 hy).2.1⟩
    let Mfun : ℝ → ℝ := fun t ↦
      sSup {r : ℝ | ∃ y : Fin n → ℝ, Fin.append ![t] y ∈ A ∧ r = |f (WithLp.toLp 2 y)|}
    have hMfun_def : D.IsDefinableFun U₀ (fun u ↦ Mfun (u 0)) := by
      refine (hf_def.sSup_append hA_def hK'_def (fun _ hw ↦ hw.2.1) hU₀_def
        hne_u hbdd_u).congr fun u _ ↦ ?_
      have hu_eq : ![u 0] = u := funext fun i ↦ by fin_cases i; rfl
      dsimp only [Mfun]
      rw [hu_eq]
    have hMfun_sa : TauCeti.IsUnarySemialgebraicOn Mfun (Set.Ioi 0) :=
      Real.OMinimalStructure.isUnarySemialgebraicOn_of_isDefinableFun hMfun_def
    have hIoi_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hMfun_tendsto : Tendsto Mfun (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      by_contra hnot
      push Not at hnot
      have hseq : ∀ k : ℕ, ∃ t ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1)), ε ≤ Mfun t := fun k ↦ by
        obtain ⟨t, ht0, htdist, hge⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
        have ht_pos : 0 < t := ht0
        have ht_lt : t < 1 / ((k : ℝ) + 1) := by
          simpa only [Real.dist_eq, sub_zero, abs_of_pos ht_pos] using htdist
        have hM_nn : 0 ≤ Mfun t := by
          obtain ⟨y, hy⟩ := hne_u ![t] ht_pos
          exact (abs_nonneg _).trans (le_csSup (hbdd_u ![t] ht_pos) ⟨y, hy, rfl⟩)
        exact ⟨t, ⟨ht_pos, ht_lt⟩, by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hM_nn] using hge⟩
      choose t ht_mem ht_ge using hseq
      have hx_seq : ∀ k : ℕ, ∃ x ∈ K, |g x| ≤ t k ∧ ε / 2 ≤ |f x| := fun k ↦ by
        have ht_ge' : ε / 2 < Mfun (t k) := lt_of_lt_of_le (half_lt_self hε) (ht_ge k)
        obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
          exists_lt_of_lt_csSup (by
            obtain ⟨y', hy'⟩ := hne_u ![t k] (ht_mem k).1
            exact ⟨|f (WithLp.toLp 2 y')|, y', hy', rfl⟩) ht_ge'
        have hy' := (hA_mem_iff ![t k] y).1 hy
        exact ⟨WithLp.toLp 2 y, hy'.2.1, hy'.2.2, hlt.le⟩
      choose x hxK hxg hxf using hx_seq
      obtain ⟨x_star, hx_star_K, φ, hφ_mono, hx_lim⟩ := hKc.tendsto_subseq hxK
      have hφ_gt : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have ht_lim : Tendsto (fun k : ℕ ↦ t (φ k)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ_gt
          (fun k ↦ (ht_mem (φ k)).1.le) (fun k ↦ (ht_mem (φ k)).2.le)
      have hg_lim : Tendsto (fun k : ℕ ↦ |g (x (φ k))|) atTop (𝓝 |g x_star|) :=
        ((hg_cont x_star hx_star_K).abs).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
            (Eventually.of_forall fun k ↦ hxK (φ k)))
      have hg_zero : g x_star = 0 := abs_eq_zero.1 <| le_antisymm
        (le_of_tendsto_of_tendsto hg_lim ht_lim (Eventually.of_forall fun k ↦ hxg (φ k)))
        (abs_nonneg _)
      have hf_lim : Tendsto (fun k : ℕ ↦ |f (x (φ k))|) atTop (𝓝 |f x_star|) :=
        ((hf_cont x_star hx_star_K).abs).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
            (Eventually.of_forall fun k ↦ hxK (φ k)))
      have hf_ge : ε / 2 ≤ |f x_star| :=
        ge_of_tendsto hf_lim (Eventually.of_forall fun k ↦ hxf (φ k))
      rw [hz x_star hx_star_K hg_zero, abs_zero] at hf_ge
      linarith
    by_cases hM0 : Mfun =ᶠ[𝓝[>] 0] 0
    · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hM0
      let δ₁ : ℝ := min (δ / 2) 1
      have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) one_pos
      refine ⟨1, one_pos, M₀ / δ₁, div_pos hM₀ hδ₁, fun x hx ↦ ?_⟩
      rw [pow_one]
      by_cases hgx : |g x| ≤ δ₁
      · by_cases hg0 : g x = 0
        · rw [hz x hx hg0, abs_zero, hg0, abs_zero, mul_zero]
        · have hgu : |g x| ∈ Set.Ioo 0 δ :=
            ⟨abs_pos.2 hg0, hgx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))⟩
          have hM_eq : Mfun |g x| = 0 := hsub hgu
          have hfx_le : |f x| ≤ Mfun |g x| := by
            refine le_csSup (hbdd_u ![|g x|] hgu.1) ⟨WithLp.ofLp x, (hA_mem_iff _ _).2 ?_, ?_⟩
            · exact ⟨hgu.1, by simpa only [K', Set.mem_preimage, WithLp.toLp_ofLp] using hx,
                by simp [WithLp.toLp_ofLp]⟩
            · simp only [WithLp.toLp_ofLp]
          rw [hM_eq] at hfx_le
          have : |f x| = 0 := le_antisymm hfx_le (abs_nonneg _)
          rw [this]
          exact mul_nonneg (div_nonneg hM₀.le hδ₁.le) (abs_nonneg _)
      · push Not at hgx
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁]
        exact mul_le_mul (hf_bd x hx) hgx.le hδ₁.le hM₀.le
    · let q := TauCeti.semialgebraicOrderRight hMfun_sa hIoi_mem hM0
      obtain ⟨c, hc_ne, htend⟩ := TauCeti.semialgebraicOrderRight_spec hMfun_sa hIoi_mem hM0
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        by_contra hq_nonpos
        push Not at hq_nonpos
        have hlt_abs : ∀ᶠ t : ℝ in 𝓝[>] 0, |c| / 2 * t ^ (q : ℝ) ≤ |Mfun t| := by
          filter_upwards [htend.abs.eventually (le_mem_nhds (half_lt_self (abs_pos.2 hc_ne))),
            self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
          rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
            le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht
        have hbad : ∀ᶠ t : ℝ in 𝓝[>] 0,
            0 < t ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ |c| / 2 * t ^ (q : ℝ) ≤ |Mfun t| ∧
            |Mfun t| < |c| / 4 := by
          filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos, hlt_abs,
            hMfun_tendsto.eventually
              (Metric.ball_mem_nhds 0 (by positivity : 0 < |c| / 4))]
            with t ht0 ht1 hbt hsm
          exact ⟨ht0, ht1, hbt, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsm⟩
        obtain ⟨t, ht_pos, ht_le1, hbd_t, hmt_small⟩ := hbad.exists
        have h1_le : (1 : ℝ) ≤ t ^ (q : ℝ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht_le1.2.le hq_nonpos
        have hhalf : |c| / 2 ≤ |Mfun t| :=
          (le_mul_of_one_le_right (by positivity) h1_le).trans hbd_t
        have hc_pos : 0 < |c| := abs_pos.2 hc_ne
        linarith
      have hM_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, |Mfun t| ≤ (|c| + 1) * t ^ (q : ℝ) := by
        filter_upwards [htend.abs.eventually (ge_mem_nhds (lt_add_one |c|)),
          self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
          div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hM_ev
      let N : ℕ := Nat.ceil (1 / (q : ℝ)) + 1
      have hN_pos : 0 < N := Nat.succ_pos _
      have hNq : (1 : ℝ) ≤ (N : ℝ) * (q : ℝ) := by
        have h1 : 1 / (q : ℝ) ≤ (N : ℝ) := by
          have hceil := Nat.le_ceil (1 / (q : ℝ))
          have hsucc : (Nat.ceil (1 / (q : ℝ)) : ℝ) ≤ (N : ℝ) := by
            dsimp only [N]
            exact_mod_cast Nat.le_succ (Nat.ceil (1 / (q : ℝ)))
          exact hceil.trans hsucc
        exact (div_le_iff₀ hq_pos).1 h1
      let δ₁ : ℝ := min δ 1
      have hδ₁ : 0 < δ₁ := lt_min hδ one_pos
      let C₁ : ℝ := (|c| + 1) ^ N
      let C₂ : ℝ := M₀ ^ N / δ₁
      refine ⟨N, hN_pos, max C₁ C₂ + 1, by positivity, fun x hx ↦ ?_⟩
      by_cases hg0 : g x = 0
      · rw [hz x hx hg0, abs_zero, zero_pow hN_pos.ne', hg0, abs_zero, mul_zero]
      · have hg_pos : 0 < |g x| := abs_pos.2 hg0
        by_cases hgx : |g x| < δ₁
        · have hgu : |g x| ∈ Set.Ioo 0 δ := ⟨hg_pos, hgx.trans_le (min_le_left _ _)⟩
          have hfx_le_M : |f x| ≤ |Mfun (|g x|)| := by
            have hle : |f x| ≤ Mfun |g x| :=
              le_csSup (hbdd_u ![|g x|] hg_pos) ⟨WithLp.ofLp x, (hA_mem_iff _ _).2
                ⟨hg_pos, by simpa only [K', Set.mem_preimage, WithLp.toLp_ofLp] using hx,
                  by simp [WithLp.toLp_ofLp]⟩,
                by simp only [WithLp.toLp_ofLp]⟩
            exact hle.trans (le_abs_self _)
          have hM_le : |Mfun (|g x|)| ≤ (|c| + 1) * |g x| ^ (q : ℝ) := hsub hgu
          have hpow1 : |f x| ^ N ≤ ((|c| + 1) * |g x| ^ (q : ℝ)) ^ N :=
            pow_le_pow_left₀ (abs_nonneg _) (hfx_le_M.trans hM_le) N
          have hpow_g : (|g x| ^ (q : ℝ)) ^ N ≤ |g x| := by
            rw [← Real.rpow_natCast (|g x| ^ (q : ℝ)), ← Real.rpow_mul hg_pos.le, mul_comm]
            have hle1 : |g x| ≤ 1 := hgx.le.trans (min_le_right _ _)
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hg_pos hle1 hNq
          have hC₁_le : C₁ ≤ max C₁ C₂ + 1 := (le_max_left C₁ C₂).trans (lt_add_one _).le
          calc |f x| ^ N ≤ (|c| + 1) ^ N * (|g x| ^ (q : ℝ)) ^ N := by rwa [mul_pow] at hpow1
            _ ≤ C₁ * |g x| := mul_le_mul_of_nonneg_left hpow_g (by positivity)
            _ ≤ (max C₁ C₂ + 1) * |g x| := mul_le_mul_of_nonneg_right hC₁_le hg_pos.le
        · push Not at hgx
          have hC₂_le : C₂ ≤ max C₁ C₂ + 1 := (le_max_right C₁ C₂).trans (lt_add_one _).le
          have hbdN : |f x| ^ N ≤ C₂ * |g x| := by
            rw [show C₂ = M₀ ^ N / δ₁ from rfl, div_mul_eq_mul_div, le_div_iff₀ hδ₁]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hf_bd x hx) N) hgx hδ₁.le
              (by positivity)
          exact hbdN.trans (mul_le_mul_of_nonneg_right hC₂_le hg_pos.le)

/-- **Compact Continuous Semialgebraic Factorization** (`BCR` Theorem 2.6.6): under the hypotheses
of `exists_pow_le_mul_abs_of_isCompact_semialgebraic`, there exist `N : ℕ`, `0 < N`, and a
continuous semialgebraic function `h` on `K` such that `f x ^ N = h x * g x` for all `x ∈ K`. -/
theorem exists_pow_eq_continuous_semialgebraic_mul_of_isCompact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K))
    (hg_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ g (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K))
    (hz : ∀ x ∈ K, g x = 0 → f x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn h K ∧
      TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ h (WithLp.toLp 2 y)) (WithLp.toLp 2 ⁻¹' K) ∧
      ∀ x ∈ K, f x ^ N = h x * g x := by
  classical
  obtain ⟨N₀, _, C, hC, hbd⟩ :=
    exists_pow_le_mul_abs_of_isCompact_semialgebraic hKc hf_cont hg_cont hf_sa hg_sa hz
  let N : ℕ := N₀ + 1
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if g x = 0 then 0 else f x ^ N / g x
  have hh_bd : ∀ x ∈ K, |h x| ≤ C * |f x| := fun x hx ↦ by
    dsimp only [h]
    split_ifs with hg0
    · rw [abs_zero]; exact mul_nonneg hC.le (abs_nonneg _)
    · rw [abs_div, abs_pow, div_le_iff₀ (abs_pos.2 hg0), pow_succ, mul_assoc, mul_comm |f x|]
      have h1 := mul_le_mul_of_nonneg_left (hbd x hx) (abs_nonneg (f x))
      linarith
  have hh_cont : ContinuousOn h K := fun x₀ hx₀ ↦ by
    by_cases hg0 : g x₀ = 0
    · rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx₀]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hfx₀ : f x₀ = 0 := hz x₀ hx₀ hg0
      have hcont := (continuousWithinAt_iff_continuousAt_domRestrict _ hx₀).1 (hf_cont x₀ hx₀).abs
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (ε / C) (div_pos hε hC)
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hfy_lt : |f y.1| < ε / C := by
        simpa only [Set.domRestrict_apply, Real.dist_eq, hfx₀, abs_zero, sub_zero, abs_abs]
          using hball hy
      have hh0 : h x₀ = 0 := by simp [h, hg0]
      rw [Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq, hh0, sub_zero]
      calc |h y.1| ≤ C * |f y.1| := hh_bd y.1 y.2
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hfy_lt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    · have hdiv_cont : ContinuousWithinAt (fun x ↦ f x ^ N / g x) K x₀ :=
        ((hf_cont x₀ hx₀).pow N).div (hg_cont x₀ hx₀) hg0
      have hne_nhds : ∀ᶠ x in 𝓝[K] x₀, g x ≠ 0 :=
        (hg_cont x₀ hx₀).eventually_ne hg0
      exact hdiv_cont.congr_of_eventuallyEq (hne_nhds.mono fun x hx ↦ by simp [h, hx])
        (by simp [h, hg0])
  have hh_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ h (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' K) := by
    have hpow_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y) ^ N)
        (WithLp.toLp 2 ⁻¹' K) := by
      clear hh_cont hh_bd
      induction N with
      | zero =>
        simpa using TauCeti.isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ)) hf_sa.isSemialgebraic
      | succ k ih =>
        exact (ih.mul hf_sa).congr fun _ _ ↦ funext fun _ ↦ by simp [pow_succ]
    simpa [h] using hpow_sa.div₀ hg_sa
  refine ⟨N, Nat.succ_pos N₀, h, hh_cont, hh_sa, fun x hx ↦ ?_⟩
  dsimp only [h]
  split_ifs with hg0
  · rw [hz x hx hg0, zero_pow (Nat.succ_ne_zero N₀), zero_mul]
  · rw [div_mul_cancel₀ _ hg0]

private lemma isSemialgebraicOn_pow {σ : Type*} {s : Set (σ → ℝ)}
    {φ : (σ → ℝ) → (Unit → ℝ)} (hφ : TauCeti.IsSemialgebraicOn φ s) (k : ℕ) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ φ y () ^ k) s := by
  induction k with
  | zero => simpa using TauCeti.isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ)) hφ.isSemialgebraic
  | succ k ih => exact (ih.mul hφ).congr fun _ _ ↦ funext fun _ ↦ by simp [pow_succ]

private lemma exists_pow_weight_bound_ball {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.ball x₀ r))
    (hφ_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ φ (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' Metric.ball x₀ r)) :
    ∃ (k_exp : ℕ) (C_w : ℝ), 0 < C_w ∧
      ∀ x ∈ Metric.ball x₀ r, (r ^ 2 - ‖x - x₀‖ ^ 2) ^ k_exp * |φ x| ≤ C_w := by
  let D := Real.semialgebraicOMinimalStructure
  let B' : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' Metric.ball x₀ r
  have hB'_sa : TauCeti.IsSemialgebraic B' := TauCeti.isSemialgebraic_preimage_toLp_ball x₀ r
  have hB'_def : D.IsDefinable B' := Real.OMinimalStructure.isDefinable_semialgebraic_iff.2 hB'_sa
  let wPoly : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (r ^ 2) - ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x₀ i)) ^ 2
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ MvPolynomial.eval (WithLp.ofLp x) wPoly
  have hw_eq : ∀ x : EuclideanSpace ℝ (Fin n), w x = r ^ 2 - ‖x - x₀‖ ^ 2 := fun x ↦ by
    simp only [w, wPoly, map_sub, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  have hw_pos : ∀ x ∈ Metric.ball x₀ r, 0 < w x := fun x hx ↦ by
    rw [hw_eq, sub_pos, sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hr]
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  let A_w : Set (Fin (1 + n) → ℝ) :=
    {z | 0 < z 0 ∧ z 0 < r ^ 2 ∧ (fun j : Fin n ↦ z (Fin.natAdd 1 j)) ∈ B' ∧
      z 0 ≤ w (WithLp.toLp 2 (fun j : Fin n ↦ z (Fin.natAdd 1 j)))}
  have hφ_def_B' : D.IsDefinableFun B' (fun y ↦ |φ (WithLp.toLp 2 y)|) :=
    (Real.OMinimalStructure.isDefinableFun_of_isSemialgebraicOn_toLp hφ_sa).abs
  have hw_def_B' : D.IsDefinableFun B' (fun y ↦ w (WithLp.toLp 2 y)) :=
    Real.OMinimalStructure.isDefinableFun_of_isSemialgebraicOn_toLp
      (by simpa [w] using (TauCeti.isSemialgebraicOn_eval (fun (_ : Unit) ↦ wPoly) hB'_sa))
  have hA_w_def : D.IsDefinable A_w := by
    let W : Set (Fin (1 + n) → ℝ) := {z | (fun j : Fin n ↦ z (Fin.natAdd 1 j)) ∈ B'}
    have hW : D.IsDefinable W := hB'_def.preimage_coord (fun j ↦ Fin.natAdd 1 j)
    have hw_W : D.IsDefinableFun W (fun z ↦ w (WithLp.toLp 2 (fun j ↦ z (Fin.natAdd 1 j)))) :=
      hw_def_B'.comp_map ⟨hW, fun j ↦ IsDefinableFun.proj hW (Fin.natAdd 1 j)⟩ (fun _ hz ↦ hz)
    exact ((IsDefinable.const_lt_coord D 0 (0 : Fin (1 + n))).inter
      ((IsDefinable.coord_lt_const D (0 : Fin (1 + n)) (r ^ 2)).inter
        (IsDefinable.le_fun (IsDefinableFun.proj hW 0) hw_W))).of_eq
      (Set.ext fun z ↦ by
        simp only [A_w, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
  let U_w : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < r ^ 2}
  have hU_w_def : D.IsDefinable U_w :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 (r ^ 2))
  have hA_w_iff : ∀ (u : Fin 1 → ℝ) (y : Fin n → ℝ),
      Fin.append u y ∈ A_w ↔ 0 < u 0 ∧ u 0 < r ^ 2 ∧ y ∈ B' ∧ u 0 ≤ w (WithLp.toLp 2 y) :=
    fun u y ↦ by
      simp only [A_w, Set.mem_ofPred_eq, Fin.append_right]
      rfl
  have hne_w : ∀ u ∈ U_w, ∃ y : Fin n → ℝ, Fin.append u y ∈ A_w := fun u hu ↦ by
    refine ⟨WithLp.ofLp x₀, (hA_w_iff u _).2 ⟨hu.1, hu.2, ?_, ?_⟩⟩
    · simpa only [B', Set.mem_preimage, WithLp.toLp_ofLp] using Metric.mem_ball_self hr
    · rw [WithLp.toLp_ofLp, hw_eq, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
      exact hu.2.le
  have hbdd_w : ∀ u ∈ U_w, BddAbove
      {s : ℝ | ∃ y : Fin n → ℝ, Fin.append u y ∈ A_w ∧ s = |φ (WithLp.toLp 2 y)|} :=
    fun u hu ↦ by
      let r_t : ℝ := Real.sqrt (r ^ 2 - u 0)
      have hr_t_lt : r_t < r := by
        rw [Real.sqrt_lt' hr, sub_lt_self_iff]; exact hu.1
      obtain ⟨M_t, hM_t⟩ := (isCompact_closedBall x₀ r_t).exists_bound_of_continuousOn
        (hφ_cont.mono (Metric.closedBall_subset_ball hr_t_lt))
      refine ⟨max M_t 0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy' := (hA_w_iff u y).1 hy
      have hy_cb : WithLp.toLp 2 y ∈ Metric.closedBall x₀ r_t := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt (sub_nonneg.2 hu.2.le)]
        have := hy'.2.2.2
        rw [hw_eq] at this
        linarith
      exact (Real.norm_eq_abs _ ▸ hM_t _ hy_cb).trans (le_max_left _ _)
  let Mw : ℝ → ℝ := fun t ↦
    sSup {s : ℝ | ∃ y : Fin n → ℝ, Fin.append ![t] y ∈ A_w ∧ s = |φ (WithLp.toLp 2 y)|}
  have hMw_def : D.IsDefinableFun U_w (fun u ↦ Mw (u 0)) := by
    refine (hφ_def_B'.sSup_append hA_w_def hB'_def (fun _ hw ↦ hw.2.2.1)
      hU_w_def hne_w hbdd_w).congr fun u _ ↦ ?_
    have hu_eq : ![u 0] = u := funext fun i ↦ by fin_cases i; rfl
    dsimp only [Mw]
    rw [hu_eq]
  have hMw_sa : TauCeti.IsUnarySemialgebraicOn Mw (Set.Ioo 0 (r ^ 2)) :=
    Real.OMinimalStructure.isUnarySemialgebraicOn_of_isDefinableFun hMw_def
  have hIoo_nhds : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) (r ^ 2) :=
    Ioo_mem_nhdsGT (pow_pos hr 2)
  by_cases hMw0 : Mw =ᶠ[𝓝[>] 0] 0
  · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hMw0
    let r₁ : ℝ := Real.sqrt (max (r ^ 2 - min (δ / 2) (r ^ 2 / 2)) 0)
    have hr₁_lt : r₁ < r := by
      rw [Real.sqrt_lt' hr, max_lt_iff]
      exact ⟨sub_lt_self _ (lt_min (half_pos hδ) (half_pos (pow_pos hr 2))), pow_pos hr 2⟩
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
      (hφ_cont.mono (Metric.closedBall_subset_ball hr₁_lt))
    refine ⟨0, max M₁ 1, by positivity, fun x hx ↦ ?_⟩
    rw [pow_zero, one_mul]
    by_cases hwx : w x < min (δ / 2) (r ^ 2 / 2)
    · have hw_mem : w x ∈ Set.Ioo 0 δ :=
        ⟨hw_pos x hx, hwx.trans_le (le_trans (min_le_left _ _) (half_lt_self hδ).le)⟩
      have hw_r2 : w x < r ^ 2 :=
        hwx.trans_le (le_trans (min_le_right _ _) (half_lt_self (pow_pos hr 2)).le)
      have hφx_le : |φ x| ≤ Mw (w x) := le_csSup (hbdd_w ![w x] ⟨hw_mem.1, hw_r2⟩)
        ⟨WithLp.ofLp x, (hA_w_iff ![w x] _).2 ⟨hw_mem.1, hw_r2,
          by simpa only [B', Set.mem_preimage, WithLp.toLp_ofLp] using hx,
          by simp [WithLp.toLp_ofLp]⟩,
          by simp only [WithLp.toLp_ofLp]⟩
      rw [hsub hw_mem] at hφx_le
      exact hφx_le.trans (by positivity)
    · push Not at hwx
      have hx_cb : x ∈ Metric.closedBall x₀ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt (le_max_right _ _)]
        refine (le_max_left _ _).trans' ?_
        rw [hw_eq] at hwx; linarith
      exact (Real.norm_eq_abs _ ▸ hM₁ x hx_cb).trans (le_max_left M₁ 1)
  · let q := TauCeti.semialgebraicOrderRight hMw_sa hIoo_nhds hMw0
    obtain ⟨c, hc_ne, htend⟩ := TauCeti.semialgebraicOrderRight_spec hMw_sa hIoo_nhds hMw0
    have hMw_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, |Mw t| ≤ (|c| + 1) * t ^ (q : ℝ) := by
      filter_upwards [htend.abs.eventually (ge_mem_nhds (lt_add_one |c|)),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hMw_ev
    let δ₀ : ℝ := min δ (min (r ^ 2 / 2) 1)
    have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min (half_pos (pow_pos hr 2)) one_pos)
    let k_exp : ℕ := if (0 : ℝ) ≤ q then 0 else Nat.ceil (-(q : ℝ))
    have hk_ge : -(k_exp : ℝ) ≤ (q : ℝ) := by
      dsimp only [k_exp]
      split_ifs with hq
      · simp [hq]
      · have := Nat.le_ceil (-(q : ℝ)); linarith
    let r₁ : ℝ := Real.sqrt (r ^ 2 - δ₀)
    have hr₁_lt : r₁ < r := by
      rw [Real.sqrt_lt' hr, sub_lt_self_iff]; exact hδ₀
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
      (hφ_cont.mono (Metric.closedBall_subset_ball hr₁_lt))
    let C_hi : ℝ := max M₁ 0 * max (r ^ 2) 1 ^ k_exp
    refine ⟨k_exp, max (|c| + 1) C_hi + 1, by positivity, fun x hx ↦ ?_⟩
    rw [← hw_eq x]
    have hwx_pos : 0 < w x := hw_pos x hx
    have hwx_le : w x ≤ r ^ 2 := by
      rw [hw_eq]; linarith [sq_nonneg ‖x - x₀‖]
    by_cases hwx_small : w x < δ₀
    · have hwx_le1 : w x ≤ 1 := hwx_small.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hwx_r2 : w x < r ^ 2 :=
        lt_of_le_of_lt (hwx_small.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (half_lt_self (pow_pos hr 2))
      have hwx_Ioo : w x ∈ Set.Ioo 0 δ := ⟨hwx_pos, hwx_small.trans_le (min_le_left _ _)⟩
      have hφx_le : |φ x| ≤ |Mw (w x)| := (le_csSup (hbdd_w ![w x] ⟨hwx_pos, hwx_r2⟩)
        ⟨WithLp.ofLp x, (hA_w_iff ![w x] _).2 ⟨hwx_pos, hwx_r2,
          by simpa only [B', Set.mem_preimage, WithLp.toLp_ofLp] using hx,
          by simp [WithLp.toLp_ofLp]⟩,
          by simp only [WithLp.toLp_ofLp]⟩).trans (le_abs_self _)
      have hpow_le : w x ^ (k_exp : ℝ) * w x ^ (q : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hwx_pos]
        exact Real.rpow_le_one hwx_pos.le hwx_le1 (by linarith)
      calc w x ^ k_exp * |φ x|
          ≤ w x ^ k_exp * ((|c| + 1) * w x ^ (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (hφx_le.trans (hsub hwx_Ioo)) (pow_nonneg hwx_pos.le _)
        _ = (|c| + 1) * (w x ^ (k_exp : ℝ) * w x ^ (q : ℝ)) := by
            rw [Real.rpow_natCast]; ring
        _ ≤ |c| + 1 := mul_le_of_le_one_right (by positivity) hpow_le
        _ ≤ max (|c| + 1) C_hi + 1 := (le_max_left _ _).trans (lt_add_one _).le
    · push Not at hwx_small
      have hx_cb : x ∈ Metric.closedBall x₀ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt (by
            have : δ₀ ≤ r ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith [pow_pos hr 2])]
        rw [hw_eq] at hwx_small; linarith
      have hwx_pow_le : w x ^ k_exp ≤ max (r ^ 2) 1 ^ k_exp :=
        pow_le_pow_left₀ hwx_pos.le (hwx_le.trans (le_max_left _ _)) k_exp
      calc w x ^ k_exp * |φ x|
          ≤ max (r ^ 2) 1 ^ k_exp * max M₁ 0 :=
            mul_le_mul hwx_pow_le ((Real.norm_eq_abs _ ▸ hM₁ x hx_cb).trans (le_max_left _ _))
              (abs_nonneg _) (by positivity)
        _ = C_hi := by ring
        _ ≤ max (|c| + 1) C_hi + 1 := (le_max_right _ _).trans (lt_add_one _).le

private lemma continuousOn_weight_mul_ext {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {w φ g : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : Continuous w)
    (hw_eq : ∀ x, w x = r ^ 2 - ‖x - x₀‖ ^ 2) (hφ_cont : ContinuousOn φ (Metric.ball x₀ r))
    {k : ℕ} {C : ℝ} (hC : 0 < C)
    (h_growth : ∀ x ∈ Metric.ball x₀ r, w x ^ k * |φ x| ≤ C)
    (hg_in : ∀ x ∈ Metric.ball x₀ r, g x = w x ^ (k + 1) * φ x)
    (hg_out : ∀ x ∉ Metric.ball x₀ r, g x = 0) :
    ContinuousOn g (Metric.closedBall x₀ r) := by
  let m : ℕ := k + 1
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ r
  have hw_nonneg : ∀ x ∈ K, 0 ≤ w x := fun x hx ↦ by
    rw [hw_eq, sub_nonneg, sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hr]
    simpa only [K, Metric.mem_closedBall, dist_eq_norm] using hx
  have hw_zero_of_not_ball : ∀ x ∈ K, x ∉ Metric.ball x₀ r → w x = 0 := fun x hx hnot ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    rw [hw_eq, le_antisymm hx hnot, sub_self]
  intro x hx
  by_cases hxb : x ∈ Metric.ball x₀ r
  · have hf_at : ContinuousWithinAt (fun y ↦ w y ^ m * φ y) K x :=
      ((hw_cont.continuousAt.pow m).mul
        ((hφ_cont x hxb).continuousAt (Metric.isOpen_ball.mem_nhds hxb))).continuousWithinAt
    have hev : ∀ᶠ y in 𝓝[K] x, g y = w y ^ m * φ y := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxb)] with y hy
      exact hg_in y hy
    exact hf_at.congr_of_eventuallyEq hev (hg_in x hxb)
  · have hwx0 : w x = 0 := hw_zero_of_not_ball x hx hxb
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx, Metric.continuousAt_iff]
    intro ε hε
    have hw_cat : ContinuousAt (fun y : K ↦ w y.1) ⟨x, hx⟩ :=
      (hw_cont.comp continuous_subtype_val).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hw_cat (ε / C) (div_pos hε hC)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hwy_lt : w y.1 < ε / C := by
      have hd := hball hy
      rw [Real.dist_eq, hwx0, sub_zero, abs_of_nonneg (hw_nonneg y.1 y.2)] at hd
      exact hd
    rw [Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq, hg_out x hxb, sub_zero]
    by_cases hyb : y.1 ∈ Metric.ball x₀ r
    · calc |g y.1|
          = w y.1 * (w y.1 ^ k * |φ y.1|) := by
            rw [hg_in y.1 hyb, abs_mul, abs_pow,
              abs_of_nonneg (hw_nonneg y.1 y.2), pow_succ']
            ring
        _ ≤ w y.1 * C := mul_le_mul_of_nonneg_left (h_growth y.1 hyb) (hw_nonneg y.1 y.2)
        _ < (ε / C) * C := mul_lt_mul_of_pos_right hwy_lt hC
        _ = ε := div_mul_cancel₀ ε hC.ne'
    · simp [hg_out y.1 hyb, hε]

/-- **Open-Ball Semialgebraic Factorization** (`BCR` Theorem 2.6.6 on an open ball): if `r > 0`,
`f, g` are continuous and semialgebraic on `Metric.ball x₀ r`, and `g x = 0 → f x = 0` on
`Metric.ball x₀ r`, then there exist `N : ℕ`, `0 < N`, and a continuous semialgebraic function `h`
on `Metric.ball x₀ r` such that `f x ^ N = h x * g x` for all `x ∈ Metric.ball x₀ r`. -/
theorem exists_pow_eq_continuous_semialgebraic_mul_of_ball {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ r))
    (hg_cont : ContinuousOn g (Metric.ball x₀ r))
    (hf_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' Metric.ball x₀ r))
    (hg_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ g (WithLp.toLp 2 y))
      (WithLp.toLp 2 ⁻¹' Metric.ball x₀ r))
    (hz : ∀ x ∈ Metric.ball x₀ r, g x = 0 → f x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn h (Metric.ball x₀ r) ∧
      TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ h (WithLp.toLp 2 y))
        (WithLp.toLp 2 ⁻¹' Metric.ball x₀ r) ∧
      ∀ x ∈ Metric.ball x₀ r, f x ^ N = h x * g x := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ r
  let K' : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' K
  let B' : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' Metric.ball x₀ r
  have hKc : IsCompact K := isCompact_closedBall x₀ r
  have hK'_sa : TauCeti.IsSemialgebraic K' := TauCeti.isSemialgebraic_preimage_toLp_closedBall x₀ r
  have hB'_sa : TauCeti.IsSemialgebraic B' := TauCeti.isSemialgebraic_preimage_toLp_ball x₀ r
  let wPoly : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (r ^ 2) - ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x₀ i)) ^ 2
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ MvPolynomial.eval (WithLp.ofLp x) wPoly
  have hw_eq : ∀ x : EuclideanSpace ℝ (Fin n), w x = r ^ 2 - ‖x - x₀‖ ^ 2 := fun x ↦ by
    simp only [w, wPoly, map_sub, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  have hw_pos : ∀ x ∈ Metric.ball x₀ r, 0 < w x := fun x hx ↦ by
    rw [hw_eq, sub_pos, sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hr]
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hw_cont : Continuous w :=
    (MvPolynomial.continuous_eval wPoly).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).continuous
  have hw_sa_B' : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ w (WithLp.toLp 2 y)) B' := by
    simpa [w] using (TauCeti.isSemialgebraicOn_eval (fun (_ : Unit) ↦ wPoly) hB'_sa)
  obtain ⟨k_f, C_f, hC_f, hgf⟩ := exists_pow_weight_bound_ball x₀ hr hf_cont hf_sa
  obtain ⟨k_g, C_g, hC_g, hgg⟩ := exists_pow_weight_bound_ball x₀ hr hg_cont hg_sa
  let m_f : ℕ := k_f + 1
  let m_g : ℕ := k_g + 1
  let fTilde : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ Metric.ball x₀ r then w x ^ m_f * f x else 0
  let gTilde : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ Metric.ball x₀ r then w x ^ m_g * g x else 0
  have hfT_cont : ContinuousOn fTilde K :=
    continuousOn_weight_mul_ext x₀ hr hw_cont hw_eq hf_cont hC_f
      (by simpa only [hw_eq] using hgf)
      (fun _ hx ↦ ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hx))
      (fun _ hx ↦ ite_eq_right_iff.2 fun hin ↦ False.elim (hx hin))
  have hgT_cont : ContinuousOn gTilde K :=
    continuousOn_weight_mul_ext x₀ hr hw_cont hw_eq hg_cont hC_g
      (by simpa only [hw_eq] using hgg)
      (fun _ hx ↦ ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hx))
      (fun _ hx ↦ ite_eq_right_iff.2 fun hin ↦ False.elim (hx hin))
  have h_glue_sa : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ} (m : ℕ),
      TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ φ (WithLp.toLp 2 y)) B' →
      TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦
        if WithLp.toLp 2 y ∈ Metric.ball x₀ r then w (WithLp.toLp 2 y) ^ m * φ (WithLp.toLp 2 y)
        else 0) K' := fun {φ} m hφ_sa ↦ by
    have hKB' : K' ∩ B' = B' := Set.inter_eq_right.2 fun _ hy ↦ Metric.ball_subset_closedBall hy
    have hmul : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦
        w (WithLp.toLp 2 y) ^ m * φ (WithLp.toLp 2 y)) (K' ∩ B') := by
      rw [hKB']
      exact (isSemialgebraicOn_pow hw_sa_B' m).mul hφ_sa
    exact hmul.glue (TauCeti.isSemialgebraicOn_const (fun _ : Unit ↦ (0 : ℝ))
      (hK'_sa.sdiff hB'_sa))
      (fun y hy ↦ funext fun _ ↦ by
        have hyb : WithLp.toLp 2 y ∈ Metric.ball x₀ r := hy.2
        simp [hyb])
      (fun y hy ↦ funext fun _ ↦ by
        have hyb : WithLp.toLp 2 y ∉ Metric.ball x₀ r := hy.2
        simp [hyb])
  have hfT_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ fTilde (WithLp.toLp 2 y)) K' :=
    h_glue_sa m_f hf_sa
  have hgT_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ gTilde (WithLp.toLp 2 y)) K' :=
    h_glue_sa m_g hg_sa
  have hzT : ∀ x ∈ K, gTilde x = 0 → fTilde x = 0 := fun x _ hgx ↦ by
    by_cases hxb : x ∈ Metric.ball x₀ r
    · simp only [gTilde, hxb, ↓reduceIte, mul_eq_zero] at hgx
      rcases hgx with hwp | hgx0
      · exact False.elim ((pow_pos (hw_pos x hxb) m_g).ne' hwp)
      · simp only [fTilde, hxb, ↓reduceIte, hz x hxb hgx0, mul_zero]
    · simp only [fTilde, hxb, ↓reduceIte]
  obtain ⟨N, hN, h_c, hh_c_cont, hh_c_sa, hh_c_eq⟩ :=
    exists_pow_eq_continuous_semialgebraic_mul_of_isCompact hKc hfT_cont hgT_cont hfT_sa hgT_sa hzT
  let h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if w x ^ (N * m_f) = 0 then 0 else h_c x * w x ^ m_g / w x ^ (N * m_f)
  have hh_cont : ContinuousOn h (Metric.ball x₀ r) := by
    have hh_c_B : ContinuousOn h_c (Metric.ball x₀ r) :=
      hh_c_cont.mono Metric.ball_subset_closedBall
    have hw_B : ContinuousOn w (Metric.ball x₀ r) := hw_cont.continuousOn
    have hq_cont : ContinuousOn (fun x ↦ h_c x * w x ^ m_g / w x ^ (N * m_f))
        (Metric.ball x₀ r) :=
      (hh_c_B.mul (hw_B.pow m_g)).div (hw_B.pow (N * m_f))
        fun x hx ↦ (pow_pos (hw_pos x hx) (N * m_f)).ne'
    exact hq_cont.congr fun x hx ↦ by
      simp only [h, (pow_pos (hw_pos x hx) (N * m_f)).ne', ↓reduceIte]
  have hh_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ h (WithLp.toLp 2 y)) B' := by
    have hh_c_B' : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ h_c (WithLp.toLp 2 y)) B' :=
      hh_c_sa.mono hB'_sa fun _ hy ↦ Metric.ball_subset_closedBall hy
    have hnum := hh_c_B'.mul (isSemialgebraicOn_pow hw_sa_B' m_g)
    have hden := isSemialgebraicOn_pow hw_sa_B' (N * m_f)
    simpa [h] using hnum.div₀ hden
  refine ⟨N, hN, h, hh_cont, hh_sa, fun x hx ↦ ?_⟩
  have hwp_pos : 0 < w x ^ (N * m_f) := pow_pos (hw_pos x hx) (N * m_f)
  have heq := hh_c_eq x (Metric.ball_subset_closedBall hx)
  simp only [fTilde, gTilde, hx, ↓reduceIte, mul_pow, ← pow_mul] at heq
  rw [show h x = h_c x * w x ^ m_g / w x ^ (N * m_f) by
    simp only [h, hwp_pos.ne', ↓reduceIte]]
  rw [mul_comm (m_f) N] at heq
  calc f x ^ N = (w x ^ (N * m_f) * f x ^ N) / w x ^ (N * m_f) := by
        rw [mul_div_cancel_left₀ _ hwp_pos.ne']
    _ = (h_c x * (w x ^ m_g * g x)) / w x ^ (N * m_f) := by rw [heq]
    _ = (h_c x * w x ^ m_g / w x ^ (N * m_f)) * g x := by ring

end SemialgebraicComparison

end EuclideanSpace
