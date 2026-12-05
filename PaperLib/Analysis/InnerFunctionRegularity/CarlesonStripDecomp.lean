module

public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.InnerFunctionRegularity.PolarGreenIdentity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Carleson Strip Decomposition and Telescoping Boundary-Integral Estimate

Decomposes a Carleson square `Complex.garnettCarlesonSquare θ₀ h` minus a finite angularly
disjoint family of sub-squares into horizontal and vertical polar boundary segments (`GarnettSeg`),
and proves the telescoping Green boundary-integral bound
`Complex.green_boundary_bound_garnettCarlesonDiff`.

## Main declarations

- `Complex.disjoint_Ioo_of_disjoint_garnettCarlesonSquare`
- `Complex.GarnettSeg`
- `Complex.garnettAdjPairs`
- `Complex.garnettCarlesonSegs`
- `Complex.exists_garnettCarlesonStrips`
- `Complex.green_strips_log_bound_garnett`
- `Complex.green_strips_up_bound_garnett`
- `Complex.green_boundary_bound_garnettCarlesonDiff`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma intervalIntegrable_norm_f_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun θ ↦ ‖f (pcirc r θ)‖ ^ 2) volume a b :=
  ((continuous_norm.comp_continuousOn (hf.continuousOn.comp
    (by fun_prop : Continuous fun θ : ℝ ↦ pcirc r θ).continuousOn fun θ _ ↦
      pcirc_mem_ball hr0 hr1 θ)).pow 2).intervalIntegrable

private lemma intervalIntegrable_log_deriv_rad {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    IntervalIntegrable (fun r ↦ Real.log (1 / r) * ‖deriv f (pcirc r θ)‖) volume r₁ r₂ :=
  ((ContinuousOn.log (continuousOn_const.div continuousOn_id
      fun _ (hr : _ ∈ Icc r₁ r₂) ↦ (hr₁.trans_le hr.1).ne')
    fun _ (hr : _ ∈ Icc r₁ r₂) ↦ (div_pos one_pos (hr₁.trans_le hr.1)).ne').mul
    (continuous_norm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ ↦ pcirc r θ).continuousOn
      fun _ (hr : _ ∈ Icc r₁ r₂) ↦
        pcirc_mem_ball (hr₁.trans_le hr.1).le (hr.2.trans_lt hr₂) θ))).intervalIntegrable_of_Icc
    hr₁₂

private lemma intervalIntegrable_log_deriv_ang {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r θ₁ θ₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun θ ↦ Real.log (1 / r) * ‖deriv f (pcirc r θ)‖) volume θ₁ θ₂ :=
  (continuousOn_const.mul (continuous_norm.comp_continuousOn
    ((hf.deriv isOpen_ball).continuousOn.comp
      (by fun_prop : Continuous fun θ : ℝ ↦ pcirc r θ).continuousOn fun θ _ ↦
        pcirc_mem_ball hr0 hr1 θ))).intervalIntegrable

private lemma list_sum_map_le {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {L : List α} {f g : α → M} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => exact add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x ↦ c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_filter_split {α : Type*} (L : List α) (p : α → Bool) (f : α → ℝ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun x ↦ !p x).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p x <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, List.map_cons, List.sum_cons, ih] <;> ring

private lemma list_sum_map_ite_eq_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (L.map fun x ↦ if P x then f x else 0).sum = ((L.filter fun x ↦ decide (P x)).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hx : P x <;> simp [hx, ih]

/-- Adjacent consecutive pairs of a list. -/
@[expose] def garnettAdjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: garnettAdjPairs (b :: t)

@[simp] lemma garnettAdjPairs_nil {α : Type*} : garnettAdjPairs ([] : List α) = [] := rfl

@[simp] lemma garnettAdjPairs_singleton {α : Type*} (a : α) : garnettAdjPairs [a] = [] := rfl

@[simp] lemma garnettAdjPairs_cons_cons {α : Type*} (a b : α) (t : List α) :
    garnettAdjPairs (a :: b :: t) = (a, b) :: garnettAdjPairs (b :: t) := rfl

/-- Both entries of any adjacent pair in `garnettAdjPairs L` belong to `L`. -/
lemma mem_of_mem_garnettAdjPairs {α : Type*} {L : List α} {p : α × α}
    (hp : p ∈ garnettAdjPairs L) : p.1 ∈ L ∧ p.2 ∈ L := by
  induction L with
  | nil => simp [garnettAdjPairs] at hp
  | cons a t ih =>
    cases t with
    | nil => simp [garnettAdjPairs] at hp
    | cons b u =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := ih hp'; exact ⟨by simp [h1], by simp [h2]⟩

private lemma list_sum_adjPairs_le {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (L : List α) (fL fR : α → M)
    (hnn : ∀ x ∈ L, 0 ≤ fL x ∧ 0 ≤ fR x) :
    ((garnettAdjPairs L).map fun p ↦ fR p.1 + fL p.2).sum ≤ (L.map fun x ↦ fL x + fR x).sum := by
  have hstr : ∀ (x : α) (xs : List α), (∀ y ∈ x :: xs, 0 ≤ fL y ∧ 0 ≤ fR y) →
      ((garnettAdjPairs (x :: xs)).map fun p ↦ fR p.1 + fL p.2).sum + fL x ≤
        ((x :: xs).map fun y ↦ fL y + fR y).sum := fun x xs ↦ by
    induction xs generalizing x with
    | nil =>
      intro h
      simp only [garnettAdjPairs, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
        zero_add, add_zero]
      exact le_add_of_nonneg_right (h x (by simp)).2
    | cons y ys ih =>
      intro h; have ih' := ih y fun z hz ↦ h z (by simp [hz])
      simp only [garnettAdjPairs, List.map_cons, List.sum_cons] at ih' ⊢
      rw [show fR x + fL y + ((garnettAdjPairs (y :: ys)).map fun p ↦ fR p.1 + fL p.2).sum +
          fL x =
        fL x + fR x + (((garnettAdjPairs (y :: ys)).map fun p ↦ fR p.1 + fL p.2).sum + fL y)
          by ac_rfl]
      exact add_le_add_right ih' _
  cases L with
  | nil => simp [garnettAdjPairs]
  | cons x xs => exact (le_add_of_nonneg_right (hnn x (by simp)).1).trans (hstr x xs hnn)

/-- Disjoint Carleson squares with $h_1 \in (0, 1]$ and $h_2 > 0$ have disjoint open angular
intervals. -/
lemma disjoint_Ioo_of_disjoint_garnettCarlesonSquare {θ₁ h₁ θ₂ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ 1) (hh₂ : 0 < h₂)
    (hd : Disjoint (garnettCarlesonSquare θ₁ h₁) (garnettCarlesonSquare θ₂ h₂)) :
    Disjoint (Ioo θ₁ (θ₁ + h₁)) (Ioo θ₂ (θ₂ + h₂)) := by
  rw [Set.disjoint_left]; intro θ hθ₁ hθ₂
  have := min_le_left h₁ h₂; have := min_le_right h₁ h₂; have := lt_min hh₁ hh₂
  exact Set.disjoint_left.mp hd
    (mul_exp_mem_garnettCarlesonSquare (r := 1 - min h₁ h₂ / 2)
      (by linarith) (by linarith) (by linarith) ⟨hθ₁.1.le, hθ₁.2.le⟩)
    (mul_exp_mem_garnettCarlesonSquare (r := 1 - min h₁ h₂ / 2)
      (by linarith) (by linarith) (by linarith) ⟨hθ₂.1.le, hθ₂.2.le⟩)

/-- Oriented polar boundary segment (circular horizontal arc or radial vertical segment) for
Carleson strip Green estimates. -/
inductive GarnettSeg
  | horiz (r a b : ℝ) : GarnettSeg
  | vert (θ r₁ r₂ : ℝ) : GarnettSeg

namespace GarnettSeg

/-- Lower parameter endpoint of a `GarnettSeg` segment. -/
@[expose] def lo : GarnettSeg → ℝ
  | .horiz _ a _ => a
  | .vert _ r₁ _ => r₁

/-- Upper parameter endpoint of a `GarnettSeg` segment. -/
@[expose] def hi : GarnettSeg → ℝ
  | .horiz _ _ b => b
  | .vert _ _ r₂ => r₂

/-- Parametric point $r e^{i\theta}$ along a `GarnettSeg` segment. -/
@[expose] noncomputable def pt : GarnettSeg → ℝ → ℂ
  | .horiz r _ _ => fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  | .vert θ _ _ => fun r ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Parameter length `s.hi - s.lo` of a `GarnettSeg` segment. -/
@[expose] def len (s : GarnettSeg) : ℝ := s.hi - s.lo

/-- Logarithmic boundary-flux integral $\int \log(1/\|z\|)\|f'(z)\|\,dt$ along a segment. -/
@[expose] noncomputable def logInt (f : ℂ → ℂ) (s : GarnettSeg) : ℝ :=
  ∫ t in s.lo..s.hi, Real.log (1 / ‖s.pt t‖) * ‖deriv f (s.pt t)‖

/-- Boundary-distance derivative integral $\int (1 - \|z\|)\|f'(z)\|\,dt$ along a segment. -/
@[expose] noncomputable def bInt (f : ℂ → ℂ) (s : GarnettSeg) : ℝ :=
  ∫ t in s.lo..s.hi, (1 - ‖s.pt t‖) * ‖deriv f (s.pt t)‖

/-- Squared boundary-distance derivative integral $\int (1 - \|z\|)^2\|f'(z)\|^2\,dt$ along a
segment. -/
@[expose] noncomputable def bSq (f : ℂ → ℂ) (s : GarnettSeg) : ℝ :=
  ∫ t in s.lo..s.hi, (1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2

@[simp] lemma lo_horiz (r a b : ℝ) : (horiz r a b).lo = a := rfl

@[simp] lemma lo_vert (θ r₁ r₂ : ℝ) : (vert θ r₁ r₂).lo = r₁ := rfl

@[simp] lemma hi_horiz (r a b : ℝ) : (horiz r a b).hi = b := rfl

@[simp] lemma hi_vert (θ r₁ r₂ : ℝ) : (vert θ r₁ r₂).hi = r₂ := rfl

@[simp] lemma pt_horiz (r a b θ : ℝ) :
    (horiz r a b).pt θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp] lemma pt_vert (θ r₁ r₂ r : ℝ) :
    (vert θ r₁ r₂).pt r = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

lemma len_def (s : GarnettSeg) : s.len = s.hi - s.lo := rfl

lemma logInt_def (f : ℂ → ℂ) (s : GarnettSeg) :
    s.logInt f = ∫ t in s.lo..s.hi, Real.log (1 / ‖s.pt t‖) * ‖deriv f (s.pt t)‖ := rfl

lemma bInt_def (f : ℂ → ℂ) (s : GarnettSeg) :
    s.bInt f = ∫ t in s.lo..s.hi, (1 - ‖s.pt t‖) * ‖deriv f (s.pt t)‖ := rfl

lemma bSq_def (f : ℂ → ℂ) (s : GarnettSeg) :
    s.bSq f = ∫ t in s.lo..s.hi, (1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2 := rfl

lemma continuous_pt (s : GarnettSeg) : Continuous s.pt := by
  cases s <;> dsimp [pt] <;> fun_prop

lemma logInt_horiz (f : ℂ → ℂ) {r a b : ℝ} (hr : 0 ≤ r) :
    (horiz r a b).logInt f = ∫ θ in a..b, Real.log (1 / r) *
      ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  simp only [logInt, lo, hi, pt, norm_pcirc hr]

lemma logInt_vert (f : ℂ → ℂ) {θ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    (vert θ r₁ r₂).logInt f = ∫ r in r₁..r₂, Real.log (1 / r) *
      ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  dsimp only [logInt, lo, hi]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le h₁₂] at hr; simp only [pt, norm_pcirc (hr₁.trans hr.1)]

/-- On a segment staying in the annulus $1/2 \le \|z\| < 1$, the logarithmic boundary-flux
integral is at most twice the boundary-distance derivative integral. -/
lemma logInt_le_two_bInt {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (s : GarnettSeg) (hle : s.lo ≤ s.hi)
    (hsub : ∀ t ∈ Icc s.lo s.hi, 1 / 2 ≤ ‖s.pt t‖ ∧ ‖s.pt t‖ < 1) :
    s.logInt f ≤ 2 * s.bInt f := by
  dsimp [logInt, bInt]; rw [← intervalIntegral.integral_const_mul]
  have hnc : ContinuousOn (fun t ↦ ‖s.pt t‖) (Icc s.lo s.hi) :=
    (continuous_norm.comp (continuous_pt s)).continuousOn
  have hdc : ContinuousOn (fun t ↦ ‖deriv f (s.pt t)‖) (Icc s.lo s.hi) :=
    continuous_norm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.comp
      (continuous_pt s).continuousOn fun t ht ↦ mem_ball_zero_iff.mpr (hsub t ht).2)
  have hlogc : ContinuousOn (fun t ↦ Real.log (1 / ‖s.pt t‖)) (Icc s.lo s.hi) :=
    ContinuousOn.log (continuousOn_const.div hnc fun t ht ↦ by linarith [(hsub t ht).1])
      fun t ht ↦ (div_pos one_pos (by linarith [(hsub t ht).1] : (0 : ℝ) < ‖s.pt t‖)).ne'
  refine intervalIntegral.integral_mono_on hle ((hlogc.mul hdc).intervalIntegrable_of_Icc hle)
    ((continuousOn_const.mul ((continuousOn_const.sub hnc).mul hdc)).intervalIntegrable_of_Icc hle)
    fun t ht ↦ ?_
  have hpos : (0 : ℝ) < ‖s.pt t‖ := by linarith [(hsub t ht).1]
  have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
  have h2 : (1 / ‖s.pt t‖ - 1) * ‖s.pt t‖ = 1 - ‖s.pt t‖ := by field_simp [hpos.ne']
  have h3 : 0 ≤ 1 / ‖s.pt t‖ - 1 := sub_nonneg.mpr ((one_le_div hpos).mpr (hsub t ht).2.le)
  have h4 : Real.log (1 / ‖s.pt t‖) ≤ 2 * (1 - ‖s.pt t‖) := by nlinarith [(hsub t ht).1]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv f (s.pt t)))

end GarnettSeg

/-- Boundary segments of the strip decomposition for a Carleson square minus sub-squares. -/
@[expose] noncomputable def garnettCarlesonSegs (θ₀ h R : ℝ) (S : List (ℝ × ℝ × ℝ))
    (hne : S ≠ []) : List GarnettSeg :=
  .horiz (1 - h) θ₀ (θ₀ + h) :: .vert θ₀ (1 - h) (S.head hne).2.2 ::
  .vert (θ₀ + h) (1 - h) (S.getLast hne).2.2 ::
  (((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ .horiz s.2.2 s.1 s.2.1) ++
    ((garnettAdjPairs S).map fun p ↦ .vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)))

lemma garnettCarlesonSegs_def (θ₀ h R : ℝ) (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ []) :
    garnettCarlesonSegs θ₀ h R S hne =
      .horiz (1 - h) θ₀ (θ₀ + h) :: .vert θ₀ (1 - h) (S.head hne).2.2 ::
      .vert (θ₀ + h) (1 - h) (S.getLast hne).2.2 ::
      (((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ .horiz s.2.2 s.1 s.2.1) ++
        ((garnettAdjPairs S).map fun p ↦
          .vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2))) := rfl

private lemma pairwise_le_of_sorted_disjoint_Ioo {L : List (ℝ × ℝ)}
    (hsort : L.Pairwise (fun p q ↦ p.1 ≤ q.1))
    (hdisj : L.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)))
    (hlt : ∀ p ∈ L, p.1 < p.2) : L.Pairwise (fun p q ↦ p.2 ≤ q.1) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hsort hdisj ⊢
    refine ⟨fun q hq ↦ ?_, ih hsort.2 hdisj.2 fun r hr ↦ hlt r (by simp [hr])⟩
    rcases le_or_gt p.2 q.1 with hle | hgt
    · exact hle
    · have := hsort.1 q hq; have hqlt := hlt q (by simp [hq])
      have := lt_min hgt hqlt; have := min_le_left p.2 q.2; have := min_le_right p.2 q.2
      exact (Set.disjoint_left.mp (hdisj.1 q hq)
        (show (q.1 + min p.2 q.2) / 2 ∈ Ioo p.1 p.2 from ⟨by linarith, by linarith⟩)
        (show (q.1 + min p.2 q.2) / 2 ∈ Ioo q.1 q.2 from ⟨by linarith, by linarith⟩)).elim

private lemma sum_sub_telescope (g : ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) (rest : List (ℝ × ℝ × ℝ))
    (hadj : ∀ p ∈ garnettAdjPairs (a :: rest), p.1.2.1 = p.2.1) :
    ((a :: rest).map fun s ↦ g s.2.2 s.2.1 - g s.2.2 s.1).sum =
      -g a.2.2 a.1 + g ((a :: rest).getLast (List.cons_ne_nil _ _)).2.2
          ((a :: rest).getLast (List.cons_ne_nil _ _)).2.1 +
        ((garnettAdjPairs (a :: rest)).map fun p ↦ g p.1.2.2 p.1.2.1 - g p.2.2.2 p.1.2.1).sum := by
  induction rest generalizing a with
  | nil => simp [garnettAdjPairs]; ring
  | cons b t ih =>
    have hab : a.2.1 = b.1 := hadj (a, b) (by simp [garnettAdjPairs])
    have ih' := ih b fun p hp ↦ hadj p (by simp [garnettAdjPairs, hp])
    simp only [List.map_cons, List.sum_cons, garnettAdjPairs,
      List.getLast_cons (List.cons_ne_nil b t)]
    rw [show g b.2.2 b.2.1 - g b.2.2 b.1 + (t.map fun s ↦ g s.2.2 s.2.1 - g s.2.2 s.1).sum =
      ((b :: t).map fun s ↦ g s.2.2 s.2.1 - g s.2.2 s.1).sum from rfl, ih', hab]; ring

private noncomputable def buildStrips (curr θ_end R : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ × ℝ)
  | [] => if curr < θ_end then [(curr, θ_end, R)] else []
  | (a, b) :: rest =>
      let tail := (a, b, 1 - (b - a)) :: buildStrips b θ_end R rest
      if curr < a then (curr, a, R) :: tail else tail

private lemma buildStrips_spec (curr θ_end R : ℝ) (L : List (ℝ × ℝ)) (hce : curr ≤ θ_end)
    (hL : ∀ p ∈ L, curr ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ θ_end ∧ 1 - (p.2 - p.1) < R)
    (hch : L.Pairwise (fun p q ↦ p.2 ≤ q.1)) :
    let S := buildStrips curr θ_end R L
    (curr < θ_end → S ≠ []) ∧
    (∀ hne : S ≠ [], (S.head hne).1 = curr ∧ (S.getLast hne).2.1 = θ_end) ∧
    (∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1) ∧
    (∀ s ∈ S, curr ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ_end ∧ s.2.2 ≤ R ∧
      (((s.1, s.2.1) ∈ L ∧ s.2.2 = 1 - (s.2.1 - s.1)) ∨
        (s.2.2 = R ∧ ∀ p ∈ L, Disjoint (Ioo s.1 s.2.1) (Ioo p.1 p.2)))) ∧
    (S.map fun s ↦ s.2.1 - s.1).sum = θ_end - curr ∧
    (S.filter fun s ↦ decide (s.2.2 < R)).map (fun s ↦ (s.1, s.2.1)) = L ∧
    S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1) := by
  induction L generalizing curr with
  | nil =>
    dsimp only [buildStrips]; split_ifs with hlt
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨rfl, rfl⟩, by simp [garnettAdjPairs], fun s hs ↦ by
        simp only [List.mem_singleton] at hs; subst hs
        exact ⟨le_rfl, hlt, le_rfl, le_rfl, Or.inr ⟨rfl, by simp⟩⟩, by simp, by simp, by simp⟩
    · have heq := le_antisymm hce (not_lt.mp hlt)
      exact ⟨fun h ↦ (hlt h).elim, fun h ↦ (h rfl).elim, by simp [garnettAdjPairs], by simp,
        by simp [heq], by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩; have hp := hL (a, b) (by simp); have hch' := List.pairwise_cons.mp hch
    obtain ⟨hR_ne, hR_hl, hR_adj, hR_mem, hR_sum, hR_fil, hR_pw⟩ := ih b hp.2.2.1
      (fun q hq ↦ let h := hL q (by simp [hq]); ⟨hch'.1 q hq, h.2.1, h.2.2.1, h.2.2.2⟩) hch'.2
    let T := buildStrips b θ_end R rest
    have htl_last : (((a, b, 1 - (b - a)) :: T).getLast (List.cons_ne_nil _ _)).2.1 = θ_end := by
      cases hT : T with
      | nil => simpa using le_antisymm hp.2.2.1 (not_lt.mp fun hlt ↦ hR_ne hlt hT)
      | cons c cs =>
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        simpa [T, hT] using (hR_hl (by change T ≠ []; rw [hT]; simp)).2
    have htl_adj : ∀ q ∈ garnettAdjPairs ((a, b, 1 - (b - a)) :: T), q.1.2.1 = q.2.1 := by
      cases hT : T with
      | nil => simp [garnettAdjPairs]
      | cons c cs =>
        rintro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · simpa [T, hT] using (hR_hl (by change T ≠ []; rw [hT]; simp)).1.symm
        · exact hR_adj q (by change q ∈ garnettAdjPairs T; rwa [hT])
    have htl_mem : ∀ s ∈ (a, b, 1 - (b - a)) :: T,
        a ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ_end ∧ s.2.2 ≤ R ∧
        (((s.1, s.2.1) ∈ (a, b) :: rest ∧ s.2.2 = 1 - (s.2.1 - s.1)) ∨
          (s.2.2 = R ∧ ∀ q ∈ (a, b) :: rest, Disjoint (Ioo s.1 s.2.1) (Ioo q.1 q.2))) := by
      rintro s hs; rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨le_rfl, hp.2.1, hp.2.2.1, hp.2.2.2.le, Or.inl ⟨by simp, rfl⟩⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hR_mem s hs'
        refine ⟨hp.2.1.le.trans h1, h2, h3, h4, h5.elim (fun ⟨hm, hr⟩ ↦ Or.inl ⟨by simp [hm], hr⟩)
          fun ⟨hr, hd⟩ ↦ Or.inr ⟨hr, fun q hq ↦ (List.mem_cons.mp hq).elim
            (fun h ↦ h ▸ Set.disjoint_left.mpr fun _ x1 x2 ↦ by linarith [x1.1, x2.2]) (hd q)⟩⟩
    have htl_pw : ((a, b, 1 - (b - a)) :: T).Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1) :=
      List.pairwise_cons.mpr ⟨fun s hs ↦ (hR_mem s hs).1, hR_pw⟩
    have htl_fil : (((a, b, 1 - (b - a)) :: T).filter fun s ↦ decide (s.2.2 < R)).map
        (fun s ↦ (s.1, s.2.1)) = (a, b) :: rest := by simp [T, hp.2.2.2, hR_fil]
    dsimp only [buildStrips]; split_ifs with hca
    · refine ⟨fun _ ↦ by simp,
        fun _ ↦ ⟨rfl, by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact htl_last⟩,
        fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ by rw [h]) (htl_adj q), fun s hs ↦ ?_,
        by simp only [List.map_cons, List.sum_cons]; linarith [hR_sum],
        by simpa [List.filter_cons, T] using htl_fil,
        List.pairwise_cons.mpr ⟨fun s hs ↦ (htl_mem s hs).1, htl_pw⟩⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · refine ⟨le_rfl, hca, hp.2.1.le.trans hp.2.2.1, le_rfl, Or.inr ⟨rfl, fun q hq ↦ ?_⟩⟩
        have hqa : a ≤ q.1 := (List.mem_cons.mp hq).elim (fun h ↦ h ▸ le_rfl)
          fun hq' ↦ hp.2.1.le.trans (hch'.1 q hq')
        exact Set.disjoint_left.mpr fun _ x1 x2 ↦ by linarith [x1.2, x2.1]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := htl_mem s hs'; exact ⟨hca.le.trans h1, h2, h3, h4, h5⟩
    · have hca_eq := le_antisymm hp.1 (not_lt.mp hca)
      exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨hca_eq.symm, htl_last⟩, htl_adj, fun s hs ↦ by
          obtain ⟨h1, h2, h3, h4, h5⟩ := htl_mem s hs; exact ⟨hca_eq ▸ h1, h2, h3, h4, h5⟩,
        by simp only [List.map_cons, List.sum_cons]; linarith [hR_sum, hca_eq], htl_fil, htl_pw⟩

private lemma sum_intervalIntegral_chain (φ : ℝ → ℝ) (a b : ℝ) (S : List (ℝ × ℝ × ℝ))
    (hne : S ≠ []) (hcont : ContinuousOn φ (Icc a b))
    (hhead : (S.head hne).1 = a) (hlast : (S.getLast hne).2.1 = b)
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hmem : ∀ s ∈ S, a ≤ s.1 ∧ s.1 ≤ s.2.1 ∧ s.2.1 ≤ b)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1)) :
    (S.map fun s ↦ ∫ θ in s.1..s.2.1, φ θ).sum = ∫ θ in a..b, φ θ := by
  induction S generalizing a with
  | nil => exact (hne rfl).elim
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons] at hhead; simp only [List.getLast_singleton] at hlast
      simp [hhead, hlast]
    | cons t ts =>
      simp only [List.head_cons] at hhead
      have hst : s.2.1 = t.1 := hadj (s, t) (by simp [garnettAdjPairs])
      have hs := hmem s (by simp); have hpw' := List.pairwise_cons.mp hpw
      have ih' := ih t.1 (List.cons_ne_nil _ _)
        (hcont.mono (Icc_subset_Icc (hhead ▸ hs.2.1.trans_eq hst) le_rfl)) rfl
        (by simpa [List.getLast_cons (List.cons_ne_nil t ts)] using hlast)
        (fun p hp ↦ hadj p (by simp [garnettAdjPairs, hp]))
        (fun u hu ↦ ⟨hst ▸ hpw'.1 u hu, (hmem u (by simp [hu])).2.1, (hmem u (by simp [hu])).2.2⟩)
        hpw'.2
      simp only [List.map_cons, List.sum_cons]
      rw [show (∫ θ in t.1..t.2.1, φ θ) + (ts.map fun s ↦ ∫ θ in s.1..s.2.1, φ θ).sum =
        ((t :: ts).map fun s ↦ ∫ θ in s.1..s.2.1, φ θ).sum from rfl, ih', ← hst, hhead]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (uIcc_of_le (hhead ▸ hs.2.1) ▸
          Icc_subset_Icc le_rfl hs.2.2)).intervalIntegrable)
        ((hcont.mono (uIcc_of_le hs.2.2 ▸
          Icc_subset_Icc (hs.1.trans hs.2.1) le_rfl)).intervalIntegrable)

/-- Existence of a partition of $[\theta_0, \theta_0 + h]$ into adjacent Carleson strips
separating a finite family of angularly disjoint sub-squares from radius $R$. -/
lemma exists_garnettCarlesonStrips {θ₀ h R : ℝ} (hh0 : 0 < h) (hR_lo : 1 - h < R)
    {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k))) :
    ∃ (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ []),
      (S.head hne).1 = θ₀ ∧ (S.getLast hne).2.1 = θ₀ + h ∧
      (∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1) ∧
      S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1) ∧
      (∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R ∧
        ((∃ j ∈ F, s.1 = θ_sub j ∧ s.2.1 = θ_sub j + h_sub j ∧ s.2.2 = 1 - h_sub j) ∨
          (s.2.2 = R ∧ ∀ j ∈ F, Disjoint (Ioo s.1 s.2.1) (Ioo (θ_sub j) (θ_sub j + h_sub j))))) ∧
      (S.map fun s ↦ s.2.1 - s.1).sum = h ∧
      (∀ g : ℝ × ℝ → ℝ, ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ g (s.1, s.2.1)).sum =
        ∑ j ∈ F, g (θ_sub j, θ_sub j + h_sub j)) := by
  set raw : List (ℝ × ℝ) := F.toList.map fun j ↦ (θ_sub j, θ_sub j + h_sub j)
  set L : List (ℝ × ℝ) := raw.mergeSort (fun p q ↦ decide (p.1 ≤ q.1))
  have hperm : L.Perm raw := List.mergeSort_perm raw _
  have hL_sort : L.Pairwise (fun p q ↦ p.1 ≤ q.1) :=
    (List.pairwise_mergeSort (le := fun (p q : ℝ × ℝ) ↦ decide (p.1 ≤ q.1))
      (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by rcases le_total a.1 b.1 with h | h <;> simp [h]) raw).imp fun hpq ↦
      of_decide_eq_true hpq
  have hL_disj : L.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) :=
    (hperm.pairwise_iff fun h ↦ h.symm).mpr <| by
      rw [List.pairwise_map]
      exact F.nodup_toList.imp_of_mem fun hj hk hne ↦
        hdisj _ (Finset.mem_toList.mp hj) _ (Finset.mem_toList.mp hk) hne
  have hL_mem : ∀ p ∈ L, θ₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ θ₀ + h ∧ 1 - (p.2 - p.1) < R ∧
      p.2 - p.1 ≤ h / 2 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hperm.subset hp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsub j (Finset.mem_toList.mp hj)
    exact ⟨h3, by linarith, h4, by linarith, by linarith⟩
  set S := buildStrips θ₀ (θ₀ + h) R L
  obtain ⟨hS_ne, hS_hl, hS_adj, hS_mem, hS_sum, hS_fil, hS_pw⟩ := buildStrips_spec θ₀ (θ₀ + h) R L
    (by linarith) (fun p hp ↦ let h := hL_mem p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (pairwise_le_of_sorted_disjoint_Ioo hL_sort hL_disj fun p hp ↦ (hL_mem p hp).2.1)
  refine ⟨S, hS_ne (by linarith), (hS_hl _).1, (hS_hl _).2, hS_adj, hS_pw, fun s hs ↦ ?_,
    by linarith, fun g ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS_mem s hs
    rcases h5 with ⟨hm, hr⟩ | ⟨hr, hd⟩
    · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (hperm.subset hm)
      exact ⟨h1, h2, h3, by linarith [(hL_mem _ hm).2.2.2.2], h4,
        Or.inl ⟨j, Finset.mem_toList.mp hj, (Prod.mk.inj hjeq).1.symm, (Prod.mk.inj hjeq).2.symm,
          by linarith [(Prod.mk.inj hjeq).1, (Prod.mk.inj hjeq).2]⟩⟩
    · exact ⟨h1, h2, h3, by linarith, h4, Or.inr ⟨hr, fun j hj ↦ hd _ (hperm.mem_iff.mpr
        (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩))⟩⟩
  · rw [show ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ g (s.1, s.2.1)) =
        ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ (s.1, s.2.1)).map g by
        rw [List.map_map]; rfl,
      hS_fil, (hperm.map g).sum_eq, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
      Finset.coe_toList]; rfl

private lemma green_strips_both_bounds_garnett {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {θ₀ h R : ℝ} (hh1 : h < 1)
    (hR_lo : 1 - h < R) (hR1 : R < 1) (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ [])
    (hhead : (S.head hne).1 = θ₀) (hlast : (S.getLast hne).2.1 = θ₀ + h)
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hmem : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R) :
    ((∫ θ in θ₀..(θ₀ + h), ‖f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
        (S.map fun s ↦
          ∫ θ in s.1..s.2.1, ‖f ((s.2.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2).sum ≤
      2 * ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum) ∧
    ((S.map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f ((s.2.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2).sum -
        (∫ θ in θ₀..(θ₀ + h), ‖f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ≤
      4 * (S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * r).sum +
      2 * ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum) := by
  set r₀ : ℝ := 1 - h
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith [hmem _ (List.head_mem hne)]
  have hR_pos : 0 < R := hr₀_pos.trans hR_lo
  set V : ℝ → ℝ → ℝ := fun r θ ↦
    ∫ s in r₀..r, Real.log (R / s) / s * deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ
  have hrad_int_le : ∀ {r θ₁ θ₂ : ℝ} (sgn : ℝ), |sgn| = 1 → 0 < r → r ≤ R → θ₁ ≤ θ₂ →
      sgn * (∫ θ in θ₁..θ₂, Real.log (R / r) * r * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r) ≤
        2 * ∫ θ in θ₁..θ₂, Real.log (1 / r) * ‖deriv f (pcirc r θ)‖ := by
    intro r θ₁ θ₂ sgn hsgn hr0 hrR hθ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hθ
      ((intervalIntegrable_deriv_radial hf (c := R) hr0 (hrR.trans_lt hR1) hθ).const_mul sgn)
      ((intervalIntegrable_log_deriv_ang hf hr0.le (hrR.trans_lt hR1)).const_mul 2) fun θ _ ↦ ?_
    have h1 := abs_deriv_norm_sq_radial_le hf hb hr0.le (hrR.trans_lt hR1) θ
    have h2 : Real.log (R / r) * r ≤ Real.log (1 / r) := by
      have := Real.log_le_log (div_pos (hr0.trans_le hrR) hr0)
        (div_le_div_of_nonneg_right hR1.le hr0.le)
      nlinarith [Real.log_nonneg ((one_le_div hr0).mpr hrR), hrR.trans_lt hR1]
    have h3 : 0 ≤ Real.log (R / r) * r :=
      mul_nonneg (Real.log_nonneg ((one_le_div hr0).mpr hrR)) hr0.le
    have h4 := le_abs_self (sgn * (Real.log (R / r) * r * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r))
    rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_nonneg h3] at h4
    nlinarith [norm_nonneg (deriv f (pcirc r θ))]
  have hsingle : ∀ s ∈ S,
      (∫ θ in s.1..s.2.1, ‖f (pcirc r₀ θ)‖ ^ 2) - (∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2) ≤
      (if s.2.2 < R then 2 * ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖
        else 0) -
        (∫ θ in s.1..s.2.1, Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀) +
        (V s.2.2 s.2.1 - V s.2.2 s.1) := fun s hs ↦ by
    obtain ⟨_, hxy, _, hr_lo, hr_hi⟩ := hmem s hs
    have hg := green_second_identity_garnettPolarBox_log_div hf hR_pos hr₀_pos hr_lo.le
      (hr_hi.trans_lt hR1) hxy.le
    have harea_nn : 0 ≤ 4 * ∫ r in r₀..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r :=
      mul_nonneg (by norm_num) <| intervalIntegral.integral_nonneg hr_lo.le fun r hr ↦
        intervalIntegral.integral_nonneg hxy.le fun _ _ ↦ mul_nonneg (mul_nonneg
          (Real.log_nonneg ((one_le_div (hr₀_pos.trans_le hr.1)).mpr (hr.2.trans hr_hi)))
          (sq_nonneg _)) (hr₀_pos.trans_le hr.1).le
    have hbot : (∫ θ in s.1..s.2.1, Real.log (R / s.2.2) * s.2.2 *
        deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) s.2.2) ≤
        if s.2.2 < R then 2 * ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖
        else 0 := by
      split_ifs with hlt
      · simpa using hrad_int_le 1 (by norm_num) (hr₀_pos.trans hr_lo) hr_hi hxy.le
      · simp [le_antisymm hr_hi (not_lt.mp hlt), div_self hR_pos.ne']
    dsimp only [V]; linarith
  have hsingle_up : ∀ s ∈ S,
      (∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2) - (∫ θ in s.1..s.2.1, ‖f (pcirc r₀ θ)‖ ^ 2) ≤
      (4 * ∫ r in r₀..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) +
      (if s.2.2 < R then 2 * ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖
        else 0) +
      (∫ θ in s.1..s.2.1, Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀) -
      (V s.2.2 s.2.1 - V s.2.2 s.1) := fun s hs ↦ by
    obtain ⟨_, hxy, _, hr_lo, hr_hi⟩ := hmem s hs
    have hg := green_second_identity_garnettPolarBox_log_div hf hR_pos hr₀_pos hr_lo.le
      (hr_hi.trans_lt hR1) hxy.le
    have hbot_neg : -(∫ θ in s.1..s.2.1, Real.log (R / s.2.2) * s.2.2 *
        deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) s.2.2) ≤
        if s.2.2 < R then 2 * ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖
        else 0 := by
      split_ifs with hlt
      · simpa using hrad_int_le (-1) (by norm_num) (hr₀_pos.trans hr_lo) hr_hi hxy.le
      · simp [le_antisymm hr_hi (not_lt.mp hlt), div_self hR_pos.ne']
    dsimp only [V]; linarith
  have hS_sum := list_sum_map_le hsingle
  rw [list_sum_map_sub, list_sum_map_add, list_sum_map_sub, list_sum_map_ite_eq_filter,
    list_sum_map_const_mul] at hS_sum
  have hS_sum_up := list_sum_map_le hsingle_up
  rw [list_sum_map_sub, list_sum_map_sub, list_sum_map_add, list_sum_map_add,
    list_sum_map_const_mul, list_sum_map_ite_eq_filter, list_sum_map_const_mul] at hS_sum_up
  have htop_u := sum_intervalIntegral_chain (fun θ ↦ ‖f (pcirc r₀ θ)‖ ^ 2) θ₀ (θ₀ + h) S hne
    ((continuous_norm.comp_continuousOn (hf.continuousOn.comp
      (by fun_prop : Continuous fun θ : ℝ ↦ pcirc r₀ θ).continuousOn fun θ _ ↦
        pcirc_mem_ball hr₀_pos.le hr₀_lt1 θ)).pow 2)
    hhead hlast hadj (fun s hs ↦ let h := hmem s hs; ⟨h.1, h.2.1.le, h.2.2.1⟩) hpw
  have htop_dr : (S.map fun s ↦ ∫ θ in s.1..s.2.1,
        Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀).sum =
      ∫ θ in θ₀..(θ₀ + h), Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀ := by
    refine sum_intervalIntegral_chain _ θ₀ (θ₀ + h) S hne ?_ hhead hlast hadj
      (fun s hs ↦ let h := hmem s hs; ⟨h.1, h.2.1.le, h.2.2.1⟩) hpw
    rw [show (fun θ : ℝ ↦ Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀) =
        fun θ : ℝ ↦ Real.log (R / r₀) * r₀ * (2 * (star (f (pcirc r₀ θ)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r₀ θ))).re) from
      funext fun θ ↦ congrArg _ (deriv_norm_sq_radial_eq hf hr₀_pos.le hr₀_lt1 θ)]
    have hpc : Continuous fun θ : ℝ ↦ pcirc r₀ θ := by fun_prop
    have hmap : MapsTo (fun θ : ℝ ↦ pcirc r₀ θ) (Icc θ₀ (θ₀ + h)) (ball (0 : ℂ) 1) :=
      fun θ _ ↦ pcirc_mem_ball hr₀_pos.le hr₀_lt1 θ
    exact continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn (hf.continuousOn.comp hpc.continuousOn hmap)).mul
        ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)).continuousOn.mul
          ((hf.deriv isOpen_ball).continuousOn.comp hpc.continuousOn hmap)))))
  have hh_pos : 0 ≤ h := by
    have := hmem _ (List.head_mem hne); have := hmem _ (List.getLast_mem hne); linarith
  have htop_dr_le : -(∫ θ in θ₀..(θ₀ + h),
        Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀) ≤
      2 * ∫ θ in θ₀..(θ₀ + h), Real.log (1 / r₀) * ‖deriv f (pcirc r₀ θ)‖ := by
    simpa using hrad_int_le (-1) (by norm_num) hr₀_pos hR_lo.le (by linarith)
  have htop_dr_up_le : (∫ θ in θ₀..(θ₀ + h),
        Real.log (R / r₀) * r₀ * deriv (fun t ↦ ‖f (pcirc t θ)‖ ^ 2) r₀) ≤
      2 * ∫ θ in θ₀..(θ₀ + h), Real.log (1 / r₀) * ‖deriv f (pcirc r₀ θ)‖ := by
    simpa using hrad_int_le 1 (by norm_num) hr₀_pos hR_lo.le (by linarith)
  have hvert_seg_le : ∀ {r₁ r₂ θ : ℝ}, r₀ ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R →
      |∫ s in r₁..r₂, Real.log (R / s) / s * deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ| ≤
        2 * ∫ s in r₁..r₂, Real.log (1 / s) * ‖deriv f (pcirc s θ)‖ := by
    intro r₁ r₂ θ hr1 hr12 hr2
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr12).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr12
      (by simpa only [Real.norm_eq_abs] using (intervalIntegrable_deriv_angular hf (c := R) (θ := θ)
        hR_pos (hr₀_pos.trans_le hr1) hr12 (hr2.trans_lt hR1)).norm)
      ((intervalIntegrable_log_deriv_rad hf (hr₀_pos.trans_le hr1) hr12
        (hr2.trans_lt hR1)).const_mul 2) fun s hs ↦ ?_
    have hs0 : 0 < s := hr₀_pos.trans_le (hr1.trans hs.1); have hsR : s ≤ R := hs.2.trans hr2
    have hln_nn : 0 ≤ Real.log (R / s) / s :=
      div_nonneg (Real.log_nonneg ((one_le_div hs0).mpr hsR)) hs0.le
    rw [abs_mul, abs_of_nonneg hln_nn]
    calc Real.log (R / s) / s * |deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ|
        ≤ Real.log (R / s) / s * (2 * s * ‖deriv f (pcirc s θ)‖) :=
          mul_le_mul_of_nonneg_left (abs_deriv_norm_sq_angular_le hf hb hs0.le (hsR.trans_lt hR1) θ)
            hln_nn
      _ = 2 * (Real.log (R / s) * ‖deriv f (pcirc s θ)‖) := by field_simp [hs0.ne']
      _ ≤ 2 * (Real.log (1 / s) * ‖deriv f (pcirc s θ)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.log_le_log (div_pos (hs0.trans_le hsR) hs0)
              (div_le_div_of_nonneg_right hR1.le hs0.le)) (norm_nonneg _)) (by norm_num)
  have hV_diff : ∀ {r₁ r₂ θ : ℝ}, r₀ ≤ r₁ → r₁ ≤ R → r₀ ≤ r₂ → r₂ ≤ R →
      |V r₁ θ - V r₂ θ| ≤ 2 * ∫ s in (min r₁ r₂)..(max r₁ r₂),
        Real.log (1 / s) * ‖deriv f (pcirc s θ)‖ := by
    intro r₁ r₂ θ hr1_lo hr1_hi hr2_lo hr2_hi
    have hint : ∀ {a b : ℝ}, r₀ ≤ a → a ≤ b → b ≤ R → IntervalIntegrable
        (fun s ↦ Real.log (R / s) / s * deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ) volume a b :=
      fun ha hab hbR ↦ intervalIntegrable_deriv_angular hf (c := R) (θ := θ) hR_pos
        (hr₀_pos.trans_le ha) hab (hbR.trans_lt hR1)
    rcases le_total r₁ r₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have := intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hr1_lo hr1_hi) (hint hr1_lo hle hr2_hi)
      rw [show V r₁ θ - V r₂ θ = -(∫ s in r₁..r₂, Real.log (R / s) / s *
        deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ) by dsimp [V]; linarith, abs_neg]
      exact hvert_seg_le hr1_lo hle hr2_hi
    · rw [min_eq_right hle, max_eq_left hle]
      have := intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hr2_lo hr2_hi) (hint hr2_lo hle hr1_hi)
      rw [show V r₁ θ - V r₂ θ = ∫ s in r₂..r₁, Real.log (R / s) / s *
        deriv (fun φ ↦ ‖f (pcirc s φ)‖ ^ 2) θ by dsimp [V]; linarith]
      exact hvert_seg_le hr2_lo hle hr1_hi
  cases S with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    have htele := sum_sub_telescope V a rest hadj
    have hhead_m := hmem a (by simp)
    have hlast_m := hmem ((a :: rest).getLast (List.cons_ne_nil _ _)) (List.getLast_mem _)
    have hleft_abs : |V a.2.2 a.1| ≤
        2 * ∫ r in r₀..a.2.2, Real.log (1 / r) * ‖deriv f (pcirc r θ₀)‖ := by
      rw [show a.1 = θ₀ by simpa using hhead]
      exact hvert_seg_le le_rfl hhead_m.2.2.2.1.le hhead_m.2.2.2.2
    have hright_abs : |V ((a :: rest).getLast (List.cons_ne_nil _ _)).2.2
        ((a :: rest).getLast (List.cons_ne_nil _ _)).2.1| ≤
        2 * ∫ r in r₀..((a :: rest).getLast (List.cons_ne_nil _ _)).2.2,
          Real.log (1 / r) * ‖deriv f (pcirc r (θ₀ + h))‖ := by
      rw [hlast]; exact hvert_seg_le le_rfl hlast_m.2.2.2.1.le hlast_m.2.2.2.2
    have hleft_le := (neg_le_abs _).trans hleft_abs
    have hleft_up := (le_abs_self _).trans hleft_abs
    have hright_le := (le_abs_self _).trans hright_abs
    have hright_up := (neg_le_abs _).trans hright_abs
    have hadj_sum_le : ((garnettAdjPairs (a :: rest)).map
        fun p ↦ V p.1.2.2 p.1.2.1 - V p.2.2.2 p.1.2.1).sum ≤
        2 * ((garnettAdjPairs (a :: rest)).map fun p ↦
          ∫ r in (min p.1.2.2 p.2.2.2)..(max p.1.2.2 p.2.2.2),
            Real.log (1 / r) * ‖deriv f (pcirc r p.1.2.1)‖).sum := by
      rw [← list_sum_map_const_mul]
      exact list_sum_map_le fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
        have hm1 := hmem p.1 hp1; have hm2 := hmem p.2 hp2
        exact (le_abs_self _).trans
          (hV_diff hm1.2.2.2.1.le hm1.2.2.2.2 hm2.2.2.2.1.le hm2.2.2.2.2 (θ := p.1.2.1))
    have hadj_sum_up : -((garnettAdjPairs (a :: rest)).map
        fun p ↦ V p.1.2.2 p.1.2.1 - V p.2.2.2 p.1.2.1).sum ≤
        2 * ((garnettAdjPairs (a :: rest)).map fun p ↦
          ∫ r in (min p.1.2.2 p.2.2.2)..(max p.1.2.2 p.2.2.2),
            Real.log (1 / r) * ‖deriv f (pcirc r p.1.2.1)‖).sum := by
      rw [← list_sum_map_const_mul, show -((garnettAdjPairs (a :: rest)).map
          fun p ↦ V p.1.2.2 p.1.2.1 - V p.2.2.2 p.1.2.1).sum =
          ((garnettAdjPairs (a :: rest)).map
          fun p ↦ -(V p.1.2.2 p.1.2.1 - V p.2.2.2 p.1.2.1)).sum by
        induction (garnettAdjPairs (a :: rest)) with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; linarith]
      exact list_sum_map_le fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
        have hm1 := hmem p.1 hp1; have hm2 := hmem p.2 hp2
        exact (neg_le_abs _).trans
          (hV_diff hm1.2.2.2.1.le hm1.2.2.2.2 hm2.2.2.2.1.le hm2.2.2.2.2 (θ := p.1.2.1))
    have hsegs_eq : ((garnettCarlesonSegs θ₀ h R (a :: rest) hne).map (GarnettSeg.logInt f)).sum =
        (∫ θ in θ₀..(θ₀ + h), Real.log (1 / r₀) * ‖deriv f (pcirc r₀ θ)‖) +
        (∫ r in r₀..a.2.2, Real.log (1 / r) * ‖deriv f (pcirc r θ₀)‖) +
        (∫ r in r₀..((a :: rest).getLast hne).2.2,
          Real.log (1 / r) * ‖deriv f (pcirc r (θ₀ + h))‖) +
        (((a :: rest).filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
          ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖).sum +
        ((garnettAdjPairs (a :: rest)).map fun p ↦
          ∫ r in (min p.1.2.2 p.2.2.2)..(max p.1.2.2 p.2.2.2),
            Real.log (1 / r) * ‖deriv f (pcirc r p.1.2.1)‖).sum := by
      have hm1 : (((a :: rest).filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
          (GarnettSeg.horiz s.2.2 s.1 s.2.1).logInt f) =
          (((a :: rest).filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
            ∫ θ in s.1..s.2.1, Real.log (1 / s.2.2) * ‖deriv f (pcirc s.2.2 θ)‖) :=
        List.map_congr_left fun s hs ↦ GarnettSeg.logInt_horiz f
          (hr₀_pos.le.trans (hmem s (List.mem_filter.mp hs).1).2.2.2.1.le)
      have hm2 : ((garnettAdjPairs (a :: rest)).map fun p ↦
          (GarnettSeg.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)).logInt f) =
          ((garnettAdjPairs (a :: rest)).map fun p ↦
            ∫ r in (min p.1.2.2 p.2.2.2)..(max p.1.2.2 p.2.2.2),
              Real.log (1 / r) * ‖deriv f (pcirc r p.1.2.1)‖) :=
        List.map_congr_left fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
          exact GarnettSeg.logInt_vert f
            (hr₀_pos.le.trans (le_min (hmem p.1 hp1).2.2.2.1.le (hmem p.2 hp2).2.2.2.1.le))
            min_le_max
      simp only [garnettCarlesonSegs, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_map, List.head_cons, Function.comp_def]
      rw [hm1, hm2, show (1 - h : ℝ) = r₀ from rfl, GarnettSeg.logInt_horiz f hr₀_pos.le,
        GarnettSeg.logInt_vert f hr₀_pos.le hhead_m.2.2.2.1.le,
        GarnettSeg.logInt_vert f hr₀_pos.le hlast_m.2.2.2.1.le]; ring
    rw [htop_u, htop_dr, htele] at hS_sum hS_sum_up
    rw [hsegs_eq]; exact ⟨by linarith, by linarith⟩

/-- Telescoping logarithmic boundary-flux estimate over the polar strip list `S`. -/
lemma green_strips_log_bound_garnett {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {θ₀ h R : ℝ} (hh2 : h ≤ 1 / 2)
    (hR_lo : 1 - h < R) (hR1 : R < 1) (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ [])
    (hhead : (S.head hne).1 = θ₀) (hlast : (S.getLast hne).2.1 = θ₀ + h)
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hmem : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R) :
    (∫ θ in θ₀..(θ₀ + h), ‖f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
      (S.map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f ((s.2.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2).sum ≤
    2 * ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum :=
  (green_strips_both_bounds_garnett hf hb (by linarith) hR_lo hR1 S hne hhead hlast hadj hpw
    hmem).1

/-- Upward telescoping Green's boundary-and-area estimate over the polar strip list `S`. -/
lemma green_strips_up_bound_garnett {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {θ₀ h R : ℝ} (hh2 : h ≤ 1 / 2)
    (hR_lo : 1 - h < R) (hR1 : R < 1) (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ [])
    (hhead : (S.head hne).1 = θ₀) (hlast : (S.getLast hne).2.1 = θ₀ + h)
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hmem : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R) :
    (S.map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f ((s.2.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2).sum -
      (∫ θ in θ₀..(θ₀ + h), ‖f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ≤
    4 * (S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
      Real.log (R / r) * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * r).sum +
    2 * ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum :=
  (green_strips_both_bounds_garnett hf hb (by linarith) hR_lo hR1 S hne hhead hlast hadj hpw
    hmem).2

/-- **Telescoping Green's boundary bound on a Carleson difference domain**: for holomorphic $f$ on
$\mathbb{D}$ with $\|f\| \le 1$, a Carleson square $Q = Q(\theta_0, h)$ ($0 < h \le 1/2$),
radius $R \in (1 - h, 1)$, and a finite family of sub-squares $Q_j = Q(\theta_j, h_j) \subset Q$
with $0 < h_j \le h / 2$, pairwise disjoint open angular intervals, and $1 - h_j < R$, the $L^2$
mass drop across $\Omega_R = (Q \cap \{|z| \le R\}) \setminus \bigcup_j Q_j$ is bounded by
$2 \int_{\partial \Omega_R} \log(1/\|z\|) \|f'(z)\| \, ds$. -/
theorem green_boundary_bound_garnettCarlesonDiff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {θ₀ h R : ℝ} (hh0 : 0 < h) (hh2 : h ≤ 1 / 2) (hR_lo : 1 - h < R) (hR1 : R < 1)
    {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k))) :
    (∫ θ in θ₀..(θ₀ + h), ‖f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
      (∑ j ∈ F, ∫ θ in θ_sub j..(θ_sub j + h_sub j),
        ‖f (((1 - h_sub j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
      (h - ∑ j ∈ F, h_sub j) ≤
    2 * ((∫ θ in θ₀..(θ₀ + h), Real.log (1 / (1 - h)) *
          ‖deriv f (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
      (∑ j ∈ F, ∫ θ in θ_sub j..(θ_sub j + h_sub j), Real.log (1 / (1 - h_sub j)) *
        ‖deriv f (((1 - h_sub j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
      (∫ r in (1 - h)..R, Real.log (1 / r) *
        ‖deriv f ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))‖) +
      (∫ r in (1 - h)..R, Real.log (1 / r) *
        ‖deriv f ((r : ℂ) * Complex.exp (((θ₀ + h : ℝ) : ℂ) * Complex.I))‖) +
      ∑ j ∈ F, ((∫ r in (1 - h_sub j)..R, Real.log (1 / r) *
          ‖deriv f ((r : ℂ) * Complex.exp ((θ_sub j : ℂ) * Complex.I))‖) +
        (∫ r in (1 - h_sub j)..R, Real.log (1 / r) *
          ‖deriv f ((r : ℂ) * Complex.exp (((θ_sub j + h_sub j : ℝ) : ℂ) * Complex.I))‖))) := by
  obtain ⟨S, hne, hhead, hlast, hadj, hpw, hS_mem, hS_sum, hfil_map⟩ :=
    exists_garnettCarlesonStrips hh0 hR_lo F θ_sub h_sub hsub hdisj
  have hS_b : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R :=
    fun s hs ↦ let h := hS_mem s hs; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hgb := green_strips_log_bound_garnett hf hb hh2 hR_lo hR1 S hne hhead hlast hadj hpw hS_b
  have hfil_A : ∀ s ∈ S.filter fun s ↦ decide (s.2.2 < R), s.2.2 = 1 - (s.2.1 - s.1) := by
    intro s hs; obtain ⟨hsS, hlt⟩ := List.mem_filter.mp hs
    rcases (hS_mem s hsS).2.2.2.2.2 with ⟨_, _, _, _, _⟩ | ⟨hr, _⟩
    · linarith
    · exact ((of_decide_eq_true hlt).ne hr).elim
  have hbot_le : (S.map fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum ≤
      (∑ j ∈ F, ∫ θ in θ_sub j..(θ_sub j + h_sub j), ‖f (pcirc (1 - h_sub j) θ)‖ ^ 2) +
        (h - ∑ j ∈ F, h_sub j) := by
    rw [list_sum_filter_split S (fun s ↦ decide (s.2.2 < R))]
    have hA : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum =
        ∑ j ∈ F, ∫ θ in θ_sub j..(θ_sub j + h_sub j), ‖f (pcirc (1 - h_sub j) θ)‖ ^ 2 := by
      rw [List.map_congr_left fun s hs ↦ by rw [hfil_A s hs]]
      simpa [add_sub_cancel_left] using
        hfil_map fun p ↦ ∫ θ in p.1..p.2, ‖f (pcirc (1 - (p.2 - p.1)) θ)‖ ^ 2
    have hB_len : ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum =
        h - ∑ j ∈ F, h_sub j := by
      have h1 := list_sum_filter_split S (fun s ↦ decide (s.2.2 < R)) (fun s ↦ s.2.1 - s.1)
      have h2 := hfil_map fun p ↦ p.2 - p.1; simp only [add_sub_cancel_left] at h2; linarith
    have hB_le : ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum ≤
        ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum :=
      list_sum_map_le fun s hs ↦ by
        have hb' := hS_b s (List.mem_filter.mp hs).1
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on hb'.2.1.le
            (intervalIntegrable_norm_f_sq hf (by linarith) (hb'.2.2.2.2.trans_lt hR1))
            (continuousOn_const (c := (1 : ℝ)) |>.intervalIntegrable (μ := volume)) fun θ _ ↦ by
              have := hb _ (pcirc_mem_ball (by linarith) (hb'.2.2.2.2.trans_lt hR1) θ)
              nlinarith [norm_nonneg (f (pcirc s.2.2 θ))]
    linarith
  have hrad_nn : ∀ {u v θ : ℝ}, 1 - h ≤ u → u ≤ v → v ≤ R →
      0 ≤ ∫ r in u..v, Real.log (1 / r) * ‖deriv f (pcirc r θ)‖ := fun _ huv hv ↦
    intervalIntegral.integral_nonneg huv fun _ hr ↦ mul_nonneg
      (Real.log_nonneg ((one_le_div (by linarith [hr.1])).mpr ((hr.2.trans hv).trans_lt hR1).le))
      (norm_nonneg _)
  have hrad_mono : ∀ {a b c d θ : ℝ}, 1 - h ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ R →
      (∫ r in b..c, Real.log (1 / r) * ‖deriv f (pcirc r θ)‖) ≤
        ∫ r in a..d, Real.log (1 / r) * ‖deriv f (pcirc r θ)‖ := by
    intro a b c d θ ha hab hbc hcd hd
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_deriv_rad hf (θ := θ) (by linarith) hab
        ((hbc.trans (hcd.trans hd)).trans_lt hR1))
      (intervalIntegrable_log_deriv_rad hf (θ := θ) (by linarith) hbc ((hcd.trans hd).trans_lt hR1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_deriv_rad hf (θ := θ) (by linarith) (hab.trans hbc)
        ((hcd.trans hd).trans_lt hR1))
      (intervalIntegrable_log_deriv_rad hf (θ := θ) (by linarith) hcd (hd.trans_lt hR1))
    linarith [hrad_nn (θ := θ) ha hab (hbc.trans (hcd.trans hd)),
      hrad_nn (θ := θ) (ha.trans (hab.trans hbc)) hcd hd]
  have hbot_log : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
      (GarnettSeg.horiz s.2.2 s.1 s.2.1).logInt f).sum =
      ∑ j ∈ F, ∫ θ in θ_sub j..(θ_sub j + h_sub j),
        Real.log (1 / (1 - h_sub j)) * ‖deriv f (pcirc (1 - h_sub j) θ)‖ := by
    rw [List.map_congr_left fun s hs ↦ by
      have hb' := hS_b s (List.mem_filter.mp hs).1
      rw [GarnettSeg.logInt_horiz f (by linarith), hfil_A s hs]]
    have hm := hfil_map fun p ↦
      ∫ θ in p.1..p.2, Real.log (1 / (1 - (p.2 - p.1))) * ‖deriv f (pcirc (1 - (p.2 - p.1)) θ)‖
    simpa only [add_sub_cancel_left] using hm
  set fL : ℝ × ℝ × ℝ → ℝ := fun s ↦
    if s.2.2 < R then ∫ r in s.2.2..R, Real.log (1 / r) * ‖deriv f (pcirc r s.1)‖ else 0
  set fR : ℝ × ℝ × ℝ → ℝ := fun s ↦
    if s.2.2 < R then ∫ r in s.2.2..R, Real.log (1 / r) * ‖deriv f (pcirc r s.2.1)‖ else 0
  have hnn_LR : ∀ s ∈ S, 0 ≤ fL s ∧ 0 ≤ fR s := fun s hs ↦ by
    have hb' := hS_b s hs; dsimp [fL, fR]
    constructor <;> (split_ifs; exact hrad_nn hb'.2.2.2.1.le hb'.2.2.2.2 le_rfl; exact le_rfl)
  have hadj_le : ((garnettAdjPairs S).map fun p ↦
      (GarnettSeg.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)).logInt f).sum ≤
      ∑ j ∈ F, ((∫ r in (1 - h_sub j)..R, Real.log (1 / r) * ‖deriv f (pcirc r (θ_sub j))‖) +
        (∫ r in (1 - h_sub j)..R,
          Real.log (1 / r) * ‖deriv f (pcirc r (θ_sub j + h_sub j))‖)) := by
    have h1 : ((garnettAdjPairs S).map fun p ↦
        (GarnettSeg.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)).logInt f).sum ≤
        ((garnettAdjPairs S).map fun p ↦ fR p.1 + fL p.2).sum :=
      list_sum_map_le fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
        have hb1 := hS_b p.1 hp1; have hb2 := hS_b p.2 hp2; have hpeq := hadj p hp
        have hn1 := (hnn_LR p.1 hp1).2; have hn2 := (hnn_LR p.2 hp2).1
        rw [GarnettSeg.logInt_vert f
          (by linarith [le_min hb1.2.2.2.1.le hb2.2.2.2.1.le]) min_le_max]
        rcases lt_trichotomy p.1.2.2 p.2.2.2 with hlt | heq | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          dsimp only [fR]; simp only [hlt.trans_le hb2.2.2.2.2, ↓reduceIte]
          linarith [hrad_mono hb1.2.2.2.1.le le_rfl hlt.le hb2.2.2.2.2 le_rfl (θ := p.1.2.1)]
        · rw [heq, min_self, max_self, intervalIntegral.integral_same]; linarith
        · rw [min_eq_right hgt.le, max_eq_left hgt.le, hpeq]
          dsimp only [fL]; simp only [hgt.trans_le hb1.2.2.2.2, ↓reduceIte]
          linarith [hrad_mono hb2.2.2.2.1.le le_rfl hgt.le hb1.2.2.2.2 le_rfl (θ := p.2.1)]
    refine (h1.trans (list_sum_adjPairs_le S fL fR hnn_LR)).trans_eq ?_
    have hite : (S.map fun s ↦ fL s + fR s).sum =
        (S.map fun s ↦ if s.2.2 < R then
          (∫ r in s.2.2..R, Real.log (1 / r) * ‖deriv f (pcirc r s.1)‖) +
          (∫ r in s.2.2..R, Real.log (1 / r) * ‖deriv f (pcirc r s.2.1)‖) else 0).sum := by
      congr 1; refine List.map_congr_left fun s _ ↦ ?_; dsimp [fL, fR]; split_ifs <;> ring
    rw [hite, list_sum_map_ite_eq_filter, List.map_congr_left fun s hs ↦ by rw [hfil_A s hs]]
    simpa [add_sub_cancel_left] using hfil_map fun p ↦
      (∫ r in (1 - (p.2 - p.1))..R, Real.log (1 / r) * ‖deriv f (pcirc r p.1)‖) +
      (∫ r in (1 - (p.2 - p.1))..R, Real.log (1 / r) * ‖deriv f (pcirc r p.2)‖)
  have hleft_le := hrad_mono le_rfl le_rfl (hS_b _ (List.head_mem hne)).2.2.2.1.le
    (hS_b _ (List.head_mem hne)).2.2.2.2 le_rfl (θ := θ₀)
  have hright_le := hrad_mono le_rfl le_rfl (hS_b _ (List.getLast_mem hne)).2.2.2.1.le
    (hS_b _ (List.getLast_mem hne)).2.2.2.2 le_rfl (θ := θ₀ + h)
  simp only [garnettCarlesonSegs, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, GarnettSeg.logInt_horiz f (by linarith : (0 : ℝ) ≤ 1 - h),
    GarnettSeg.logInt_vert f (by linarith : (0 : ℝ) ≤ 1 - h)
      (hS_b _ (List.head_mem hne)).2.2.2.1.le,
    GarnettSeg.logInt_vert f (by linarith : (0 : ℝ) ≤ 1 - h)
      (hS_b _ (List.getLast_mem hne)).2.2.2.1.le] at hgb
  change (∫ θ in θ₀..(θ₀ + h), ‖f (pcirc (1 - h) θ)‖ ^ 2) - _ - _ ≤ _; linarith

end Complex
