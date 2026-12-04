module

public import PaperLib.CategoryTheory.Triangulated.Entropy
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Slope
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shifting Numbers and Legendre–Fenchel Transform of Categorical Entropy

Upper, lower, and average shifting numbers $\tau^+(F)$, $\tau^-(F)$, $\tau(F)$ of triangulated
endofunctors, their characterization via Ext-distance shifts and entropy slopes as $t \to
\pm\infty$, linear entropy envelope bounds, functorial invariance (shifts, iterates, Serre-duality
inversion, cyclic and conjugacy invariance, bounded Hom-support vanishing), and the
Legendre–Fenchel transform $h^*_s(F)$ via `TauCeti.fenchelConjugate`.

## Main declarations

- `upperShiftingNumber`, `lowerShiftingNumber`, `shiftingNumber`, `entropyLegendreTransform`
  (with `_def` and `@[simp]` zero-object lemmas).
- `tendsto_categoricalEntropy_div_atTop_upperShiftingNumber`,
  `tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber`,
  `tendsto_extTopShift_div_upperShiftingNumber`, `tendsto_extBotShift_div_lowerShiftingNumber`,
  `mul_upperShiftingNumber_le_categoricalEntropy`,
  `categoricalEntropy_le_zero_add_mul_upperShiftingNumber`,
  `mul_lowerShiftingNumber_le_categoricalEntropy`,
  `categoricalEntropy_le_zero_add_mul_lowerShiftingNumber`,
  `lowerShiftingNumber_le_upperShiftingNumber`, generator independence.
- Functorial invariance (`_comp_shiftFunctor`, `_iter`, `_equivalence_inverse`, `_comp_comm`,
  `_conjugate`, `_of_bounded_support`).
- `entropyLegendreTransform_effectiveDomain`,
  `neg_categoricalEntropy_zero_le_entropyLegendreTransform`,
  `exists_entropyLegendreTransform_eq_neg_zero`, `entropyLegendreTransform_comp_shiftFunctor`.
- Concrete `[Nontrivial]` witnesses for `shiftFunctor _ m` on
  `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open PaperLib.CategoryTheory.Equivalence (transportedEndofunctorIterIso)
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterSuccIso' iterMulIso)
open scoped ZeroObject

universe u_k v u

section ShiftingCore

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Upper shifting number $\tau^+(F) = \lim_{t \to +\infty} h_t(F) / t$. -/
noncomputable def upperShiftingNumber (G : D) (F : D ⥤ D) : ℝ :=
  Filter.limUnder Filter.atTop (fun t : ℝ ↦ categoricalEntropy G F t / t)

/-- Unfolding identity for `upperShiftingNumber`. -/
theorem upperShiftingNumber_def (G : D) (F : D ⥤ D) : upperShiftingNumber G F =
    Filter.limUnder Filter.atTop (fun t : ℝ ↦ categoricalEntropy G F t / t) := rfl

/-- Lower shifting number $\tau^-(F) = \lim_{t \to -\infty} h_t(F) / t$. -/
noncomputable def lowerShiftingNumber (G : D) (F : D ⥤ D) : ℝ :=
  Filter.limUnder Filter.atBot (fun t : ℝ ↦ categoricalEntropy G F t / t)

/-- Unfolding identity for `lowerShiftingNumber`. -/
theorem lowerShiftingNumber_def (G : D) (F : D ⥤ D) : lowerShiftingNumber G F =
    Filter.limUnder Filter.atBot (fun t : ℝ ↦ categoricalEntropy G F t / t) := rfl

/-- Average shifting number $\tau(F) = (\tau^+(F) + \tau^-(F)) / 2$. -/
noncomputable def shiftingNumber (G : D) (F : D ⥤ D) : ℝ :=
  (upperShiftingNumber G F + lowerShiftingNumber G F) / 2

/-- Unfolding identity for `shiftingNumber`. -/
theorem shiftingNumber_def (G : D) (F : D ⥤ D) :
    shiftingNumber G F = (upperShiftingNumber G F + lowerShiftingNumber G F) / 2 := rfl

/-- Legendre–Fenchel transform $h^*_s(F) = \sup_{t \in \mathbb{R}} (s t - h_t(F))$ via
`TauCeti.fenchelConjugate`. -/
noncomputable def entropyLegendreTransform (G : D) (F : D ⥤ D) (s : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (categoricalEntropy G F t : EReal)) s

/-- Unfolding identity for `entropyLegendreTransform`. -/
theorem entropyLegendreTransform_def (G : D) (F : D ⥤ D) (s : ℝ) : entropyLegendreTransform G F s =
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (categoricalEntropy G F t : EReal)) s :=
  rfl

/-- A zero object gives `upperShiftingNumber G F = 0`. -/
@[simp]
theorem upperShiftingNumber_zero_obj {G : D} (hG : IsZero G) (F : D ⥤ D) [F.Additive] :
    upperShiftingNumber G F = 0 :=
  (tendsto_const_nhds.congr fun t ↦ by simp [categoricalEntropy_zero_obj hG F t]).limUnder_eq

/-- A zero object gives `lowerShiftingNumber G F = 0`. -/
@[simp]
theorem lowerShiftingNumber_zero_obj {G : D} (hG : IsZero G) (F : D ⥤ D) [F.Additive] :
    lowerShiftingNumber G F = 0 :=
  (tendsto_const_nhds.congr fun t ↦ by simp [categoricalEntropy_zero_obj hG F t]).limUnder_eq

/-- A zero object gives `shiftingNumber G F = 0`. -/
@[simp]
theorem shiftingNumber_zero_obj {G : D} (hG : IsZero G) (F : D ⥤ D) [F.Additive] :
    shiftingNumber G F = 0 := by simp [shiftingNumber_def, hG]

end ShiftingCore

section ShiftingNumbers

variable {k : Type u_k} [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [Linear k D] [IsGradHomFinite k D] [∀ n : ℤ, (shiftFunctor D n).Linear k]

private lemma tendsto_slope_atTop_of_convex {h : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {A B : ℝ} (hupper : ∀ t : ℝ, h t ≤ A + B * |t|) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ h t / t) atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun t ↦ (h t - h 0) / t
  have hmono : MonotoneOn g (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
    simpa [g] using hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y)
      (ne_of_gt hx) (ne_of_gt hy) hlt.le
  have hbdd : BddAbove (g '' Set.Ioi 0) := ⟨|A - h 0| + B, by
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht1 : 1 ≤ t
    · have h1 := hupper t; rw [abs_of_pos ht] at h1
      have hdiv : (h t - h 0) / t ≤ (A - h 0) / t + B := by
        rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']; linarith
      refine hdiv.trans (add_le_add_left ?_ B)
      calc (A - h 0) / t ≤ |(A - h 0) / t| := le_abs_self _
        _ = |A - h 0| / t := by rw [abs_div, abs_of_pos ht]
        _ ≤ |A - h 0| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one ht1
        _ = |A - h 0| := div_one _
    · have h1 := hupper 1; rw [abs_one, mul_one] at h1
      have hle1 : g t ≤ g 1 := hmono ht zero_lt_one (le_of_not_ge ht1)
      have := le_abs_self (A - h 0); dsimp only [g] at hle1; rw [div_one] at hle1; linarith⟩
  let L := sSup (g '' Set.Ioi 0)
  have hne : (g '' Set.Ioi 0).Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
  have htg : Tendsto g atTop (𝓝 L) := tendsto_order.mpr ⟨fun a ha ↦ by
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hat⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hat.trans_le (hmono ht₀ (ht₀.trans_le ht) ht),
    fun b hb ↦ (eventually_gt_atTop 0).mono fun t ht ↦ (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb⟩
  have h0 : Tendsto (fun t : ℝ ↦ g t + h 0 / t) atTop (𝓝 L) := by
    simpa using htg.add ((tendsto_const_nhds (x := h 0)).div_atTop tendsto_id)
  exact ⟨L, h0.congr' (eventually_gt_atTop 0 |>.mono fun t _ ↦ by dsimp only [g]; ring)⟩

private lemma tendsto_slope_atBot_of_convex {h : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {A B : ℝ} (hupper : ∀ t : ℝ, h t ≤ A + B * |t|) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ h t / t) atBot (𝓝 L) := by
  have hconv' : ConvexOn ℝ Set.univ (fun t ↦ h (-t)) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have := hconv.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
    have harg : a • (-x) + b • (-y) = -(a • x + b • y) := by simp [smul_eq_mul]; ring
    rw [harg] at this; exact this⟩
  obtain ⟨L', hten'⟩ := tendsto_slope_atTop_of_convex hconv'
    fun t ↦ by simpa [abs_neg] using hupper (-t)
  exact ⟨-L', (hten'.comp tendsto_neg_atBot_atTop).neg.congr fun t ↦ by simp [div_neg]⟩

/-- **Upper shifting number limit as `t → +∞`**: $\lim_{t \to +\infty} h_t(F) / t = \tau^+(F)$. -/
theorem tendsto_categoricalEntropy_div_atTop_upperShiftingNumber
    {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F) :
    Tendsto (fun t : ℝ ↦ categoricalEntropy G F t / t) atTop (𝓝 (upperShiftingNumber G F)) := by
  obtain ⟨A, B, hup⟩ := exists_linear_upper_bound_categoricalEntropy (k := k) hG hbound hF
  obtain ⟨L, hL⟩ := tendsto_slope_atTop_of_convex
    (convexOn_categoricalEntropy (k := k) hG hbound hF) hup
  rw [upperShiftingNumber_def, hL.limUnder_eq]; exact hL

/-- **Lower shifting number limit as `t → -∞`**: $\lim_{t \to -\infty} h_t(F) / t = \tau^-(F)$. -/
theorem tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber
    {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F) :
    Tendsto (fun t : ℝ ↦ categoricalEntropy G F t / t) atBot (𝓝 (lowerShiftingNumber G F)) := by
  obtain ⟨A, B, hup⟩ := exists_linear_upper_bound_categoricalEntropy (k := k) hG hbound hF
  obtain ⟨L, hL⟩ := tendsto_slope_atBot_of_convex
    (convexOn_categoricalEntropy (k := k) hG hbound hF) hup
  rw [lowerShiftingNumber_def, hL.limUnder_eq]; exact hL

/-- **Upper shifting number via Ext-distance**:
$\lim_{n \to \infty} \varepsilon^+(G_1, F^n G_2) / n = \tau^+(F)$. -/
theorem tendsto_extTopShift_div_upperShiftingNumber {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁) (hG₂ : IsSplitGenerator G₂)
    (hbound : HasExtComplexityLowerBound k G₁) (hF : IsNotVirtuallyZero F) :
    Tendsto (fun n : ℕ ↦ (extTopShift G₁ ((iter F n).obj G₂) : ℝ) / n)
      atTop (𝓝 (upperShiftingNumber G₁ F)) := by
  have hten_tau := tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG₁ hbound hF
  have hten0 := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF 0
  have hsand (t : ℝ) (ht : 0 < t) : ∀ᶠ n : ℕ in atTop,
      (extTopShift G₁ ((iter F n).obj G₂) : ℝ) / n ≤
        (Real.log (extDistance k G₁ ((iter F n).obj G₂) t) / n) / t ∧
      (Real.log (extDistance k G₁ ((iter F n).obj G₂) t) / n -
        Real.log (extDistance k G₁ ((iter F n).obj G₂) 0) / n) / t ≤
        (extTopShift G₁ ((iter F n).obj G₂) : ℝ) / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hne, hepos⟩ := extDistance_pos_of_lowerBound k hbound
      (not_isZero_iter_of_isSplitGenerator hG₂ hF n)
    have h1 := Real.log_le_log (Real.exp_pos _) (exp_extTopShift_mul_le_extDistance (k := k) hne t)
    have h2 := Real.log_le_log (hepos t)
      (extDistance_le_extDistance_zero_mul_exp_extTopShift (k := k) G₁ ((iter F n).obj G₂) ht.le)
    rw [Real.log_exp] at h1
    rw [Real.log_mul (hepos 0).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨by rw [le_div_iff₀ ht, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hnpos]; exact h1,
      by rw [div_le_iff₀ ht, ← sub_div, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hnpos]; linarith⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h0 : Tendsto (fun t : ℝ ↦ categoricalEntropy G₁ F t / t - categoricalEntropy G₁ F 0 / t)
        atTop (𝓝 (upperShiftingNumber G₁ F)) := by
      simpa using hten_tau.sub ((tendsto_const_nhds (x := _)).div_atTop tendsto_id)
    have hlim_sub := h0.congr fun t ↦ (sub_div _ _ _).symm
    obtain ⟨t, ht0, hta⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (hlim_sub.eventually (lt_mem_nhds ha))).exists
    have hten_t := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF t
    filter_upwards [hsand t ht0, ((hten_t.sub hten0).div_const t).eventually (lt_mem_nhds hta)]
      with n hsn hln using hln.trans_le hsn.2
  · obtain ⟨t, ht0, htb⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (hten_tau.eventually (gt_mem_nhds hb))).exists
    have hten_t := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF t
    filter_upwards [hsand t ht0, (hten_t.div_const t).eventually (gt_mem_nhds htb)]
      with n hsn hun using hsn.1.trans_lt hun

/-- **Lower shifting number via Ext-distance**:
$\lim_{n \to \infty} \varepsilon^-(G_1, F^n G_2) / n = \tau^-(F)$. -/
theorem tendsto_extBotShift_div_lowerShiftingNumber {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁) (hG₂ : IsSplitGenerator G₂)
    (hbound : HasExtComplexityLowerBound k G₁) (hF : IsNotVirtuallyZero F) :
    Tendsto (fun n : ℕ ↦ (extBotShift G₁ ((iter F n).obj G₂) : ℝ) / n)
      atTop (𝓝 (lowerShiftingNumber G₁ F)) := by
  have hten_tau := tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG₁ hbound hF
  have hten0 := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF 0
  have hsand (t : ℝ) (ht : t < 0) : ∀ᶠ n : ℕ in atTop,
      (Real.log (extDistance k G₁ ((iter F n).obj G₂) t) / n) / t ≤
        (extBotShift G₁ ((iter F n).obj G₂) : ℝ) / n ∧
      (extBotShift G₁ ((iter F n).obj G₂) : ℝ) / n ≤
        (Real.log (extDistance k G₁ ((iter F n).obj G₂) t) / n -
          Real.log (extDistance k G₁ ((iter F n).obj G₂) 0) / n) / t := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hne, hepos⟩ := extDistance_pos_of_lowerBound k hbound
      (not_isZero_iter_of_isSplitGenerator hG₂ hF n)
    have h1 := Real.log_le_log (Real.exp_pos _) (exp_extBotShift_mul_le_extDistance (k := k) hne t)
    have h2 := Real.log_le_log (hepos t)
      (extDistance_le_extDistance_zero_mul_exp_extBotShift (k := k) G₁ ((iter F n).obj G₂) ht.le)
    rw [Real.log_exp] at h1
    rw [Real.log_mul (hepos 0).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨by rw [div_le_iff_of_neg ht, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hnpos]; exact h1,
      by rw [le_div_iff_of_neg ht, ← sub_div, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hnpos]; linarith⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨t, ht0, hta⟩ :=
      ((eventually_lt_atBot (0 : ℝ)).and (hten_tau.eventually (lt_mem_nhds ha))).exists
    have hten_t := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF t
    filter_upwards [hsand t ht0, (hten_t.div_const t).eventually (lt_mem_nhds hta)]
      with n hsn hln using hln.trans_le hsn.1
  · have h0 : Tendsto (fun t : ℝ ↦ categoricalEntropy G₁ F t / t - categoricalEntropy G₁ F 0 / t)
        atBot (𝓝 (lowerShiftingNumber G₁ F)) := by
      simpa using hten_tau.sub ((tendsto_const_nhds (x := _)).div_atBot tendsto_id)
    have hlim_sub := h0.congr fun t ↦ (sub_div _ _ _).symm
    obtain ⟨t, ht0, htb⟩ :=
      ((eventually_lt_atBot (0 : ℝ)).and (hlim_sub.eventually (gt_mem_nhds hb))).exists
    have hten_t := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG₁ hG₂ hbound hF t
    filter_upwards [hsand t ht0, ((hten_t.sub hten0).div_const t).eventually (gt_mem_nhds htb)]
      with n hsn hun using hsn.2.trans_lt hun

/-- Lower linear envelope for `t ≥ 0`: $t \tau^+(F) \le h_t(F)$. -/
theorem mul_upperShiftingNumber_le_categoricalEntropy {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {t : ℝ} (ht : 0 ≤ t) :
    t * upperShiftingNumber G F ≤ categoricalEntropy G F t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simpa using categoricalEntropy_zero_nonneg (k := k) hG hbound hF
  refine le_of_tendsto_of_tendsto
    ((tendsto_extTopShift_div_upperShiftingNumber (k := k) hG hG hbound hF).const_mul t)
    (tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF t)
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      dsimp only
      have hle := Real.log_le_log (Real.exp_pos _) (exp_extTopShift_mul_le_extDistance (k := k)
        (extDistance_pos_of_lowerBound k hbound (not_isZero_iter_of_isSplitGenerator hG hF n)).1 t)
      rw [Real.log_exp] at hle
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith)

/-- Upper linear envelope for `t ≥ 0`: $h_t(F) \le h_0(F) + t \tau^+(F)$. -/
theorem categoricalEntropy_le_zero_add_mul_upperShiftingNumber {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {t : ℝ} (ht : 0 ≤ t) :
    categoricalEntropy G F t ≤ categoricalEntropy G F 0 + t * upperShiftingNumber G F := by
  rcases eq_or_lt_of_le ht with rfl | _; · simp
  refine le_of_tendsto_of_tendsto
    (tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF t)
    ((tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF 0).add
      ((tendsto_extTopShift_div_upperShiftingNumber (k := k) hG hG hbound hF).const_mul t))
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      dsimp only
      have hepos := (extDistance_pos_of_lowerBound k hbound
        (not_isZero_iter_of_isSplitGenerator hG hF n)).2
      have hle := Real.log_le_log (hepos t)
        (extDistance_le_extDistance_zero_mul_exp_extTopShift (k := k) G ((iter F n).obj G) ht)
      rw [Real.log_mul (hepos 0).ne' (Real.exp_pos _).ne', Real.log_exp] at hle
      rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith)

/-- Lower linear envelope for `t ≤ 0`: $t \tau^-(F) \le h_t(F)$. -/
theorem mul_lowerShiftingNumber_le_categoricalEntropy {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {t : ℝ} (ht : t ≤ 0) :
    t * lowerShiftingNumber G F ≤ categoricalEntropy G F t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simpa using categoricalEntropy_zero_nonneg (k := k) hG hbound hF
  refine le_of_tendsto_of_tendsto
    ((tendsto_extBotShift_div_lowerShiftingNumber (k := k) hG hG hbound hF).const_mul t)
    (tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF t)
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      dsimp only
      have hle := Real.log_le_log (Real.exp_pos _) (exp_extBotShift_mul_le_extDistance (k := k)
        (extDistance_pos_of_lowerBound k hbound (not_isZero_iter_of_isSplitGenerator hG hF n)).1 t)
      rw [Real.log_exp] at hle
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith)

/-- Upper linear envelope for `t ≤ 0`: $h_t(F) \le h_0(F) + t \tau^-(F)$. -/
theorem categoricalEntropy_le_zero_add_mul_lowerShiftingNumber {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {t : ℝ} (ht : t ≤ 0) :
    categoricalEntropy G F t ≤ categoricalEntropy G F 0 + t * lowerShiftingNumber G F := by
  rcases eq_or_lt_of_le ht with rfl | _; · simp
  refine le_of_tendsto_of_tendsto
    (tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF t)
    ((tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF 0).add
      ((tendsto_extBotShift_div_lowerShiftingNumber (k := k) hG hG hbound hF).const_mul t))
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      dsimp only
      have hepos := (extDistance_pos_of_lowerBound k hbound
        (not_isZero_iter_of_isSplitGenerator hG hF n)).2
      have hle := Real.log_le_log (hepos t)
        (extDistance_le_extDistance_zero_mul_exp_extBotShift (k := k) G ((iter F n).obj G) ht)
      rw [Real.log_mul (hepos 0).ne' (Real.exp_pos _).ne', Real.log_exp] at hle
      rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith)

/-- Always $\tau^-(F) \le \tau^+(F)$. -/
theorem lowerShiftingNumber_le_upperShiftingNumber {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) : lowerShiftingNumber G F ≤ upperShiftingNumber G F :=
  le_of_tendsto_of_tendsto
    (tendsto_extBotShift_div_lowerShiftingNumber (k := k) hG hG hbound hF)
    (tendsto_extTopShift_div_upperShiftingNumber (k := k) hG hG hbound hF)
    (eventually_gt_atTop 0 |>.mono fun n _ ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast extBotShift_le_extTopShift G ((iter F n).obj G)) (Nat.cast_nonneg n))

/-- Generator independence of `upperShiftingNumber`. -/
theorem upperShiftingNumber_eq_of_isSplitGenerator {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁) (hG₂ : IsSplitGenerator G₂)
    (hbound : HasExtComplexityLowerBound k G₁) (hF : IsNotVirtuallyZero F) :
    upperShiftingNumber G₁ F = upperShiftingNumber G₂ F := by
  simp only [upperShiftingNumber_def,
    categoricalEntropy_eq_of_isSplitGenerator (k := k) hG₁ hG₂ hbound hF]

/-- Generator independence of `lowerShiftingNumber`. -/
theorem lowerShiftingNumber_eq_of_isSplitGenerator {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁) (hG₂ : IsSplitGenerator G₂)
    (hbound : HasExtComplexityLowerBound k G₁) (hF : IsNotVirtuallyZero F) :
    lowerShiftingNumber G₁ F = lowerShiftingNumber G₂ F := by
  simp only [lowerShiftingNumber_def,
    categoricalEntropy_eq_of_isSplitGenerator (k := k) hG₁ hG₂ hbound hF]

/-- Generator independence of `shiftingNumber`. -/
theorem shiftingNumber_eq_of_isSplitGenerator {G₁ G₂ : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG₁ : IsSplitGenerator G₁) (hG₂ : IsSplitGenerator G₂)
    (hbound : HasExtComplexityLowerBound k G₁) (hF : IsNotVirtuallyZero F) :
    shiftingNumber G₁ F = shiftingNumber G₂ F := by
  simp only [shiftingNumber_def,
    upperShiftingNumber_eq_of_isSplitGenerator (k := k) hG₁ hG₂ hbound hF,
    lowerShiftingNumber_eq_of_isSplitGenerator (k := k) hG₁ hG₂ hbound hF]

end ShiftingNumbers

section FunctorialProperties

variable {k : Type u_k} [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [Linear k D] [IsGradHomFinite k D] [∀ n : ℤ, (shiftFunctor D n).Linear k]

private instance instCommShiftIter' (F : D ⥤ D) [F.CommShift ℤ] : ∀ n : ℕ, (iter F n).CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 D).CommShift ℤ)
  | n + 1 => let _ := instCommShiftIter' F n; inferInstanceAs ((iter F n ⋙ F).CommShift ℤ)

private instance instIsTriangulatedIter' (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ∀ n : ℕ, (iter F n).IsTriangulated
  | 0 => inferInstanceAs ((𝟭 D).IsTriangulated)
  | n + 1 => let _ := instIsTriangulatedIter' F n; inferInstanceAs ((iter F n ⋙ F).IsTriangulated)

private instance instAdditiveIter (F : D ⥤ D) [F.Additive] : ∀ n : ℕ, (iter F n).Additive
  | 0 => inferInstanceAs ((𝟭 D).Additive)
  | n + 1 => let _ := instAdditiveIter F n; inferInstanceAs ((iter F n ⋙ F).Additive)

private instance instLinearIter (F : D ⥤ D) [F.Additive] [F.Linear k] :
    ∀ n : ℕ, (iter F n).Linear k
  | 0 => inferInstanceAs ((𝟭 D).Linear k)
  | n + 1 =>
    let _ := instAdditiveIter F n; let _ := instLinearIter F n
    inferInstanceAs ((iter F n ⋙ F).Linear k)

private noncomputable def compShiftIterIso (F : D ⥤ D) [F.CommShift ℤ] (m : ℤ) :
    ∀ n : ℕ, iter (F ⋙ shiftFunctor D m) n ≅ iter F n ⋙ shiftFunctor D ((n : ℤ) * m)
  | 0 => (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (𝟭 D) (by simpa using (shiftFunctorZero D ℤ).symm)
  | n + 1 =>
      Functor.isoWhiskerRight (compShiftIterIso F m n) (F ⋙ shiftFunctor D m) ≪≫
        Functor.associator (iter F n) (shiftFunctor D ((n : ℤ) * m)) (F ⋙ shiftFunctor D m) ≪≫
        Functor.isoWhiskerLeft (iter F n)
          ((Functor.associator _ F (shiftFunctor D m)).symm ≪≫
            Functor.isoWhiskerRight (F.commShiftIso ((n : ℤ) * m)) (shiftFunctor D m) ≪≫
            Functor.associator F (shiftFunctor D ((n : ℤ) * m)) (shiftFunctor D m) ≪≫
            Functor.isoWhiskerLeft F
              (shiftFunctorAdd' D ((n : ℤ) * m) m (((n + 1 : ℕ) : ℤ) * m)
                (by push_cast; ring)).symm) ≪≫
        (Functor.associator (iter F n) F _).symm

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Shift compatibility of categorical entropy**: $h_t(F \circ [m]) = h_t(F) + m t$. -/
theorem categoricalEntropy_comp_shiftFunctor {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (m : ℤ) (t : ℝ) :
    categoricalEntropy G (F ⋙ shiftFunctor D m) t = categoricalEntropy G F t + (m : ℝ) * t := by
  have hten' : Tendsto (fun n : ℕ ↦
      Real.log (complexity G ((iter (F ⋙ shiftFunctor D m) n).obj G) t).toReal / n)
      atTop (𝓝 (categoricalEntropy G F t + (m : ℝ) * t)) :=
    ((tendsto_categoricalEntropy (k := k) hG hbound hF t).add tendsto_const_nhds).congr' <|
      eventually_gt_atTop 0 |>.mono fun n hn ↦ by
        dsimp only
        obtain ⟨hp, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
          (not_isZero_iter_of_isSplitGenerator hG hF n) t
        rw [complexity_congr (Iso.refl G) ((compShiftIterIso F m n).app G) t,
          Functor.comp_obj, complexity_shift_right, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' hp.ne',
          Real.log_exp, add_div]
        push_cast; rw [mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne', add_comm]
  rw [categoricalEntropy_def, hten'.limUnder_eq]

/-- **Shift compatibility of upper shifting number**: $\tau^+(F \circ [m]) = \tau^+(F) + m$. -/
theorem upperShiftingNumber_comp_shiftFunctor {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (m : ℤ) : upperShiftingNumber G (F ⋙ shiftFunctor D m) = upperShiftingNumber G F + m :=
  (((tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG hbound hF).add
    tendsto_const_nhds).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      rw [categoricalEntropy_comp_shiftFunctor (k := k) hG hbound hF m t, add_div,
        mul_div_cancel_right₀ _ ht.ne'])).limUnder_eq

/-- **Shift compatibility of lower shifting number**: $\tau^-(F \circ [m]) = \tau^-(F) + m$. -/
theorem lowerShiftingNumber_comp_shiftFunctor {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (m : ℤ) : lowerShiftingNumber G (F ⋙ shiftFunctor D m) = lowerShiftingNumber G F + m :=
  (((tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG hbound hF).add
    tendsto_const_nhds).congr' (eventually_lt_atBot (0 : ℝ) |>.mono fun t ht ↦ by
      rw [categoricalEntropy_comp_shiftFunctor (k := k) hG hbound hF m t, add_div,
        mul_div_cancel_right₀ _ ht.ne])).limUnder_eq

/-- **Shift compatibility of shifting number**: $\tau(F \circ [m]) = \tau(F) + m$. -/
theorem shiftingNumber_comp_shiftFunctor {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (m : ℤ) : shiftingNumber G (F ⋙ shiftFunctor D m) = shiftingNumber G F + m := by
  rw [shiftingNumber_def, shiftingNumber_def,
    upperShiftingNumber_comp_shiftFunctor (k := k) hG hbound hF m,
    lowerShiftingNumber_comp_shiftFunctor (k := k) hG hbound hF m]; ring

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Power compatibility of categorical entropy**: for `n ≥ 1`, $h_t(F^n) = n h_t(F)$. -/
theorem categoricalEntropy_iter {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    categoricalEntropy G (iter F n) t = (n : ℝ) * categoricalEntropy G F t := by
  have hsub := (tendsto_categoricalEntropy (k := k) hG hbound hF t).comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left n h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hn⟩)
  exact ((hsub.const_mul (n : ℝ)).congr' <| eventually_gt_atTop 0 |>.mono fun m _ ↦ by
    dsimp only [Function.comp_apply]
    rw [complexity_congr (Iso.refl G) ((iterMulIso F n m).app G) t, Nat.cast_mul,
      mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_pos.mpr hn).ne']).limUnder_eq

/-- **Power compatibility of upper shifting number**: for `n ≥ 1`, $\tau^+(F^n) = n \tau^+(F)$. -/
theorem upperShiftingNumber_iter {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    {n : ℕ} (hn : 0 < n) : upperShiftingNumber G (iter F n) = (n : ℝ) * upperShiftingNumber G F :=
  (((tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG hbound hF).const_mul
    (n : ℝ)).congr fun t ↦ by
      rw [categoricalEntropy_iter (k := k) hG hbound hF hn t, mul_div_assoc]).limUnder_eq

/-- **Power compatibility of lower shifting number**: for `n ≥ 1`, $\tau^-(F^n) = n \tau^-(F)$. -/
theorem lowerShiftingNumber_iter {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    {n : ℕ} (hn : 0 < n) : lowerShiftingNumber G (iter F n) = (n : ℝ) * lowerShiftingNumber G F :=
  (((tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG hbound hF).const_mul
    (n : ℝ)).congr fun t ↦ by
      rw [categoricalEntropy_iter (k := k) hG hbound hF hn t, mul_div_assoc]).limUnder_eq

/-- **Power compatibility of shifting number**: for `n ≥ 1`, $\tau(F^n) = n \tau(F)$. -/
theorem shiftingNumber_iter {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    {n : ℕ} (hn : 0 < n) : shiftingNumber G (iter F n) = (n : ℝ) * shiftingNumber G F := by
  rw [shiftingNumber_def, shiftingNumber_def, upperShiftingNumber_iter (k := k) hG hbound hF hn,
    lowerShiftingNumber_iter (k := k) hG hbound hF hn]; ring

omit [IsTriangulated D] in
private lemma isSplitGenerator_equivalence_functor_obj {F : D ⥤ D} [F.IsEquivalence]
    [F.CommShift ℤ] [F.IsTriangulated] {G : D} (hG : IsSplitGenerator G) :
    IsSplitGenerator (F.obj G) := fun E' ↦
  let ⟨T⟩ := hG (F.inv.obj E')
  ⟨(T.map F).congr (Iso.refl _) (F.asEquivalence.counitIso.app E')⟩

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] in
private lemma isNotVirtuallyZero_of_isEquivalence (F : D ⥤ D) [F.IsEquivalence]
    (hNT : ∃ X : D, ¬ IsZero X) : IsNotVirtuallyZero F := fun n ↦ by
  obtain ⟨X, hX⟩ := hNT; have _ : (iter F n).IsEquivalence := inferInstance
  exact ⟨X, fun hz ↦ hX (IsZero.of_full_of_faithful_of_isZero (iter F n) X hz)⟩

private noncomputable def equivalence_iter_adjIso (e : D ≌ D) :
    ∀ n : ℕ, iter e.functor n ⋙ iter e.inverse n ≅ 𝟭 D
  | 0 => Iso.refl (𝟭 D)
  | n + 1 =>
      Functor.associator _ e.functor _ ≪≫ Functor.isoWhiskerLeft (iter e.functor n)
        (Functor.isoWhiskerLeft e.functor (iterSuccIso' e.inverse n) ≪≫
          (Functor.associator e.functor e.inverse _).symm ≪≫
          Functor.isoWhiskerRight e.unitIso.symm (iter e.inverse n) ≪≫
          Functor.leftUnitor _) ≪≫ equivalence_iter_adjIso e n

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [IsGradHomFinite k D] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
private lemma extDistance_equivalence_iter_adj (e : D ≌ D) (hCS' : e.inverse.CommShift ℤ)
    (hAdd' : e.inverse.Additive) (hLin' : e.inverse.Linear k) (X Y : D) (n : ℕ) (t : ℝ) :
    extDistance k ((iter e.functor n).obj X) Y t =
      extDistance k X ((iter e.inverse n).obj Y) t := by
  have _ : (iter e.inverse n).IsEquivalence := inferInstance
  simp only [extDistance_def]; congr 1; ext m; let F := iter e.inverse n
  exact ((LinearEquiv.ofBijective (F.mapLinearMap (R := k))
    ⟨fun _ _ h ↦ F.map_injective h, fun g ↦ ⟨F.preimage g, F.map_preimage g⟩⟩) ≪≫ₗ
      { toFun := fun f ↦ ((equivalence_iter_adjIso e n).inv.app X) ≫ f ≫
          (F.commShiftIso (-m)).hom.app Y
        invFun := fun g ↦ ((equivalence_iter_adjIso e n).hom.app X) ≫ g ≫
          (F.commShiftIso (-m)).inv.app Y
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp
        map_add' := fun _ _ ↦ by simp [Preadditive.comp_add, Preadditive.add_comp]
        map_smul' := fun _ _ ↦ by simp [Linear.comp_smul, Linear.smul_comp] }).finrank_eq ▸ rfl

/-- **Serre duality inversion of categorical entropy**: $h_t(e^{-1}) = h_{-t}(e)$. -/
theorem categoricalEntropy_equivalence_inverse (S : SerreFunctor k D) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (e : D ≌ D) (hCS : e.functor.CommShift ℤ)
    (hTri : e.functor.IsTriangulated) (hCS' : e.inverse.CommShift ℤ)
    (hTri' : e.inverse.IsTriangulated) (hLin' : e.inverse.Linear k) {G : D}
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hNT : ∃ X : D, ¬ IsZero X) (t : ℝ) :
    categoricalEntropy G e.inverse t = categoricalEntropy G e.functor (-t) := by
  have h1 := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG
    (isSplitGenerator_equivalence_functor_obj hG : IsSplitGenerator (S.functor.obj G))
    hbound (isNotVirtuallyZero_of_isEquivalence e.inverse hNT) t
  have h2 := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound
    (isNotVirtuallyZero_of_isEquivalence e.functor hNT) (-t)
  exact tendsto_nhds_unique (h1.congr fun n ↦ by
    rw [← extDistance_equivalence_iter_adj (k := k) e hCS' inferInstance hLin' G
      (S.functor.obj G) n t, extDistance_serreFunctor_right S ((iter e.functor n).obj G) G t]) h2

/-- **Serre duality inversion of upper shifting number**: $\tau^+(e^{-1}) = -\tau^-(e)$. -/
theorem upperShiftingNumber_equivalence_inverse (S : SerreFunctor k D) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (e : D ≌ D) (hCS : e.functor.CommShift ℤ)
    (hTri : e.functor.IsTriangulated) (hCS' : e.inverse.CommShift ℤ)
    (hTri' : e.inverse.IsTriangulated) (hLin' : e.inverse.Linear k) {G : D}
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hNT : ∃ X : D, ¬ IsZero X) :
    upperShiftingNumber G e.inverse = - lowerShiftingNumber G e.functor :=
  ((((tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG hbound
    (isNotVirtuallyZero_of_isEquivalence e.functor hNT)).comp
    tendsto_neg_atTop_atBot).neg).congr fun t ↦ by
      simp [categoricalEntropy_equivalence_inverse S e hCS hTri hCS' hTri' hLin' hG hbound hNT t,
        div_neg]).limUnder_eq

/-- **Serre duality inversion of lower shifting number**: $\tau^-(e^{-1}) = -\tau^+(e)$. -/
theorem lowerShiftingNumber_equivalence_inverse (S : SerreFunctor k D) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (e : D ≌ D) (hCS : e.functor.CommShift ℤ)
    (hTri : e.functor.IsTriangulated) (hCS' : e.inverse.CommShift ℤ)
    (hTri' : e.inverse.IsTriangulated) (hLin' : e.inverse.Linear k) {G : D}
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hNT : ∃ X : D, ¬ IsZero X) :
    lowerShiftingNumber G e.inverse = - upperShiftingNumber G e.functor :=
  ((((tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG hbound
    (isNotVirtuallyZero_of_isEquivalence e.functor hNT)).comp
    tendsto_neg_atBot_atTop).neg).congr fun t ↦ by
      simp [categoricalEntropy_equivalence_inverse S e hCS hTri hCS' hTri' hLin' hG hbound hNT t,
        div_neg]).limUnder_eq

/-- **Serre duality inversion of shifting number**: $\tau(e^{-1}) = -\tau(e)$. -/
theorem shiftingNumber_equivalence_inverse (S : SerreFunctor k D) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (e : D ≌ D) (hCS : e.functor.CommShift ℤ)
    (hTri : e.functor.IsTriangulated) (hCS' : e.inverse.CommShift ℤ)
    (hTri' : e.inverse.IsTriangulated) (hLin' : e.inverse.Linear k) {G : D}
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hNT : ∃ X : D, ¬ IsZero X) :
    shiftingNumber G e.inverse = - shiftingNumber G e.functor := by
  rw [shiftingNumber_def, shiftingNumber_def,
    upperShiftingNumber_equivalence_inverse S e hCS hTri hCS' hTri' hLin' hG hbound hNT,
    lowerShiftingNumber_equivalence_inverse S e hCS hTri hCS' hTri' hLin' hG hbound hNT]; ring

private def compIterShiftIso (F F' : D ⥤ D) :
    ∀ n : ℕ, iter (F ⋙ F') (n + 1) ≅ F ⋙ iter (F' ⋙ F) n ⋙ F'
  | 0 => Functor.leftUnitor (F ⋙ F') ≪≫ Functor.isoWhiskerLeft F (Functor.leftUnitor F').symm
  | n + 1 =>
      Functor.isoWhiskerRight (compIterShiftIso F F' n) (F ⋙ F') ≪≫
        Functor.associator F (iter (F' ⋙ F) n ⋙ F') (F ⋙ F') ≪≫
        Functor.isoWhiskerLeft F
          (Functor.associator (iter (F' ⋙ F) n) F' (F ⋙ F') ≪≫
            Functor.isoWhiskerLeft (iter (F' ⋙ F) n) (Functor.associator F' F F').symm ≪≫
            (Functor.associator (iter (F' ⋙ F) n) (F' ⋙ F) F').symm)

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
private lemma categoricalEntropy_comp_le {G : D} {F F' : D ⥤ D} (hCSF : F.CommShift ℤ)
    (hTriF : F.IsTriangulated) (hCSF' : F'.CommShift ℤ) (hTriF' : F'.IsTriangulated)
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hFF' : IsNotVirtuallyZero (F ⋙ F')) (hF'F : IsNotVirtuallyZero (F' ⋙ F)) (t : ℝ) :
    categoricalEntropy G (F ⋙ F') t ≤ categoricalEntropy G (F' ⋙ F) t := by
  have h1 := tendsto_categoricalEntropy (k := k) hG hbound hFF' t
  have h2 := tendsto_categoricalEntropy (k := k) hG hbound hF'F t
  have hFG_lt := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG (F.obj G)
  have hF'G_lt := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG (F'.obj G)
  have hFGnz : ¬ IsZero (F.obj G) := fun hz ↦
    not_isZero_iter_of_isSplitGenerator hG hFF' 1
      ((F'.map_isZero hz).of_iso ((iterOneIso (F ⋙ F')).app G).symm)
  have hF'Gnz : ¬ IsZero (F'.obj G) := fun hz ↦
    not_isZero_iter_of_isSplitGenerator hG hF'F 1
      ((F.map_isZero hz).of_iso ((iterOneIso (F' ⋙ F)).app G).symm)
  obtain ⟨hFGp, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound hFGnz t
  obtain ⟨hF'Gp, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound hF'Gnz t
  set C : ℝ := Real.log (complexity G (F'.obj G) t).toReal +
    Real.log (complexity G (F.obj G) t).toReal
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ)).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at this
    exact this.congr' <| eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; push_cast; field_simp
  have hRhs := (h2.mul hrat).add ((tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [mul_one, add_zero] at hRhs
  refine le_of_tendsto_of_tendsto (h1.comp (tendsto_add_atTop_nat 1)) hRhs ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  obtain ⟨hp1, _⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hFF' (n + 1)) t
  obtain ⟨hp2, hlt2⟩ := complexity_toReal_pos_of_lowerBound k hG hbound
    (not_isZero_iter_of_isSplitGenerator hG hF'F n) t
  have hA := (complexity_comp_le hlt2 ((complexity_map_le _ G (F.obj G) t).trans_lt hFG_lt)).trans
    (mul_le_mul_right (complexity_map_le _ G (F.obj G) t) _)
  have hB : complexity G ((iter (F ⋙ F') (n + 1)).obj G) t ≤ complexity G (F'.obj G) t *
      (complexity G ((iter (F' ⋙ F) n).obj G) t * complexity G (F.obj G) t) := by
    rw [complexity_congr (Iso.refl G) ((compIterShiftIso F F' n).app G) t]
    exact (complexity_comp_le hF'G_lt
      ((complexity_map_le F' G _ t).trans_lt (hA.trans_lt (ENNReal.mul_lt_top hlt2 hFG_lt)))).trans
      (mul_le_mul_right ((complexity_map_le F' G _ t).trans hA) _)
  have hreal : (complexity G ((iter (F ⋙ F') (n + 1)).obj G) t).toReal ≤
      (complexity G (F'.obj G) t).toReal * ((complexity G ((iter (F' ⋙ F) n).obj G) t).toReal *
        (complexity G (F.obj G) t).toReal) := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top hF'G_lt.ne (ENNReal.mul_ne_top hlt2.ne hFG_lt.ne)) hB
  have hlog := Real.log_le_log hp1 hreal
  rw [Real.log_mul hF'Gp.ne' (mul_pos hp2 hFGp).ne', Real.log_mul hp2.ne' hFGp.ne'] at hlog
  rw [div_mul_div_cancel₀ (Nat.cast_pos.mpr hn).ne', ← add_div,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.succ_pos n))]
  dsimp only [C]; linarith

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Cyclic invariance of categorical entropy**: $h_t(F' \circ F) = h_t(F \circ F')$. -/
theorem categoricalEntropy_comp_comm {G : D} {F F' : D ⥤ D} (hCSF : F.CommShift ℤ)
    (hTriF : F.IsTriangulated) (hCSF' : F'.CommShift ℤ) (hTriF' : F'.IsTriangulated)
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hFF' : IsNotVirtuallyZero (F ⋙ F')) (hF'F : IsNotVirtuallyZero (F' ⋙ F)) (t : ℝ) :
    categoricalEntropy G (F ⋙ F') t = categoricalEntropy G (F' ⋙ F) t :=
  le_antisymm (categoricalEntropy_comp_le (k := k) hCSF hTriF hCSF' hTriF' hG hbound hFF' hF'F t)
    (categoricalEntropy_comp_le (k := k) hCSF' hTriF' hCSF hTriF hG hbound hF'F hFF' t)

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Cyclic invariance of upper shifting number**: $\tau^+(F' \circ F) = \tau^+(F \circ F')$. -/
theorem upperShiftingNumber_comp_comm {G : D} {F F' : D ⥤ D} (hCSF : F.CommShift ℤ)
    (hTriF : F.IsTriangulated) (hCSF' : F'.CommShift ℤ) (hTriF' : F'.IsTriangulated)
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hFF' : IsNotVirtuallyZero (F ⋙ F')) (hF'F : IsNotVirtuallyZero (F' ⋙ F)) :
    upperShiftingNumber G (F ⋙ F') = upperShiftingNumber G (F' ⋙ F) := by
  simp only [upperShiftingNumber_def,
    categoricalEntropy_comp_comm (k := k) hCSF hTriF hCSF' hTriF' hG hbound hFF' hF'F]

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Cyclic invariance of lower shifting number**: $\tau^-(F' \circ F) = \tau^-(F \circ F')$. -/
theorem lowerShiftingNumber_comp_comm {G : D} {F F' : D ⥤ D} (hCSF : F.CommShift ℤ)
    (hTriF : F.IsTriangulated) (hCSF' : F'.CommShift ℤ) (hTriF' : F'.IsTriangulated)
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hFF' : IsNotVirtuallyZero (F ⋙ F')) (hF'F : IsNotVirtuallyZero (F' ⋙ F)) :
    lowerShiftingNumber G (F ⋙ F') = lowerShiftingNumber G (F' ⋙ F) := by
  simp only [lowerShiftingNumber_def,
    categoricalEntropy_comp_comm (k := k) hCSF hTriF hCSF' hTriF' hG hbound hFF' hF'F]

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Cyclic invariance of shifting number**: $\tau(F' \circ F) = \tau(F \circ F')$. -/
theorem shiftingNumber_comp_comm {G : D} {F F' : D ⥤ D} (hCSF : F.CommShift ℤ)
    (hTriF : F.IsTriangulated) (hCSF' : F'.CommShift ℤ) (hTriF' : F'.IsTriangulated)
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hFF' : IsNotVirtuallyZero (F ⋙ F')) (hF'F : IsNotVirtuallyZero (F' ⋙ F)) :
    shiftingNumber G (F ⋙ F') = shiftingNumber G (F' ⋙ F) := by
  simp only [shiftingNumber_def,
    upperShiftingNumber_comp_comm (k := k) hCSF hTriF hCSF' hTriF' hG hbound hFF' hF'F,
    lowerShiftingNumber_comp_comm (k := k) hCSF hTriF hCSF' hTriF' hG hbound hFF' hF'F]

omit [IsTriangulated D] in
/-- **Conjugacy invariance of categorical entropy** along an equivalence `e : D ≌ D'`. -/
theorem categoricalEntropy_conjugate {D' : Type*} [Category* D'] [HasZeroObject D']
    [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (e : D ≌ D') (hCS : e.functor.CommShift ℤ) (hTri : e.functor.IsTriangulated)
    (hCS' : e.inverse.CommShift ℤ) (hTri' : e.inverse.IsTriangulated) (G : D) (F : D ⥤ D) (t : ℝ) :
    categoricalEntropy (e.functor.obj G) ((e.inverse ⋙ F) ⋙ e.functor) t =
      categoricalEntropy G F t := by
  simp only [categoricalEntropy_def]; congr 1; ext n
  have hcongr := complexity_congr (Iso.refl (e.functor.obj G))
    ((transportedEndofunctorIterIso e F n).app G) t
  change complexity (e.functor.obj G)
    ((iter ((e.inverse ⋙ F) ⋙ e.functor) n).obj (e.functor.obj G)) t =
    complexity (e.functor.obj G) (e.functor.obj ((iter F n).obj G)) t at hcongr
  have heq : complexity (e.functor.obj G)
      ((iter ((e.inverse ⋙ F) ⋙ e.functor) n).obj (e.functor.obj G)) t =
      complexity G ((iter F n).obj G) t :=
    hcongr.trans <| le_antisymm (complexity_map_le e.functor G ((iter F n).obj G) t) <|
      (complexity_congr (e.unitIso.app G) (e.unitIso.app ((iter F n).obj G)) t).le.trans
        (complexity_map_le e.inverse (e.functor.obj G) (e.functor.obj ((iter F n).obj G)) t)
  rw [heq]

omit [IsTriangulated D] in
/-- **Conjugacy invariance of upper shifting number** along an equivalence `e : D ≌ D'`. -/
theorem upperShiftingNumber_conjugate {D' : Type*} [Category* D'] [HasZeroObject D']
    [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (e : D ≌ D') (hCS : e.functor.CommShift ℤ) (hTri : e.functor.IsTriangulated)
    (hCS' : e.inverse.CommShift ℤ) (hTri' : e.inverse.IsTriangulated) (G : D) (F : D ⥤ D) :
    upperShiftingNumber (e.functor.obj G) ((e.inverse ⋙ F) ⋙ e.functor) =
      upperShiftingNumber G F := by
  simp only [upperShiftingNumber_def, categoricalEntropy_conjugate e hCS hTri hCS' hTri']

omit [IsTriangulated D] in
/-- **Conjugacy invariance of lower shifting number** along an equivalence `e : D ≌ D'`. -/
theorem lowerShiftingNumber_conjugate {D' : Type*} [Category* D'] [HasZeroObject D']
    [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (e : D ≌ D') (hCS : e.functor.CommShift ℤ) (hTri : e.functor.IsTriangulated)
    (hCS' : e.inverse.CommShift ℤ) (hTri' : e.inverse.IsTriangulated) (G : D) (F : D ⥤ D) :
    lowerShiftingNumber (e.functor.obj G) ((e.inverse ⋙ F) ⋙ e.functor) =
      lowerShiftingNumber G F := by
  simp only [lowerShiftingNumber_def, categoricalEntropy_conjugate e hCS hTri hCS' hTri']

omit [IsTriangulated D] in
/-- **Conjugacy invariance of shifting number** along an equivalence `e : D ≌ D'`. -/
theorem shiftingNumber_conjugate {D' : Type*} [Category* D'] [HasZeroObject D']
    [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (e : D ≌ D') (hCS : e.functor.CommShift ℤ) (hTri : e.functor.IsTriangulated)
    (hCS' : e.inverse.CommShift ℤ) (hTri' : e.inverse.IsTriangulated) (G : D) (F : D ⥤ D) :
    shiftingNumber (e.functor.obj G) ((e.inverse ⋙ F) ⋙ e.functor) = shiftingNumber G F := by
  simp only [shiftingNumber_def, upperShiftingNumber_conjugate e hCS hTri hCS' hTri',
    lowerShiftingNumber_conjugate e hCS hTri hCS' hTri']

/-- **Bounded Hom-support constancy of categorical entropy**: if $\mathrm{Hom}(G, F^n G[r]) = 0$
for all $n \ge 0$ and $|r| \ge M$, then $h_t(F) = h_0(F)$. -/
theorem categoricalEntropy_eq_zero_param_of_bounded_support {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {M : ℕ}
    (hsupp : ∀ (n : ℕ) (r : ℤ), M ≤ r.natAbs → Subsingleton (G ⟶ ((iter F n).obj G)⟦r⟧)) (t : ℝ) :
    categoricalEntropy G F t = categoricalEntropy G F 0 := by
  have ht := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF t
  have h0 := tendsto_log_extDistance_div_categoricalEntropy (k := k) hG hG hbound hF 0
  have hsand (n : ℕ) (hn : 0 < n) :
      Real.log (extDistance k G ((iter F n).obj G) 0) / n - (M : ℝ) * |t| / n ≤
        Real.log (extDistance k G ((iter F n).obj G) t) / n ∧
      Real.log (extDistance k G ((iter F n).obj G) t) / n ≤
        Real.log (extDistance k G ((iter F n).obj G) 0) / n + (M : ℝ) * |t| / n := by
    have hepos := (extDistance_pos_of_lowerBound k hbound
      (not_isZero_iter_of_isSplitGenerator hG hF n)).2
    have hmem_bd : ∀ r ∈ (finite_extSupport k G ((iter F n).obj G)).toFinset, |(r : ℝ)| ≤ M := by
      intro r hr
      have hlt : (-r).natAbs < M := lt_of_not_ge fun hge ↦
        ((finite_extSupport k G ((iter F n).obj G)).mem_toFinset.mp hr) (hsupp n (-r) hge)
      have hnat : r.natAbs ≤ M := by simp only [Int.natAbs_neg] at hlt; omega
      have habs : |(r : ℝ)| = (r.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [habs]; exact_mod_cast hnat
    have hle_lo : Real.exp (-(M : ℝ) * |t|) * extDistance k G ((iter F n).obj G) 0 ≤
        extDistance k G ((iter F n).obj G) t := by
      rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hexp : -(M : ℝ) * |t| ≤ (r : ℝ) * t := by
        have := neg_abs_le ((r : ℝ) * t); rw [abs_mul] at this
        linarith [mul_le_mul_of_nonneg_right (hmem_bd r hr) (abs_nonneg t)]
      simpa [mul_comm (Real.exp _)] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (Nat.cast_nonneg (Module.finrank k (G ⟶ ((iter F n).obj G)⟦-r⟧)))
    have hle_hi : extDistance k G ((iter F n).obj G) t ≤
        Real.exp ((M : ℝ) * |t|) * extDistance k G ((iter F n).obj G) 0 := by
      rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hexp : (r : ℝ) * t ≤ (M : ℝ) * |t| := by
        have := le_abs_self ((r : ℝ) * t); rw [abs_mul] at this
        linarith [mul_le_mul_of_nonneg_right (hmem_bd r hr) (abs_nonneg t)]
      simpa [mul_comm (Real.exp _)] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (Nat.cast_nonneg (Module.finrank k (G ⟶ ((iter F n).obj G)⟦-r⟧)))
    have hl1 := Real.log_le_log (mul_pos (Real.exp_pos _) (hepos 0)) hle_lo
    have hl2 := Real.log_le_log (hepos t) hle_hi
    rw [Real.log_mul (Real.exp_pos _).ne' (hepos 0).ne', Real.log_exp] at hl1 hl2
    exact ⟨by rw [← sub_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith,
      by rw [← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]; linarith⟩
  have hHi := h0.add ((tendsto_const_nhds (x := (M : ℝ) * |t|)).div_atTop
    tendsto_natCast_atTop_atTop)
  have hLo := h0.sub ((tendsto_const_nhds (x := (M : ℝ) * |t|)).div_atTop
    tendsto_natCast_atTop_atTop)
  rw [add_zero] at hHi; rw [sub_zero] at hLo
  exact le_antisymm
    (le_of_tendsto_of_tendsto ht hHi (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hsand n hn).2))
    (le_of_tendsto_of_tendsto hLo ht (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hsand n hn).1))

/-- **Bounded Hom-support vanishing of upper shifting number**: $\tau^+(F) = 0$. -/
theorem upperShiftingNumber_eq_zero_of_bounded_support {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {M : ℕ}
    (hsupp : ∀ (n : ℕ) (r : ℤ), M ≤ r.natAbs → Subsingleton (G ⟶ ((iter F n).obj G)⟦r⟧)) :
    upperShiftingNumber G F = 0 :=
  ((tendsto_const_nhds (x := categoricalEntropy G F 0) |>.div_atTop tendsto_id).congr fun t ↦ by
    rw [categoricalEntropy_eq_zero_param_of_bounded_support (k := k) hG hbound hF hsupp t]; rfl
  ).limUnder_eq

/-- **Bounded Hom-support vanishing of lower shifting number**: $\tau^-(F) = 0$. -/
theorem lowerShiftingNumber_eq_zero_of_bounded_support {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {M : ℕ}
    (hsupp : ∀ (n : ℕ) (r : ℤ), M ≤ r.natAbs → Subsingleton (G ⟶ ((iter F n).obj G)⟦r⟧)) :
    lowerShiftingNumber G F = 0 :=
  ((tendsto_const_nhds (x := categoricalEntropy G F 0) |>.div_atBot tendsto_id).congr fun t ↦ by
    rw [categoricalEntropy_eq_zero_param_of_bounded_support (k := k) hG hbound hF hsupp t]; rfl
  ).limUnder_eq

/-- **Bounded Hom-support vanishing of shifting number**: $\tau(F) = 0$. -/
theorem shiftingNumber_eq_zero_of_bounded_support {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) {M : ℕ}
    (hsupp : ∀ (n : ℕ) (r : ℤ), M ≤ r.natAbs → Subsingleton (G ⟶ ((iter F n).obj G)⟦r⟧)) :
    shiftingNumber G F = 0 := by
  rw [shiftingNumber_def,
    upperShiftingNumber_eq_zero_of_bounded_support (k := k) hG hbound hF hsupp,
    lowerShiftingNumber_eq_zero_of_bounded_support (k := k) hG hbound hF hsupp]; simp

end FunctorialProperties

section LegendreTransform

variable {k : Type u_k} [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [Linear k D] [IsGradHomFinite k D] [∀ n : ℤ, (shiftFunctor D n).Linear k]

/-- **Effective domain of the Legendre–Fenchel transform of categorical entropy**:
$\{s \in \mathbb{R} \mid h^*_s(F) \neq \top\} = [\tau^-(F), \tau^+(F)]$. -/
theorem entropyLegendreTransform_effectiveDomain {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) : {s : ℝ | entropyLegendreTransform G F s ≠ ⊤} =
      Set.Icc (lowerShiftingNumber G F) (upperShiftingNumber G F) := by
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun hne ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hfin : ∀ t : ℝ,
        t * s - categoricalEntropy G F t ≤ (entropyLegendreTransform G F s).toReal := fun t ↦ by
      have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun x ↦ (categoricalEntropy G F x : EReal)) t s
      rw [← entropyLegendreTransform_def] at hsub
      have hbot : entropyLegendreTransform G F s ≠ ⊥ := by
        rw [entropyLegendreTransform_def]
        exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
          (f := fun x ↦ (categoricalEntropy G F x : EReal)) (x := 0) (EReal.coe_ne_top _) s
      rw [← EReal.coe_toReal hne hbot, LinearMap.mul_apply', ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hsub; exact hsub
    set M := (entropyLegendreTransform G F s).toReal
    have htBot : Tendsto (fun t : ℝ ↦ s - M / t) atBot (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub
        ((tendsto_const_nhds (x := M)).div_atBot tendsto_id)
    have htTop : Tendsto (fun t : ℝ ↦ s - M / t) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub
        ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)
    exact ⟨le_of_tendsto_of_tendsto
      (tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG hbound hF) htBot
      (eventually_lt_atBot (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only; have := hfin t; rw [le_sub_iff_add_le, ← add_div, div_le_iff_of_neg ht]
        linarith),
      le_of_tendsto_of_tendsto htTop
        (tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG hbound hF)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by
          dsimp only; have := hfin t; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht]; linarith)⟩
  · have hle : entropyLegendreTransform G F s ≤ ((0 : ℝ) : EReal) :=
      TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun t ↦ by
        rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
        by_cases ht : 0 ≤ t
        · linarith [mul_upperShiftingNumber_le_categoricalEntropy (k := k) hG hbound hF ht,
            mul_le_mul_of_nonneg_left hhi ht]
        · have ht' : t ≤ 0 := le_of_not_ge ht
          linarith [mul_lowerShiftingNumber_le_categoricalEntropy (k := k) hG hbound hF ht',
            mul_le_mul_of_nonpos_left hlo ht']
    exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top 0))

omit [IsTriangulated D] in
/-- Lower bound on `entropyLegendreTransform`: for every `s : ℝ`, $-h_0(F) \le h^*_s(F)$. -/
theorem neg_categoricalEntropy_zero_le_entropyLegendreTransform (G : D) (F : D ⥤ D) (s : ℝ) :
    ((-categoricalEntropy G F 0 : ℝ) : EReal) ≤ entropyLegendreTransform G F s := by
  simpa [entropyLegendreTransform_def] using TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun t ↦ (categoricalEntropy G F t : EReal)) 0 s

/-- **Minimum attainment of `entropyLegendreTransform`**: there exists
$s \in [\tau^-(F), \tau^+(F)]$ such that $h^*_s(F) = -h_0(F)$. -/
theorem exists_entropyLegendreTransform_eq_neg_zero {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) : ∃ s ∈ Set.Icc (lowerShiftingNumber G F) (upperShiftingNumber G F),
      entropyLegendreTransform G F s = ((-categoricalEntropy G F 0 : ℝ) : EReal) := by
  have hconv := convexOn_categoricalEntropy (k := k) hG hbound hF
  let h := categoricalEntropy G F
  let S : Set ℝ := (fun t : ℝ ↦ (h t - h 0) / t) '' Set.Iio 0
  have hne : S.Nonempty := ⟨(h (-1) - h 0) / (-1), -1, by norm_num, rfl⟩
  have hbdd : BddAbove S := ⟨(h 1 - h 0) / 1, by
    rintro _ ⟨t, ht, rfl⟩
    simpa [h] using hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ t) (Set.mem_univ 1)
      (ne_of_lt ht) one_ne_zero (ht.le.trans zero_le_one)⟩
  let s₀ := sSup S
  have heq : entropyLegendreTransform G F s₀ = ((-categoricalEntropy G F 0 : ℝ) : EReal) :=
    le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun t ↦ by
      rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h1 : (h t - h 0) / t ≤ s₀ := le_csSup hbdd ⟨t, ht, rfl⟩
        rw [div_le_iff_of_neg ht] at h1; linarith
      · simp
      · have h1 : s₀ ≤ (h t - h 0) / t := csSup_le hne <| by
          rintro _ ⟨u, hu, rfl⟩
          simpa [h] using hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ u) (Set.mem_univ t)
            (ne_of_lt hu) (ne_of_gt ht) (hu.le.trans ht.le)
        rw [le_div_iff₀ ht] at h1; linarith)
      (neg_categoricalEntropy_zero_le_entropyLegendreTransform G F s₀)
  exact ⟨s₀, by rw [← entropyLegendreTransform_effectiveDomain (k := k) hG hbound hF]; simp [heq],
    heq⟩

omit [∀ n : ℤ, (shiftFunctor D n).Linear k] in
/-- **Shift law for `entropyLegendreTransform`**: $h^*_s(F \circ [m]) = h^*_{s - m}(F)$. -/
theorem entropyLegendreTransform_comp_shiftFunctor {G : D} {F : D ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (m : ℤ) (s : ℝ) :
    entropyLegendreTransform G (F ⋙ shiftFunctor D m) s = entropyLegendreTransform G F (s - m) := by
  simp only [entropyLegendreTransform_def, TauCeti.fenchelConjugate_apply, LinearMap.mul_apply']
  congr 1; ext t
  rw [categoricalEntropy_comp_shiftFunctor (k := k) hG hbound hF m t,
    ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

end LegendreTransform

/-! ### Concrete `[Nontrivial]` witnesses for `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` -/

section BoundedDerivedRatShiftingWitness

attribute [local instance] HasDerivedCategory.standard

/-- Upper shifting number of `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` is `m`. -/
theorem upperShiftingNumber_shiftFunctor_boundedDerivedRat (m : ℤ) :
    upperShiftingNumber boundedDerivedRatLine
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) = m :=
  (tendsto_const_nhds.congr' <| eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by
    rw [categoricalEntropy_shiftFunctor_boundedDerivedRat,
      mul_div_cancel_right₀ _ ht.ne']).limUnder_eq

/-- Lower shifting number of `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` is `m`. -/
theorem lowerShiftingNumber_shiftFunctor_boundedDerivedRat (m : ℤ) :
    lowerShiftingNumber boundedDerivedRatLine
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) = m :=
  (tendsto_const_nhds.congr' <| eventually_lt_atBot (0 : ℝ) |>.mono fun t ht ↦ by
    rw [categoricalEntropy_shiftFunctor_boundedDerivedRat,
      mul_div_cancel_right₀ _ ht.ne]).limUnder_eq

/-- Shifting number of `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` is `m`. -/
theorem shiftingNumber_shiftFunctor_boundedDerivedRat (m : ℤ) :
    shiftingNumber boundedDerivedRatLine
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) = m := by
  rw [shiftingNumber_def, upperShiftingNumber_shiftFunctor_boundedDerivedRat,
    lowerShiftingNumber_shiftFunctor_boundedDerivedRat]; ring

/-- The Legendre–Fenchel transform of `shiftFunctor _ m` on `D^b(FGModuleCat ℚ)` equals `0` at
`s = m` and `⊤` for `s ≠ m`. -/
theorem entropyLegendreTransform_shiftFunctor_boundedDerivedRat (m : ℤ) (s : ℝ) :
    entropyLegendreTransform boundedDerivedRatLine
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) s =
      if s = m then ((0 : ℝ) : EReal) else ⊤ := by
  simp only [entropyLegendreTransform_def, TauCeti.fenchelConjugate_apply, LinearMap.mul_apply',
    categoricalEntropy_shiftFunctor_boundedDerivedRat]
  split_ifs with hs
  · subst hs
    have h0 : (fun t : ℝ ↦ ((t * (m : ℝ) : ℝ) : EReal) - (((m : ℝ) * t : ℝ) : EReal)) =
        fun _ ↦ ((0 : ℝ) : EReal) := by ext t; rw [← EReal.coe_sub, mul_comm, sub_self]
    rw [h0, ciSup_const]
  · refine eq_top_iff.mpr (le_iSup_iff.mpr fun b hb ↦ ?_); by_contra hlt
    have htop : b ≠ ⊤ := fun h ↦ hlt (by simp [h])
    have hsub : ∀ t : ℝ, ((t * (s - m) : ℝ) : EReal) ≤ b := fun t ↦ by
      have := hb t; rw [← EReal.coe_sub] at this; convert this using 2; ring
    have hbot : b ≠ ⊥ := fun h ↦ by
      have := hsub 0; rw [h, zero_mul] at this; exact not_lt_of_ge this (EReal.bot_lt_coe 0)
    have hleR : ∀ t : ℝ, t * (s - m) ≤ b.toReal := fun t ↦ by
      have := hsub t; rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at this; exact this
    have := hleR ((b.toReal + 1) / (s - m))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs)] at this; linarith

end BoundedDerivedRatShiftingWitness

end CategoryTheory.Triangulated
