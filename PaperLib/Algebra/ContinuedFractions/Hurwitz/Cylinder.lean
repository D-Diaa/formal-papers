module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cylinders, Range Sets, and Regularity for Hurwitz Continued Fractions

Cylinders (`cylinder`), range sets (`range`, `rangeStep`), regularity (`IsRegularPrefix`,
`regularPrefixes`, `regularExtensions`, `IsRegularSeq`, `IsRegularComplex`), (Lean with standard
axioms) finite-state
range closure (`finite_range_set`, `finite_pos_volume_range`), interior rotated-quadrant inclusion
(`exists_pow_I_mul_interior_range_subset`, `1 / 4` volume lower bound, full-range extension
`exists_quadrant_range_snoc_eq_square`), Lebesgue nullness (`volume_not_isRegularComplex_eq_zero`),
witnesses, and Erratum 3 (`not_exists_pow_I_mul_range_subset_one_one_add_I`).
-/

@[expose] public section

namespace HurwitzContFract

open Complex Filter MeasureTheory Set Topology

/-! ### Hurwitz cylinders -/

/-- The $n$-th Hurwitz cylinder $\mathcal{C}_n(\mathbf{a})$, guarded by `rem z i.1 ≠ 0` so
totalized termination digits `0` cannot match `a i = 0`. -/
def cylinder (n : ℕ) (a : Fin n → GaussianInt) : Set ℂ :=
  {z ∈ square | ∀ i : Fin n, rem z i.1 ≠ 0 ∧ digit z (i.1 + 1) = a i}

theorem cylinder_def (n : ℕ) (a : Fin n → GaussianInt) :
    cylinder n a = {z ∈ square | ∀ i : Fin n, rem z i.1 ≠ 0 ∧ digit z (i.1 + 1) = a i} := rfl

@[simp, grind =] theorem mem_cylinder_iff {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ} :
    z ∈ cylinder n a ↔
      z ∈ square ∧ ∀ i : Fin n, rem z i.1 ≠ 0 ∧ digit z (i.1 + 1) = a i := Iff.rfl

@[simp, grind =] theorem cylinder_zero (a : Fin 0 → GaussianInt) : cylinder 0 a = square := by
  ext z; simp

theorem cylinder_subset_square (n : ℕ) (a : Fin n → GaussianInt) : cylinder n a ⊆ square :=
  fun _ hz ↦ hz.1

theorem rem_ne_zero_of_mem_cylinder {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ cylinder n a) (i : Fin n) : rem z i.1 ≠ 0 := (hz.2 i).1

theorem digit_eq_of_mem_cylinder {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ cylinder n a) (i : Fin n) : digit z (i.1 + 1) = a i := (hz.2 i).2

theorem cylinder_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    cylinder (n + 1) (Fin.snoc a b) =
      {z ∈ cylinder n a | rem z n ≠ 0 ∧ digit z (n + 1) = b} := by
  ext z; simp only [mem_cylinder_iff, mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc,
    Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]; tauto

theorem cylinder_snoc_subset {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    cylinder (n + 1) (Fin.snoc a b) ⊆ cylinder n a := by rw [cylinder_snoc]; exact fun _ h ↦ h.1

/-- If any digit in `a` has algebraic norm `< 2`, the cylinder is empty. -/
theorem cylinder_eq_empty_of_norm_lt_two {n : ℕ} {a : Fin n → GaussianInt}
    (h : ∃ i : Fin n, (a i).norm < 2) : cylinder n a = ∅ :=
  let ⟨i, hi⟩ := h
  Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    have h2 := two_le_norm_digit_succ (rem_ne_zero_of_mem_cylinder hz i)
    rw [digit_eq_of_mem_cylinder hz i] at h2; omega

theorem cylinder_snoc_zero_eq_empty {n : ℕ} (a : Fin n → GaussianInt) :
    cylinder (n + 1) (Fin.snoc a 0) = ∅ :=
  cylinder_eq_empty_of_norm_lt_two ⟨Fin.last n, by simp [Zsqrtd.norm_zero]⟩

theorem disjoint_cylinder {n : ℕ} {a a' : Fin n → GaussianInt} (hne : a ≠ a') :
    Disjoint (cylinder n a) (cylinder n a') :=
  Set.disjoint_left.mpr fun _ hza hza' ↦ hne (funext fun i ↦
    (digit_eq_of_mem_cylinder hza i).symm.trans (digit_eq_of_mem_cylinder hza' i))

theorem measurableSet_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    MeasurableSet (cylinder n a) := by
  rw [show cylinder n a = square ∩ ⋂ i : Fin n,
      ({z : ℂ | rem z i.1 ≠ 0} ∩ {z : ℂ | digit z (i.1 + 1) = a i}) by ext z; simp]
  exact measurableSet_square.inter (MeasurableSet.iInter fun i ↦
    ((measurableSet_singleton 0).preimage (measurable_rem i.1)).compl.inter
      ((measurableSet_singleton (a i)).preimage (measurable_digit (i.1 + 1))))

theorem mem_cylinder_digit {n : ℕ} {z : ℂ} (hz : z ∈ square) (hrem : ∀ k < n, rem z k ≠ 0) :
    z ∈ cylinder n (fun i : Fin n ↦ digit z (i.1 + 1)) := ⟨hz, fun i ↦ ⟨hrem i.1 i.2, rfl⟩⟩

theorem iUnion_cylinder_eq (n : ℕ) :
    ⋃ a : Fin n → GaussianInt, cylinder n a = {z ∈ square | ∀ k < n, rem z k ≠ 0} := by
  ext z; exact ⟨fun ⟨_, ⟨_, rfl⟩, hz⟩ ↦ ⟨hz.1, fun k hk ↦ (hz.2 ⟨k, hk⟩).1⟩,
    fun ⟨hz, hr⟩ ↦ Set.mem_iUnion.mpr ⟨fun i : Fin n ↦ digit z (i.1 + 1), mem_cylinder_digit hz hr⟩⟩

/-! ### Range sets, one-step transitions, and local inverses -/

/-- The $n$-th range set $\mathfrak{F}_n(\mathbf{a}) = T^n[\mathcal{C}_n(\mathbf{a})]$. -/
noncomputable def range (n : ℕ) (a : Fin n → GaussianInt) : Set ℂ :=
  (gaussMap^[n]) '' cylinder n a

theorem range_def (n : ℕ) (a : Fin n → GaussianInt) :
    range n a = (gaussMap^[n]) '' cylinder n a := rfl

theorem range_subset_square (n : ℕ) (a : Fin n → GaussianInt) : range n a ⊆ square := by
  rintro _ ⟨z, hz, rfl⟩; cases n with
  | zero => simpa using hz.1
  | succ _ => rw [Function.iterate_succ_apply']; exact gaussMap_mem_square _

@[simp, grind =] theorem range_zero (a : Fin 0 → GaussianInt) : range 0 a = square := by
  simp [range_def]

/-- One-step range transition `{w ∈ square | (w + b)⁻¹ ∈ S \ {0}}`. -/
def rangeStep (b : GaussianInt) (S : Set ℂ) : Set ℂ := {w ∈ square | (w + (b : ℂ))⁻¹ ∈ S \ {0}}

theorem rangeStep_def (b : GaussianInt) (S : Set ℂ) :
    rangeStep b S = {w ∈ square | (w + (b : ℂ))⁻¹ ∈ S \ {0}} := rfl

@[simp, grind =] theorem mem_rangeStep_iff {b : GaussianInt} {S : Set ℂ} {w : ℂ} :
    w ∈ rangeStep b S ↔ w ∈ square ∧ (w + (b : ℂ))⁻¹ ∈ S \ {0} := Iff.rfl

theorem rangeStep_subset_square (b : GaussianInt) (S : Set ℂ) : rangeStep b S ⊆ square :=
  fun _ hw ↦ hw.1

@[simp, grind =] theorem rangeStep_empty (b : GaussianInt) : rangeStep b ∅ = ∅ := by ext w; simp

theorem rangeStep_eq_empty_of_norm_lt_two {b : GaussianInt} {S : Set ℂ} (hS : S ⊆ square)
    (hb : b.norm < 2) : rangeStep b S = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    have h2 := two_le_norm_round_inv_of_mem_puncturedSquare ⟨hS hw.2.1, hw.2.2⟩
    rw [sub_mem_square_iff_round_eq.mp (by rw [inv_inv, add_sub_cancel_right]; exact hw.1)] at h2
    omega

/-- One-step recursion for range sets under `Fin.snoc`. -/
theorem range_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    range (n + 1) (Fin.snoc a b) = rangeStep b (range n a) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; rw [cylinder_snoc] at hz; have hrem := rem_of_mem_square hz.1.1 n
    have hune : gaussMap^[n] z ≠ 0 := hrem ▸ hz.2.1
    have hrb : round (gaussMap^[n] z)⁻¹ = b := by
      have := hz.2.2; rwa [digit_succ_of_ne_zero hz.2.1, hrem] at this
    have hT : gaussMap^[n + 1] z = (gaussMap^[n] z)⁻¹ - (b : ℂ) := by
      rw [Function.iterate_succ_apply', gaussMap_of_ne_zero hune, hrb]
    exact ⟨by rw [Function.iterate_succ_apply']; exact gaussMap_mem_square _,
      by rw [hT, sub_add_cancel, inv_inv]; exact ⟨z, hz.1, rfl⟩,
      by rw [hT, sub_add_cancel, inv_inv]; exact hune⟩
  · rintro ⟨hw, ⟨⟨z, hz, hzu⟩, hu0⟩⟩; have hrem := rem_of_mem_square hz.1 n
    have hne : rem z n ≠ 0 := by rw [hrem, hzu]; exact hu0
    have hinv : (rem z n)⁻¹ = w + (b : ℂ) := by rw [hrem, hzu, inv_inv]
    have hrb : round (rem z n)⁻¹ = b :=
      sub_mem_square_iff_round_eq.mp (by rw [hinv, add_sub_cancel_right]; exact hw)
    exact ⟨z, by rw [cylinder_snoc]; exact ⟨hz, hne, by rw [digit_succ_of_ne_zero hne, hrb]⟩,
      by rw [Function.iterate_succ_apply', ← hrem, gaussMap_of_ne_zero hne, hrb, hinv]; ring⟩

theorem cylinder_nonempty_iff_range_nonempty {n : ℕ} {a : Fin n → GaussianInt} :
    (cylinder n a).Nonempty ↔ (range n a).Nonempty := Set.image_nonempty.symm

theorem measurableSet_range (n : ℕ) (a : Fin n → GaussianInt) : MeasurableSet (range n a) := by
  induction n with
  | zero => rw [range_zero]; exact measurableSet_square
  | succ n ih =>
    rw [← Fin.snoc_init_self a, range_snoc, rangeStep_def]
    exact measurableSet_square.inter (((ih (Fin.init a)).diff (measurableSet_singleton 0)).preimage
      (measurable_inv.comp (measurable_id.add_const _)))

private noncomputable def stepFwd (b : GaussianInt) (z : ℂ) : ℂ := z⁻¹ - (b : ℂ)

private noncomputable def stepInv (b : GaussianInt) (w : ℂ) : ℂ := (w + (b : ℂ))⁻¹

private noncomputable def cylFwd : (n : ℕ) → (Fin n → GaussianInt) → ℂ → ℂ
  | 0, _, z => z | n + 1, a, z => stepFwd (a (Fin.last n)) (cylFwd n (Fin.init a) z)

private noncomputable def cylInv : (n : ℕ) → (Fin n → GaussianInt) → ℂ → ℂ
  | 0, _, w => w | n + 1, a, w => cylInv n (Fin.init a) (stepInv (a (Fin.last n)) w)

private lemma cylFwd_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) (z : ℂ) :
    cylFwd (n + 1) (Fin.snoc a b) z = stepFwd b (cylFwd n a z) := by simp [cylFwd]

private lemma cylInv_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) (w : ℂ) :
    cylInv (n + 1) (Fin.snoc a b) w = cylInv n a (stepInv b w) := by simp [cylInv]

private lemma cylFwd_eq_iterate {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ cylinder n a) : cylFwd n a z = gaussMap^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.snoc_init_self a] at hz ⊢; rw [cylinder_snoc] at hz
    rw [cylFwd_snoc, ih hz.1, Function.iterate_succ_apply']
    have hrem := rem_of_mem_square hz.1.1 n; have hdig : digit z (n + 1) = a (Fin.last n) := hz.2.2
    rw [digit_succ_of_ne_zero hz.2.1, hrem] at hdig
    rw [gaussMap_of_ne_zero (hrem ▸ hz.2.1), stepFwd, hdig]

private lemma cylInv_cylFwd_eventually {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ cylinder n a) :
    ContinuousAt (cylFwd n a) z ∧ ∀ᶠ z' in 𝓝 z, cylInv n a (cylFwd n a z') = z' := by
  induction n with
  | zero => exact ⟨continuousAt_id, Eventually.of_forall fun _ ↦ rfl⟩
  | succ n ih =>
    rw [← Fin.snoc_init_self a] at hz ⊢; rw [cylinder_snoc] at hz; obtain ⟨hcont, hev⟩ := ih hz.1
    have hu0 : cylFwd n (Fin.init a) z ≠ 0 := by
      rw [cylFwd_eq_iterate hz.1]; exact (rem_of_mem_square hz.1.1 n) ▸ hz.2.1
    refine ⟨?_, ?_⟩
    · rw [show cylFwd (n + 1) (Fin.snoc (Fin.init a) (a (Fin.last n))) =
          stepFwd (a (Fin.last n)) ∘ cylFwd n (Fin.init a) from funext (cylFwd_snoc _ _)]
      exact ((continuousAt_inv₀ hu0).sub continuousAt_const).comp hcont
    · filter_upwards [hev, hcont.eventually (isOpen_ne.mem_nhds hu0)] with z' hz' _
      rw [cylFwd_snoc, cylInv_snoc, stepInv, stepFwd, sub_add_cancel, inv_inv, hz']

private lemma cylFwd_cylInv_eventually {n : ℕ} {a : Fin n → GaussianInt} {w : ℂ}
    (hw : w ∈ range n a) : DifferentiableAt ℂ (cylInv n a) w ∧ cylInv n a w ∈ cylinder n a ∧
      ∀ᶠ w' in 𝓝 w, cylFwd n a (cylInv n a w') = w' := by
  induction n generalizing w with
  | zero =>
    rw [range_zero] at hw
    exact ⟨differentiableAt_id, by rwa [cylinder_zero], .of_forall fun _ ↦ rfl⟩
  | succ n ih =>
    rw [← Fin.snoc_init_self a] at hw ⊢; rw [range_snoc] at hw; set b := a (Fin.last n)
    have hne : w + (b : ℂ) ≠ 0 := fun h0 ↦ hw.2.2 (by rw [h0, inv_zero]; exact Set.mem_singleton 0)
    have hsi : DifferentiableAt ℂ (stepInv b) w :=
      DifferentiableAt.comp (x := w) ((differentiableAt_inv_iff (𝕜 := ℂ)).mpr hne)
        (DifferentiableAt.add (𝕜 := ℂ) differentiableAt_id (differentiableAt_const (b : ℂ)))
    obtain ⟨hdiff, hmem, hev⟩ := ih hw.2.1
    change cylInv n (Fin.init a) (stepInv b w) ∈ cylinder n (Fin.init a) at hmem
    have hrem := rem_of_mem_square hmem.1 n
    have hval : gaussMap^[n] (cylInv n (Fin.init a) (stepInv b w)) = stepInv b w := by
      rw [← cylFwd_eq_iterate hmem]; exact hev.self_of_nhds
    refine ⟨?_, ?_, ?_⟩
    · rw [show cylInv (n + 1) (Fin.snoc (Fin.init a) b) =
          cylInv n (Fin.init a) ∘ stepInv b from funext (cylInv_snoc _ _)]
      exact DifferentiableAt.comp (x := w) hdiff hsi
    · rw [cylInv_snoc, cylinder_snoc]
      have hne' : rem (cylInv n (Fin.init a) (stepInv b w)) n ≠ 0 := by
        rw [hrem, hval]; exact hw.2.2
      refine ⟨hmem, hne', ?_⟩
      rw [digit_succ_of_ne_zero hne', hrem, hval, stepInv, inv_inv]
      exact sub_mem_square_iff_round_eq.mp (by rw [add_sub_cancel_right]; exact hw.1)
    · filter_upwards [hsi.continuousAt.eventually hev,
        (continuousAt_id.add continuousAt_const).eventually (isOpen_ne.mem_nhds hne)] with w' hw' _
      rw [cylInv_snoc, cylFwd_snoc, hw', stepFwd, stepInv, inv_inv, add_sub_cancel_right]

private lemma image_cylInv_range (n : ℕ) (a : Fin n → GaussianInt) :
    cylInv n a '' range n a = cylinder n a := by
  ext z; refine ⟨fun ⟨_, hw, h⟩ ↦ h ▸ (cylFwd_cylInv_eventually hw).2.1, fun hz ↦
    ⟨gaussMap^[n] z, ⟨z, hz, rfl⟩, ?_⟩⟩
  rw [← cylFwd_eq_iterate hz]; exact (cylInv_cylFwd_eventually hz).2.self_of_nhds

/-- On any cylinder `cylinder n a`, `gaussMap^[n]` is injective. -/
theorem injOn_iterate_gaussMap_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    Set.InjOn (gaussMap^[n]) (cylinder n a) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
  have h1 := (cylInv_cylFwd_eventually hz₁).2.self_of_nhds
  have h2 := (cylInv_cylFwd_eventually hz₂).2.self_of_nhds
  rw [cylFwd_eq_iterate hz₁] at h1; rw [cylFwd_eq_iterate hz₂] at h2; rw [← h1, ← h2, heq]

/-- On any cylinder `cylinder n a`, `gaussMap^[n]` is a bijection onto `range n a`. -/
theorem bijOn_iterate_gaussMap_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    Set.BijOn (gaussMap^[n]) (cylinder n a) (range n a) :=
  ⟨fun _ hz ↦ ⟨_, hz, rfl⟩, injOn_iterate_gaussMap_cylinder n a, fun _ hw ↦ hw⟩

private lemma one_lt_norm_sub_of_four_le_norm {c : GaussianInt} (hc : 4 ≤ c.norm)
    {w : ℂ} (hw : w ∈ square) : 1 < ‖w - (c : ℂ)‖ := by
  have hcn : (2 : ℝ) ≤ ‖(c : ℂ)‖ := by
    have : (4 : ℝ) ≤ ‖(c : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast hc
    nlinarith [norm_nonneg (c : ℂ)]
  have htri : ‖(c : ℂ)‖ - ‖w‖ ≤ ‖w - (c : ℂ)‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (c : ℂ) w
  linarith [norm_lt_one_of_mem_square hw]

/-- One-step range formula `range 1 ![b] = {w ∈ square | (w + b)⁻¹ ∈ puncturedSquare}`. -/
theorem range_one (b : GaussianInt) :
    range 1 ![b] = {w ∈ square | (w + (b : ℂ))⁻¹ ∈ puncturedSquare} := by
  rw [show (![b] : Fin 1 → GaussianInt) = Fin.snoc Fin.elim0 b by funext i; fin_cases i; rfl,
    range_snoc, range_zero, rangeStep_def, puncturedSquare_def]

/-- Exact characterization of `range 1 ![b]` via exteriors of the four unit disks. -/
theorem range_one_eq_inter (b : GaussianInt) :
    range 1 ![b] = square ∩ (fun w : ℂ ↦ w + (b : ℂ)) ⁻¹'
      (closedExterior (-1) ∩ closedExterior Complex.I ∩ openExterior 1 ∩
        openExterior (-Complex.I)) := by
  rw [range_one]; ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, ← image_inv_puncturedSquare]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨(w + (b : ℂ))⁻¹, h, inv_inv _⟩,
    fun ⟨_, hu, huw⟩ ↦ by rw [← huw, inv_inv]; exact hu⟩

private lemma toComplex_shift (w : ℂ) (p b : GaussianInt) :
    w - ((p - b : GaussianInt) : ℂ) = w + (b : ℂ) - (p : ℂ) := by
  rw [GaussianInt.toComplex_sub]; ring

private lemma mem_range_one_iff_disks {b : GaussianInt} {w : ℂ} :
    w ∈ range 1 ![b] ↔ w ∈ square ∧
      1 ≤ ‖w - ((⟨-1, 0⟩ - b : GaussianInt) : ℂ)‖ ∧ 1 ≤ ‖w - ((⟨0, 1⟩ - b : GaussianInt) : ℂ)‖ ∧
      1 < ‖w - ((⟨1, 0⟩ - b : GaussianInt) : ℂ)‖ ∧ 1 < ‖w - ((⟨0, -1⟩ - b : GaussianInt) : ℂ)‖ := by
  rw [range_one_eq_inter]
  simp only [mem_inter_iff, mem_preimage, mem_closedExterior_iff, mem_openExterior_iff,
    toComplex_shift, GaussianInt.toComplex_def', Int.cast_neg, Int.cast_one, Int.cast_zero,
    zero_mul, add_zero, one_mul, zero_add, neg_mul]; tauto

private lemma norm_le_three_coords {c : GaussianInt} (h : c.norm ≤ 3) :
    (c.re = -1 ∨ c.re = 0 ∨ c.re = 1) ∧ (c.im = -1 ∨ c.im = 0 ∨ c.im = 1) := by
  have hsq : c.re * c.re + c.im * c.im ≤ 3 := by simpa [Zsqrtd.norm_def] using h
  exact ⟨by have : -1 ≤ c.re ∧ c.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega,
    by have : -1 ≤ c.im ∧ c.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega⟩

/-- Whenever `8 ≤ b.norm`, `range 1 ![b]` is the full fundamental square. -/
theorem range_one_eq_square_of_eight_le_norm {b : GaussianInt} (hb : 8 ≤ b.norm) :
    range 1 ![b] = square := by
  rw [range_one_eq_inter]; refine Set.inter_eq_left.mpr fun w hw ↦ ?_
  have hwbd : ‖w‖ < 3 / 4 := by nlinarith [norm_sq_le_half_of_mem_square hw, norm_nonneg w]
  have hbn : (11 / 4 : ℝ) < ‖(b : ℂ)‖ := by
    have : (8 : ℝ) ≤ ‖(b : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast hb
    nlinarith [norm_nonneg (b : ℂ)]
  have hchk : ∀ e : ℂ, ‖e‖ = 1 → 1 < ‖w + (b : ℂ) - e‖ := fun e he ↦ by
    have h1 := norm_sub_norm_le (b : ℂ) (e - w); have h2 := norm_sub_le e w
    rw [show (b : ℂ) - (e - w) = w + (b : ℂ) - e by ring] at h1; linarith
  simp only [mem_preimage, mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff]
  exact ⟨⟨⟨(hchk (-1) (by simp)).le, (hchk Complex.I Complex.norm_I).le⟩,
    hchk 1 (by simp)⟩, hchk (-Complex.I) (by simp)⟩

/-! ### Regularity predicates -/

/-- A finite prefix `a` is **regular** if `cylinder n a` has nonempty topological interior. -/
def IsRegularPrefix (n : ℕ) (a : Fin n → GaussianInt) : Prop := (interior (cylinder n a)).Nonempty

theorem isRegularPrefix_def (n : ℕ) (a : Fin n → GaussianInt) :
    IsRegularPrefix n a ↔ (interior (cylinder n a)).Nonempty := Iff.rfl

theorem isRegularPrefix_zero (a : Fin 0 → GaussianInt) : IsRegularPrefix 0 a := by
  rw [isRegularPrefix_def, cylinder_zero, interior_square]
  exact ⟨0, by simp [Complex.mem_reProdIm]; norm_num⟩

/-- A prefix `a` is regular iff `range n a` has nonempty interior. -/
theorem isRegularPrefix_iff_interior_range_nonempty {n : ℕ} {a : Fin n → GaussianInt} :
    IsRegularPrefix n a ↔ (interior (range n a)).Nonempty := by
  constructor
  · rintro ⟨z, hz⟩; have hzc : z ∈ cylinder n a := interior_subset hz
    obtain ⟨hdiff, _, hev⟩ := cylFwd_cylInv_eventually ⟨z, hzc, rfl⟩
    have hinv_z : cylInv n a (gaussMap^[n] z) = z := by
      rw [← cylFwd_eq_iterate hzc]; exact (cylInv_cylFwd_eventually hzc).2.self_of_nhds
    refine ⟨gaussMap^[n] z, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hdiff.continuousAt.eventually
      (hinv_z.symm ▸ mem_interior_iff_mem_nhds.mp hz), hev] with w' hm' hf'
    exact ⟨cylInv n a w', hm', by rw [← cylFwd_eq_iterate hm', hf']⟩
  · rintro ⟨w, hw⟩; obtain ⟨_, hzc, hev_w⟩ := cylFwd_cylInv_eventually (interior_subset hw)
    obtain ⟨hcont, hev_z⟩ := cylInv_cylFwd_eventually hzc
    refine ⟨cylInv n a w, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hcont.eventually
      (hev_w.self_of_nhds.symm ▸ mem_interior_iff_mem_nhds.mp hw), hev_z] with z' hr' hinv'
    have := (cylFwd_cylInv_eventually hr').2.1; rwa [hinv'] at this

theorem isRegularPrefix_of_snoc {n : ℕ} {a : Fin n → GaussianInt} {b : GaussianInt}
    (h : IsRegularPrefix (n + 1) (Fin.snoc a b)) : IsRegularPrefix n a :=
  h.mono (interior_mono (cylinder_snoc_subset a b))

/-- The set $\Omega_R(n)$ of regular prefixes of length $n$. -/
def regularPrefixes (n : ℕ) : Set (Fin n → GaussianInt) := {a | IsRegularPrefix n a}

theorem regularPrefixes_def (n : ℕ) : regularPrefixes n = {a | IsRegularPrefix n a} := rfl

@[simp, grind =] theorem mem_regularPrefixes_iff {n : ℕ} {a : Fin n → GaussianInt} :
    a ∈ regularPrefixes n ↔ IsRegularPrefix n a := Iff.rfl

/-- The set $R(\mathbf{a}; m)$ of length-$m$ regular extensions of `a`. -/
def regularExtensions {n : ℕ} (a : Fin n → GaussianInt) (m : ℕ) : Set (Fin m → GaussianInt) :=
  {b | IsRegularPrefix (n + m) (Fin.append a b)}

theorem regularExtensions_def {n : ℕ} (a : Fin n → GaussianInt) (m : ℕ) :
    regularExtensions a m = {b | IsRegularPrefix (n + m) (Fin.append a b)} := rfl

@[simp, grind =] theorem mem_regularExtensions_iff {n m : ℕ} {a : Fin n → GaussianInt}
    {b : Fin m → GaussianInt} :
    b ∈ regularExtensions a m ↔ IsRegularPrefix (n + m) (Fin.append a b) := Iff.rfl

/-- An infinite sequence `a` is **regular** if every positive-length prefix is regular. -/
def IsRegularSeq (a : ℕ → GaussianInt) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsRegularPrefix n (fun i : Fin n ↦ a (i.1 + 1))

theorem isRegularSeq_def (a : ℕ → GaussianInt) :
    IsRegularSeq a ↔ ∀ n : ℕ, 1 ≤ n → IsRegularPrefix n (fun i : Fin n ↦ a (i.1 + 1)) := Iff.rfl

theorem isRegularSeq_iff_forall (a : ℕ → GaussianInt) :
    IsRegularSeq a ↔ ∀ n : ℕ, IsRegularPrefix n (fun i : Fin n ↦ a (i.1 + 1)) :=
  ⟨fun h n ↦ match n with | 0 => isRegularPrefix_zero _ | n + 1 => h (n + 1) (Nat.succ_pos n),
    fun h n _ ↦ h n⟩

/-- `z : ℂ` is **regular** if it is not Gaussian rational and its digit sequence is regular. -/
def IsRegularComplex (z : ℂ) : Prop := ¬ GaussianInt.IsGaussianRational z ∧ IsRegularSeq (digit z)

theorem isRegularComplex_def (z : ℂ) :
    IsRegularComplex z ↔ ¬ GaussianInt.IsGaussianRational z ∧ IsRegularSeq (digit z) := Iff.rfl

/-! ### Finite-state range automaton and quadrant closure (under standard Lean axioms) -/

private inductive Cmp : Type | ge | gt | eq deriving DecidableEq

private instance : Finite Cmp :=
  Finite.of_injective (fun | .ge => (0 : Fin 3) | .gt => 1 | .eq => 2)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

private def Cmp.holds : Cmp → ℝ → Prop | .ge, x => 0 ≤ x | .gt, x => 0 < x | .eq, x => x = 0

private lemma Cmp.holds_div_iff (r : Cmp) {a d : ℝ} (hd : 0 < d) : r.holds (a / d) ↔ r.holds a := by
  cases r with
  | ge => exact ⟨fun h ↦ by have := mul_nonneg h hd.le; rwa [div_mul_cancel₀ _ hd.ne'] at this,
      fun h ↦ div_nonneg h hd.le⟩
  | gt => exact ⟨fun h ↦ by have := mul_pos h hd; rwa [div_mul_cancel₀ _ hd.ne'] at this,
      fun h ↦ div_pos h hd⟩
  | eq => simp only [Cmp.holds, div_eq_zero_iff, hd.ne', or_false]

private lemma Cmp.holds_mul_two_iff (r : Cmp) (a : ℝ) : r.holds (2 * a) ↔ r.holds a := by
  simpa [mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    (Cmp.holds_div_iff r (a := 2 * a) (d := 2) (by norm_num)).symm

private lemma Cmp.holds_sq_sub_one_iff (r : Cmp) {y : ℝ} (hy : 0 ≤ y) :
    r.holds (y ^ 2 - 1) ↔ r.holds (y - 1) := by
  cases r <;> (dsimp only [Cmp.holds]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩)

private def center : Fin 8 → GaussianInt :=
  ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩]

private def centerIdx? (c : GaussianInt) : Option (Fin 8) :=
  match c.re, c.im with
  | 1, 0 => some 0 | -1, 0 => some 1 | 0, 1 => some 2 | 0, -1 => some 3
  | 1, 1 => some 4 | 1, -1 => some 5 | -1, 1 => some 6 | -1, -1 => some 7
  | _, _ => none

private lemma eq_center_of_centerIdx? {c : GaussianInt} {i : Fin 8} (h : centerIdx? c = some i) :
    c = center i := by unfold centerIdx? at h; split at h <;> cases h <;> exact Zsqrtd.ext ‹_› ‹_›

private lemma four_le_norm_of_centerIdx?_none {c : GaussianInt} (h0 : c ≠ 0)
    (hn : centerIdx? c = none) : 4 ≤ c.norm := by
  by_contra hlt; obtain ⟨hre, him⟩ := norm_le_three_coords (c := c) (by omega)
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi <;>
    first | exact h0 (Zsqrtd.ext hr hi) | simp [centerIdx?, hr, hi] at hn

private noncomputable def atomVal (i : Fin 10) (w : ℂ) : ℝ :=
  if h : i.1 < 8 then ‖w - (center ⟨i.1, h⟩ : ℂ)‖ - 1
  else if i.1 = 8 then w.re + 1 / 2 else w.im + 1 / 2

private lemma atomVal_lt {i : Fin 10} (h : i.1 < 8) (w : ℂ) :
    atomVal i w = ‖w - (center ⟨i.1, h⟩ : ℂ)‖ - 1 := by simp [atomVal, h]

private lemma atomVal_eight (w : ℂ) : atomVal 8 w = w.re + 1 / 2 := by simp [atomVal]

private lemma atomVal_nine (w : ℂ) : atomVal 9 w = w.im + 1 / 2 := by simp [atomVal]

private def quadGood (k : Fin 4) (c : GaussianInt) : Prop :=
  match k with
  | 0 => 0 < c.re ∨ 0 < c.im | 1 => c.re < 0 ∨ 0 < c.im
  | 2 => c.re < 0 ∨ c.im < 0 | 3 => 0 < c.re ∨ c.im < 0

private def pickQuad (b : GaussianInt) : Fin 4 :=
  if 2 ≤ b.re then 2 else if b.re ≤ -2 then 0 else if 2 ≤ b.im then 2 else if b.im ≤ -2 then 0
  else if b.re = 1 ∧ b.im = 1 then 2 else if b.re = -1 ∧ b.im = 1 then 3
  else if b.re = -1 ∧ b.im = -1 then 0 else 1

private lemma quadGood_sub_of_abs_le_one {b p : GaussianInt} (hb : 2 ≤ b.norm)
    (hpr : |p.re| ≤ 1) (hpi : |p.im| ≤ 1) (hne : p - b ≠ 0) :
    quadGood (pickQuad b) (p - b) := by
  have hne' : p.re ≠ b.re ∨ p.im ≠ b.im := by
    by_contra h; push Not at h; exact hne (Zsqrtd.ext (by simp [h.1]) (by simp [h.2]))
  rw [abs_le] at hpr hpi; unfold pickQuad
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact Or.inl (by simp; omega)
  · exact Or.inl (by simp; omega)
  · exact Or.inr (by simp; omega)
  · exact Or.inr (by simp; omega)
  · simp [quadGood, h5.1, h5.2]; omega
  · simp [quadGood, h6.1, h6.2]; omega
  · simp [quadGood, h7.1, h7.2]; omega
  · have hnorm : 2 ≤ b.re * b.re + b.im * b.im := by simpa [Zsqrtd.norm_def] using hb
    have hb1 : b.re = 1 ∧ b.im = -1 := by
      rcases sq_eq_one_iff.mp (by nlinarith : b.re ^ 2 = 1) with r | r <;>
        rcases sq_eq_one_iff.mp (by nlinarith : b.im ^ 2 = 1) with i | i <;>
        first | exact ⟨r, i⟩ | exact (h5 ⟨r, i⟩).elim | exact (h6 ⟨r, i⟩).elim |
          exact (h7 ⟨r, i⟩).elim
    simp [quadGood, hb1.1, hb1.2]; omega

private def evalAtoms (A : Set (Fin 10 × Cmp)) : Set ℂ :=
  {w ∈ square | ∀ p ∈ A, p.2.holds (atomVal p.1 w)}

private def hasEq (A : Set (Fin 10 × Cmp)) : Prop := ∃ i : Fin 10, (i, .eq) ∈ A

private def IsGood (k : Fin 4) (S : Set ℂ) : Prop :=
  S = ∅ ∨ ∃ A : Set (Fin 10 × Cmp), S = evalAtoms A ∧
    ∀ p ∈ A, ∀ h : p.1.1 < 8, quadGood k (center ⟨p.1.1, h⟩)

private lemma isGood_square (k : Fin 4) : IsGood k square :=
  Or.inr ⟨∅, by ext w; simp [evalAtoms], fun _ h ↦ h.elim⟩

private lemma isGood_of_forall {k : Fin 4} {P : ℂ → Prop} (h : ∀ w ∈ square, P w) :
    IsGood k {w ∈ square | P w} := by
  rw [show {w ∈ square | P w} = square by ext w; exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, h w hw⟩⟩]
  exact isGood_square k

private lemma isGood_of_not {k : Fin 4} {P : ℂ → Prop} (h : ∀ w ∈ square, ¬ P w) :
    IsGood k {w ∈ square | P w} :=
  Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ h w hw.1 hw.2)

private lemma isGood_inter {k : Fin 4} {S₁ S₂ : Set ℂ} (h₁ : IsGood k S₁) (h₂ : IsGood k S₂) :
    IsGood k (S₁ ∩ S₂) := by
  rcases h₁ with rfl | ⟨A₁, rfl, g₁⟩; · exact Or.inl (Set.empty_inter _)
  rcases h₂ with rfl | ⟨A₂, rfl, g₂⟩; · exact Or.inl (Set.inter_empty _)
  refine Or.inr ⟨A₁ ∪ A₂, ?_, fun p hp ↦ hp.elim (g₁ p) (g₂ p)⟩
  ext w; simp only [evalAtoms, mem_inter_iff, mem_ofPred_eq, mem_union]
  exact ⟨fun ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hw, fun p hp ↦ hp.elim (h1 p) (h2 p)⟩,
    fun ⟨hw, h⟩ ↦ ⟨⟨hw, fun p hp ↦ h p (Or.inl hp)⟩, ⟨hw, fun p hp ↦ h p (Or.inr hp)⟩⟩⟩

private lemma isGood_iInter {ι : Sort*} {k : Fin 4} {F : ι → Set ℂ}
    (hF : ∀ i, IsGood k (F i)) : IsGood k (square ∩ ⋂ i, F i) := by
  by_cases hemp : ∃ i, F i = ∅
  · obtain ⟨i, hi⟩ := hemp
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      have := (mem_iInter.mp hw.2) i; rwa [hi] at this)
  · have hA : ∀ i, ∃ A : Set (Fin 10 × Cmp), F i = evalAtoms A ∧
        ∀ p ∈ A, ∀ h : p.1.1 < 8, quadGood k (center ⟨p.1.1, h⟩) :=
      fun i ↦ (hF i).resolve_left fun h0 ↦ hemp ⟨i, h0⟩
    choose A hAeq hAgood using hA
    refine Or.inr ⟨⋃ i, A i, ?_, fun p hp hlt ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp; exact hAgood i p hi hlt⟩
    ext w; simp only [evalAtoms, mem_ofPred_eq, mem_inter_iff, mem_iInter, hAeq, mem_iUnion]
    exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, fun p ⟨i, hi⟩ ↦ (h i).2 p hi⟩,
      fun ⟨hw, h⟩ ↦ ⟨hw, fun i ↦ ⟨hw, fun p hp ↦ h p ⟨i, hp⟩⟩⟩⟩

private lemma isGood_disk {k : Fin 4} {c : GaussianInt} (r : Cmp) (hc : c ≠ 0 → quadGood k c) :
    IsGood k {w ∈ square | r.holds (‖w - (c : ℂ)‖ - 1)} := by
  by_cases h0 : c = 0
  · subst h0; refine isGood_of_not fun w hw hr ↦ ?_
    have := norm_lt_one_of_mem_square hw; simp only [map_zero, sub_zero] at hr
    cases r <;> (dsimp only [Cmp.holds] at hr; linarith)
  · cases hidx : centerIdx? c with
    | some i =>
      refine Or.inr ⟨{(⟨i.1, by omega⟩, r)}, ?_, fun p hp hlt ↦ ?_⟩
      · ext w; simp only [evalAtoms, mem_ofPred_eq, mem_singleton_iff, forall_eq,
          atomVal_lt (i := ⟨i.1, by omega⟩) i.2, eq_center_of_centerIdx? hidx]
      · rw [mem_singleton_iff] at hp; subst hp
        rw [show center ⟨i.1, hlt⟩ = c from (eq_center_of_centerIdx? hidx).symm]; exact hc h0
    | none =>
      have h4 := four_le_norm_of_centerIdx?_none h0 hidx
      cases r with
      | eq => exact isGood_of_not fun w hw hr ↦
          (by dsimp only [Cmp.holds] at hr; linarith [one_lt_norm_sub_of_four_le_norm h4 hw])
      | ge => exact isGood_of_forall fun w hw ↦
          sub_nonneg.mpr (one_lt_norm_sub_of_four_le_norm h4 hw).le
      | gt => exact isGood_of_forall fun w hw ↦
          sub_pos.mpr (one_lt_norm_sub_of_four_le_norm h4 hw)

private lemma isGood_lineAtom {k : Fin 4} {idx : Fin 10} (hidx : 8 ≤ idx.1) (r : Cmp) :
    IsGood k {w ∈ square | r.holds (atomVal idx w)} :=
  Or.inr ⟨{(idx, r)}, by ext w; simp [evalAtoms], fun p hp hlt ↦ by
    rw [mem_singleton_iff] at hp; subst hp; dsimp at hlt; omega⟩

private lemma isGood_upper {k : Fin 4} {idx : Fin 10} (hidx : 8 ≤ idx.1) {coord : ℂ → ℝ}
    (hc : ∀ w ∈ square, coord w ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2))
    (hat : ∀ w, atomVal idx w = coord w + 1 / 2) (m : ℤ) (r : Cmp) :
    IsGood k {w ∈ square | r.holds (1 / 2 - (coord w + (m : ℝ)))} := by
  rcases lt_trichotomy m 1 with hlt | rfl | hgt
  · have hm : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
    cases r with
    | eq => exact isGood_of_not fun w hw hr ↦
        (by dsimp [Cmp.holds] at hr; linarith [(hc w hw).2])
    | _ => exact isGood_of_forall fun w hw ↦ (by dsimp [Cmp.holds]; linarith [(hc w hw).2])
  · cases r with
    | gt => exact isGood_of_not fun w hw hr ↦
        (by dsimp [Cmp.holds] at hr; push_cast at hr; linarith [(hc w hw).1])
    | _ =>
      convert isGood_lineAtom hidx .eq using 1; ext w
      simp only [mem_ofPred_eq, hat, Cmp.holds, Int.cast_one]
      exact and_congr_right fun hw ↦ ⟨fun h ↦ by linarith [(hc w hw).1], fun h ↦ by linarith⟩
  · have hm : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    exact isGood_of_not fun w hw hr ↦
      (by cases r <;> (dsimp [Cmp.holds] at hr; linarith [(hc w hw).1]))

private lemma isGood_lower {k : Fin 4} {idx : Fin 10} (hidx : 8 ≤ idx.1) {coord : ℂ → ℝ}
    (hc : ∀ w ∈ square, coord w ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2))
    (hat : ∀ w, atomVal idx w = coord w + 1 / 2) (m : ℤ) (r : Cmp) :
    IsGood k {w ∈ square | r.holds (coord w + (m : ℝ) + 1 / 2)} := by
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    exact isGood_of_not fun w hw hr ↦
      (by cases r <;> (dsimp [Cmp.holds] at hr; linarith [(hc w hw).2]))
  · convert isGood_lineAtom hidx r using 1; ext w; simp [mem_ofPred_eq, hat]
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    cases r with
    | eq => exact isGood_of_not fun w hw hr ↦
        (by dsimp [Cmp.holds] at hr; linarith [(hc w hw).1])
    | _ => exact isGood_of_forall fun w hw ↦ (by dsimp [Cmp.holds]; linarith [(hc w hw).1])

private lemma unit_cmp_inv_iff {u c : ℂ} (hu : u ≠ 0) (hc : ‖c‖ = 1) (r : Cmp) :
    r.holds (‖u⁻¹ - c‖ - 1) ↔ r.holds (1 / 2 - (c * u).re) := by
  have hu_pos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
  have hsq : ‖u⁻¹ - c‖ ^ 2 - 1 = (1 - 2 * (c * u).re) / ‖u‖ ^ 2 := by
    have hcu : ‖c * u‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_mul, hc, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hcu
    have hmul : ‖1 - c * u‖ ^ 2 = 1 - 2 * (c * u).re + ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      nlinarith [hcu]
    rw [show u⁻¹ - c = (1 - c * u) / u by field_simp [hu], norm_div, div_pow, hmul,
      div_sub_one hu_pos.ne']; ring
  rw [← Cmp.holds_sq_sub_one_iff r (norm_nonneg _), hsq, Cmp.holds_div_iff r hu_pos,
    show 1 - 2 * (c * u).re = 2 * (1 / 2 - (c * u).re) by ring, Cmp.holds_mul_two_iff]

private lemma diag_cmp_inv_iff {u c : ℂ} (hu : u ≠ 0) (hc : ‖c‖ ^ 2 = 2) (r : Cmp) :
    r.holds (‖u⁻¹ - c‖ - 1) ↔ r.holds (‖u - starRingEnd ℂ c‖ - 1) := by
  have hu_pos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
  have hsq : ‖u⁻¹ - c‖ ^ 2 - 1 = (‖u - starRingEnd ℂ c‖ ^ 2 - 1) / ‖u‖ ^ 2 := by
    have hnum : ‖1 - c * u‖ ^ 2 - ‖u‖ ^ 2 = ‖u - starRingEnd ℂ c‖ ^ 2 - 1 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im] at hc ⊢
      ring_nf at hc ⊢; nlinarith [hc]
    rw [show u⁻¹ - c = (1 - c * u) / u by field_simp [hu], norm_div, div_pow,
      div_sub_one hu_pos.ne', hnum]
  rw [← Cmp.holds_sq_sub_one_iff r (norm_nonneg _), hsq, Cmp.holds_div_iff r hu_pos,
    Cmp.holds_sq_sub_one_iff r (norm_nonneg _)]

private def conjG (c : GaussianInt) : GaussianInt := ⟨c.re, -c.im⟩

private lemma toComplex_conjG (c : GaussianInt) :
    ((conjG c : GaussianInt) : ℂ) = starRingEnd ℂ (c : ℂ) :=
  Complex.ext (by rw [Complex.conj_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_re]; rfl)
    (by rw [Complex.conj_im, ← GaussianInt.intCast_im, ← GaussianInt.intCast_im]; simp [conjG])

private lemma add_ne_zero_of_two_le_norm {w : ℂ} (hw : w ∈ square) {b : GaussianInt}
    (hb : 2 ≤ b.norm) : w + (b : ℂ) ≠ 0 := fun h0 ↦ by
  have h2 : (1 : ℝ) < ‖(b : ℂ)‖ := by
    have : (2 : ℝ) ≤ ‖(b : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast hb
    nlinarith [norm_nonneg (b : ℂ)]
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at h2; linarith [norm_lt_one_of_mem_square hw]

private lemma diag_center_norm_eq_two : ∀ j : Fin 8, 4 ≤ j.1 → (center j).norm = 2 := by decide

private lemma diag_conjG_abs_le_one :
    ∀ j : Fin 8, 4 ≤ j.1 → |(conjG (center j)).re| ≤ 1 ∧ |(conjG (center j)).im| ≤ 1 := by decide

private lemma isGood_step_atom {b : GaussianInt} (hb : 2 ≤ b.norm) (i : Fin 10) (r : Cmp) :
    IsGood (pickQuad b) {w ∈ square | r.holds (atomVal i (w + (b : ℂ))⁻¹)} := by
  have hre : ∀ w, (w + (b : ℂ)).re = w.re + b.re := fun w ↦ by
    rw [Complex.add_re, ← GaussianInt.intCast_re]
  have him : ∀ w, (w + (b : ℂ)).im = w.im + b.im := fun w ↦ by
    rw [Complex.add_im, ← GaussianInt.intCast_im]
  have hcongr : ∀ {P Q : ℂ → Prop}, (∀ w ∈ square, P w ↔ Q w) →
      IsGood (pickQuad b) {w ∈ square | Q w} → IsGood (pickQuad b) {w ∈ square | P w} :=
    fun {P Q} heq hQ ↦ by
      rwa [show {w ∈ square | P w} = {w ∈ square | Q w} by ext w; exact and_congr_right (heq w)]
  by_cases h4 : i.1 < 4
  · have hunit : ∀ (j : Fin 10) (hj : j.1 < 8) (c : ℂ), (center ⟨j.1, hj⟩ : ℂ) = c → ‖c‖ = 1 →
        ∀ {g : ℂ → ℝ}, (∀ w, 1 / 2 - (c * (w + (b : ℂ))).re = g w) →
        IsGood (pickQuad b) {w ∈ square | r.holds (g w)} →
        IsGood (pickQuad b) {w ∈ square | r.holds (atomVal j (w + (b : ℂ))⁻¹)} :=
      fun j hj c hc hnc {g} heq hG ↦ hcongr (fun w hw ↦ by
        rw [atomVal_lt hj, hc, unit_cmp_inv_iff (add_ne_zero_of_two_le_norm hw hb) hnc, heq]) hG
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      exact hunit 0 (by decide) 1 (by simp [center, GaussianInt.toComplex_def']) (by simp)
        (fun w ↦ by rw [one_mul, hre]) (isGood_upper (idx := 8) (by decide)
          (fun _ hw ↦ (mem_square_iff.mp hw).1) atomVal_eight b.re r)
    · obtain rfl : i = 1 := Fin.ext h
      exact hunit 1 (by decide) (-1) (by simp [center, GaussianInt.toComplex_def']) (by simp)
        (fun w ↦ by rw [neg_one_mul, Complex.neg_re, hre]; ring) (isGood_lower (idx := 8)
          (by decide) (fun _ hw ↦ (mem_square_iff.mp hw).1) atomVal_eight b.re r)
    · obtain rfl : i = 2 := Fin.ext h
      exact hunit 2 (by decide) Complex.I (by simp [center, GaussianInt.toComplex_def'])
        Complex.norm_I (fun w ↦ by rw [Complex.I_mul_re, him]; ring) (isGood_lower (idx := 9)
          (by decide) (fun _ hw ↦ (mem_square_iff.mp hw).2) atomVal_nine b.im r)
    · obtain rfl : i = 3 := Fin.ext h
      exact hunit 3 (by decide) (-Complex.I) (by simp [center, GaussianInt.toComplex_def'])
        (by simp) (fun w ↦ by rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, him])
        (isGood_upper (idx := 9) (by decide) (fun _ hw ↦ (mem_square_iff.mp hw).2)
          atomVal_nine b.im r)
  · by_cases h8 : i.1 < 8
    · have hbd := diag_conjG_abs_le_one ⟨i.1, h8⟩ (show 4 ≤ i.1 by omega)
      refine hcongr (fun w hw ↦ ?_) (isGood_disk r (quadGood_sub_of_abs_le_one hb hbd.1 hbd.2))
      have hnn : ‖(center ⟨i.1, h8⟩ : ℂ)‖ ^ 2 = 2 := by
        rw [norm_toComplex_sq_eq_norm]
        exact_mod_cast diag_center_norm_eq_two ⟨i.1, h8⟩ (show 4 ≤ i.1 by omega)
      rw [atomVal_lt h8, diag_cmp_inv_iff (add_ne_zero_of_two_le_norm hw hb) hnn r,
        toComplex_shift, toComplex_conjG]
    · have hline : ∀ (p : GaussianInt) (c : ℂ), |p.re| ≤ 1 → |p.im| ≤ 1 → (p : ℂ) = c →
          ‖c‖ = 1 → IsGood (pickQuad b)
            {w ∈ square | r.holds (1 / 2 - (c * (w + (b : ℂ))⁻¹).re)} :=
        fun p c hpr hpi hpc hc ↦ hcongr (fun w hw ↦ by
          have h1 := unit_cmp_inv_iff (u := (w + (b : ℂ))⁻¹)
            (inv_ne_zero (add_ne_zero_of_two_le_norm hw hb)) hc r
          rw [inv_inv] at h1; rw [toComplex_shift, hpc, h1])
          (isGood_disk r (quadGood_sub_of_abs_le_one hb hpr hpi))
      rcases (by omega : i.1 = 8 ∨ i.1 = 9) with h | h
      · obtain rfl : i = 8 := Fin.ext h
        exact hcongr (fun _ _ ↦ by
          rw [atomVal_eight, neg_one_mul, Complex.neg_re]
          exact Iff.of_eq (congrArg r.holds (by ring)))
          (hline ⟨-1, 0⟩ (-1) (by decide) (by decide)
            (by simp [GaussianInt.toComplex_def']) (by simp))
      · obtain rfl : i = 9 := Fin.ext h
        exact hcongr (fun _ _ ↦ by
          rw [atomVal_nine, Complex.I_mul_re]; exact Iff.of_eq (congrArg r.holds (by ring)))
          (hline ⟨0, 1⟩ Complex.I (by decide) (by decide)
            (by simp [GaussianInt.toComplex_def']) Complex.norm_I)

private lemma isGood_rangeStep {k : Fin 4} {S : Set ℂ} (hS : IsGood k S) (b : GaussianInt) :
    IsGood (pickQuad b) (rangeStep b S) := by
  rcases hS with rfl | ⟨A, rfl, _⟩; · rw [rangeStep_empty]; exact Or.inl rfl
  by_cases hb : b.norm < 2; · exact Or.inl (rangeStep_eq_empty_of_norm_lt_two (fun _ h ↦ h.1) hb)
  have hb2 : 2 ≤ b.norm := by omega
  have hd := fun (p : GaussianInt) (h1 : |p.re| ≤ 1) (h2 : |p.im| ≤ 1) (r : Cmp) ↦
    isGood_disk r (quadGood_sub_of_abs_le_one hb2 h1 h2)
  have hbase := isGood_inter (isGood_inter (isGood_inter
      (hd ⟨-1, 0⟩ (by decide) (by decide) .ge) (hd ⟨0, 1⟩ (by decide) (by decide) .ge))
      (hd ⟨1, 0⟩ (by decide) (by decide) .gt)) (hd ⟨0, -1⟩ (by decide) (by decide) .gt)
  have hatoms := isGood_iInter (F := fun p : A ↦
      {w ∈ square | p.1.2.holds (atomVal p.1.1 (w + (b : ℂ))⁻¹)})
    fun p ↦ isGood_step_atom hb2 p.1.1 p.1.2
  convert isGood_inter hbase hatoms using 1
  ext w; by_cases hw : w ∈ square
  · have hinv0 : (w + (b : ℂ))⁻¹ ≠ 0 := inv_ne_zero (add_ne_zero_of_two_le_norm hw hb2)
    have hr1 := (mem_range_one_iff_disks (b := b) (w := w)).symm
    simp only [range_one, mem_ofPred_eq, puncturedSquare_def, Set.mem_sdiff,
      Set.mem_singleton_iff, hw, true_and, hinv0, not_false_eq_true, and_true] at hr1
    simp only [mem_rangeStep_iff, Set.mem_sdiff, mem_singleton_iff, evalAtoms, mem_ofPred_eq,
      mem_inter_iff, mem_iInter, hw, true_and, hinv0, not_false_eq_true, and_true, Cmp.holds,
      sub_nonneg, sub_pos, Subtype.forall]
    exact ⟨fun ⟨hsq, h⟩ ↦ ⟨by have := hr1.mpr hsq; tauto, h⟩, fun ⟨hb', h⟩ ↦ ⟨hr1.mp (by tauto), h⟩⟩
  · simp [hw]

private lemma exists_isGood_range (n : ℕ) (a : Fin n → GaussianInt) :
    ∃ k : Fin 4, IsGood k (range n a) := by
  induction n with
  | zero => exact ⟨0, by rw [range_zero]; exact isGood_square 0⟩
  | succ n ih =>
    obtain ⟨_, hg⟩ := ih (Fin.init a)
    exact ⟨pickQuad (a (Fin.last n)), by
      conv_rhs => rw [← Fin.snoc_init_self a]
      rw [range_snoc]; exact isGood_rangeStep hg _⟩

/-- The set of all reachable Hurwitz range sets `range n a` is finite. -/
theorem finite_range_set_all :
    {S : Set ℂ | ∃ n : ℕ, ∃ a : Fin n → GaussianInt, S = range n a}.Finite :=
  ((Set.finite_singleton (∅ : Set ℂ)).union (Set.finite_range evalAtoms)).subset
    fun _ ⟨n, a, h⟩ ↦ let ⟨_, hg⟩ := exists_isGood_range n a
      hg.elim (fun h0 ↦ Or.inl (h.trans h0)) fun ⟨A, hA, _⟩ ↦ Or.inr ⟨A, (h.trans hA).symm⟩

/-- The set of all nonempty reachable Hurwitz range sets is finite. -/
theorem finite_range_set :
    {S : Set ℂ | ∃ n : ℕ, ∃ a : Fin n → GaussianInt, S = range n a ∧ S.Nonempty}.Finite :=
  finite_range_set_all.subset fun _ ⟨n, a, h, _⟩ ↦ ⟨n, a, h⟩

/-- The set of positive Lebesgue measures of positive-length Hurwitz range sets is finite. -/
theorem finite_pos_volume_range :
    {v : ENNReal | ∃ n : ℕ, ∃ a : Fin n → GaussianInt, 1 ≤ n ∧
      v = MeasureTheory.volume (range n a) ∧ v ≠ 0}.Finite :=
  (finite_range_set_all.image MeasureTheory.volume).subset fun _ ⟨n, a, _, hv, _⟩ ↦
    ⟨range n a, ⟨n, a, rfl⟩, hv.symm⟩

/-- Nonemptiness of positive-length range volumes, witnessed by `range 1 ![⟨3, 0⟩] = square`. -/
theorem nonempty_pos_volume_range :
    {v : ENNReal | ∃ n : ℕ, ∃ a : Fin n → GaussianInt, 1 ≤ n ∧
      v = MeasureTheory.volume (range n a) ∧ v ≠ 0}.Nonempty :=
  ⟨1, 1, ![⟨3, 0⟩], le_rfl, by rw [range_one_eq_square_of_eight_le_norm (by decide), volume_square],
    one_ne_zero⟩

/-! ### Rotated quadrant geometry and structural trichotomy -/

/-- The open negative quadrant `(-1/2, 0) × (-1/2, 0)` inside `interior square`. -/
def openNegQuadrant : Set ℂ := {z ∈ interior square | z.re < 0 ∧ z.im < 0}

theorem openNegQuadrant_def :
    openNegQuadrant = {z ∈ interior square | z.re < 0 ∧ z.im < 0} := rfl

@[simp, grind =] theorem mem_openNegQuadrant_iff {z : ℂ} :
    z ∈ openNegQuadrant ↔ z ∈ interior square ∧ z.re < 0 ∧ z.im < 0 := Iff.rfl

theorem isOpen_openNegQuadrant : IsOpen openNegQuadrant :=
  isOpen_interior.inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt Complex.continuous_im continuous_const))

theorem openNegQuadrant_nonempty : openNegQuadrant.Nonempty :=
  ⟨⟨-1 / 4, -1 / 4⟩, by rw [mem_openNegQuadrant_iff, interior_square, mem_reProdIm]; norm_num⟩

/-- The open negative quadrant has Lebesgue measure `1 / 4`. -/
theorem volume_openNegQuadrant : MeasureTheory.volume openNegQuadrant = 1 / 4 := by
  have heq : openNegQuadrant =
      measurableEquivRealProd ⁻¹' (Set.Ioo (-1 / 2 : ℝ) 0 ×ˢ Set.Ioo (-1 / 2 : ℝ) 0) := by
    ext z; simp only [mem_openNegQuadrant_iff, interior_square, mem_reProdIm, Set.mem_Ioo,
      mem_preimage, mem_prod, measurableEquivRealProd_apply]
    exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩, h2, h4⟩⟩
  rw [heq, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
  change (volume.prod volume) (Set.Ioo (-1 / 2 : ℝ) 0 ×ˢ Set.Ioo (-1 / 2 : ℝ) 0) = 1 / 4
  rw [Measure.prod_prod, Real.volume_Ioo, show (0 : ℝ) - (-1 / 2) = 1 / 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), show ENNReal.ofReal 4 = 4 by norm_num, one_div]

private lemma one_lt_norm_of_normSq {z : ℂ} (h : 1 < Complex.normSq z) : 1 < ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg z]

/-- Exact formula for `range 1 ![⟨-1, -1⟩]`. -/
theorem range_one_neg_one_sub_I :
    range 1 ![⟨-1, -1⟩] = {w ∈ square | 1 < ‖w - 1‖ ∧ 1 ≤ ‖w - Complex.I‖} := by
  ext w; rw [mem_range_one_iff_disks, mem_ofPred_eq,
    show ((⟨-1, 0⟩ - ⟨-1, -1⟩ : GaussianInt) : ℂ) = Complex.I by simp [GaussianInt.toComplex_def'],
    show ((⟨0, -1⟩ - ⟨-1, -1⟩ : GaussianInt) : ℂ) = 1 by simp [GaussianInt.toComplex_def']]
  exact ⟨fun ⟨hw, hI, _, _, h1⟩ ↦ ⟨hw, h1, hI⟩, fun ⟨hw, h1, hI⟩ ↦
    ⟨hw, hI, (one_lt_norm_sub_of_four_le_norm (by decide) hw).le,
      one_lt_norm_sub_of_four_le_norm (by decide) hw, h1⟩⟩

/-- Exact formula for `interior (range 1 ![⟨-1, -1⟩])`. -/
theorem interior_range_one_neg_one_sub_I :
    interior (range 1 ![⟨-1, -1⟩]) =
      {w ∈ interior square | 1 < ‖w - 1‖ ∧ 1 < ‖w - Complex.I‖} := by
  rw [show range 1 ![⟨-1, -1⟩] = square ∩ (openExterior 1 ∩ closedExterior Complex.I) by
        rw [range_one_neg_one_sub_I]; ext w; simp,
    interior_inter, interior_inter, (isOpen_openExterior 1).interior_eq,
    show interior (closedExterior Complex.I) = openExterior Complex.I by
      rw [closedExterior_def, openExterior_def, interior_compl, closure_ball _ one_ne_zero]]
  ext w; simp only [mem_inter_iff, mem_openExterior_iff, mem_ofPred_eq]

theorem openNegQuadrant_subset_interior_range_neg_one_sub_I :
    openNegQuadrant ⊆ interior (range 1 ![⟨-1, -1⟩]) := fun w hw ↦ by
  rw [interior_range_one_neg_one_sub_I]
  exact ⟨hw.1,
    one_lt_norm_of_normSq (by rw [normSq_apply]; simp; nlinarith [hw.2.1, hw.2.2]),
    one_lt_norm_of_normSq (by rw [normSq_apply]; simp; nlinarith [hw.2.1, hw.2.2])⟩

private lemma one_lt_norm_sub_of_quadGood_zero {w : ℂ}
    (hw : w ∈ interior (range 1 ![⟨-1, -1⟩])) {c : GaussianInt} (hc : quadGood 0 c) :
    1 < ‖w - (c : ℂ)‖ := by
  rw [interior_range_one_neg_one_sub_I] at hw; obtain ⟨hsq, h1, hI⟩ := hw
  by_cases h4 : 4 ≤ c.norm
  · exact one_lt_norm_sub_of_four_le_norm h4 (interior_subset hsq)
  · rw [interior_square, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsq
    have hlt1 : 2 * w.re < w.re * w.re + w.im * w.im := by
      have : 1 < normSq (w - 1) := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (w - 1)]
      rw [normSq_apply] at this; simp at this; linarith
    have hltI : 2 * w.im < w.re * w.re + w.im * w.im := by
      have : 1 < normSq (w - I) := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (w - I)]
      rw [normSq_apply] at this; simp at this; linarith
    obtain ⟨hre, him⟩ := norm_le_three_coords (c := c) (by omega)
    refine one_lt_norm_of_normSq ?_; rw [normSq_apply]
    simp only [sub_re, sub_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    simp only [quadGood] at hc
    rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi <;>
      (simp only [hr, hi] at hc ⊢;
        first | omega | (push_cast; nlinarith [hsq.1.1, hsq.1.2, hsq.2.1, hsq.2.2]))

private lemma pow_I_mul_mem_interior_square (n : ℕ) {w : ℂ} (hw : w ∈ interior square) :
    Complex.I ^ n * w ∈ interior square := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', mul_assoc]; rw [interior_square, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at ih ⊢
    simp only [I_mul_re, I_mul_im]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma one_lt_norm_sub_of_quadGood (k : Fin 4) {w : ℂ}
    (hw : w ∈ interior (range 1 ![⟨-1, -1⟩])) {c : GaussianInt} (hc : quadGood k c) :
    1 < ‖Complex.I ^ (k : ℕ) * w - (c : ℂ)‖ := by
  have hrot : ∀ (u : ℂ) (c' : GaussianInt), ‖u‖ = 1 → u * (c' : ℂ) = (c : ℂ) → quadGood 0 c' →
      1 < ‖u * w - (c : ℂ)‖ := fun u c' hu heq hc' ↦ by
    rw [show ‖u * w - (c : ℂ)‖ = ‖w - (c' : ℂ)‖ by rw [← heq, ← mul_sub, norm_mul, hu, one_mul]]
    exact one_lt_norm_sub_of_quadGood_zero hw hc'
  fin_cases k <;> dsimp only
  · simpa using one_lt_norm_sub_of_quadGood_zero hw hc
  · rw [pow_one]; exact hrot I ⟨c.im, -c.re⟩ norm_I
      (Complex.ext (by simp [GaussianInt.im_toComplex, ← GaussianInt.intCast_re])
        (by simp [GaussianInt.re_toComplex, ← GaussianInt.intCast_im]))
      (by simp only [quadGood] at hc ⊢; rcases hc with h | h <;> omega)
  · simpa only [I_sq] using hrot (-1) ⟨-c.re, -c.im⟩ (by simp)
      (Complex.ext (by simp [← GaussianInt.intCast_re]) (by simp [← GaussianInt.intCast_im]))
      (by simp only [quadGood] at hc ⊢; rcases hc with h | h <;> omega)
  · simpa only [I_pow_three] using hrot (-I) ⟨-c.im, c.re⟩ (by simp)
      (Complex.ext (by simp [GaussianInt.im_toComplex, ← GaussianInt.intCast_re])
        (by simp [GaussianInt.re_toComplex, ← GaussianInt.intCast_im]))
      (by simp only [quadGood] at hc ⊢; rcases hc with h | h <;> omega)

private lemma volume_re_eq (a : ℝ) : MeasureTheory.volume {w : ℂ | w.re = a} = 0 := by
  rw [show {w : ℂ | w.re = a} = measurableEquivRealProd ⁻¹' ({a} ×ˢ Set.univ) by ext w; simp,
    volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton a).prod MeasurableSet.univ).nullMeasurableSet]
  change (volume.prod volume) ({a} ×ˢ Set.univ) = 0
  rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_im_eq (a : ℝ) : MeasureTheory.volume {w : ℂ | w.im = a} = 0 := by
  rw [show {w : ℂ | w.im = a} = measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {a}) by ext w; simp,
    volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton a)).nullMeasurableSet]
  change (volume.prod volume) (Set.univ ×ˢ {a}) = 0
  rw [Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma interior_eq_empty_of_volume_eq_zero {s : Set ℂ} (hs : MeasureTheory.volume s = 0) :
    interior s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
  (isOpen_interior.measure_pos volume ⟨z, hz⟩).ne' (measure_mono_null interior_subset hs)

private lemma volume_eq_zero_of_sphere_or_line {s : Set ℂ}
    (h : (∃ c : ℂ, s ⊆ Metric.sphere c 1) ∨ s ⊆ {w : ℂ | w.re = -1 / 2} ∨
      s ⊆ {w : ℂ | w.im = -1 / 2}) : MeasureTheory.volume s = 0 := by
  rcases h with ⟨c, hc⟩ | hre | him
  · exact measure_mono_null hc (Measure.addHaar_sphere volume c 1)
  · exact measure_mono_null hre (volume_re_eq (-1 / 2))
  · exact measure_mono_null him (volume_im_eq (-1 / 2))

private lemma subset_sphere_or_line_of_hasEq {A : Set (Fin 10 × Cmp)} (heq : hasEq A) :
    (∃ c : ℂ, evalAtoms A ⊆ Metric.sphere c 1) ∨
      evalAtoms A ⊆ {w : ℂ | w.re = -1 / 2} ∨ evalAtoms A ⊆ {w : ℂ | w.im = -1 / 2} := by
  obtain ⟨i, hi⟩ := heq; by_cases hlt : i.1 < 8
  · exact Or.inl ⟨(center ⟨i.1, hlt⟩ : ℂ), fun w hw ↦ by
      have h := hw.2 (i, .eq) hi; rw [atomVal_lt hlt] at h; dsimp [Cmp.holds] at h
      rwa [Metric.mem_sphere, dist_eq_norm, ← sub_eq_zero]⟩
  · rcases (by omega : i.1 = 8 ∨ i.1 = 9) with h8 | h9
    · obtain rfl : i = 8 := Fin.ext h8
      exact Or.inr (Or.inl fun w hw ↦ by
        have h := hw.2 (8, .eq) hi; rw [atomVal_eight] at h; dsimp [Cmp.holds] at h
        change w.re = -1 / 2; linarith)
    · obtain rfl : i = 9 := Fin.ext h9
      exact Or.inr (Or.inr fun w hw ↦ by
        have h := hw.2 (9, .eq) hi; rw [atomVal_nine] at h; dsimp [Cmp.holds] at h
        change w.im = -1 / 2; linarith)

private lemma rotated_quad_subset_interior_evalAtoms {k : Fin 4} {A : Set (Fin 10 × Cmp)}
    (hg : ∀ p ∈ A, ∀ h : p.1.1 < 8, quadGood k (center ⟨p.1.1, h⟩)) (hneq : ¬ hasEq A) :
    (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' interior (range 1 ![⟨-1, -1⟩]) ⊆
      interior (evalAtoms A) := by
  refine interior_maximal ?_ ((Homeomorph.mulLeft₀ _ (pow_ne_zero _ I_ne_zero)).isOpenMap _
    isOpen_interior)
  rintro _ ⟨w, hw, rfl⟩
  have hsq_in := pow_I_mul_mem_interior_square k
    (by rw [interior_range_one_neg_one_sub_I] at hw; exact hw.1)
  have hsq_ioo : -1 / 2 < (I ^ (k : ℕ) * w).re ∧ -1 / 2 < (I ^ (k : ℕ) * w).im := by
    rw [interior_square, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsq_in
    exact ⟨hsq_in.1.1, hsq_in.2.1⟩
  refine ⟨interior_subset hsq_in, fun ⟨i, r⟩ hp ↦ ?_⟩
  have hpos : 0 < atomVal i (I ^ (k : ℕ) * w) := by
    by_cases hlt : i.1 < 8
    · rw [atomVal_lt hlt, sub_pos]; exact one_lt_norm_sub_of_quadGood k hw (hg (i, r) hp hlt)
    · rcases (by omega : i.1 = 8 ∨ i.1 = 9) with h8 | h9
      · rw [show i = 8 from Fin.ext h8, atomVal_eight]; linarith [hsq_ioo.1]
      · rw [show i = 9 from Fin.ext h9, atomVal_nine]; linarith [hsq_ioo.2]
  cases r with | eq => exact (hneq ⟨i, hp⟩).elim | ge => exact hpos.le | gt => exact hpos

/-- **Repaired interior rotated-quadrant inclusion**: for every regular prefix `a`, there exists
`k : Fin 4` such that `i^k * interior (range 1 ![⟨-1, -1⟩]) ⊆ interior (range n a)`. -/
theorem exists_pow_I_mul_interior_range_subset {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    ∃ k : Fin 4, (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' interior (range 1 ![⟨-1, -1⟩]) ⊆
      interior (range n a) := by
  obtain ⟨k, hg⟩ := exists_isGood_range n a
  have hne := isRegularPrefix_iff_interior_range_nonempty.mp ha
  rcases hg with h0 | ⟨A, hA, hgA⟩; · simp [h0] at hne
  rw [hA] at hne ⊢
  refine ⟨k, rotated_quad_subset_interior_evalAtoms hgA fun heq ↦ ?_⟩
  rw [interior_eq_empty_of_volume_eq_zero
    (volume_eq_zero_of_sphere_or_line (subset_sphere_or_line_of_hasEq heq))] at hne
  exact hne.ne_empty rfl

theorem exists_pow_I_mul_interior_range_subset_range {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    ∃ k : Fin 4, (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' interior (range 1 ![⟨-1, -1⟩]) ⊆
      range n a :=
  let ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset ha; ⟨k, hk.trans interior_subset⟩

private lemma volume_pow_I_mul_openNegQuadrant (k : Fin 4) :
    MeasureTheory.volume ((fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant) = 1 / 4 := by
  let f : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := (I ^ (k : ℕ) * ·), invFun := ((I ^ (k : ℕ))⁻¹ * ·), left_inv := fun _ ↦ by simp,
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ by simp [real_smul]; ring, norm_map' := fun _ ↦ by simp }
  rw [show (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant =
        f.symm ⁻¹' openNegQuadrant from f.image_eq_preimage_symm openNegQuadrant,
    f.symm.measurePreserving.measure_preimage
      isOpen_openNegQuadrant.measurableSet.nullMeasurableSet, volume_openNegQuadrant]

/-- Uniform positive lower bound (`1 / 4`) on the Lebesgue measure of every regular range set. -/
theorem exists_pos_le_volume_range :
    ∃ c : ENNReal, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → GaussianInt),
      IsRegularPrefix n a → c ≤ MeasureTheory.volume (range n a) :=
  ⟨1 / 4, by norm_num, fun _ _ ha ↦
    let ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset_range ha
    (volume_pow_I_mul_openNegQuadrant k).symm.le.trans (measure_mono
      ((Set.image_mono openNegQuadrant_subset_interior_range_neg_one_sub_I).trans hk))⟩

/-- **Full-range extension quadrant lemma**: for every regular prefix `a`, there is `k : Fin 4`
such that appending any `b` with `(i^k * b).re ≤ -2` and `2 ≤ (i^k * b).im` produces the full
square `range (n + 1) (Fin.snoc a b) = square` (hence is regular). -/
theorem exists_quadrant_range_snoc_eq_square {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    ∃ k : Fin 4, ∀ b : GaussianInt,
      (Complex.I ^ (k : ℕ) * (b : ℂ)).re ≤ -2 → 2 ≤ (Complex.I ^ (k : ℕ) * (b : ℂ)).im →
      range (n + 1) (Fin.snoc a b) = square ∧ IsRegularPrefix (n + 1) (Fin.snoc a b) := by
  obtain ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset_range ha
  refine ⟨k, fun b hbre hbim ↦ ?_⟩
  have hfull : range (n + 1) (Fin.snoc a b) = square := by
    rw [range_snoc]
    refine subset_antisymm (rangeStep_subset_square _ _) fun w hw ↦ ⟨hw, ?_⟩
    set u : ℂ := I ^ (k : ℕ); set v : ℂ := u * (w + (b : ℂ))
    have hw_bd : ‖u * w‖ < 3 / 4 := by
      have : ‖u * w‖ ^ 2 ≤ 1 / 2 := by
        rw [norm_mul, show ‖u‖ = 1 by simp [u], one_mul]; exact norm_sq_le_half_of_mem_square hw
      nlinarith [norm_nonneg (u * w)]
    have hvre : v.re < -5 / 4 := by
      have : v.re = (u * w).re + (u * (b : ℂ)).re := by simp [v, mul_add]
      linarith [(abs_le.mp (abs_re_le_norm (u * w))).2]
    have hvim : 5 / 4 < v.im := by
      have : v.im = (u * w).im + (u * (b : ℂ)).im := by simp [v, mul_add]
      linarith [(abs_le.mp (abs_im_le_norm (u * w))).1]
    have hns : normSq v = v.re * v.re + v.im * v.im := normSq_apply v
    have hns_pos : 0 < normSq v := by nlinarith
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hns_pos; linarith
    have hv_inv_mem : v⁻¹ ∈ openNegQuadrant := by
      rw [mem_openNegQuadrant_iff, interior_square, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
      have h1 : (v⁻¹).re < 0 := inv_re v ▸ div_neg_of_neg_of_pos (by linarith) hns_pos
      have h2 : (v⁻¹).im < 0 := inv_im v ▸ div_neg_of_neg_of_pos (by linarith) hns_pos
      exact ⟨⟨⟨by rw [inv_re, lt_div_iff₀ hns_pos]; nlinarith, by linarith⟩,
        ⟨by rw [inv_im, lt_div_iff₀ hns_pos]; nlinarith, by linarith⟩⟩, h1, h2⟩
    have hu_ne : u ≠ 0 := pow_ne_zero _ I_ne_zero
    rw [show (w + (b : ℂ))⁻¹ = u * v⁻¹ by
      rw [show v = u * (w + (b : ℂ)) from rfl, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hu_ne, one_mul]]
    exact ⟨hk ⟨v⁻¹, openNegQuadrant_subset_interior_range_neg_one_sub_I hv_inv_mem, rfl⟩,
      mul_ne_zero hu_ne (inv_ne_zero hv0)⟩
  exact ⟨hfull, isRegularPrefix_iff_interior_range_nonempty.mpr (by
    rw [hfull, interior_square]; exact ⟨0, by simp [mem_reProdIm]; norm_num⟩)⟩

/-! ### Irregular prefixes and Lebesgue null-measure theorems -/

/-- Every irregular prefix has its range set contained in a single unit circle or boundary line. -/
theorem exists_sphere_or_line_of_not_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : ¬ IsRegularPrefix n a) :
    (∃ c : ℂ, range n a ⊆ Metric.sphere c 1) ∨
      range n a ⊆ {w : ℂ | w.re = -1 / 2} ∨ range n a ⊆ {w : ℂ | w.im = -1 / 2} := by
  obtain ⟨k, hg⟩ := exists_isGood_range n a
  rcases hg with h0 | ⟨A, hA, hgA⟩; · rw [h0]; exact Or.inr (Or.inl (Set.empty_subset _))
  rw [hA]; by_cases heq : hasEq A; · exact subset_sphere_or_line_of_hasEq heq
  exfalso; apply ha; rw [isRegularPrefix_iff_interior_range_nonempty, hA]
  obtain ⟨w, hw⟩ := openNegQuadrant_nonempty
  exact ⟨I ^ (k : ℕ) * w, rotated_quad_subset_interior_evalAtoms hgA heq
    ⟨w, openNegQuadrant_subset_interior_range_neg_one_sub_I hw, rfl⟩⟩

/-- Every irregular prefix has a range set of Lebesgue measure zero. -/
theorem volume_range_eq_zero_of_not_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : ¬ IsRegularPrefix n a) : MeasureTheory.volume (range n a) = 0 :=
  volume_eq_zero_of_sphere_or_line (exists_sphere_or_line_of_not_isRegularPrefix ha)

/-- Every irregular prefix has a cylinder of Lebesgue measure zero. -/
theorem volume_cylinder_eq_zero_of_not_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : ¬ IsRegularPrefix n a) : MeasureTheory.volume (cylinder n a) = 0 := by
  rw [← image_cylInv_range n a]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun w hw ↦ ((cylFwd_cylInv_eventually hw).1.restrictScalars ℝ).differentiableWithinAt)
    (volume_range_eq_zero_of_not_isRegularPrefix ha)

/-- The set of irregular complex numbers inside `square` has Lebesgue measure zero. -/
theorem volume_not_isRegularComplex_eq_zero :
    MeasureTheory.volume {z ∈ square | ¬ IsRegularComplex z} = 0 := by
  have hsub : {z ∈ square | ¬ IsRegularComplex z} ⊆
      {z : ℂ | GaussianInt.IsGaussianRational z} ∪
        ⋃ n : ℕ, ⋃ a : Fin n → GaussianInt, ⋃ (_ : ¬ IsRegularPrefix n a), cylinder n a := by
    intro z ⟨hz, hnot⟩; by_cases hrat : GaussianInt.IsGaussianRational z; · exact Or.inl hrat
    refine Or.inr ?_
    have hnotseq : ¬ IsRegularSeq (digit z) := fun hs ↦ hnot ⟨hrat, hs⟩
    rw [isRegularSeq_def] at hnotseq; push Not at hnotseq; obtain ⟨n, _, hn⟩ := hnotseq
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨fun i : Fin n ↦ digit z (i.1 + 1),
      mem_iUnion.mpr ⟨hn, mem_cylinder_digit hz
        (fun k _ ↦ rem_ne_zero_of_not_isGaussianRational hrat k)⟩⟩⟩
  exact measure_mono_null hsub (measure_union_null volume_isGaussianRational
    (measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦
      measure_iUnion_null fun ha ↦ volume_cylinder_eq_zero_of_not_isRegularPrefix ha))

/-! ### Concrete witnesses and Erratum 3 counterexample -/

private lemma range_one_one_add_I :
    range 1 ![⟨1, 1⟩] = {w ∈ square | 1 ≤ ‖w + 1‖ ∧ 1 < ‖w + Complex.I‖} := by
  ext w; rw [mem_range_one_iff_disks, mem_ofPred_eq,
    show ((⟨0, 1⟩ - ⟨1, 1⟩ : GaussianInt) : ℂ) = -1 by simp [GaussianInt.toComplex_def'],
    show ((⟨1, 0⟩ - ⟨1, 1⟩ : GaussianInt) : ℂ) = -Complex.I by simp [GaussianInt.toComplex_def'],
    sub_neg_eq_add, sub_neg_eq_add]
  exact ⟨fun ⟨hw, _, h1, hI, _⟩ ↦ ⟨hw, h1, hI⟩, fun ⟨hw, h1, hI⟩ ↦
    ⟨hw, (one_lt_norm_sub_of_four_le_norm (by decide) hw).le, h1, hI,
      one_lt_norm_sub_of_four_le_norm (by decide) hw⟩⟩

private lemma range_one_neg_one_add_I :
    range 1 ![⟨-1, 1⟩] = {w ∈ square | 1 ≤ ‖w - 1‖ ∧ 1 ≤ ‖w + Complex.I‖} := by
  ext w; rw [mem_range_one_iff_disks, mem_ofPred_eq,
    show ((⟨-1, 0⟩ - ⟨-1, 1⟩ : GaussianInt) : ℂ) = -Complex.I by simp [GaussianInt.toComplex_def'],
    show ((⟨0, 1⟩ - ⟨-1, 1⟩ : GaussianInt) : ℂ) = 1 by simp [GaussianInt.toComplex_def'],
    sub_neg_eq_add]
  exact ⟨fun ⟨hw, hI, h1, _, _⟩ ↦ ⟨hw, h1, hI⟩, fun ⟨hw, h1, hI⟩ ↦
    ⟨hw, hI, h1, one_lt_norm_sub_of_four_le_norm (by decide) hw,
      one_lt_norm_sub_of_four_le_norm (by decide) hw⟩⟩

private lemma isRegularPrefix_of_open_two_ext {b : GaussianInt} {c₁ c₂ z₀ : ℂ}
    (hsub : interior square ∩ openExterior c₁ ∩ openExterior c₂ ⊆ range 1 ![b])
    (hz₀ : z₀ ∈ interior square) (h1 : 1 < normSq (z₀ - c₁))
    (h2 : 1 < normSq (z₀ - c₂)) : IsRegularPrefix 1 ![b] :=
  isRegularPrefix_iff_interior_range_nonempty.mpr ⟨z₀, interior_maximal hsub
    ((isOpen_interior.inter (isOpen_openExterior c₁)).inter (isOpen_openExterior c₂))
    ⟨⟨hz₀, mem_openExterior_iff.mpr (one_lt_norm_of_normSq h1)⟩,
      mem_openExterior_iff.mpr (one_lt_norm_of_normSq h2)⟩⟩

theorem isRegularPrefix_one_neg_one_sub_I : IsRegularPrefix 1 ![⟨-1, -1⟩] :=
  isRegularPrefix_iff_interior_range_nonempty.mpr
    (openNegQuadrant_nonempty.mono openNegQuadrant_subset_interior_range_neg_one_sub_I)

theorem isRegularPrefix_one_one_add_I : IsRegularPrefix 1 ![⟨1, 1⟩] :=
  isRegularPrefix_of_open_two_ext (c₁ := -1) (c₂ := -I) (z₀ := ⟨1 / 4, 1 / 4⟩)
    (fun w ⟨⟨hs, h1⟩, h2⟩ ↦ by
      rw [range_one_one_add_I]; rw [mem_openExterior_iff, sub_neg_eq_add] at h1 h2
      exact ⟨interior_subset hs, h1.le, h2⟩)
    (by rw [interior_square, mem_reProdIm]; norm_num)
    (by norm_num [normSq_apply]) (by norm_num [normSq_apply])

theorem isRegularPrefix_one_neg_one_add_I : IsRegularPrefix 1 ![⟨-1, 1⟩] :=
  isRegularPrefix_of_open_two_ext (c₁ := 1) (c₂ := -I) (z₀ := ⟨-1 / 4, 1 / 4⟩)
    (fun w ⟨⟨hs, h1⟩, h2⟩ ↦ by
      rw [range_one_neg_one_add_I]; rw [mem_openExterior_iff] at h1 h2; rw [sub_neg_eq_add] at h2
      exact ⟨interior_subset hs, h1.le, h2.le⟩)
    (by rw [interior_square, mem_reProdIm]; norm_num)
    (by norm_num [normSq_apply]) (by norm_num [normSq_apply])

/-- Boundary-sharpness counterexample: without taking topological interiors, no right-angle
rotation `i^k * range 1 ![⟨-1, -1⟩]` is contained in `range 1 ![⟨1, 1⟩]`. -/
theorem not_exists_pow_I_mul_range_subset_one_one_add_I :
    ¬ ∃ k : Fin 4, (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' range 1 ![⟨-1, -1⟩] ⊆
      range 1 ![⟨1, 1⟩] := by
  rintro ⟨k, hk⟩; set w₀ : ℂ := ⟨-1 / 2, -1 / 2⟩
  have hw₀ : w₀ ∈ range 1 ![⟨-1, -1⟩] := by
    rw [range_one_neg_one_sub_I]; exact ⟨by rw [mem_square_iff]; norm_num [w₀],
      one_lt_norm_of_normSq (by norm_num [normSq_apply, w₀]),
      (one_lt_norm_of_normSq (by norm_num [normSq_apply, w₀])).le⟩
  have hmem := hk ⟨w₀, hw₀, rfl⟩; rw [range_one_one_add_I] at hmem; fin_cases k
  · have h1 : 1 ≤ ‖w₀ + 1‖ := by simpa using hmem.2.1
    have : ‖w₀ + 1‖ ^ 2 < 1 := by rw [← normSq_eq_norm_sq, normSq_apply]; norm_num [w₀]
    nlinarith [norm_nonneg (w₀ + 1)]
  · have hsq := (mem_square_iff.mp hmem.1).1.2; simp [w₀] at hsq; norm_num at hsq
  · have hsq := (mem_square_iff.mp hmem.1).1.2; simp [w₀] at hsq; norm_num at hsq
  · have hsq := (mem_square_iff.mp hmem.1).2.2; simp [w₀, pow_succ] at hsq; norm_num at hsq

/-- **Explicit infinite family of nonempty irregular prefixes**: for `m ≥ 2`, the length-`2`
cylinder for `![⟨-1, 1⟩, ⟨1, -m⟩]` is nonempty (its range contains `-1/2`), yet irregular. -/
theorem isIrregularPrefix_neg_one_add_I_one_sub_m_I {m : ℤ} (hm : 2 ≤ m) :
    (cylinder 2 ![⟨-1, 1⟩, ⟨1, -m⟩]).Nonempty ∧ ¬ IsRegularPrefix 2 ![⟨-1, 1⟩, ⟨1, -m⟩] := by
  have hrange : range 2 ![⟨-1, 1⟩, ⟨1, -m⟩] = rangeStep ⟨1, -m⟩ (range 1 ![⟨-1, 1⟩]) := by
    rw [show (![⟨-1, 1⟩, ⟨1, -m⟩] : Fin 2 → GaussianInt) =
      Fin.snoc (![⟨-1, 1⟩] : Fin 1 → GaussianInt) ⟨1, -m⟩ by funext i; fin_cases i <;> rfl,
      range_snoc]
  constructor
  · rw [cylinder_nonempty_iff_range_nonempty, hrange]
    refine ⟨(-1 / 2 : ℂ), neg_half_mem_square, ?_⟩
    set v : ℂ := (-1 / 2 : ℂ) + ((⟨1, -m⟩ : GaussianInt) : ℂ)
    have hvre : v.re = 1 / 2 := by rw [add_re, GaussianInt.re_toComplex]; norm_num
    have hvim : v.im = -(m : ℝ) := by rw [add_im, GaussianInt.im_toComplex]; simp
    have hv0 : v ≠ 0 := fun h0 ↦ by have := congrArg re h0; rw [hvre] at this; norm_num at this
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hv_inv_sq : v⁻¹ ∈ square := by
      have hns : 0 < normSq v := by rw [normSq_apply]; nlinarith [hvre, hvim]
      rw [mem_square_iff, Set.mem_Ico, Set.mem_Ico, inv_re, inv_im, le_div_iff₀ hns,
        div_lt_iff₀ hns, le_div_iff₀ hns, div_lt_iff₀ hns, normSq_apply]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    exact ⟨by rw [range_one_neg_one_add_I]; exact ⟨hv_inv_sq,
        (re_le_half_iff_le_norm_inv_sub_one hv0).mp (by linarith [hvre]),
        (im_le_half_iff_le_norm_inv_add_I hv0).mp (by linarith [hvim])⟩, inv_ne_zero hv0⟩
  · intro hreg; rw [isRegularPrefix_iff_interior_range_nonempty, hrange] at hreg
    have hsub : rangeStep ⟨1, -m⟩ (range 1 ![⟨-1, 1⟩]) ⊆ {w : ℂ | w.re = -1 / 2} := fun w hw ↦ by
      have hne : w + ((⟨1, -m⟩ : GaussianInt) : ℂ) ≠ 0 :=
        fun h0 ↦ hw.2.2 (by rw [h0, inv_zero]; exact Set.mem_singleton 0)
      have hle := (re_le_half_iff_le_norm_inv_sub_one hne).mpr
        (by have := hw.2.1; rw [range_one_neg_one_add_I] at this; exact this.2.1)
      rw [add_re, GaussianInt.re_toComplex, Int.cast_one] at hle
      have hge := (mem_square_iff.mp hw.1).1.1; change w.re = -1 / 2; linarith
    rw [interior_eq_empty_of_volume_eq_zero
      (measure_mono_null hsub (volume_re_eq (-1 / 2)))] at hreg
    exact hreg.ne_empty rfl

end HurwitzContFract
