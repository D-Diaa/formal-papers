module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Coordinate-Replacement Convex Symmetrization and Random-Difference Concentration

Coordinate-replacement convex symmetrization on finite heterogeneous product probability spaces,
`Lᵖ` and exponential MGF specializations, sub-exponential moment-to-tail conversion, and a
permutation-invariant Hamming-Lipschitz block-concatenation lemma.

## Main declarations

* `ProbabilityTheory.convexOn_add_sub_le_of_abs_le`,
  `ProbabilityTheory.integral_rademacher_convexOn_le`
* `ProbabilityTheory.integral_convex_sub_integral_le_rademacher`,
  `ProbabilityTheory.integral_convex_sub_integral_le_rademacher_of_iIndepFun`
* `ProbabilityTheory.integral_abs_sub_integral_rpow_le_rademacher`,
  `ProbabilityTheory.integral_exp_mul_sub_integral_le_prod_cosh`,
  `ProbabilityTheory.measureReal_abs_ge_le_of_rpow_moment_bound`
* `ProbabilityTheory.length_flatten_ofFn_ge`,
  `ProbabilityTheory.exists_perm_hamming_prefix_flatten_le`,
  `ProbabilityTheory.abs_sub_prefix_flatten_le_of_perm_invariant_hamming_lipschitz`
* `ProbabilityTheory.rademacherFinTwoFirst`,
  `ProbabilityTheory.integral_abs_rademacherFinTwoFirst_eq_symmetrization`,
  `ProbabilityTheory.exists_not_convexOn_symmetrization_fails`
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Rademacher Convex Contraction -/

/-- **Two-point convex contraction.** If `φ : ℝ → ℝ` is convex on `ℝ`, then for any `c : ℝ` and
`|a| ≤ b`, `(1 / 2) * (φ (c + a) + φ (c - a)) ≤ (1 / 2) * (φ (c + b) + φ (c - b))`. -/
theorem convexOn_add_sub_le_of_abs_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (c : ℝ) {a b : ℝ} (hab : |a| ≤ b) :
    (1 / 2 : ℝ) * (φ (c + a) + φ (c - a)) ≤ (1 / 2 : ℝ) * (φ (c + b) + φ (c - b)) := by
  rcases eq_or_lt_of_le ((abs_nonneg a).trans hab) with rfl | hb_pos
  · rw [abs_nonpos_iff.mp hab]
  · have ha := abs_le.mp hab
    have h1 : 0 ≤ (b + a) / (2 * b) := div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ (b - a) / (2 * b) := div_nonneg (by linarith) (by positivity)
    have hs : (b + a) / (2 * b) + (b - a) / (2 * b) = 1 := by field_simp; ring
    have hle1 := hφ.2 (Set.mem_univ (c + b)) (Set.mem_univ (c - b)) h1 h2 hs
    have hle2 := hφ.2 (Set.mem_univ (c + b)) (Set.mem_univ (c - b)) h2 h1 (by linarith)
    simp only [smul_eq_mul] at hle1 hle2
    rw [show (b + a) / (2 * b) * (c + b) + (b - a) / (2 * b) * (c - b) = c + a by
      field_simp; ring] at hle1
    rw [show (b - a) / (2 * b) * (c + b) + (b + a) / (2 * b) * (c - b) = c - a by
      field_simp; ring] at hle2
    linarith [show ((b + a) / (2 * b) + (b - a) / (2 * b)) * φ (c + b) +
      ((b - a) / (2 * b) + (b + a) / (2 * b)) * φ (c - b) = φ (c + b) + φ (c - b) by
        rw [hs, add_comm ((b - a) / (2 * b)), hs]; ring]

/-- **Rademacher integral convex contraction.** For convex `φ : ℝ → ℝ`, `c : ℝ`, and `|a| ≤ b`,
`∫ ε, φ (c + ε * a) ∂rademacherMeasure ≤ ∫ ε, φ (c + ε * b) ∂rademacherMeasure`. -/
theorem integral_rademacher_convexOn_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (c : ℝ) {a b : ℝ} (hab : |a| ≤ b) :
    ∫ ε, φ (c + ε * a) ∂rademacherMeasure ≤ ∫ ε, φ (c + ε * b) ∂rademacherMeasure := by
  have hrew (x : ℝ) : ∫ ε, φ (c + ε * x) ∂rademacherMeasure =
      (1 / 2 : ℝ) * (φ (c + x) + φ (c - x)) := by
    rw [integral_rademacherMeasure]; simp only [smul_eq_mul, neg_one_mul, one_mul, ← sub_eq_add_neg]
    ring
  rw [hrew a, hrew b]; exact convexOn_add_sub_le_of_abs_le hφ c hab

/-! ### 2. Coordinate-Replacement Convex Symmetrization -/

private abbrev SymmSp {n : ℕ} (α : Fin n → Type*) := (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ)

private noncomputable abbrev symmM {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) : Measure (SymmSp α) :=
  (Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi fun _ : Fin n ↦ rademacherMeasure))

private abbrev radSum {n : ℕ} {α : Fin n → Type*} (F : ∀ i, α i → α i → ℝ) (p : SymmSp α) : ℝ :=
  ∑ i : Fin n, p.2.2 i * F i (p.1 i) (p.2.1 i)

private lemma piSucc_0 {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := Fin.insertNth_apply_same 0 a w

private lemma piSucc_S {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k :=
  Fin.insertNth_apply_succAbove 0 a w k

private lemma piSucc_upd0 {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (a a' : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w)) 0 a' =
      (MeasurableEquiv.piFinSuccAbove α 0).symm (a', w) := funext fun i ↦
  Fin.cases (by rw [Function.update_self, piSucc_0]) (fun j ↦ by
    rw [Function.update_of_ne (Fin.succ_ne_zero j), show Fin.succ j = Fin.succAbove 0 j from rfl,
      piSucc_S, piSucc_S]) i

private lemma piSucc_updS {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) (j : Fin n) (u : α (Fin.succAbove 0 j)) :
    Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w)) (Fin.succAbove 0 j) u =
      (MeasurableEquiv.piFinSuccAbove α 0).symm (a, Function.update w j u) := funext fun i ↦
  Fin.cases (by rw [Function.update_of_ne (Fin.succAbove_ne 0 j).symm, piSucc_0, piSucc_0])
    (fun k ↦ by
      rw [show (Fin.succ k) = Fin.succAbove 0 k from rfl, piSucc_S]
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun h ↦ hkj (Fin.succAbove_right_injective h)),
          Function.update_of_ne hkj, piSucc_S]) i

private lemma exists_affine_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ m b : ℝ, ∀ x : ℝ, m * x + b ≤ φ x := by
  set S : Set ℝ := (fun x : ℝ ↦ (φ 0 - φ x) / (0 - x)) '' Set.Iio 0
  have hne : S.Nonempty := ⟨(φ 0 - φ (-1)) / (0 - (-1)), -1, by norm_num, rfl⟩
  have hbd : BddAbove S := ⟨(φ 1 - φ 0) / (1 - 0), fun _ ⟨x, hx, hr⟩ ↦ hr ▸
    hφ.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ 1) hx zero_lt_one⟩
  refine ⟨sSup S, φ 0, fun x ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := mul_le_mul_of_nonneg_right (le_csSup hbd ⟨x, hx, rfl⟩) (by linarith : 0 ≤ 0 - x)
    rw [div_mul_cancel₀ _ (by linarith)] at h; linarith
  · simp
  · have h := mul_le_mul_of_nonneg_right (csSup_le hne fun _ ⟨y, hy, hr⟩ ↦ by
      subst hr; exact hφ.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ x) hy hx)
      (by linarith : 0 ≤ x - 0)
    rw [div_mul_cancel₀ _ (by linarith)] at h; linarith

private lemma int_of_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hgh : ∀ᵐ ω ∂μ, g ω ≤ f ω ∧ f ω ≤ h ω) : Integrable f μ :=
  (hh.abs.add hg.abs).mono' hf (hgh.mono fun ω ⟨h1, h2⟩ ↦ by
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    exact ⟨by linarith [neg_abs_le (g ω), abs_nonneg (h ω)],
      by linarith [le_abs_self (h ω), abs_nonneg (g ω)]⟩)

private lemma mp_prod4 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μα : Measure α) (μβ : Measure β) (μγ : Measure γ)
    (μδ : Measure δ) [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μγ] [SigmaFinite μδ] :
    MeasurePreserving (fun p : (α × β) × γ × δ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) :=
  (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm.comp <|
    ((MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μγ μβ μδ)).comp <|
      ((MeasurePreserving.id μα).prod ((Measure.measurePreserving_swap (μ := μβ) (ν := μγ)).prod
        (MeasurePreserving.id μδ))).comp <|
        ((MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μβ μγ μδ).symm).comp <|
          measurePreserving_prodAssoc μα μβ (μγ.prod μδ)

private lemma ae_rad_iff {P : ℝ → Prop} : (∀ᵐ ε ∂rademacherMeasure, P ε) ↔ P (-1) ∧ P 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hp⟩ ↦ ?_⟩
  · have pt (x : ℝ) (hx : x = -1 ∨ x = 1) : P x := by
      by_contra hP; have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hP) (ae_iff.mp h)
      rw [rademacherMeasure_singleton] at h0; simp [hx] at h0
    exact ⟨pt (-1) (Or.inl rfl), pt 1 (Or.inr rfl)⟩
  · rw [ae_iff]; refine measure_mono_null (t := ({(-1 : ℝ), 1} : Set ℝ)ᶜ)
      (fun ε hε hm ↦ by rcases hm with rfl | rfl <;> exact hε ‹_›) ?_
    have hc : MeasurableSet (({(-1 : ℝ), 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
    rw [rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]; simp

private lemma sec_int {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf_m : Measurable f) (hf_i : Integrable f (Measure.pi μ)) {F : ∀ i, α i → α i → ℝ}
    (hd : ∀ i y y', |f y - f (Function.update y i y')| ≤ F i (y i) y')
    (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    Integrable (fun a : α 0 ↦ f ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w))) (μ 0) := by
  set e := MeasurableEquiv.piFinSuccAbove α 0
  obtain ⟨w₀, hw₀⟩ := (TauCeti.integrable_pi_succ μ hf_i).prod_left_ae.exists
  let mix (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then w₀ j else w j
  have hbd : ∀ s : Finset (Fin n), ∃ C, ∀ a, |f (e.symm (a, w)) - f (e.symm (a, mix s))| ≤ C := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ ↦ by simp [mix]⟩
    | @insert j s hj ih =>
        obtain ⟨C, hC⟩ := ih; refine ⟨C + F (Fin.succAbove 0 j) (w j) (w₀ j), fun a ↦ ?_⟩
        have hu : mix (insert j s) = Function.update (mix s) j (w₀ j) := funext fun k ↦ by
          by_cases h : k = j
          · subst h; rw [Function.update_self]; simp only [mix, Finset.mem_insert_self, ↓reduceIte]
          · rw [Function.update_of_ne h]; simp [mix, h]
        have hs : |f (e.symm (a, mix s)) - f (e.symm (a, mix (insert j s)))| ≤
            F (Fin.succAbove 0 j) (w j) (w₀ j) := by
          rw [hu, ← piSucc_updS]; have h := hd (Fin.succAbove 0 j) (e.symm (a, mix s)) (w₀ j)
          rw [piSucc_S] at h; simpa only [mix, ite_eq_right hj] using h
        have htri := abs_add_le (f (e.symm (a, w)) - f (e.symm (a, mix s)))
          (f (e.symm (a, mix s)) - f (e.symm (a, mix (insert j s))))
        rw [sub_add_sub_cancel] at htri; linarith [hC a]
  obtain ⟨C, hC⟩ := hbd Finset.univ
  have hmix : mix Finset.univ = w₀ := funext fun j ↦ ite_eq_left (Finset.mem_univ j)
  refine (hw₀.abs.add (integrable_const C)).mono' ((hf_m.comp e.symm.measurable).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  have htri := abs_add_le (f (e.symm (a, w)) - f (e.symm (a, w₀))) (f (e.symm (a, w₀)))
  rw [sub_add_cancel] at htri
  have hCa : |f (e.symm (a, w)) - f (e.symm (a, w₀))| ≤ C := hmix ▸ hC a
  change |f (e.symm (a, w))| ≤ |f (e.symm (a, w₀))| + C
  linarith

private lemma mp_unpack {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    let e := MeasurableEquiv.piFinSuccAbove α 0
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
    MeasurePreserving (fun q : (α 0 × α 0 × ℝ) × SymmSp (fun j ↦ α (Fin.succAbove 0 j)) ↦
        (e.symm (q.1.1, q.2.1), e.symm (q.1.2.1, q.2.2.1), eR.symm (q.1.2.2, q.2.2.2)))
      (((μ 0).prod ((μ 0).prod rademacherMeasure)).prod (symmM μ')) (symmM μ) := by
  intro e eR μ'
  set π' := Measure.pi μ'; set ρ' := Measure.pi (fun _ : Fin n ↦ rademacherMeasure)
  exact ((measurePreserving_piFinSuccAbove μ 0).symm.prod
    ((measurePreserving_piFinSuccAbove μ 0).symm.prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacherMeasure) 0).symm)).comp <|
    ((MeasurePreserving.id ((μ 0).prod π')).prod (mp_prod4 (μ 0) rademacherMeasure π' ρ')).comp <|
      mp_prod4 (μ 0) ((μ 0).prod rademacherMeasure) π' (π'.prod ρ')

private lemma coord_symm_B_bounds {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {F : ∀ i, α i → α i → ℝ}
    (hFm : ∀ i, Measurable (Function.uncurry (F i))) {g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ}
    (hgm : Measurable g) (hgi : Integrable g (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)))
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {I : ℝ} (hF0 : ∀ a a', 0 ≤ F 0 a a')
    (hRi : Integrable (fun p : SymmSp α ↦ φ (radSum F p)) (symmM μ))
    (ih : ∀ c : ℝ, Integrable (fun t ↦ φ (c + radSum (fun j ↦ F (Fin.succAbove 0 j)) t))
        (symmM fun j : Fin n ↦ μ (Fin.succAbove 0 j)) →
      Integrable (fun w ↦ φ (c + (g w - I))) (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) ∧
      ∫ w, φ (c + (g w - I)) ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)) ≤
        ∫ t, φ (c + radSum (fun j ↦ F (Fin.succAbove 0 j)) t)
          ∂symmM (fun j : Fin n ↦ μ (Fin.succAbove 0 j))) :
    let π' := Measure.pi (fun j : Fin n ↦ μ (Fin.succAbove 0 j))
    let B : (α 0 × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun q ↦
      (1 / 2 : ℝ) * (φ (g q.2 - I + F 0 q.1.1 q.1.2) + φ (g q.2 - I - F 0 q.1.1 q.1.2))
    Integrable B (((μ 0).prod (μ 0)).prod π') ∧
    ∫ q, B q ∂(((μ 0).prod (μ 0)).prod π') ≤ ∫ p, φ (radSum F p) ∂symmM μ := by
  intro π' B; set e := MeasurableEquiv.piFinSuccAbove α 0
  set eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  set μ' := fun j : Fin n ↦ μ (Fin.succAbove 0 j); set F' := fun j : Fin n ↦ F (Fin.succAbove 0 j)
  set headM := (μ 0).prod ((μ 0).prod rademacherMeasure); set pairM := (μ 0).prod (μ 0)
  have hmp := mp_unpack μ
  have hsum (q : (α 0 × α 0 × ℝ) × SymmSp (fun j : Fin n ↦ α (Fin.succAbove 0 j))) :
      radSum F (e.symm (q.1.1, q.2.1), e.symm (q.1.2.1, q.2.2.1), eR.symm (q.1.2.2, q.2.2.2)) =
        q.1.2.2 * F 0 q.1.1 q.1.2.1 + radSum F' q.2 := by
    rw [radSum, Fin.sum_univ_succAbove _ 0]; dsimp only
    rw [piSucc_0 (α := fun _ : Fin (n + 1) ↦ ℝ), piSucc_0, piSucc_0]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [piSucc_S (α := fun _ : Fin (n + 1) ↦ ℝ), piSucc_S, piSucc_S])
  have hRu : Integrable (fun q : (α 0 × α 0 × ℝ) × _ ↦
      φ (q.1.2.2 * F 0 q.1.1 q.1.2.1 + radSum F' q.2)) (headM.prod (symmM μ')) :=
    (funext fun q ↦ congrArg φ (hsum q)) ▸ hmp.integrable_comp_of_integrable hRi
  have hIH := hRu.prod_right_ae.mono fun h hh ↦ ih (h.2.2 * F 0 h.1 h.2.1) hh
  have hassoc := measurePreserving_prodAssoc (μ 0) (μ 0) rademacherMeasure
  have hIHp : ∀ᵐ p : α 0 × α 0 ∂pairM, Integrable (fun w ↦ B (p, w)) π' ∧ ∫ w, B (p, w) ∂π' ≤
      ∫ ε₀, ∫ t, φ (ε₀ * F 0 p.1 p.2 + radSum F' t) ∂symmM μ' ∂rademacherMeasure := by
    refine (Measure.ae_ae_of_ae_prod (hassoc.quasiMeasurePreserving.ae hIH)).mono fun p hp ↦ ?_
    obtain ⟨hn, hp'⟩ := ae_rad_iff.mp hp
    change Integrable (fun w ↦ φ (-1 * F 0 p.1 p.2 + (g w - I))) π' ∧
      ∫ w, φ (-1 * F 0 p.1 p.2 + (g w - I)) ∂π' ≤
        ∫ t, φ (-1 * F 0 p.1 p.2 + radSum F' t) ∂symmM μ' at hn
    change Integrable (fun w ↦ φ (1 * F 0 p.1 p.2 + (g w - I))) π' ∧
      ∫ w, φ (1 * F 0 p.1 p.2 + (g w - I)) ∂π' ≤
        ∫ t, φ (1 * F 0 p.1 p.2 + radSum F' t) ∂symmM μ' at hp'
    have hBeq : (fun w ↦ B (p, w)) = fun w ↦ (1 / 2 : ℝ) *
        (φ (1 * F 0 p.1 p.2 + (g w - I)) + φ (-1 * F 0 p.1 p.2 + (g w - I))) := funext fun w ↦ by
      simp only [B, one_mul, neg_one_mul]; congr 2 <;> congr 1 <;> ring
    refine ⟨by rw [hBeq]; exact (hp'.1.add hn.1).const_mul (1 / 2 : ℝ), ?_⟩
    rw [hBeq, integral_const_mul, integral_add hp'.1 hn.1, integral_rademacherMeasure]
    simp only [smul_eq_mul]; linarith [hp'.2, hn.2]
  obtain ⟨m, b, haff⟩ := exists_affine_le hφ
  have hφm := (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable
  let L := fun w ↦ m * (g w - I) + b
  have hLi : Integrable L π' :=
    ((hgi.sub (integrable_const I)).const_mul m).add (integrable_const b)
  have hRp : Integrable (fun p : α 0 × α 0 ↦ ∫ ε₀, ∫ t,
      φ (ε₀ * F 0 p.1 p.2 + radSum F' t) ∂symmM μ' ∂rademacherMeasure) pairM :=
    (hassoc.integrable_comp_of_integrable hRu.integral_prod_left).integral_prod_left
  have hBi : Integrable B (pairM.prod π') := by
    have hBm : Measurable B := ((hφm.comp (((hgm.sub_const I).comp measurable_snd).add
      ((hFm 0).comp measurable_fst))).add (hφm.comp (((hgm.sub_const I).comp measurable_snd).sub
        ((hFm 0).comp measurable_fst)))).const_mul (1 / 2 : ℝ)
    have hDm : Measurable (fun q : (α 0 × α 0) × _ ↦ B q - L q.2) :=
      hBm.sub ((((hgm.sub_const I).const_mul m).add_const b).comp measurable_snd)
    have hDi : Integrable (fun q ↦ B q - L q.2) (pairM.prod π') := by
      rw [integrable_prod_iff hDm.aestronglyMeasurable]
      refine ⟨hIHp.mono fun p hp ↦ hp.1.sub hLi,
        (hRp.abs.add (integrable_const |∫ w, L w ∂π'|)).mono'
          hDm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (hIHp.mono fun p hp ↦ ?_)⟩
      have hnorm : ∫ w, ‖B (p, w) - L w‖ ∂π' = (∫ w, B (p, w) ∂π') - ∫ w, L w ∂π' := by
        rw [← integral_sub hp.1 hLi]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        have hc := convexOn_add_sub_le_of_abs_le hφ (g w - I) (a := 0) (b := F 0 p.1 p.2)
          (by simpa only [abs_zero] using hF0 p.1 p.2)
        simp only [add_zero, sub_zero] at hc
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (by dsimp [L, B]; linarith [haff (g w - I)]))]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm]
      simp only [Pi.add_apply]
      linarith [hp.2, le_abs_self (∫ ε₀, ∫ t, φ (ε₀ * F 0 p.1 p.2 + radSum F' t)
        ∂symmM μ' ∂rademacherMeasure), neg_abs_le (∫ w, L w ∂π')]
    exact (funext fun q ↦ sub_add_cancel (B q) (L q.2)) ▸ hDi.add (hLi.comp_snd pairM)
  refine ⟨hBi, ?_⟩
  have h1 := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hRi.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  have hReq : ∫ p, φ (radSum F p) ∂symmM μ = ∫ p : α 0 × α 0, ∫ ε₀, ∫ t,
      φ (ε₀ * F 0 p.1 p.2 + radSum F' t) ∂symmM μ' ∂rademacherMeasure ∂pairM := by
    rw [h1, show (fun q : (α 0 × α 0 × ℝ) × _ ↦ _) = fun q ↦
        φ (q.1.2.2 * F 0 q.1.1 q.1.2.1 + radSum F' q.2) from funext fun q ↦ congrArg φ (hsum q),
      integral_prod _ hRu, ← hassoc.integral_comp']
    exact integral_prod _ (hassoc.integrable_comp_of_integrable hRu.integral_prod_left)
  rw [integral_prod _ hBi, hReq]
  exact integral_mono_ae hBi.integral_prod_left hRp (hIHp.mono fun _ hp ↦ hp.2)

private lemma coord_symm_aux :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ},
      Measurable f → Integrable f (Measure.pi μ) → ∀ {F : ∀ i, α i → α i → ℝ},
      (∀ i, Measurable (Function.uncurry (F i))) →
      (∀ i y y', |f y - f (Function.update y i y')| ≤ F i (y i) y') →
      ∀ {φ : ℝ → ℝ}, ConvexOn ℝ Set.univ φ →
      Integrable (fun p : SymmSp α ↦ φ (radSum F p)) (symmM μ) →
      Integrable (fun y ↦ φ (f y - ∫ z, f z ∂Measure.pi μ)) (Measure.pi μ) ∧
      ∫ y, φ (f y - ∫ z, f z ∂Measure.pi μ) ∂Measure.pi μ ≤
        ∫ p : SymmSp α, φ (radSum F p) ∂symmM μ
  | 0, α, _, μ, _, f, _, _, _, _, _, φ, _, _ => by
      have hL : (fun y : ∀ i : Fin 0, α i ↦ φ (f y - ∫ z, f z ∂Measure.pi μ)) = fun _ ↦ φ 0 :=
        funext fun y ↦ by
          rw [show f = fun _ ↦ f y from funext fun z ↦ by rw [Subsingleton.elim z y]]; simp
      exact ⟨by rw [hL]; exact integrable_const _, by rw [hL]; simp [radSum]⟩
  | n + 1, α, _, μ, _, f, hf_m, hf_i, F, hFm, hd, φ, hφ, hRi => by
      set e := MeasurableEquiv.piFinSuccAbove α 0; set μ' := fun j : Fin n ↦ μ (Fin.succAbove 0 j)
      set π := Measure.pi μ; set π' := Measure.pi μ'; set I := ∫ z, f z ∂π
      set pairM := (μ 0).prod (μ 0); set g := fun w ↦ ∫ a, f (e.symm (a, w)) ∂μ 0
      have hf_pm : Measurable (fun p : α 0 × _ ↦ f (e.symm p)) := hf_m.comp e.symm.measurable
      have hf_pi := TauCeti.integrable_pi_succ μ hf_i
      have hgm : Measurable g := hf_pm.stronglyMeasurable.integral_prod_left.measurable
      have hgi : Integrable g π' := hf_pi.integral_prod_right; have hsec := sec_int μ hf_m hf_i hd
      have hIg : I = ∫ z, g z ∂π' := by
        rw [show I = ∫ z, f z ∂π from rfl, TauCeti.integral_pi_succ μ f, integral_prod_symm _ hf_pi]
      have hgd : ∀ (j : Fin n) (w : ∀ k, α (Fin.succAbove 0 k)) u,
          |g w - g (Function.update w j u)| ≤ F (Fin.succAbove 0 j) (w j) u := fun j w u ↦ by
        rw [← integral_sub (hsec w) (hsec (Function.update w j u))]
        have hle := norm_integral_le_of_norm_le_const (μ := μ 0)
          (f := fun a ↦ f (e.symm (a, w)) - f (e.symm (a, Function.update w j u)))
          (C := F (Fin.succAbove 0 j) (w j) u) (ae_of_all (μ 0) fun a ↦ by
            rw [Real.norm_eq_abs, ← piSucc_updS]
            have h := hd (Fin.succAbove 0 j) (e.symm (a, w)) u; rwa [piSucc_S] at h)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hle
      have hF0 : ∀ a a', 0 ≤ F 0 a a' := fun a a' ↦ by
        have hne : ∀ j : Fin n, Nonempty (α (Fin.succAbove 0 j)) := fun j ↦ by
          by_contra h; have hu := measure_univ (μ := μ (Fin.succAbove 0 j))
          rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at hu
          exact zero_ne_one hu
        have h := hd 0 (e.symm (a, fun j ↦ (hne j).some)) a'
        rw [piSucc_0] at h; exact (abs_nonneg _).trans h
      have ⟨hBi, hBle⟩ := coord_symm_B_bounds μ hFm hgm hgi hφ (I := I) hF0 hRi fun c hh ↦ by
        have hsh : ConvexOn ℝ Set.univ (fun u ↦ φ (c + u)) :=
          ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
            change φ (c + (a • x + b • y)) ≤ _
            rw [show c + (a • x + b • y) = a • (c + x) + b • (c + y) by
              simp only [smul_eq_mul]; linear_combination c * hab.symm]
            exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
        have hrec := coord_symm_aux μ' hgm hgi (fun j ↦ hFm (Fin.succAbove 0 j)) hgd hsh hh
        rwa [← hIg] at hrec
      obtain ⟨m, b, haff⟩ := exists_affine_le hφ
      have hφc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
      let B : (α 0 × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun q ↦
        (1 / 2 : ℝ) * (φ (g q.2 - I + F 0 q.1.1 q.1.2) + φ (g q.2 - I - F 0 q.1.1 q.1.2))
      let A : (α 0 × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ :=
        fun q ↦ φ (f (e.symm (q.1.1, q.2)) - f (e.symm (q.1.2, q.2)) + (g q.2 - I))
      let As : (α 0 × α 0) × _ → ℝ := fun q ↦ A ((q.1.2, q.1.1), q.2)
      have hAm : Measurable A := hφc.measurable.comp
        (((hf_pm.comp (measurable_fst.fst.prodMk measurable_snd)).sub
          (hf_pm.comp (measurable_fst.snd.prodMk measurable_snd))).add
          ((hgm.sub_const I).comp measurable_snd))
      have hAB : ∀ q, (1 / 2 : ℝ) * (A q + As q) ≤ B q := fun ⟨⟨a, a'⟩, w⟩ ↦ by
        have hst : |f (e.symm (a, w)) - f (e.symm (a', w))| ≤ F 0 a a' := by
          have h := hd 0 (e.symm (a, w)) a'; rwa [piSucc_upd0, piSucc_0] at h
        simpa only [A, As, B,
          show g w - I + (f (e.symm (a, w)) - f (e.symm (a', w))) =
            f (e.symm (a, w)) - f (e.symm (a', w)) + (g w - I) by ring,
          show g w - I - (f (e.symm (a, w)) - f (e.symm (a', w))) =
            f (e.symm (a', w)) - f (e.symm (a, w)) + (g w - I) by ring] using
          convexOn_add_sub_le_of_abs_le hφ (g w - I) hst
      have hmp1 : MeasurePreserving (fun q : (α 0 × α 0) × _ ↦ (q.1.1, q.2))
          (pairM.prod π') ((μ 0).prod π') :=
        ((MeasurePreserving.id (μ 0)).prod (measurePreserving_snd (μ := μ 0) (ν := π'))).comp
          (measurePreserving_prodAssoc (μ 0) (μ 0) π')
      have hmpS : MeasurePreserving (fun q : (α 0 × α 0) × _ ↦ ((q.1.2, q.1.1), q.2))
          (pairM.prod π') (pairM.prod π') :=
        (Measure.measurePreserving_swap (μ := μ 0) (ν := μ 0)).prod (MeasurePreserving.id π')
      have hf1 : Integrable (fun q : (α 0 × α 0) × _ ↦ f (e.symm (q.1.1, q.2)))
          (pairM.prod π') := hmp1.integrable_comp_of_integrable hf_pi
      have hf2 : Integrable (fun q : (α 0 × α 0) × _ ↦ f (e.symm (q.1.2, q.2)))
          (pairM.prod π') := (hmp1.comp hmpS).integrable_comp_of_integrable hf_pi
      have hgp : Integrable (fun q : (α 0 × α 0) × _ ↦ g q.2 - I) (pairM.prod π') :=
        (hgi.sub (integrable_const I)).comp_snd pairM
      have hAi : Integrable A (pairM.prod π') := int_of_bounds hAm.aestronglyMeasurable
        ((((hf1.sub hf2).add hgp).const_mul m).add (integrable_const b))
        ((hBi.const_mul 2).sub ((((hf2.sub hf1).add hgp).const_mul m).add (integrable_const b)))
        (ae_of_all _ fun q ↦ ⟨haff _, by
          change A q ≤ 2 * B q -
            (m * (f (e.symm (q.1.2, q.2)) - f (e.symm (q.1.1, q.2)) + (g q.2 - I)) + b)
          have h1 := haff (f (e.symm (q.1.2, q.2)) - f (e.symm (q.1.1, q.2)) + (g q.2 - I))
          have h2 := hAB q
          change (1 / 2 : ℝ) * (A q + As q) ≤ B q at h2
          dsimp only [As, A] at h2 ⊢
          linarith⟩)
      have hAsi : Integrable As (pairM.prod π') := hmpS.integrable_comp_of_integrable hAi
      have hAleB : ∫ q, A q ∂(pairM.prod π') ≤ ∫ q, B q ∂(pairM.prod π') := by
        have hmap := integral_map hmpS.measurable.aemeasurable
          (by rw [hmpS.map_eq]; exact hAi.aestronglyMeasurable)
        rw [hmpS.map_eq] at hmap
        have hle := integral_mono ((hAi.add hAsi).const_mul (1 / 2 : ℝ)) hBi hAB
        change ∫ q, (1 / 2 : ℝ) * (A q + As q) ∂(pairM.prod π') ≤ _ at hle
        rw [integral_const_mul, integral_add hAi hAsi, show ∫ q, As q ∂(pairM.prod π') =
          ∫ q, A q ∂(pairM.prod π') from hmap.symm] at hle; linarith
      let eRe : (α 0 × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) ≃ᵐ
          (α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j))) × α 0 :=
        (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
          MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm
      have hmpR : MeasurePreserving eRe (pairM.prod π') (((μ 0).prod π').prod (μ 0)) :=
        (measurePreserving_prodAssoc (μ 0) π' (μ 0)).symm.comp <|
          ((MeasurePreserving.id (μ 0)).prod
            (Measure.measurePreserving_swap (μ := μ 0) (ν := π'))).comp <|
              measurePreserving_prodAssoc (μ 0) (μ 0) π'
      let A' : (α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j))) × α 0 → ℝ :=
        fun r ↦ φ (f (e.symm r.1) - f (e.symm (r.2, r.1.2)) + (g r.1.2 - I))
      have hA'i : Integrable A' (((μ 0).prod π').prod (μ 0)) :=
        hmpR.symm.integrable_comp_of_integrable hAi
      have hJen : ∀ᵐ p : α 0 × _ ∂((μ 0).prod π'),
          φ (f (e.symm p) - I) ≤ ∫ a', A' (p, a') ∂μ 0 := by
        refine hA'i.prod_right_ae.mono fun p hp ↦ ?_
        have hs : Integrable (fun a' : α 0 ↦ f (e.symm p) - f (e.symm (a', p.2))) (μ 0) :=
          (integrable_const (f (e.symm p))).sub (hsec p.2)
        have hhi : Integrable
            (fun a' : α 0 ↦ f (e.symm p) - f (e.symm (a', p.2)) + (g p.2 - I)) (μ 0) :=
          hs.add (integrable_const _)
        have hm : ∫ a' : α 0, (f (e.symm p) - f (e.symm (a', p.2)) + (g p.2 - I)) ∂μ 0 =
            f (e.symm p) - I := by
          rw [integral_add hs (integrable_const _), integral_sub (integrable_const _) (hsec p.2)]
          simp only [integral_const, probReal_univ, one_smul]; ring
        have hφhi : Integrable
            (φ ∘ fun a' : α 0 ↦ f (e.symm p) - f (e.symm (a', p.2)) + (g p.2 - I)) (μ 0) := hp
        simpa only [hm, Function.comp_def] using hφ.map_integral_le hφc.continuousOn isClosed_univ
          (ae_of_all _ fun _ ↦ Set.mem_univ _) hhi hφhi
      have hLpi : Integrable (fun p : α 0 × _ ↦ φ (f (e.symm p) - I)) ((μ 0).prod π') :=
        int_of_bounds (hφc.measurable.comp (hf_pm.sub_const I)).aestronglyMeasurable
          (((hf_pi.sub (integrable_const I)).const_mul m).add (integrable_const b))
          hA'i.integral_prod_left (hJen.mono fun p hp ↦ ⟨haff _, hp⟩)
      have hLi : Integrable (fun y ↦ φ (f y - I)) π := by
        have hcomp : Integrable ((fun p : α 0 × _ ↦ φ (f (e.symm p) - I)) ∘ e) π :=
          (measurePreserving_piFinSuccAbove μ 0).integrable_comp_of_integrable hLpi
        have heq : (fun p : α 0 × _ ↦ φ (f (e.symm p) - I)) ∘ e = fun y ↦ φ (f y - I) :=
          funext fun y ↦ by simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
        rwa [heq] at hcomp
      refine ⟨hLi, ?_⟩
      calc ∫ y, φ (f y - I) ∂π = ∫ p, φ (f (e.symm p) - I) ∂((μ 0).prod π') :=
            TauCeti.integral_pi_succ μ _
        _ ≤ ∫ p, ∫ a', A' (p, a') ∂μ 0 ∂((μ 0).prod π') :=
            integral_mono_ae hLpi hA'i.integral_prod_left hJen
        _ = ∫ r, A' r ∂(((μ 0).prod π').prod (μ 0)) := (integral_prod _ hA'i).symm
        _ = ∫ q, A q ∂(pairM.prod π') := (hmpR.integral_comp' A').symm
        _ ≤ ∫ q, B q ∂(pairM.prod π') := hAleB
        _ ≤ ∫ p, φ (radSum F p) ∂symmM μ := hBle

/-- **Coordinate-replacement convex symmetrization inequality.** For probability spaces
`(α i, μ i)`, measurable integrable `f : (∀ i, α i) → ℝ`, measurable `F i : α i → α i → ℝ` with
`|f y - f (Function.update y i y')| ≤ F i (y i) y'`, and convex `φ : ℝ → ℝ`,
`∫ y, φ (f y - ∫ z, f z ∂Measure.pi μ) ∂Measure.pi μ ≤
  ∫ p, φ (∑ i, p.2.2 i * F i (p.1 i) (p.2.1 i)) ∂((Measure.pi μ).prod ((Measure.pi μ).prod
    (Measure.pi (fun _ ↦ rademacherMeasure))))`. -/
theorem integral_convex_sub_integral_le_rademacher {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (Measure.pi μ))
    {F : ∀ i, α i → α i → ℝ} (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hdiff : ∀ (i : Fin n) (y : ∀ j, α j) (y' : α i),
      |f y - f (Function.update y i y')| ≤ F i (y i) y')
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hRHS_int : Integrable (fun p : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ) ↦
        φ (∑ i : Fin n, p.2.2 i * F i (p.1 i) (p.2.1 i)))
      ((Measure.pi μ).prod ((Measure.pi μ).prod
        (Measure.pi (fun _ : Fin n ↦ rademacherMeasure))))) :
    ∫ y, φ (f y - ∫ z, f z ∂Measure.pi μ) ∂Measure.pi μ ≤
      ∫ p : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ),
        φ (∑ i : Fin n, p.2.2 i * F i (p.1 i) (p.2.1 i))
        ∂((Measure.pi μ).prod ((Measure.pi μ).prod
          (Measure.pi (fun _ : Fin n ↦ rademacherMeasure)))) :=
  (coord_symm_aux μ hf_meas hf_int hF_meas hdiff hφ hRHS_int).2

/-- **Independent-random-variables coordinate-replacement convex symmetrization.** Pushforward
form of `integral_convex_sub_integral_le_rademacher` for mutually independent `Y i : Ω → α i`. -/
theorem integral_convex_sub_integral_le_rademacher_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {Y : ∀ i, Ω → α i}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (fun i ↦ Y i ω)) P)
    {F : ∀ i, α i → α i → ℝ} (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hdiff : ∀ (i : Fin n) (y : ∀ j, α j) (y' : α i),
      |f y - f (Function.update y i y')| ≤ F i (y i) y')
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hRHS_int : Integrable (fun p : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ) ↦
        φ (∑ i : Fin n, p.2.2 i * F i (p.1 i) (p.2.1 i)))
      ((Measure.pi (fun i ↦ P.map (Y i))).prod ((Measure.pi (fun i ↦ P.map (Y i))).prod
        (Measure.pi (fun _ : Fin n ↦ rademacherMeasure))))) :
    ∫ ω, φ (f (fun i ↦ Y i ω) - ∫ ω', f (fun i ↦ Y i ω') ∂P) ∂P ≤
      ∫ p : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ),
        φ (∑ i : Fin n, p.2.2 i * F i (p.1 i) (p.2.1 i))
        ∂((Measure.pi (fun i ↦ P.map (Y i))).prod ((Measure.pi (fun i ↦ P.map (Y i))).prod
          (Measure.pi (fun _ : Fin n ↦ rademacherMeasure)))) := by
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (Y i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hY_meas i).aemeasurable).mpr inferInstance
  have hvm : Measurable (fun ω i ↦ Y i ω) := Measurable.of_eval hY_meas
  have hmap : P.map (fun ω i ↦ Y i ω) = Measure.pi μ :=
    hY_indep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable
  have hf_pi : Integrable f (Measure.pi μ) :=
    hmap ▸ (integrable_map_measure hf_meas.aestronglyMeasurable hvm.aemeasurable).mpr hf_int
  have hm : ∫ ω', f (fun i ↦ Y i ω') ∂P = ∫ z, f z ∂Measure.pi μ := by
    rw [← hmap, integral_map hvm.aemeasurable hf_meas.aestronglyMeasurable]
  have hφm : Measurable (fun y : ∀ i, α i ↦ φ (f y - ∫ z, f z ∂Measure.pi μ)) :=
    (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable.comp (hf_meas.sub_const _)
  rw [hm, ← integral_map hvm.aemeasurable hφm.aestronglyMeasurable, hmap]
  exact integral_convex_sub_integral_le_rademacher μ hf_meas hf_pi hF_meas hdiff hφ hRHS_int

/-! ### 3. `Lᵖ`, Exponential MGF, and Sub-Exponential Moment-to-Tail Specializations -/

/-- **`Lᵖ` moment coordinate-replacement symmetrization.** Specializes
`integral_convex_sub_integral_le_rademacher` to `φ(x) = |x| ^ p` for `1 ≤ p`. -/
theorem integral_abs_sub_integral_rpow_le_rademacher {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (Measure.pi μ))
    {F : ∀ i, α i → α i → ℝ} (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hdiff : ∀ (i : Fin n) (y : ∀ j, α j) (y' : α i),
      |f y - f (Function.update y i y')| ≤ F i (y i) y')
    {p : ℝ} (hp : 1 ≤ p)
    (hRHS_int : Integrable (fun q : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ) ↦
        |∑ i : Fin n, q.2.2 i * F i (q.1 i) (q.2.1 i)| ^ p)
      ((Measure.pi μ).prod ((Measure.pi μ).prod
        (Measure.pi (fun _ : Fin n ↦ rademacherMeasure))))) :
    ∫ y, |f y - ∫ z, f z ∂Measure.pi μ| ^ p ∂Measure.pi μ ≤
      ∫ q : (∀ i, α i) × (∀ i, α i) × (Fin n → ℝ),
        |∑ i : Fin n, q.2.2 i * F i (q.1 i) (q.2.1 i)| ^ p
        ∂((Measure.pi μ).prod ((Measure.pi μ).prod
          (Measure.pi (fun _ : Fin n ↦ rademacherMeasure)))) :=
  have hcvx : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have htri : |a • x + b • y| ≤ a * |x| + b * |y| := by
        simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * x) (b * y)
      simpa only [smul_eq_mul] using (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans
        ((convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x))
          (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab)⟩
  integral_convex_sub_integral_le_rademacher μ hf_meas hf_int hF_meas hdiff hcvx hRHS_int

private lemma mp_triple_zip :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)],
      MeasurePreserving (fun z : ∀ i : Fin n, (α i × α i) × ℝ ↦
          (fun i ↦ (z i).1.1, fun i ↦ (z i).1.2, fun i ↦ (z i).2))
        (Measure.pi fun i : Fin n ↦ ((μ i).prod (μ i)).prod rademacherMeasure) (symmM μ)
  | 0, α, _, μ, _ => by
      have hm : Measurable (fun z : ∀ i : Fin 0, (α i × α i) × ℝ ↦
          (fun i ↦ (z i).1.1, fun i ↦ (z i).1.2, fun i ↦ (z i).2)) :=
        (Measurable.of_eval fun i ↦ i.elim0).prodMk
          ((Measurable.of_eval fun i ↦ i.elim0).prodMk (Measurable.of_eval fun i ↦ i.elim0))
      refine ⟨hm, ?_⟩; ext s hs; rw [Measure.map_apply hm hs]
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hu : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ (Subsingleton.elim y x).symm ▸ hx
        rw [hu, Set.preimage_univ, measure_univ, measure_univ]
  | n + 1, α, _, μ, _ => by
      have hcomp := (mp_unpack μ).comp
        (((measurePreserving_prodAssoc (μ 0) (μ 0) rademacherMeasure).prod
          (mp_triple_zip (fun j : Fin n ↦ μ (Fin.succAbove 0 j)))).comp
          (measurePreserving_piFinSuccAbove
            (fun i ↦ ((μ i).prod (μ i)).prod rademacherMeasure) 0))
      have hfun : (fun z : ∀ i : Fin (n + 1), (α i × α i) × ℝ ↦
          ((MeasurableEquiv.piFinSuccAbove α 0).symm
              ((z 0).1.1, fun j ↦ (z (Fin.succAbove 0 j)).1.1),
           (MeasurableEquiv.piFinSuccAbove α 0).symm
              ((z 0).1.2, fun j ↦ (z (Fin.succAbove 0 j)).1.2),
           (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
             ((z 0).2, fun j ↦ (z (Fin.succAbove 0 j)).2))) =
          fun z ↦ (fun i ↦ (z i).1.1, fun i ↦ (z i).1.2, fun i ↦ (z i).2) := funext fun z ↦
        Prod.ext (funext fun i ↦ Fin.cases (piSucc_0 _ _) (fun j ↦ piSucc_S _ _ j) i)
          (Prod.ext (funext fun i ↦ Fin.cases (piSucc_0 _ _) (fun j ↦ piSucc_S _ _ j) i)
            (funext fun i ↦ Fin.cases (piSucc_0 (α := fun _ : Fin (n + 1) ↦ ℝ) _ _)
              (fun j ↦ piSucc_S (α := fun _ : Fin (n + 1) ↦ ℝ) _ _ j) i))
      exact hfun ▸ hcomp

/-- **Factorized hyperbolic-cosine MGF bound from coordinate-replacement symmetrization.**
If `q ↦ cosh (t * F i q.1 q.2)` is integrable on `(μ i).prod (μ i)` for every `i : Fin n`, then
`∫ y, exp (t * (f y - ∫ z, f z ∂Measure.pi μ)) ∂Measure.pi μ ≤
  ∏ i, ∫ q, cosh (t * F i q.1 q.2) ∂((μ i).prod (μ i))`. -/
theorem integral_exp_mul_sub_integral_le_prod_cosh {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (Measure.pi μ))
    {F : ∀ i, α i → α i → ℝ} (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hdiff : ∀ (i : Fin n) (y : ∀ j, α j) (y' : α i),
      |f y - f (Function.update y i y')| ≤ F i (y i) y') (t : ℝ)
    (hcosh_int : ∀ i : Fin n, Integrable (fun q : α i × α i ↦ Real.cosh (t * F i q.1 q.2))
      ((μ i).prod (μ i))) :
    ∫ y, Real.exp (t * (f y - ∫ z, f z ∂Measure.pi μ)) ∂Measure.pi μ ≤
      ∏ i : Fin n, ∫ q : α i × α i, Real.cosh (t * F i q.1 q.2) ∂((μ i).prod (μ i)) := by
  let ν : ∀ i : Fin n, Measure ((α i × α i) × ℝ) :=
    fun i ↦ ((μ i).prod (μ i)).prod rademacherMeasure
  let fac (i : Fin n) (r : (α i × α i) × ℝ) : ℝ := Real.exp (t * (r.2 * F i r.1.1 r.1.2))
  have hrc (i : Fin n) (q : α i × α i) :
      ∫ ε : ℝ, Real.exp (t * (ε * F i q.1 q.2)) ∂rademacherMeasure =
        Real.cosh (t * F i q.1 q.2) := by
    rw [integral_rademacherMeasure, Real.cosh_eq]
    simp only [smul_eq_mul, neg_one_mul, one_mul, mul_neg]; ring
  have hfi : ∀ i : Fin n, Integrable (fac i) (ν i) := fun i ↦ by
    have hm : Measurable (fac i) := Real.continuous_exp.measurable.comp
      ((measurable_snd.mul ((hF_meas i).comp measurable_fst)).const_mul t)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun _ ↦ integrable_rademacherMeasure _, ?_⟩
    simpa only [fac, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hrc] using hcosh_int i
  have hpv : ∫ z : ∀ i : Fin n, (α i × α i) × ℝ, ∏ i, fac i (z i) ∂Measure.pi ν =
      ∏ i, ∫ q : α i × α i, Real.cosh (t * F i q.1 q.2) ∂((μ i).prod (μ i)) := by
    rw [integral_fintype_prod_eq_prod fac (μ := ν)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [integral_prod _ (hfi i)]; exact integral_congr_ae (ae_of_all _ fun q ↦ hrc i q)
  have hmp := mp_triple_zip μ; let G : SymmSp α → ℝ := fun q ↦ Real.exp (t * radSum F q)
  have hGm : Measurable G := Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd.snd).mul
        ((hF_meas i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd.fst)))).const_mul t)
  have hGc : (fun z : ∀ i : Fin n, (α i × α i) × ℝ ↦
      G (fun i ↦ (z i).1.1, fun i ↦ (z i).1.2, fun i ↦ (z i).2)) = fun z ↦ ∏ i, fac i (z i) :=
    funext fun z ↦ by simp only [G, radSum, fac, Finset.mul_sum, Real.exp_sum]
  have hGi : Integrable G (symmM μ) := by
    rw [← hmp.map_eq, integrable_map_measure hGm.aestronglyMeasurable hmp.measurable.aemeasurable]
    change Integrable (fun z : ∀ i : Fin n, (α i × α i) × ℝ ↦
      G (fun i ↦ (z i).1.1, fun i ↦ (z i).1.2, fun i ↦ (z i).2)) _
    rw [hGc]; exact Integrable.fintype_prod_dep hfi
  have hGv : ∫ q, G q ∂symmM μ =
      ∏ i, ∫ q : α i × α i, Real.cosh (t * F i q.1 q.2) ∂((μ i).prod (μ i)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hGm.aestronglyMeasurable]
    exact (congrArg (fun h ↦ ∫ z, h z ∂Measure.pi ν) hGc).trans hpv
  have hcvx : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (t * x)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      change Real.exp (t * (a • x + b • y)) ≤ a • Real.exp (t * x) + b • Real.exp (t * y)
      rw [show t * (a • x + b • y) = a • (t * x) + b • (t * y) by simp only [smul_eq_mul]; ring]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  exact (integral_convex_sub_integral_le_rademacher μ hf_meas hf_int hF_meas hdiff hcvx hGi)
    |>.trans_eq hGv

/-- **Sub-exponential moment-to-tail conversion.** If `0 < K`, `0 < τ`, `1 ≤ n`, and for every
`p ≥ 1`, `|W| ^ p` is integrable with `(∫ ω, |W ω| ^ p ∂μ) ^ (1 / p) ≤ K * (√(p * n) * τ + p * τ)`,
then for every `t ≥ 0`,
`μ.real {ω | t ≤ |W ω|} ≤ 2 * Real.exp (-(1 / 32) * min (t ^ 2 / (n * (K * τ) ^ 2)) (t / (K * τ)))`.
-/
theorem measureReal_abs_ge_le_of_rpow_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
    {K τ : ℝ} {n : ℕ} (hK : 0 < K) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hW_int : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |W ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p →
      (∫ ω, |W ω| ^ p ∂μ) ^ (1 / p) ≤ K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |W ω|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * min (t ^ 2 / ((n : ℝ) * (K * τ) ^ 2)) (t / (K * τ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hKτ : 0 < K * τ := mul_pos hK hτ
  set s : ℝ := min (t ^ 2 / ((n : ℝ) * (K * τ) ^ 2)) (t / (K * τ))
  by_cases hs16 : s < 16
  · have hprob : μ.real {ω | t ≤ |W ω|} ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ _)
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ Real.exp (-(1 / 32 : ℝ) * s) :=
      (Real.exp_neg _).symm ▸ Real.exp_le_exp.mpr (by linarith)
    have h3 : (1 : ℝ) ≤ 2 * (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]; exact hexp
    linarith
  · push Not at hs16; set p : ℝ := s / 16 with hp_def
    have hp1 : 1 ≤ p := by rw [hp_def]; linarith
    have hp_pos : 0 < p := by linarith
    have hs_q : s ≤ t ^ 2 / ((n : ℝ) * (K * τ) ^ 2) := min_le_left _ _
    have hs_l : s ≤ t / (K * τ) := min_le_right _ _
    have ht_pos : 0 < t := (div_pos_iff_of_pos_right hKτ).mp
      (lt_of_lt_of_le (by norm_num) (hs16.trans hs_l))
    have hsq_le : K * τ * Real.sqrt (p * (n : ℝ)) ≤ t / 4 := by
      have h1 : p * (n : ℝ) ≤ (t / (4 * (K * τ))) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hKτ))).mp hs_q
        rw [hp_def]; linarith
      calc K * τ * Real.sqrt (p * (n : ℝ)) ≤ K * τ * (t / (4 * (K * τ))) :=
            mul_le_mul_of_nonneg_left
              ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))) hKτ.le
        _ = t / 4 := by field_simp
    have hM_le : Real.exp 1 * (K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ)) ≤ t := by
      have hlin : K * τ * p ≤ t / 16 := by
        have := (le_div_iff₀ hKτ).mp hs_l; rw [hp_def]; linarith
      have hs5 : K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ) ≤ (5 / 16 : ℝ) * t := by
        linarith [show K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ) =
          K * τ * Real.sqrt (p * (n : ℝ)) + K * τ * p by ring]
      calc Real.exp 1 * (K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ))
          ≤ Real.exp 1 * ((5 / 16 : ℝ) * t) := mul_le_mul_of_nonneg_left hs5 (Real.exp_pos _).le
        _ ≤ t := by nlinarith [Real.exp_one_lt_d9]
    have hsub : {ω : Ω | t ≤ |W ω|} ⊆ {ω : Ω | t ^ p ≤ |W ω| ^ p} := fun ω hω ↦
      Real.rpow_le_rpow ht hω hp_pos.le
    have hmk : t ^ p * μ.real {ω | t ≤ |W ω|} ≤ ∫ ω, |W ω| ^ p ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg ht p)).trans
        (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all μ fun ω ↦ Real.rpow_nonneg (abs_nonneg (W ω)) p) (hW_int p hp1) (t ^ p))
    have hnn : 0 ≤ ∫ ω, |W ω| ^ p ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (W ω)) p
    have hle : ∫ ω, |W ω| ^ p ∂μ ≤ (t / Real.exp 1) ^ p := by
      have hdiv_le : K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ) ≤ t / Real.exp 1 :=
        (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
        ((hmom p hp1).trans hdiv_le) hp_pos.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    have hdiv : (t / Real.exp 1) ^ p = t ^ p * Real.exp (-p) := by
      rw [Real.div_rpow ht (Real.exp_pos 1).le, div_eq_mul_inv, ← Real.exp_mul, one_mul,
        Real.exp_neg]
    have htp : μ.real {ω | t ≤ |W ω|} ≤ Real.exp (-p) :=
      le_of_mul_le_mul_left (hmk.trans (hle.trans_eq hdiv)) (Real.rpow_pos_of_pos ht_pos p)
    have h2 := Real.exp_le_exp.mpr (show -p ≤ -(1 / 32 : ℝ) * s by rw [hp_def]; linarith)
    linarith [Real.exp_pos (-(1 / 32 : ℝ) * s)]

/-! ### 4. Permutation-Invariant Hamming-Lipschitz Block Concatenation -/

/-- Flattening `n` nonempty lists yields a list of length at least `n`. -/
theorem length_flatten_ofFn_ge {S : Type*} {n : ℕ} (y : Fin n → List S)
    (hy : ∀ i : Fin n, 1 ≤ (y i).length) : n ≤ (List.ofFn y).flatten.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.length_append]
      have h0 := hy 0; have ht := ih (fun i ↦ y i.succ) (fun i ↦ hy i.succ); omega

private lemma perm_hamming_append {S : Type*} [DecidableEq S] {n : ℕ} (u v v' w : List S)
    (hl1 : n ≤ (u ++ v ++ w).length) (hl2 : n ≤ (u ++ v' ++ w).length) :
    ∃ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun i : Fin n ↦
        (u ++ v ++ w)[i.1]'(Nat.lt_of_lt_of_le i.isLt hl1) ≠
          (u ++ v' ++ w)[(σ i).1]'(Nat.lt_of_lt_of_le (σ i).isLt hl2)).card ≤
        max v.length v'.length := by
  set a := u.length; set b := v.length; set b' := v'.length
  set L₁ := u ++ v ++ w; set L₂ := u ++ v' ++ w
  let G₁ : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ i.1 < a ∨ (a + b ≤ i.1 ∧ i.1 + b' < n + b)
  let φ : (i : Fin n) → i ∈ G₁ → Fin n := fun i hi ↦
    if h1 : i.1 < a then i
    else ⟨i.1 - b + b', by have := (Finset.mem_filter.mp hi).2.resolve_left h1; omega⟩
  have hφi : ∀ i hi j hj, φ i hi = φ j hj → i = j := fun i hi j hj heq ↦ by
    have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
    by_cases h1 : i.1 < a <;> by_cases h2 : j.1 < a
    · simpa only [φ, dite_eq_left h1, dite_eq_left h2] using heq
    · have := hj'.resolve_left h2; simp only [φ, dite_eq_left h1, dite_eq_right h2] at heq
      have := congrArg Fin.val heq; dsimp at this; omega
    · have := hi'.resolve_left h1; simp only [φ, dite_eq_right h1, dite_eq_left h2] at heq
      have := congrArg Fin.val heq; dsimp at this; omega
    · have := hi'.resolve_left h1; have := hj'.resolve_left h2
      simp only [φ, dite_eq_right h1, dite_eq_right h2] at heq
      have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
  have hφe : ∀ i hi, L₁[i.1]'(Nat.lt_of_lt_of_le i.isLt hl1) =
      L₂[(φ i hi).1]'(Nat.lt_of_lt_of_le (φ i hi).isLt hl2) := fun i hi ↦ by
    by_cases h1 : i.1 < a
    · simp only [φ, dite_eq_left h1, L₁, L₂, List.append_assoc]
      rw [List.getElem_append_left h1, List.getElem_append_left h1]
    · have hi2 := (Finset.mem_filter.mp hi).2.resolve_left h1; simp only [φ, dite_eq_right h1]
      rw [List.getElem_append_right (as := u ++ v) (bs := w) (i := i.1)
          (h₂ := Nat.lt_of_lt_of_le i.isLt hl1) (by rw [List.length_append]; omega),
        List.getElem_append_right (as := u ++ v') (bs := w) (i := i.1 - b + b')
          (h₂ := Nat.lt_of_lt_of_le (by omega : i.1 - b + b' < n) hl2)
          (by rw [List.length_append]; omega)]
      congr 1; simp only [List.length_append]; omega
  let G₂ : Finset (Fin n) := G₁.attach.image fun x ↦ φ x.1 x.2
  have hcc : Fintype.card {x : Fin n // x ∈ G₁ᶜ} = Fintype.card {x : Fin n // x ∈ G₂ᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      Finset.card_image_of_injective _ (fun x y hxy ↦ Subtype.ext (hφi x.1 x.2 y.1 y.2 hxy)),
      Finset.card_attach]
  obtain ⟨eC⟩ := Fintype.card_eq.mp hcc
  let σf : Fin n → Fin n := fun i ↦ if hi : i ∈ G₁ then φ i hi else (eC ⟨i, by simpa⟩).1
  have hmemG₂ : ∀ (i : Fin n) (hi : i ∈ G₁), φ i hi ∈ G₂ := fun i hi ↦
    Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
  have hσi : Function.Injective σf := fun i j hij ↦ by
    by_cases hi : i ∈ G₁ <;> by_cases hj : j ∈ G₁
    · simp only [σf, dite_eq_left hi, dite_eq_left hj] at hij; exact hφi i hi j hj hij
    · simp only [σf, dite_eq_left hi, dite_eq_right hj] at hij
      exact absurd (hij ▸ hmemG₂ i hi) (Finset.mem_compl.mp (eC ⟨j, by simpa⟩).2)
    · simp only [σf, dite_eq_right hi, dite_eq_left hj] at hij
      exact absurd (hij.symm ▸ hmemG₂ j hj) (Finset.mem_compl.mp (eC ⟨i, by simpa⟩).2)
    · simp only [σf, dite_eq_right hi, dite_eq_right hj] at hij
      exact congrArg Subtype.val (eC.injective (Subtype.ext hij))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσi)
  have hsub : (Finset.univ.filter fun i : Fin n ↦ L₁[i.1]'(Nat.lt_of_lt_of_le i.isLt hl1) ≠
      L₂[(σ i).1]'(Nat.lt_of_lt_of_le (σ i).isLt hl2)) ⊆ G₁ᶜ := fun i hi ↦
    Finset.mem_compl.mpr fun hiG ↦ (Finset.mem_filter.mp hi).2 (by
      simpa only [σ, Equiv.ofBijective_apply, σf, dite_eq_left hiG] using hφe i hiG)
  refine ⟨σ, (Finset.card_le_card hsub).trans ?_⟩
  have hmap : G₁ᶜ.image Fin.val ⊆ Finset.Ico a (a + b) ∪ Finset.Ico (n + b - b') n := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hnot : ¬ (i.1 < a ∨ (a + b ≤ i.1 ∧ i.1 + b' < n + b)) := by
      simpa only [Finset.mem_compl, G₁, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    rw [Finset.mem_union]
    by_cases hlt : i.1 < a + b
    · exact Or.inl (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
    · exact Or.inr (Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩)
  calc G₁ᶜ.card = (G₁ᶜ.image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico a (a + b) ∪ Finset.Ico (n + b - b') n).card := Finset.card_le_card hmap
    _ ≤ (Finset.Ico a (a + b)).card + (Finset.Ico (n + b - b') n).card :=
        Finset.card_union_le _ _
    _ = (a + b - a) + (n - (n + b - b')) := by rw [Nat.card_Ico, Nat.card_Ico]
    _ ≤ max b b' := by omega

/-- **Combinatorial Hamming permutation bound for single-block replacement.** Replacing one
nonempty block `k` in `y : Fin n → List S` changes the length-`n` prefix of `(List.ofFn y).flatten`
by at most `max (y k).length (y' k).length` coordinates up to permutation. -/
theorem exists_perm_hamming_prefix_flatten_le {S : Type*} [DecidableEq S] {n : ℕ}
    (y y' : Fin n → List S) (hy : ∀ i : Fin n, 1 ≤ (y i).length)
    (hy' : ∀ i : Fin n, 1 ≤ (y' i).length) (k : Fin n) (hagree : ∀ i : Fin n, i ≠ k → y i = y' i) :
    ∃ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun i : Fin n ↦
        (List.ofFn y).flatten[i.1]'(Nat.lt_of_lt_of_le i.isLt (length_flatten_ofFn_ge y hy)) ≠
          (List.ofFn y').flatten[(σ i).1]'(Nat.lt_of_lt_of_le (σ i).isLt
            (length_flatten_ofFn_ge y' hy'))).card ≤
        max (y k).length (y' k).length := by
  have hsplit (z : Fin n → List S) : (List.ofFn z).flatten =
      ((List.ofFn z).take (k : ℕ)).flatten ++ z k ++
        ((List.ofFn z).drop ((k : ℕ) + 1)).flatten := by
    have hk : (k : ℕ) < (List.ofFn z).length := by simp
    conv_lhs => rw [← List.take_append_drop (k : ℕ) (List.ofFn z), List.drop_eq_getElem_cons hk,
      show (List.ofFn z)[(k : ℕ)]'hk = z k by simp]
    simp [List.flatten_append, List.append_assoc]
  have htake : (List.ofFn y).take (k : ℕ) = (List.ofFn y').take (k : ℕ) :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp only [List.length_take, List.length_ofFn] at hj
      simp only [List.getElem_take, List.getElem_ofFn]
      exact hagree ⟨j, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  have hdrop : (List.ofFn y).drop ((k : ℕ) + 1) = (List.ofFn y').drop ((k : ℕ) + 1) :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp only [List.length_drop, List.length_ofFn] at hj
      simp only [List.getElem_drop, List.getElem_ofFn]
      exact hagree ⟨(k : ℕ) + 1 + j, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  set u := ((List.ofFn y).take (k : ℕ)).flatten
  set w := ((List.ofFn y).drop ((k : ℕ) + 1)).flatten
  have hs1 : (List.ofFn y).flatten = u ++ y k ++ w := hsplit y
  have hs2 : (List.ofFn y').flatten = u ++ y' k ++ w := by rw [hsplit y', ← htake, ← hdrop]
  obtain ⟨σ, hσ⟩ := perm_hamming_append u (y k) (y' k) w
    (hs1 ▸ length_flatten_ofFn_ge y hy) (hs2 ▸ length_flatten_ofFn_ge y' hy')
  refine ⟨σ, (le_of_eq <| congrArg Finset.card <| Finset.ext fun i ↦ ?_).trans hσ⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs1, hs2]

/-- **Block-replacement Lipschitz bound for permutation-invariant Hamming-Lipschitz functions.**
If `f : (Fin n → S) → ℝ` is permutation-invariant and `L`-Lipschitz (`0 ≤ L`) in Hamming distance,
replacing block `k` changes `f` on the length-`n` flattened prefix by at most
`L * max (y k).length (y' k).length`. -/
theorem abs_sub_prefix_flatten_le_of_perm_invariant_hamming_lipschitz {S : Type*} [DecidableEq S]
    {n : ℕ} {f : (Fin n → S) → ℝ}
    (hperm : ∀ (x : Fin n → S) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x x' : Fin n → S,
      |f x - f x'| ≤ L * ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x' i).card : ℝ))
    (y y' : Fin n → List S) (hy : ∀ i : Fin n, 1 ≤ (y i).length)
    (hy' : ∀ i : Fin n, 1 ≤ (y' i).length) (k : Fin n) (hagree : ∀ i : Fin n, i ≠ k → y i = y' i) :
    |f (fun i : Fin n ↦
        (List.ofFn y).flatten[i.1]'(Nat.lt_of_lt_of_le i.isLt (length_flatten_ofFn_ge y hy))) -
      f (fun i : Fin n ↦
        (List.ofFn y').flatten[i.1]'(Nat.lt_of_lt_of_le i.isLt (length_flatten_ofFn_ge y' hy')))| ≤
      L * (max (y k).length (y' k).length : ℝ) := by
  let x : Fin n → S := fun i ↦
    (List.ofFn y).flatten[i.1]'(Nat.lt_of_lt_of_le i.isLt (length_flatten_ofFn_ge y hy))
  let x' : Fin n → S := fun i ↦
    (List.ofFn y').flatten[i.1]'(Nat.lt_of_lt_of_le i.isLt (length_flatten_ofFn_ge y' hy'))
  obtain ⟨σ, hσ⟩ := exists_perm_hamming_prefix_flatten_le y y' hy hy' k hagree
  calc |f x - f x'| = |f x - f (x' ∘ σ)| := by rw [hperm x' σ]
    _ ≤ L * ((Finset.univ.filter fun i : Fin n ↦ x i ≠ (x' ∘ σ) i).card : ℝ) := hlip x (x' ∘ σ)
    _ ≤ L * (max (y k).length (y' k).length : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hσ) hL

/-! ### 5. Nontrivial Sharpness and Non-Convexity Witnesses -/

/-- First-coordinate projection `y ↦ y 0` on the nontrivial product space `Fin 2 → ℝ`. -/
@[expose] def rademacherFinTwoFirst (y : Fin 2 → ℝ) : ℝ := y 0

/-- Definitional unfolding of `rademacherFinTwoFirst`. -/
theorem rademacherFinTwoFirst_def : rademacherFinTwoFirst = fun y : Fin 2 → ℝ ↦ y 0 := rfl

/-- Pointwise evaluation of `rademacherFinTwoFirst`. -/
@[simp, grind =]
theorem rademacherFinTwoFirst_apply (y : Fin 2 → ℝ) : rademacherFinTwoFirst y = y 0 := rfl

private lemma int_rad_eval0 (h : ℝ → ℝ) (hh : Measurable h) :
    ∫ y : Fin 2 → ℝ, h (y 0) ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) =
      ∫ x : ℝ, h x ∂rademacherMeasure := by
  have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0
  have hmap := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hh.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap; exact hmap.symm

private lemma int_rad_pair0 (h : ℝ × ℝ → ℝ) (hh : Measurable h) :
    ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ), h (p.1 0, p.2.1 0)
        ∂((Measure.pi fun _ : Fin 2 ↦ rademacherMeasure).prod
          ((Measure.pi fun _ : Fin 2 ↦ rademacherMeasure).prod
            (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure))) =
      (1 / 4 : ℝ) * (h (-1, -1) + h (-1, 1) + h (1, -1) + h (1, 1)) := by
  set ρ := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
  have hmp : MeasurePreserving (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0, p.2.1 0))
      (ρ.prod (ρ.prod ρ)) (rademacherMeasure.prod rademacherMeasure) :=
    (measurePreserving_eval _ 0).prod ((measurePreserving_eval _ 0).comp measurePreserving_fst)
  have hmap := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hh.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap; rw [← hmap]
  have h1 : ∀ᵐ x : ℝ ∂rademacherMeasure, x = -1 ∨ x = 1 :=
    (ae_rad_iff (P := fun x ↦ x = -1 ∨ x = 1)).mpr ⟨Or.inl rfl, Or.inr rfl⟩
  let M := |h (-1, -1)| + |h (-1, 1)| + |h (1, -1)| + |h (1, 1)|
  have hi : Integrable h (rademacherMeasure.prod rademacherMeasure) := by
    refine (integrable_const M).mono' hh.aestronglyMeasurable
      (((Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae h1)).mono fun ⟨x, y⟩ ⟨ha, hb⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      · dsimp only [M]
        linarith [abs_nonneg (h (-1, -1)), abs_nonneg (h (-1, 1)),
          abs_nonneg (h (1, -1)), abs_nonneg (h (1, 1))]
  rw [integral_prod _ hi]; simp_rw [integral_rademacherMeasure, smul_eq_mul]; ring

private lemma ae_rad_sign0 :
    let ρ := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
    ∀ᵐ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ∂(ρ.prod (ρ.prod ρ)),
      p.2.2 0 = -1 ∨ p.2.2 0 = 1 := by
  intro ρ
  have hmp : MeasurePreserving (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2 0)
      (ρ.prod (ρ.prod ρ)) rademacherMeasure :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0).comp measurePreserving_snd).comp
      measurePreserving_snd
  exact hmp.quasiMeasurePreserving.ae
    ((ae_rad_iff (P := fun x ↦ x = -1 ∨ x = 1)).mpr ⟨Or.inl rfl, Or.inr rfl⟩)

/-- **Non-vacuity and exact sharpness witness for coordinate-replacement convex symmetrization.**
On `Fin 2 → ℝ` with independent Rademacher coordinates, `rademacherFinTwoFirst` satisfies the
bound `F 0 a a' = |a - a'|`, `F 1 a a' = 0`, and for `φ(x) = |x|` both sides equal `1`. -/
theorem integral_abs_rademacherFinTwoFirst_eq_symmetrization :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
    let F : Fin 2 → ℝ → ℝ → ℝ := fun i a a' ↦ if i = 0 then |a - a'| else 0
    (∀ (i : Fin 2) (y : Fin 2 → ℝ) (y' : ℝ),
      |rademacherFinTwoFirst y - rademacherFinTwoFirst (Function.update y i y')| ≤ F i (y i) y') ∧
    (∫ y : Fin 2 → ℝ, |rademacherFinTwoFirst y - ∫ z, rademacherFinTwoFirst z ∂Measure.pi μ|
        ∂Measure.pi μ = 1) ∧
    (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
        |∑ i : Fin 2, p.2.2 i * F i (p.1 i) (p.2.1 i)|
        ∂((Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))) = 1) := by
  intro μ F
  have hm : ∫ z : Fin 2 → ℝ, rademacherFinTwoFirst z ∂Measure.pi μ = 0 := by
    simpa only [rademacherFinTwoFirst_apply, id_eq, integral_id_rademacherMeasure] using
      int_rad_eval0 id measurable_id
  refine ⟨fun i y y' ↦ by fin_cases i <;> simp [rademacherFinTwoFirst_apply, F], ?_, ?_⟩
  · simp_rw [hm, sub_zero, rademacherFinTwoFirst_apply]
    rw [int_rad_eval0 abs continuous_abs.measurable, integral_rademacherMeasure]; norm_num
  · have hae : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        |∑ i : Fin 2, p.2.2 i * F i (p.1 i) (p.2.1 i)|) =ᵐ[
          (Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))]
        fun p ↦ |p.1 0 - p.2.1 0| := ae_rad_sign0.mono fun p hp ↦ by
      dsimp only; rw [Fin.sum_univ_two]
      simp only [F, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero, add_zero,
        abs_mul, abs_abs]
      rcases hp with h | h <;> simp [h]
    rw [integral_congr_ae hae, int_rad_pair0 (fun q ↦ |q.1 - q.2|)
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))]
    norm_num

/-- **Non-convexity counterexample witness.** Convexity of `φ` is essential: for `φ(x) = -x ^ 2`
on `Fin 2 → ℝ` with `rademacherFinTwoFirst` and `F 0 a a' = |a - a'|`, `F 1 a a' = 0`, the RHS
equals `-2` while the LHS equals `-1`. -/
theorem exists_not_convexOn_symmetrization_fails :
    ∃ φ : ℝ → ℝ, ¬ ConvexOn ℝ Set.univ φ ∧
      let μ : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
      let F : Fin 2 → ℝ → ℝ → ℝ := fun i a a' ↦ if i = 0 then |a - a'| else 0
      ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
          φ (∑ i : Fin 2, p.2.2 i * F i (p.1 i) (p.2.1 i))
          ∂((Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))) <
        ∫ y : Fin 2 → ℝ,
          φ (rademacherFinTwoFirst y - ∫ z, rademacherFinTwoFirst z ∂Measure.pi μ)
          ∂Measure.pi μ := by
  refine ⟨fun x ↦ -(x ^ 2), fun hc ↦ ?_, ?_⟩
  · have h := hc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num at h
  · intro μ F
    have hm : ∫ z : Fin 2 → ℝ, rademacherFinTwoFirst z ∂Measure.pi μ = 0 := by
      simpa only [rademacherFinTwoFirst_apply, id_eq, integral_id_rademacherMeasure] using
        int_rad_eval0 id measurable_id
    have hL : ∫ y : Fin 2 → ℝ,
        -((rademacherFinTwoFirst y - ∫ z, rademacherFinTwoFirst z ∂Measure.pi μ) ^ 2)
        ∂Measure.pi μ = -1 := by
      simp_rw [hm, sub_zero, rademacherFinTwoFirst_apply]
      rw [int_rad_eval0 (fun x ↦ -(x ^ 2)) ((measurable_id.pow_const 2).neg),
        integral_rademacherMeasure]; norm_num
    have hae : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        -((∑ i : Fin 2, p.2.2 i * F i (p.1 i) (p.2.1 i)) ^ 2)) =ᵐ[
          (Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))]
        fun p ↦ -((p.1 0 - p.2.1 0) ^ 2) := ae_rad_sign0.mono fun p hp ↦ by
      dsimp only; rw [Fin.sum_univ_two]
      simp only [F, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero, add_zero]
      rcases hp with h | h <;> simp [h]
    have hR : ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
        -((∑ i : Fin 2, p.2.2 i * F i (p.1 i) (p.2.1 i)) ^ 2)
        ∂((Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))) = -2 := by
      rw [integral_congr_ae hae, int_rad_pair0 (fun q ↦ -((q.1 - q.2) ^ 2))
        (((measurable_fst.sub measurable_snd).pow_const 2).neg)]
      norm_num
    rw [hL, hR]; norm_num

end ProbabilityTheory
