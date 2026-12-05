module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Standard Simplex Volume, Projective Integrals, Divergence Theorems, and Edge Integrals

Pure analysis and calculus infrastructure for the double-Euler-divergence proof of the 3D
hyperbolic Schläfli formula: standard affine `n`-simplex (`stdSimplexSet`), barycentric
coordinates (`baryCoord`), quadratic form (`simplexQuadForm`), projective volume integral
(`projSimplexVolume`), exact Lebesgue volume `1 / n!` (`volume_stdSimplexSet`), Fubini iterated
integrals and coordinate permutations (`setIntegral_stdSimplexSet_two`,
`setIntegral_stdSimplexSet_three`), 2D/3D divergence theorems with Euler pullback boundary
formulas (`eulerPullback`, `integral_div_stdSimplexSet_two`,
`integral_eulerPullback_stdSimplexSet_two`, `integral_div_stdSimplexSet_three`,
`integral_eulerPullback_stdSimplexSet_three`), and the 1D hyperbolic edge integral
(`integral_inv_edgeQuad_cosh`, `integral_inv_edgeQuad`, `integral_inv_edgeQuad_one`).
-/

public section

open MeasureTheory Set
open scoped BigOperators Pointwise Topology

namespace TauCeti.Hyperboloid

/-! ### Standard affine `n`-simplex and barycentric coordinates -/

/-- The standard affine `n`-simplex `{u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}`. -/
def stdSimplexSet (n : ℕ) : Set (Fin n → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

theorem stdSimplexSet_def (n : ℕ) :
    stdSimplexSet n = {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} := by rfl

@[simp, grind =]
theorem mem_stdSimplexSet {n : ℕ} {u : Fin n → ℝ} :
    u ∈ stdSimplexSet n ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 := by rfl

theorem zero_mem_stdSimplexSet (n : ℕ) : (0 : Fin n → ℝ) ∈ stdSimplexSet n := by simp

theorem nonempty_stdSimplexSet (n : ℕ) : (stdSimplexSet n).Nonempty :=
  ⟨0, zero_mem_stdSimplexSet n⟩

theorem coord_le_one_of_mem_stdSimplexSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ stdSimplexSet n) (i : Fin n) : u i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)).trans hu.2

private lemma isClosed_scaledSimplex (n : ℕ) (r : ℝ) :
    IsClosed {u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r} := by
  rw [show {u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r} =
      (⋂ i : Fin n, {u : Fin n → ℝ | 0 ≤ u i}) ∩ {u : Fin n → ℝ | ∑ i, u i ≤ r} by ext u; simp]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The standard affine `n`-simplex is closed in `Fin n → ℝ`. -/
theorem isClosed_stdSimplexSet (n : ℕ) : IsClosed (stdSimplexSet n) := by
  simpa [stdSimplexSet_def] using isClosed_scaledSimplex n 1

/-- The standard affine `n`-simplex is Borel measurable. -/
theorem measurableSet_stdSimplexSet (n : ℕ) : MeasurableSet (stdSimplexSet n) :=
  (isClosed_stdSimplexSet n).measurableSet

/-- The standard affine `n`-simplex is compact in `Fin n → ℝ`. -/
theorem isCompact_stdSimplexSet (n : ℕ) : IsCompact (stdSimplexSet n) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_stdSimplexSet n)
    fun _ hu i _ ↦ ⟨hu.1 i, coord_le_one_of_mem_stdSimplexSet hu i⟩

/-- The standard affine `n`-simplex is bounded in `Fin n → ℝ`. -/
theorem isBounded_stdSimplexSet (n : ℕ) : Bornology.IsBounded (stdSimplexSet n) :=
  (isCompact_stdSimplexSet n).isBounded

/-- Barycentric coordinate map `u ↦ (1 - ∑ i, u i, u 0, ..., u (n - 1))`. -/
def baryCoord {n : ℕ} (u : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, u i) u

theorem baryCoord_def {n : ℕ} (u : Fin n → ℝ) :
    baryCoord u = Fin.cons (1 - ∑ i, u i) u := by rfl

@[simp, grind =]
theorem baryCoord_zero {n : ℕ} (u : Fin n → ℝ) : baryCoord u 0 = 1 - ∑ i, u i := by
  simp [baryCoord_def]

@[simp, grind =]
theorem baryCoord_succ {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : baryCoord u i.succ = u i := by
  simp [baryCoord_def]

@[simp]
theorem sum_baryCoord {n : ℕ} (u : Fin n → ℝ) : ∑ i, baryCoord u i = 1 := by
  rw [Fin.sum_univ_succ]; simp

theorem baryCoord_nonneg_of_mem {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ stdSimplexSet n) (i : Fin (n + 1)) : 0 ≤ baryCoord u i :=
  Fin.cases (by rw [baryCoord_zero]; exact sub_nonneg.mpr hu.2)
    (fun j ↦ by rw [baryCoord_succ]; exact hu.1 j) i

theorem baryCoord_le_one_of_mem {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ stdSimplexSet n) (i : Fin (n + 1)) : baryCoord u i ≤ 1 :=
  Fin.cases (by
      rw [baryCoord_zero]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hu.1 j])
    (fun j ↦ by rw [baryCoord_succ]; exact coord_le_one_of_mem_stdSimplexSet hu j) i

/-- `baryCoord` is continuous on `Fin n → ℝ`. -/
theorem continuous_baryCoord (n : ℕ) : Continuous (baryCoord (n := n)) :=
  continuous_pi fun i ↦ Fin.cases (by simp only [baryCoord_zero]; fun_prop)
    (fun j ↦ by simp only [baryCoord_succ]; fun_prop) i

/-! ### Private coordinate and integrability helpers -/

private lemma intOn_simplex {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (stdSimplexSet n)) : IntegrableOn f (stdSimplexSet n) volume :=
  hf.integrableOn_compact (isCompact_stdSimplexSet n)

private lemma intOn_const_simplex (n : ℕ) (c : ℝ) :
    IntegrableOn (fun _ : Fin n → ℝ ↦ c) (stdSimplexSet n) volume :=
  integrableOn_const (hs := (isCompact_stdSimplexSet n).measure_lt_top.ne)

private lemma eta_fin2 (u : Fin 2 → ℝ) : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl

private lemma eta_fin3 (u : Fin 3 → ℝ) : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl

private lemma mem_stdSimplexSet_two_iff (x y : ℝ) :
    ![x, y] ∈ stdSimplexSet 2 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := by
  simp only [mem_stdSimplexSet, Fin.forall_fin_two, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; tauto

private lemma mem_stdSimplexSet_three_iff (x y z : ℝ) :
    ![x, y, z] ∈ stdSimplexSet 3 ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z ≤ 1 := by
  simp [mem_stdSimplexSet, Fin.forall_fin_succ, Fin.sum_univ_three, and_assoc]

private lemma mem_stdSimplexSet_two_coords {u : Fin 2 → ℝ} :
    u ∈ stdSimplexSet 2 ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 := by
  simpa [eta_fin2 u] using mem_stdSimplexSet_two_iff (u 0) (u 1)

private lemma mem_stdSimplexSet_three_coords {u : Fin 3 → ℝ} :
    u ∈ stdSimplexSet 3 ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 ≤ 1 := by
  simpa [eta_fin3 u] using mem_stdSimplexSet_three_iff (u 0) (u 1) (u 2)

private lemma baryCoord_fin2 (x y : ℝ) : baryCoord ![x, y] = ![1 - x - y, x, y] := by
  ext i; fin_cases i <;> simp [baryCoord_def, Fin.sum_univ_two]; ring

private lemma baryCoord_fin3 (x y z : ℝ) : baryCoord ![x, y, z] = ![1 - x - y - z, x, y, z] := by
  ext i; fin_cases i <;> simp [baryCoord_def, Fin.sum_univ_three]; ring

private lemma continuousOn_comp_vec2 {α : Type*} [TopologicalSpace α] (s : Set α)
    {f : ℝ → ℝ → ℝ} (a b : α → ℝ)
    (hf : ContinuousOn (fun u : Fin 2 → ℝ ↦ f (u 0) (u 1)) (stdSimplexSet 2))
    (ha : Continuous a) (hb : Continuous b)
    (hm : ∀ x ∈ s, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) :
    ContinuousOn (fun x ↦ f (a x) (b x)) s :=
  hf.comp (continuous_pi fun i ↦ by fin_cases i <;> simpa).continuousOn
    fun x hx ↦ (mem_stdSimplexSet_two_iff _ _).mpr (hm x hx)

private lemma continuousOn_comp_vec3 {α : Type*} [TopologicalSpace α] (s : Set α)
    {f : ℝ → ℝ → ℝ → ℝ} (a b c : α → ℝ)
    (hf : ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hm : ∀ x ∈ s, 0 ≤ a x ∧ 0 ≤ b x ∧ 0 ≤ c x ∧ a x + b x + c x ≤ 1) :
    ContinuousOn (fun x ↦ f (a x) (b x) (c x)) s :=
  hf.comp (continuous_pi fun i ↦ by fin_cases i <;> simpa).continuousOn
    fun x hx ↦ (mem_stdSimplexSet_three_iff _ _ _).mpr (hm x hx)

private lemma continuousOn_swap_two {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun u : Fin 2 → ℝ ↦ f (u 0) (u 1)) (stdSimplexSet 2)) :
    ContinuousOn (fun u : Fin 2 → ℝ ↦ f (u 1) (u 0)) (stdSimplexSet 2) :=
  continuousOn_comp_vec2 (stdSimplexSet 2) (fun u : Fin 2 → ℝ ↦ u 1) (fun u : Fin 2 → ℝ ↦ u 0)
    hf (by fun_prop) (by fun_prop) fun _ hu ↦ by
      rw [mem_stdSimplexSet_two_coords] at hu; exact ⟨hu.2.1, hu.1, by linarith⟩

private lemma continuousOn_slanted_three {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 0) (u 1) (u 2)) (stdSimplexSet 3)) :
    ContinuousOn (fun u : Fin 2 → ℝ ↦ f (u 0) (u 1) (1 - u 0 - u 1)) (stdSimplexSet 2) :=
  continuousOn_comp_vec3 (stdSimplexSet 2) (fun u : Fin 2 → ℝ ↦ u 0) (fun u : Fin 2 → ℝ ↦ u 1)
    (fun u : Fin 2 → ℝ ↦ 1 - u 0 - u 1) hf (by fun_prop) (by fun_prop) (by fun_prop) fun _ hu ↦ by
      rw [mem_stdSimplexSet_two_coords] at hu; exact ⟨hu.1, hu.2.1, by linarith, by linarith⟩

private lemma setIntegral_add_add {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) :
    (∫ x in s, (f₁ x + f₂ x + f₃ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) s μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

/-! ### Exact Lebesgue volume of `stdSimplexSet n` -/

private lemma preimage_cons_stdSimplexSet_slice {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    {v : Fin n → ℝ | Fin.cons t v ∈ stdSimplexSet (n + 1)} = (1 - t) • stdSimplexSet n := by
  have hr : 0 < 1 - t := sub_pos.mpr ht1
  have hsmul : ∀ (c : ℝ) (w : Fin n → ℝ), ∑ i, (c • w) i = c * ∑ i, w i := fun c w ↦ by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  ext v; simp only [Set.mem_ofPred_eq, mem_stdSimplexSet, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.sum_univ_succ, mem_smul_set]
  refine ⟨fun ⟨⟨_, hv0⟩, hvsum⟩ ↦ ⟨(1 - t)⁻¹ • v,
      ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hv0 i), by
        rw [hsmul]; exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)).trans
          (inv_mul_cancel₀ hr.ne').le⟩,
      by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩,
    fun ⟨w, ⟨hw0, hwsum⟩, h⟩ ↦ by
      subst h; exact ⟨⟨ht0.le, fun i ↦ mul_nonneg hr.le (hw0 i)⟩, by rw [hsmul]; nlinarith⟩⟩

/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `stdSimplexSet n`. -/
theorem volume_stdSimplexSet_eq (n : ℕ) :
    volume (stdSimplexSet n) = ENNReal.ofReal ((n.factorial : ℝ)⁻¹) := by
  induction n with
  | zero => rw [show stdSimplexSet 0 = Set.univ by ext u; simp]; simp [volume]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
      ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [← hmp.measure_preimage (measurableSet_stdSimplexSet (n + 1)).nullMeasurableSet,
      Measure.prod_apply ((measurableSet_stdSimplexSet (n + 1)).preimage e.measurable)]
    have hslice : ∀ᵐ t : ℝ, volume (Prod.mk t ⁻¹' (e ⁻¹' stdSimplexSet (n + 1))) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal ((1 - t) ^ n) * volume (stdSimplexSet n)) t := by
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ 0} = 0),
        ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ 1} = 0)] with t ht0 ht1
      by_cases hmem : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem,
          show Prod.mk t ⁻¹' (e ⁻¹' stdSimplexSet (n + 1)) = (1 - t) • stdSimplexSet n by
            simpa [Set.preimage, he] using preimage_cons_stdSimplexSet_slice hmem.1 hmem.2,
          Measure.addHaar_smul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hmem.2).le _)]
        simp [Module.finrank_fintype_fun_eq_card]
      · rw [Set.indicator_of_notMem hmem, show Prod.mk t ⁻¹' (e ⁻¹' stdSimplexSet (n + 1)) = ∅ by
          ext v; simp only [Set.mem_preimage, mem_empty_iff_false, iff_false, he, mem_stdSimplexSet,
            Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, not_and]
          rintro ⟨ht_ge, hv_ge⟩ hsum
          exact hmem ⟨lt_of_le_of_ne ht_ge ht0.symm, lt_of_le_of_ne
            (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hv_ge i]) ht1⟩,
          measure_empty]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n) (Set.Icc 0 1) := by fun_prop
    rw [lintegral_congr_ae hslice, lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (by fun_prop), ih, setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
          pow_nonneg (sub_nonneg.mpr ht.2) n),
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      show ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ∫ t in (0 : ℝ)..1, t ^ n by
        simpa using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) 1
          (a := (0 : ℝ)) (b := 1), integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; push_cast; rfl

/-- The real-valued Lebesgue volume of `stdSimplexSet n` is `(n.factorial : ℝ)⁻¹`. -/
theorem volume_stdSimplexSet (n : ℕ) :
    (volume (stdSimplexSet n)).toReal = (n.factorial : ℝ)⁻¹ := by
  rw [volume_stdSimplexSet_eq, ENNReal.toReal_ofReal (by positivity)]

/-- The standard affine `n`-simplex has strictly positive Lebesgue measure. -/
theorem volume_stdSimplexSet_pos (n : ℕ) : 0 < volume (stdSimplexSet n) := by
  rw [volume_stdSimplexSet_eq]; exact ENNReal.ofReal_pos.mpr (by positivity)

/-- The standard affine `2`-simplex has area `1 / 2`. -/
theorem volume_stdSimplexSet_two : (volume (stdSimplexSet 2)).toReal = 1 / 2 := by
  rw [volume_stdSimplexSet]; norm_num [Nat.factorial]

/-- The standard affine `3`-simplex has volume `1 / 6`. -/
theorem volume_stdSimplexSet_three : (volume (stdSimplexSet 3)).toReal = 1 / 6 := by
  rw [volume_stdSimplexSet]; norm_num [Nat.factorial]

/-! ### Simplex quadratic form and projective simplex volume -/

/-- The quadratic form `u ↦ ∑ i, ∑ j, baryCoord u i * E i j * baryCoord u j`. -/
def simplexQuadForm {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, baryCoord u i * E i j * baryCoord u j

theorem simplexQuadForm_def {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u : Fin n → ℝ) :
    simplexQuadForm E u = ∑ i, ∑ j, baryCoord u i * E i j * baryCoord u j := by rfl

/-- `simplexQuadForm E` is continuous on `Fin n → ℝ`. -/
theorem continuous_simplexQuadForm {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Continuous (simplexQuadForm E) := by
  have hb := continuous_baryCoord n
  rw [show simplexQuadForm E = fun u ↦ ∑ i, ∑ j, baryCoord u i * E i j * baryCoord u j from
    funext (simplexQuadForm_def E)]; fun_prop

/-- If every entry of `E` is at least `1`, then `1 ≤ simplexQuadForm E u` on `stdSimplexSet n`. -/
theorem one_le_simplexQuadForm {n : ℕ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hE : ∀ i j, 1 ≤ E i j) {u : Fin n → ℝ} (hu : u ∈ stdSimplexSet n) :
    1 ≤ simplexQuadForm E u := by
  rw [simplexQuadForm_def]
  calc (1 : ℝ) = (∑ i, baryCoord u i) * (∑ j, baryCoord u j) := by simp
    _ = ∑ i, ∑ j, baryCoord u i * 1 * baryCoord u j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, baryCoord u i * E i j * baryCoord u j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have := baryCoord_nonneg_of_mem hu i; have := baryCoord_nonneg_of_mem hu j
            gcongr; exact hE i j

/-- Bridge identifying the 1-simplex quadratic form of a symmetric unit-diagonal `2 × 2` matrix
with `t ^ 2 + 2 * t * (1 - t) * c + (1 - t) ^ 2`. -/
theorem simplexQuadForm_edge {E : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h00 : E 0 0 = 1) (h11 : E 1 1 = 1) (h01 : E 0 1 = c) (h10 : E 1 0 = c) (t : ℝ) :
    simplexQuadForm E ![t] = t ^ 2 + 2 * t * (1 - t) * c + (1 - t) ^ 2 := by
  rw [simplexQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hb0 : baryCoord ![t] 0 = 1 - t := by simp [baryCoord_zero]
  have hb1 : baryCoord ![t] 1 = t := by simpa using baryCoord_succ ![t] 0
  rw [hb0, hb1, h00, h01, h10, h11]; ring

/-- Projective simplex volume integral
`√|det E| * ∫ u in stdSimplexSet n, (simplexQuadForm E u) ^ (-(n + 1 : ℝ) / 2)`. -/
noncomputable def projSimplexVolume {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  Real.sqrt |E.det| * ∫ u in stdSimplexSet n, (simplexQuadForm E u) ^ (-(n + 1 : ℝ) / 2)

theorem projSimplexVolume_def {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    projSimplexVolume E = Real.sqrt |E.det| *
      ∫ u in stdSimplexSet n, (simplexQuadForm E u) ^ (-(n + 1 : ℝ) / 2) := by rfl

/-- `projSimplexVolume E` is nonnegative whenever `simplexQuadForm E ≥ 0` on `stdSimplexSet n`. -/
theorem projSimplexVolume_nonneg {n : ℕ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : ∀ u ∈ stdSimplexSet n, 0 ≤ simplexQuadForm E u) : 0 ≤ projSimplexVolume E :=
  mul_nonneg (Real.sqrt_nonneg _) <|
    setIntegral_nonneg (measurableSet_stdSimplexSet n) fun u hu ↦ Real.rpow_nonneg (hQ u hu) _

/-- `projSimplexVolume E` vanishes when `E` is singular (`E.det = 0`). -/
theorem projSimplexVolume_eq_zero_of_det_eq_zero {n : ℕ}
    {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hdet : E.det = 0) : projSimplexVolume E = 0 := by
  rw [projSimplexVolume_def, hdet, abs_zero, Real.sqrt_zero, zero_mul]

/-- In dimension `3`, the exponent `-(3 + 1 : ℝ) / 2` simplifies to
`((simplexQuadForm E u) ^ 2)⁻¹`. -/
theorem projSimplexVolume_three_eq (E : Matrix (Fin 4) (Fin 4) ℝ) :
    projSimplexVolume E =
      Real.sqrt |E.det| * ∫ u in stdSimplexSet 3, ((simplexQuadForm E u) ^ 2)⁻¹ := by
  rw [projSimplexVolume_def]; congr 1
  refine setIntegral_congr_fun (measurableSet_stdSimplexSet 3) fun _ _ ↦ ?_
  rw [show -((3 : ℕ) + 1 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; simp [zpow_neg]

private lemma continuousOn_quadForm_rpow {n : ℕ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : ∀ u ∈ stdSimplexSet n, simplexQuadForm E u ≠ 0) :
    ContinuousOn (fun u ↦ (simplexQuadForm E u) ^ (-(n + 1 : ℝ) / 2)) (stdSimplexSet n) :=
  ContinuousOn.rpow_const (continuous_simplexQuadForm E).continuousOn fun u hu ↦ Or.inl (hQ u hu)

/-- Upper bound `projSimplexVolume E ≤ √|det E| / n!` when every entry of `E` is at least `1`. -/
theorem projSimplexVolume_le_sqrt_abs_det_div_factorial {n : ℕ}
    {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hE : ∀ i j, 1 ≤ E i j) :
    projSimplexVolume E ≤ Real.sqrt |E.det| / (n.factorial : ℝ) := by
  rw [projSimplexVolume_def, div_eq_mul_inv (Real.sqrt |E.det|), ← volume_stdSimplexSet n]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hcont := continuousOn_quadForm_rpow (E := E) fun _ hu ↦
    (lt_of_lt_of_le zero_lt_one (one_le_simplexQuadForm hE hu)).ne'
  have hexp : -(n + 1 : ℝ) / 2 ≤ 0 := by linarith [show (0 : ℝ) ≤ (n + 1 : ℝ) / 2 by positivity]
  rw [show (volume (stdSimplexSet n)).toReal = ∫ _u in stdSimplexSet n, (1 : ℝ) by
    simp [Measure.real]]
  exact setIntegral_mono_on (intOn_simplex hcont) (intOn_const_simplex n 1)
    (measurableSet_stdSimplexSet n) fun _ hu ↦
      (Real.rpow_le_rpow_of_exponent_le (one_le_simplexQuadForm hE hu) hexp).trans
        (Real.rpow_zero _).le

/-- Strict positivity of `projSimplexVolume E` when `E.det ≠ 0` and `0 < simplexQuadForm E` on
`stdSimplexSet n`. -/
theorem projSimplexVolume_pos_of_pos {n : ℕ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdet : E.det ≠ 0) (hQ : ∀ u ∈ stdSimplexSet n, 0 < simplexQuadForm E u) :
    0 < projSimplexVolume E := by
  rw [projSimplexVolume_def]; refine mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hdet)) ?_
  have hcont := continuousOn_quadForm_rpow (E := E) fun u hu ↦ (hQ u hu).ne'
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_stdSimplexSet n).exists_isMinOn
    (nonempty_stdSimplexSet n) hcont
  refine lt_of_lt_of_le ?_ (setIntegral_mono_on (intOn_const_simplex n _) (intOn_simplex hcont)
    (measurableSet_stdSimplexSet n) fun _ hu ↦ hmin hu)
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_stdSimplexSet]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hQ u₀ hu₀) _)

/-- Strict positivity of `projSimplexVolume E` when `E.det ≠ 0` and every entry of `E` is `≥ 1`. -/
theorem projSimplexVolume_pos {n : ℕ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdet : E.det ≠ 0) (hE : ∀ i j, 1 ≤ E i j) : 0 < projSimplexVolume E :=
  projSimplexVolume_pos_of_pos hdet fun _ hu ↦
    lt_of_lt_of_le zero_lt_one (one_le_simplexQuadForm hE hu)

/-! ### Non-vacuity witnesses for `projSimplexVolume` -/

/-- For the identity matrix `1`, `projSimplexVolume 1 ≥ (n.factorial : ℝ)⁻¹`. -/
theorem projSimplexVolume_one_ge_inv_factorial (n : ℕ) :
    (n.factorial : ℝ)⁻¹ ≤ projSimplexVolume (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  let I : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1
  have hQ_eq : ∀ u : Fin n → ℝ, simplexQuadForm I u = ∑ i, (baryCoord u i) ^ 2 := fun u ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [I, Matrix.one_apply, sq]
  have hQ_pos : ∀ u ∈ stdSimplexSet n, 0 < simplexQuadForm I u := fun u _ ↦ by
    rw [hQ_eq]; by_contra hle; push Not at hle
    have h0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg (baryCoord u i))
    have : ∑ i : Fin (n + 1), baryCoord u i = 0 := Finset.sum_eq_zero fun i _ ↦
      sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i
        (Finset.mem_univ i)
    linarith [sum_baryCoord u]
  have hQ_le : ∀ u ∈ stdSimplexSet n, simplexQuadForm I u ≤ 1 := fun u hu ↦ by
    rw [hQ_eq, ← sum_baryCoord u]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [baryCoord_nonneg_of_mem hu i, baryCoord_le_one_of_mem hu i]
  rw [projSimplexVolume_def, Matrix.det_one, abs_one, Real.sqrt_one, one_mul,
    ← volume_stdSimplexSet n, show (volume (stdSimplexSet n)).toReal =
      ∫ _u in stdSimplexSet n, (1 : ℝ) by simp [Measure.real]]
  have hcont := continuousOn_quadForm_rpow (E := I) fun u hu ↦ (hQ_pos u hu).ne'
  refine setIntegral_mono_on (intOn_const_simplex n 1) (intOn_simplex hcont)
    (measurableSet_stdSimplexSet n) fun u hu ↦ ?_
  have hpos := hQ_pos u hu
  rw [show -(n + 1 : ℝ) / 2 = -((n + 1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le]
  exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hpos _,
    Real.rpow_le_one hpos.le (hQ_le u hu) (by positivity)⟩

/-- Non-vacuity witness: `projSimplexVolume (1 : Matrix (Fin 3) (Fin 3) ℝ)` is positive. -/
theorem projSimplexVolume_one_two_pos : 0 < projSimplexVolume (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  lt_of_lt_of_le (by norm_num [Nat.factorial]) (projSimplexVolume_one_ge_inv_factorial 2)

/-- Non-vacuity witness: `projSimplexVolume (1 : Matrix (Fin 4) (Fin 4) ℝ)` is positive. -/
theorem projSimplexVolume_one_three_pos : 0 < projSimplexVolume (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
  lt_of_lt_of_le (by norm_num [Nat.factorial]) (projSimplexVolume_one_ge_inv_factorial 3)

/-- Singular witness: the zero matrix has `projSimplexVolume 0 = 0`. -/
theorem projSimplexVolume_zero (n : ℕ) :
    projSimplexVolume (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 :=
  projSimplexVolume_eq_zero_of_det_eq_zero Matrix.det_zero

/-- Non-vacuity witness in dimension `2` with all entries `≥ 1` and nonzero determinant. -/
theorem exists_pos_projSimplexVolume_two :
    ∃ E : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, 1 ≤ E i j) ∧ E.det ≠ 0 ∧ 0 < projSimplexVolume E := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hE : ∀ i j, 1 ≤ E i j := fun i j ↦ by dsimp [E]; split_ifs <;> norm_num
  have hdet : E.det ≠ 0 := by rw [Matrix.det_fin_three]; dsimp [E]; norm_num
  exact ⟨E, hE, hdet, projSimplexVolume_pos hdet hE⟩

/-- Non-vacuity witness in dimension `3` with all entries `≥ 1` and nonzero determinant. -/
theorem exists_pos_projSimplexVolume_three :
    ∃ E : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 1 ≤ E i j) ∧ E.det ≠ 0 ∧ 0 < projSimplexVolume E := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hE : ∀ i j, 1 ≤ E i j := fun i j ↦ by dsimp [E]; split_ifs <;> norm_num
  have hdet : E.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    dsimp [E]; norm_num
  exact ⟨E, hE, hdet, projSimplexVolume_pos hdet hE⟩

/-! ### Coordinate permutations and Fubini iterated integrals on `stdSimplexSet` -/

/-- Set integrals over `stdSimplexSet n` are invariant under any coordinate permutation. -/
theorem setIntegral_stdSimplexSet_comp_equiv {n : ℕ} (e : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    (∫ u in stdSimplexSet n, f (u ∘ e)) = ∫ u in stdSimplexSet n, f u := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
  have hφ : ∀ u : Fin n → ℝ, φ u = u ∘ e := fun u ↦ by
    ext i; simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : φ ⁻¹' stdSimplexSet n = stdSimplexSet n := by
    ext u; simp only [Set.mem_preimage, mem_stdSimplexSet, hφ, Function.comp_apply]
    exact ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ by simpa using hnn (e.symm i),
      by rwa [Equiv.sum_comp e u] at hsum⟩,
      fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ hnn (e i), by rwa [Equiv.sum_comp e u]⟩⟩
  rw [show (∫ u in stdSimplexSet n, f (u ∘ e)) = ∫ u in φ ⁻¹' stdSimplexSet n, f (φ u) by
    simp_rw [hφ, hpre]]
  exact hmp.setIntegral_preimage_emb φ.measurableEmbedding f (stdSimplexSet n)

private abbrev scaledSimplex (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r}

private lemma setIntegral_scaledSimplex_one {r : ℝ} (hr : 0 ≤ r) (f : (Fin 1 → ℝ) → ℝ) :
    (∫ u in scaledSimplex 1 r, f u) = ∫ x in (0 : ℝ)..r, f ![x] := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he : ∀ x : ℝ, e.symm x = ![x] := fun x ↦ by ext i; fin_cases i; rfl
  have hpre : e.symm ⁻¹' scaledSimplex 1 r = Set.Icc (0 : ℝ) r := by
    ext x; simp [scaledSimplex, he, Set.mem_Icc]
  rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
    ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f (scaledSimplex 1 r), hpre]
  simp_rw [he]

/-- Iterated integral formula on `stdSimplexSet 1`. -/
theorem setIntegral_stdSimplexSet_one (f : (Fin 1 → ℝ) → ℝ) :
    (∫ u in stdSimplexSet 1, f u) = ∫ x in (0 : ℝ)..1, f ![x] :=
  setIntegral_scaledSimplex_one zero_le_one f

private lemma setIntegral_scaledSimplex_succ_of_ae {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f : (Fin (n + 1) → ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : IntegrableOn f (scaledSimplex (n + 1) r) volume)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) r,
      IntegrableOn (fun v ↦ f (Fin.cons x v)) (scaledSimplex n (r - x)) volume →
      (∫ v in scaledSimplex n (r - x), f (Fin.cons x v)) = g x) :
    (∫ u in scaledSimplex (n + 1) r, f u) = ∫ x in (0 : ℝ)..r, g x := by
  let S := scaledSimplex (n + 1) r
  have hS : MeasurableSet S := (isClosed_scaledSimplex (n + 1) r).measurableSet
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ S.indicator f (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr ((integrable_indicator_iff hS).mpr hf)
  have hmem : ∀ (x : ℝ) (v : Fin n → ℝ), e (x, v) ∈ S ↔
      0 ≤ x ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ r - x := fun x v ↦ by
    rw [he]; simp only [S, scaledSimplex, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by linarith⟩⟩
  rw [← integral_indicator hS, ← hmp.integral_comp e.measurableEmbedding (S.indicator f),
    integral_prod _ hint, intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with x hx_int
  by_cases hx : x ∈ Set.Icc (0 : ℝ) r
  · rw [Set.indicator_of_mem hx]
    have hmeas : MeasurableSet (scaledSimplex n (r - x)) :=
      (isClosed_scaledSimplex n (r - x)).measurableSet
    have hfun : (fun v ↦ (scaledSimplex (n + 1) r).indicator f (e (x, v))) =
        (scaledSimplex n (r - x)).indicator (fun w ↦ f (Fin.cons x w)) := by
      ext v; by_cases hv : v ∈ scaledSimplex n (r - x)
      · rw [Set.indicator_of_mem ((hmem x v).mpr ⟨hx.1, hv.1, hv.2⟩), Set.indicator_of_mem hv, he]
      · rw [Set.indicator_of_notMem (fun h ↦ hv ((hmem x v).mp h).2), Set.indicator_of_notMem hv]
    rw [hfun, integral_indicator hmeas]
    exact hg x hx ((integrable_indicator_iff hmeas).mp (hfun ▸ hx_int))
  · rw [Set.indicator_of_notMem hx]
    simp [fun v ↦ Set.indicator_of_notMem (f := f) (fun h ↦ by
      obtain ⟨hx0, hv0, _⟩ := (hmem x v).mp h
      exact hx ⟨hx0, by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hv0 i]⟩)]

private lemma setIntegral_scaledSimplex_two {r : ℝ} (hr : 0 ≤ r) {f : (Fin 2 → ℝ) → ℝ}
    (hf : IntegrableOn f (scaledSimplex 2 r) volume) :
    (∫ u in scaledSimplex 2 r, f u) = ∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x), f ![x, y] :=
  setIntegral_scaledSimplex_succ_of_ae hr hf fun x hx _ ↦ by
    simpa using setIntegral_scaledSimplex_one (sub_nonneg.mpr hx.2) (fun v ↦ f (Fin.cons x v))

/-- Iterated integral formula on `stdSimplexSet 2`. -/
theorem setIntegral_stdSimplexSet_two {f : (Fin 2 → ℝ) → ℝ}
    (hf : IntegrableOn f (stdSimplexSet 2) volume) :
    (∫ u in stdSimplexSet 2, f u) = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f ![x, y] :=
  setIntegral_scaledSimplex_two zero_le_one hf

/-- Coordinate swap invariance on `stdSimplexSet 2`. -/
theorem setIntegral_stdSimplexSet_two_swap (f : (Fin 2 → ℝ) → ℝ) :
    (∫ u in stdSimplexSet 2, f ![u 1, u 0]) = ∫ u in stdSimplexSet 2, f u := by
  refine Eq.trans ?_ (setIntegral_stdSimplexSet_comp_equiv (Equiv.swap (0 : Fin 2) 1) f)
  congr 1; ext u; congr 1; ext i; fin_cases i <;> simp

/-- Iterated integral formula on `stdSimplexSet 3`. -/
theorem setIntegral_stdSimplexSet_three {f : (Fin 3 → ℝ) → ℝ}
    (hf : IntegrableOn f (stdSimplexSet 3) volume) :
    (∫ u in stdSimplexSet 3, f u) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
        ∫ z in (0 : ℝ)..(1 - x - y), f ![x, y, z] :=
  setIntegral_scaledSimplex_succ_of_ae zero_le_one hf fun x hx hfx ↦ by
    rw [setIntegral_scaledSimplex_two (sub_nonneg.mpr hx.2) hfx]
    exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ rfl

/-- Swapping the last two coordinates preserves set integrals over `stdSimplexSet 3`. -/
theorem setIntegral_stdSimplexSet_three_swap_yz (f : (Fin 3 → ℝ) → ℝ) :
    (∫ u in stdSimplexSet 3, f ![u 0, u 2, u 1]) = ∫ u in stdSimplexSet 3, f u := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have he : e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 1 := by decide
  refine Eq.trans ?_ (setIntegral_stdSimplexSet_comp_equiv e f)
  congr 1; ext u; congr 1; ext i; fin_cases i <;> simp [he]

/-- Cyclic coordinate permutation `(u 0, u 1, u 2) ↦ (u 2, u 0, u 1)` preserves set integrals over
`stdSimplexSet 3`. -/
theorem setIntegral_stdSimplexSet_three_cycle (f : (Fin 3 → ℝ) → ℝ) :
    (∫ u in stdSimplexSet 3, f ![u 2, u 0, u 1]) = ∫ u in stdSimplexSet 3, f u := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1
  have he : e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1 := by decide
  refine Eq.trans ?_ (setIntegral_stdSimplexSet_comp_equiv e f)
  congr 1; ext u; congr 1; ext i; fin_cases i <;> simp [he]

/-- Slanted-face reparametrization on `stdSimplexSet 2`: reflecting `y ↦ 1 - x - y`. -/
theorem setIntegral_stdSimplexSet_two_reparam_snd {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 0) (u 1) (1 - u 0 - u 1)) (stdSimplexSet 2)) :
    (∫ u in stdSimplexSet 2, g (u 0) (1 - u 0 - u 1) (u 1)) =
      ∫ u in stdSimplexSet 2, g (u 0) (u 1) (1 - u 0 - u 1) := by
  have hg1 : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 0) (1 - u 0 - u 1) (u 1))
      (stdSimplexSet 2) := by
    simpa [sub_sub_cancel] using continuousOn_comp_vec2 (stdSimplexSet 2)
      (fun u : Fin 2 → ℝ ↦ u 0) (fun u : Fin 2 → ℝ ↦ 1 - u 0 - u 1)
      (f := fun a b ↦ g a b (1 - a - b)) hg (by fun_prop) (by fun_prop) fun _ hu ↦ by
        rw [mem_stdSimplexSet_two_coords] at hu; exact ⟨hu.1, by linarith, by linarith⟩
  rw [setIntegral_stdSimplexSet_two (intOn_simplex hg1),
    setIntegral_stdSimplexSet_two (intOn_simplex hg)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simpa [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ g x y (1 - x - y)) (1 - x) (a := (0 : ℝ)) (b := 1 - x)

/-- Cyclic barycentric reparametrization on `stdSimplexSet 2`:
`∫_{S₂} g (1 - x - y) x y = ∫_{S₂} g x y (1 - x - y)`. -/
theorem setIntegral_stdSimplexSet_two_reparam_cycle {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 0) (u 1) (1 - u 0 - u 1)) (stdSimplexSet 2)) :
    (∫ u in stdSimplexSet 2, g (1 - u 0 - u 1) (u 0) (u 1)) =
      ∫ u in stdSimplexSet 2, g (u 0) (u 1) (1 - u 0 - u 1) := by
  have hg' : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 1) (u 0) (1 - u 0 - u 1))
      (stdSimplexSet 2) := by
    simpa only [sub_right_comm] using continuousOn_swap_two (f := fun a b ↦ g a b (1 - a - b)) hg
  rw [setIntegral_stdSimplexSet_two_reparam_snd (g := fun a b c ↦ g b a c) hg',
    show (∫ u in stdSimplexSet 2, g (u 1) (u 0) (1 - u 0 - u 1)) =
        ∫ u in stdSimplexSet 2, g (u 1) (u 0) (1 - u 1 - u 0) from
      setIntegral_congr_fun (measurableSet_stdSimplexSet 2) fun _ _ ↦ by ring_nf]
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
    setIntegral_stdSimplexSet_two_swap (fun u : Fin 2 → ℝ ↦ g (u 0) (u 1) (1 - u 0 - u 1))

/-! ### Euler pullback and divergence theorems on `stdSimplexSet 2` and `stdSimplexSet 3` -/

/-- The Euler pullback vector field on `Fin n → ℝ` associated with a vector field `F` in
barycentric coordinates:
`eulerPullback F u i = F (baryCoord u) i.succ - u i * ∑ j, F (baryCoord u) j`. -/
def eulerPullback {n : ℕ} (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  F (baryCoord u) i.succ - u i * ∑ j, F (baryCoord u) j

theorem eulerPullback_def {n : ℕ} (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : Fin n → ℝ) (i : Fin n) :
    eulerPullback F u i = F (baryCoord u) i.succ - u i * ∑ j, F (baryCoord u) j := by rfl

@[simp, grind =]
theorem eulerPullback_eq_of_coord_eq_zero {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) {u : Fin n → ℝ} {i : Fin n} (hi : u i = 0) :
    eulerPullback F u i = F (baryCoord u) i.succ := by
  rw [eulerPullback_def, hi, zero_mul, sub_zero]

/-- On the slanted face `∑ i, u i = 1`, `∑ i, eulerPullback F u i = -F (baryCoord u) 0`. -/
theorem sum_eulerPullback_of_sum_eq_one {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) {u : Fin n → ℝ} (hsum : ∑ i, u i = 1) :
    ∑ i, eulerPullback F u i = -F (baryCoord u) 0 := by
  simp_rw [eulerPullback_def]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Fin.sum_univ_succ]; ring

/-- Continuity of `eulerPullback F · i` on `stdSimplexSet n`. -/
theorem continuousOn_eulerPullback {n : ℕ} {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hF : ∀ j, ContinuousOn (fun u : Fin n → ℝ ↦ F (baryCoord u) j) (stdSimplexSet n))
    (i : Fin n) :
    ContinuousOn (fun u : Fin n → ℝ ↦ eulerPullback F u i) (stdSimplexSet n) := by
  have hsum : ∀ s : Finset (Fin (n + 1)),
      ContinuousOn (fun u : Fin n → ℝ ↦ ∑ j ∈ s, F (baryCoord u) j) (stdSimplexSet n) := fun s ↦
    Finset.induction_on s (by simpa using continuousOn_const) fun a _ ha ih ↦ by
      simp_rw [Finset.sum_insert ha]; exact (hF a).add ih
  rw [show (fun u : Fin n → ℝ ↦ eulerPullback F u i) =
      fun u ↦ F (baryCoord u) i.succ - u i * ∑ j, F (baryCoord u) j from
    funext fun u ↦ eulerPullback_def F u i]
  exact (hF i.succ).sub ((continuous_apply i).continuousOn.mul (hsum Finset.univ))

private lemma intervalIntegrable_slanted_two {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun u : Fin 2 → ℝ ↦ f (u 0) (u 1)) (stdSimplexSet 2)) :
    IntervalIntegrable (fun t : ℝ ↦ f t (1 - t)) volume 0 1 :=
  (continuousOn_comp_vec2 (Set.Icc 0 1) (fun t : ℝ ↦ t) (fun t : ℝ ↦ 1 - t) hf continuous_id
    (by fun_prop) fun _ ht ↦ ⟨ht.1, by linarith [ht.2], by linarith⟩).intervalIntegrable_of_Icc
    zero_le_one

private lemma integral_hasDerivAt_snd_stdSimplexSet_two {g dg : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 0) (u 1)) (stdSimplexSet 2))
    (hdg : ContinuousOn (fun u : Fin 2 → ℝ ↦ dg (u 0) (u 1)) (stdSimplexSet 2))
    (hderiv : ∀ x y, ![x, y] ∈ stdSimplexSet 2 → HasDerivAt (fun t ↦ g x t) (dg x y) y) :
    (∫ u in stdSimplexSet 2, dg (u 0) (u 1)) =
      (∫ x in (0 : ℝ)..1, g x (1 - x)) - (∫ x in (0 : ℝ)..1, g x 0) := by
  rw [setIntegral_stdSimplexSet_two (intOn_simplex hdg)]
  have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..(1 - x), dg (![x, y] 0) (![x, y] 1)) = g x (1 - x) - g x 0 := by
    intro x hx; rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    have hrx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_)
      ((continuousOn_comp_vec2 (Set.Icc 0 (1 - x)) (fun _ : ℝ ↦ x) (fun y : ℝ ↦ y) hdg
        continuous_const continuous_id fun _ hy ↦
          ⟨hx.1, hy.1, by linarith [hy.2]⟩).intervalIntegrable_of_Icc hrx)
    rw [Set.uIcc_of_le hrx] at hy
    exact hderiv x y ((mem_stdSimplexSet_two_iff x y).mpr ⟨hx.1, hy.1, by linarith [hy.2]⟩)
  rw [intervalIntegral.integral_congr hftc]
  exact intervalIntegral.integral_sub (intervalIntegrable_slanted_two hg)
    ((continuousOn_comp_vec2 (Set.Icc 0 1) (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (0 : ℝ)) hg continuous_id
      continuous_const fun _ hx ↦ ⟨hx.1, le_rfl, by linarith [hx.2]⟩).intervalIntegrable_of_Icc
      zero_le_one)

/-- Two-dimensional divergence theorem on `stdSimplexSet 2`. -/
theorem integral_div_stdSimplexSet_two {g₁ g₂ dg₁ dg₂ : ℝ → ℝ → ℝ}
    (hg₁ : ContinuousOn (fun u : Fin 2 → ℝ ↦ g₁ (u 0) (u 1)) (stdSimplexSet 2))
    (hg₂ : ContinuousOn (fun u : Fin 2 → ℝ ↦ g₂ (u 0) (u 1)) (stdSimplexSet 2))
    (hdg₁ : ContinuousOn (fun u : Fin 2 → ℝ ↦ dg₁ (u 0) (u 1)) (stdSimplexSet 2))
    (hdg₂ : ContinuousOn (fun u : Fin 2 → ℝ ↦ dg₂ (u 0) (u 1)) (stdSimplexSet 2))
    (hderiv₁ : ∀ x y, ![x, y] ∈ stdSimplexSet 2 → HasDerivAt (fun t ↦ g₁ t y) (dg₁ x y) x)
    (hderiv₂ : ∀ x y, ![x, y] ∈ stdSimplexSet 2 → HasDerivAt (fun t ↦ g₂ x t) (dg₂ x y) y) :
    (∫ u in stdSimplexSet 2, (dg₁ (u 0) (u 1) + dg₂ (u 0) (u 1))) =
      (∫ t in (0 : ℝ)..1, (g₁ t (1 - t) + g₂ t (1 - t))) -
        (∫ t in (0 : ℝ)..1, g₁ 0 t) - (∫ t in (0 : ℝ)..1, g₂ t 0) := by
  have hI₁ : (∫ u in stdSimplexSet 2, dg₁ (u 0) (u 1)) =
      (∫ t in (0 : ℝ)..1, g₁ t (1 - t)) - (∫ t in (0 : ℝ)..1, g₁ 0 t) := by
    rw [← setIntegral_stdSimplexSet_two_swap (fun u : Fin 2 → ℝ ↦ dg₁ (u 0) (u 1))]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_hasDerivAt_snd_stdSimplexSet_two (g := fun y x ↦ g₁ x y) (dg := fun y x ↦ dg₁ x y)
      (continuousOn_swap_two hg₁) (continuousOn_swap_two hdg₁) fun y x hxy ↦ by
        rw [mem_stdSimplexSet_two_iff] at hxy
        exact hderiv₁ x y ((mem_stdSimplexSet_two_iff x y).mpr ⟨hxy.2.1, hxy.1, by linarith⟩),
      show (∫ y in (0 : ℝ)..1, g₁ (1 - y) y) = ∫ t in (0 : ℝ)..1, g₁ t (1 - t) by
        simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ g₁ t (1 - t)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)]
  rw [integral_add (intOn_simplex hdg₁) (intOn_simplex hdg₂), hI₁,
    integral_hasDerivAt_snd_stdSimplexSet_two hg₂ hdg₂ hderiv₂,
    intervalIntegral.integral_add (intervalIntegrable_slanted_two hg₁)
      (intervalIntegrable_slanted_two hg₂)]; ring

section EulerTwo
variable {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {dg₁ dg₂ : ℝ → ℝ → ℝ}
  (hF : ∀ i, ContinuousOn (fun u : Fin 2 → ℝ ↦ F (baryCoord u) i) (stdSimplexSet 2))
  (hdg₁ : ContinuousOn (fun u : Fin 2 → ℝ ↦ dg₁ (u 0) (u 1)) (stdSimplexSet 2))
  (hdg₂ : ContinuousOn (fun u : Fin 2 → ℝ ↦ dg₂ (u 0) (u 1)) (stdSimplexSet 2))
  (hderiv₁ : ∀ x y, ![x, y] ∈ stdSimplexSet 2 →
    HasDerivAt (fun t ↦ eulerPullback F ![t, y] 0) (dg₁ x y) x)
  (hderiv₂ : ∀ x y, ![x, y] ∈ stdSimplexSet 2 →
    HasDerivAt (fun t ↦ eulerPullback F ![x, t] 1) (dg₂ x y) y)
include hF hdg₁ hdg₂ hderiv₁ hderiv₂

/-- Two-dimensional Euler pullback divergence formula on `stdSimplexSet 2`. -/
theorem integral_eulerPullback_stdSimplexSet_two :
    (∫ u in stdSimplexSet 2, (dg₁ (u 0) (u 1) + dg₂ (u 0) (u 1))) =
      -((∫ t in (0 : ℝ)..1, F ![0, t, 1 - t] 0) + (∫ t in (0 : ℝ)..1, F ![1 - t, 0, t] 1) +
        (∫ t in (0 : ℝ)..1, F ![1 - t, t, 0] 2)) := by
  let g₁ : ℝ → ℝ → ℝ := fun x y ↦ eulerPullback F ![x, y] 0
  let g₂ : ℝ → ℝ → ℝ := fun x y ↦ eulerPullback F ![x, y] 1
  rw [integral_div_stdSimplexSet_two (g₁ := g₁) (g₂ := g₂)
    (by simpa [g₁, eta_fin2] using continuousOn_eulerPullback hF 0)
    (by simpa [g₂, eta_fin2] using continuousOn_eulerPullback hF 1)
    hdg₁ hdg₂ hderiv₁ hderiv₂]
  have hsl : ∀ t : ℝ, g₁ t (1 - t) + g₂ t (1 - t) = -F ![0, t, 1 - t] 0 := fun t ↦ by
    have h := sum_eulerPullback_of_sum_eq_one F (u := ![t, 1 - t]) (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, baryCoord_fin2] at h
    simpa [g₁, g₂, show 1 - t - (1 - t) = 0 by ring] using h
  have hf1 : ∀ t : ℝ, g₁ 0 t = F ![1 - t, 0, t] 1 := fun t ↦ by
    simpa [g₁, baryCoord_fin2] using
      eulerPullback_eq_of_coord_eq_zero F (u := ![(0 : ℝ), t]) (i := 0) rfl
  have hf2 : ∀ t : ℝ, g₂ t 0 = F ![1 - t, t, 0] 2 := fun t ↦ by simp [g₂, baryCoord_fin2]
  simp_rw [hsl, hf1, hf2, intervalIntegral.integral_neg]; ring

/-- Indexed-sum form of `integral_eulerPullback_stdSimplexSet_two` using `Fin.insertNth`. -/
theorem integral_eulerPullback_stdSimplexSet_two_sum :
    (∫ u in stdSimplexSet 2, (dg₁ (u 0) (u 1) + dg₂ (u 0) (u 1))) =
      -∑ i : Fin 3, ∫ t in (0 : ℝ)..1, F (Fin.insertNth i 0 ![1 - t, t]) i := by
  rw [integral_eulerPullback_stdSimplexSet_two hF hdg₁ hdg₂ hderiv₁ hderiv₂, Fin.sum_univ_three,
    show (∫ t in (0 : ℝ)..1, F ![0, t, 1 - t] 0) = ∫ t in (0 : ℝ)..1, F ![0, 1 - t, t] 0 by
      simpa [sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ F ![0, t, 1 - t] 0) (1 : ℝ) (a := (0 : ℝ)) (b := 1)).symm]
  refine congrArg (-·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) <;>
    exact intervalIntegral.integral_congr fun _ _ ↦ by congr 1; ext j; fin_cases j <;> rfl

end EulerTwo

private lemma integral_hasDerivAt_thd_stdSimplexSet_three {g dg : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun u : Fin 3 → ℝ ↦ g (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hdg : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hderiv : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
      HasDerivAt (fun t ↦ g x y t) (dg x y z) z) :
    (∫ u in stdSimplexSet 3, dg (u 0) (u 1) (u 2)) =
      (∫ u in stdSimplexSet 2, g (u 0) (u 1) (1 - u 0 - u 1)) -
        (∫ u in stdSimplexSet 2, g (u 0) (u 1) 0) := by
  have hcont_sl := continuousOn_slanted_three hg
  have hcont_0 := continuousOn_comp_vec3 (stdSimplexSet 2) (fun u : Fin 2 → ℝ ↦ u 0)
    (fun u : Fin 2 → ℝ ↦ u 1) (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) hg (by fun_prop) (by fun_prop)
    continuous_const fun _ hu ↦ by
      rw [mem_stdSimplexSet_two_coords] at hu; exact ⟨hu.1, hu.2.1, le_rfl, by linarith⟩
  have hsub : ContinuousOn (fun u : Fin 2 → ℝ ↦ g (u 0) (u 1) (1 - u 0 - u 1) - g (u 0) (u 1) 0)
      (stdSimplexSet 2) := hcont_sl.sub hcont_0
  rw [setIntegral_stdSimplexSet_three (intOn_simplex hdg),
    ← integral_sub (intOn_simplex hcont_sl) (intOn_simplex hcont_0),
    setIntegral_stdSimplexSet_two (intOn_simplex hsub)]
  refine intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  rw [Set.uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
  have hrz : 0 ≤ 1 - x - y := by linarith [hy.2]
  change (∫ z in (0 : ℝ)..(1 - x - y), dg x y z) = g x y (1 - x - y) - g x y 0
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ ?_)
    ((continuousOn_comp_vec3 (Set.Icc 0 (1 - x - y)) (fun _ : ℝ ↦ x) (fun _ : ℝ ↦ y)
      (fun z : ℝ ↦ z) hdg continuous_const continuous_const continuous_id fun _ hz ↦
        ⟨hx.1, hy.1, hz.1, by linarith [hz.2]⟩).intervalIntegrable_of_Icc hrz)
  rw [Set.uIcc_of_le hrz] at hz
  exact hderiv x y z ((mem_stdSimplexSet_three_iff x y z).mpr
    ⟨hx.1, hy.1, hz.1, by linarith [hz.2]⟩)

/-- Three-dimensional divergence theorem on `stdSimplexSet 3`. -/
theorem integral_div_stdSimplexSet_three {g₁ g₂ g₃ dg₁ dg₂ dg₃ : ℝ → ℝ → ℝ → ℝ}
    (hg₁ : ContinuousOn (fun u : Fin 3 → ℝ ↦ g₁ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hg₂ : ContinuousOn (fun u : Fin 3 → ℝ ↦ g₂ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hg₃ : ContinuousOn (fun u : Fin 3 → ℝ ↦ g₃ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hdg₁ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₁ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hdg₂ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₂ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hdg₃ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₃ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
    (hderiv₁ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
      HasDerivAt (fun t ↦ g₁ t y z) (dg₁ x y z) x)
    (hderiv₂ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
      HasDerivAt (fun t ↦ g₂ x t z) (dg₂ x y z) y)
    (hderiv₃ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
      HasDerivAt (fun t ↦ g₃ x y t) (dg₃ x y z) z) :
    (∫ u in stdSimplexSet 3,
        (dg₁ (u 0) (u 1) (u 2) + dg₂ (u 0) (u 1) (u 2) + dg₃ (u 0) (u 1) (u 2))) =
      (∫ u in stdSimplexSet 2,
          (g₁ (u 0) (u 1) (1 - u 0 - u 1) + g₂ (u 0) (u 1) (1 - u 0 - u 1) +
            g₃ (u 0) (u 1) (1 - u 0 - u 1))) -
        (∫ u in stdSimplexSet 2, g₁ 0 (u 0) (u 1)) -
        (∫ u in stdSimplexSet 2, g₂ (u 0) 0 (u 1)) -
        (∫ u in stdSimplexSet 2, g₃ (u 0) (u 1) 0) := by
  have hI₂ : (∫ u in stdSimplexSet 3, dg₂ (u 0) (u 1) (u 2)) =
      (∫ u in stdSimplexSet 2, g₂ (u 0) (u 1) (1 - u 0 - u 1)) -
        (∫ u in stdSimplexSet 2, g₂ (u 0) 0 (u 1)) := by
    have hsw : ∀ {f : ℝ → ℝ → ℝ → ℝ},
        ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 0) (u 1) (u 2)) (stdSimplexSet 3) →
        ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 0) (u 2) (u 1)) (stdSimplexSet 3) := fun hf ↦
      continuousOn_comp_vec3 (stdSimplexSet 3) (fun u : Fin 3 → ℝ ↦ u 0) (fun u : Fin 3 → ℝ ↦ u 2)
        (fun u : Fin 3 → ℝ ↦ u 1) hf (by fun_prop) (by fun_prop) (by fun_prop) fun _ hu ↦ by
          rw [mem_stdSimplexSet_three_coords] at hu; exact ⟨hu.1, hu.2.2.1, hu.2.1, by linarith⟩
    rw [← setIntegral_stdSimplexSet_three_swap_yz (fun u : Fin 3 → ℝ ↦ dg₂ (u 0) (u 1) (u 2))]
    change (∫ u in stdSimplexSet 3, dg₂ (u 0) (u 2) (u 1)) = _
    rw [integral_hasDerivAt_thd_stdSimplexSet_three (g := fun x z y ↦ g₂ x y z)
      (dg := fun x z y ↦ dg₂ x y z) (hsw hg₂) (hsw hdg₂) fun x z y h ↦ by
        rw [mem_stdSimplexSet_three_iff] at h
        exact hderiv₂ x y z ((mem_stdSimplexSet_three_iff x y z).mpr
          ⟨h.1, h.2.2.1, h.2.1, by linarith⟩),
      setIntegral_stdSimplexSet_two_reparam_snd (continuousOn_slanted_three hg₂)]
  have hI₁ : (∫ u in stdSimplexSet 3, dg₁ (u 0) (u 1) (u 2)) =
      (∫ u in stdSimplexSet 2, g₁ (u 0) (u 1) (1 - u 0 - u 1)) -
        (∫ u in stdSimplexSet 2, g₁ 0 (u 0) (u 1)) := by
    have hcy : ∀ {f : ℝ → ℝ → ℝ → ℝ},
        ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 0) (u 1) (u 2)) (stdSimplexSet 3) →
        ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u 2) (u 0) (u 1)) (stdSimplexSet 3) := fun hf ↦
      continuousOn_comp_vec3 (stdSimplexSet 3) (fun u : Fin 3 → ℝ ↦ u 2) (fun u : Fin 3 → ℝ ↦ u 0)
        (fun u : Fin 3 → ℝ ↦ u 1) hf (by fun_prop) (by fun_prop) (by fun_prop) fun _ hu ↦ by
          rw [mem_stdSimplexSet_three_coords] at hu; exact ⟨hu.2.2.1, hu.1, hu.2.1, by linarith⟩
    rw [← setIntegral_stdSimplexSet_three_cycle (fun u : Fin 3 → ℝ ↦ dg₁ (u 0) (u 1) (u 2))]
    change (∫ u in stdSimplexSet 3, dg₁ (u 2) (u 0) (u 1)) = _
    rw [integral_hasDerivAt_thd_stdSimplexSet_three (g := fun y z x ↦ g₁ x y z)
      (dg := fun y z x ↦ dg₁ x y z) (hcy hg₁) (hcy hdg₁) fun y z x h ↦ by
        rw [mem_stdSimplexSet_three_iff] at h
        exact hderiv₁ x y z ((mem_stdSimplexSet_three_iff x y z).mpr
          ⟨h.2.2.1, h.1, h.2.1, by linarith⟩),
      setIntegral_stdSimplexSet_two_reparam_cycle (continuousOn_slanted_three hg₁)]
  rw [setIntegral_add_add (intOn_simplex hdg₁) (intOn_simplex hdg₂) (intOn_simplex hdg₃),
    setIntegral_add_add (intOn_simplex (continuousOn_slanted_three hg₁))
      (intOn_simplex (continuousOn_slanted_three hg₂))
      (intOn_simplex (continuousOn_slanted_three hg₃)),
    hI₁, hI₂, integral_hasDerivAt_thd_stdSimplexSet_three hg₃ hdg₃ hderiv₃]; ring

section EulerThree
variable {F : (Fin 4 → ℝ) → Fin 4 → ℝ} {dg₁ dg₂ dg₃ : ℝ → ℝ → ℝ → ℝ}
  (hF : ∀ i, ContinuousOn (fun u : Fin 3 → ℝ ↦ F (baryCoord u) i) (stdSimplexSet 3))
  (hdg₁ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₁ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
  (hdg₂ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₂ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
  (hdg₃ : ContinuousOn (fun u : Fin 3 → ℝ ↦ dg₃ (u 0) (u 1) (u 2)) (stdSimplexSet 3))
  (hderiv₁ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
    HasDerivAt (fun t ↦ eulerPullback F ![t, y, z] 0) (dg₁ x y z) x)
  (hderiv₂ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
    HasDerivAt (fun t ↦ eulerPullback F ![x, t, z] 1) (dg₂ x y z) y)
  (hderiv₃ : ∀ x y z, ![x, y, z] ∈ stdSimplexSet 3 →
    HasDerivAt (fun t ↦ eulerPullback F ![x, y, t] 2) (dg₃ x y z) z)
include hF hdg₁ hdg₂ hdg₃ hderiv₁ hderiv₂ hderiv₃

/-- Three-dimensional Euler pullback divergence formula on `stdSimplexSet 3`. -/
theorem integral_eulerPullback_stdSimplexSet_three :
    (∫ u in stdSimplexSet 3,
        (dg₁ (u 0) (u 1) (u 2) + dg₂ (u 0) (u 1) (u 2) + dg₃ (u 0) (u 1) (u 2))) =
      -((∫ u in stdSimplexSet 2, F ![0, u 0, u 1, 1 - u 0 - u 1] 0) +
        (∫ u in stdSimplexSet 2, F ![1 - u 0 - u 1, 0, u 0, u 1] 1) +
        (∫ u in stdSimplexSet 2, F ![1 - u 0 - u 1, u 0, 0, u 1] 2) +
        (∫ u in stdSimplexSet 2, F ![1 - u 0 - u 1, u 0, u 1, 0] 3)) := by
  let g₁ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ eulerPullback F ![x, y, z] 0
  let g₂ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ eulerPullback F ![x, y, z] 1
  let g₃ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ eulerPullback F ![x, y, z] 2
  rw [integral_div_stdSimplexSet_three (g₁ := g₁) (g₂ := g₂) (g₃ := g₃)
    (by simpa [g₁, eta_fin3] using continuousOn_eulerPullback hF 0)
    (by simpa [g₂, eta_fin3] using continuousOn_eulerPullback hF 1)
    (by simpa [g₃, eta_fin3] using continuousOn_eulerPullback hF 2)
    hdg₁ hdg₂ hdg₃ hderiv₁ hderiv₂ hderiv₃]
  have hsl : ∀ u : Fin 2 → ℝ, g₁ (u 0) (u 1) (1 - u 0 - u 1) + g₂ (u 0) (u 1) (1 - u 0 - u 1) +
      g₃ (u 0) (u 1) (1 - u 0 - u 1) = -F ![0, u 0, u 1, 1 - u 0 - u 1] 0 := fun u ↦ by
    have h := sum_eulerPullback_of_sum_eq_one F (u := ![u 0, u 1, 1 - u 0 - u 1])
      (by simp [Fin.sum_univ_three])
    simp only [Fin.sum_univ_three, baryCoord_fin3] at h
    simpa [g₁, g₂, g₃, show 1 - u 0 - u 1 - (1 - u 0 - u 1) = 0 by ring] using h
  have hf1 : ∀ u : Fin 2 → ℝ, g₁ 0 (u 0) (u 1) = F ![1 - u 0 - u 1, 0, u 0, u 1] 1 := fun u ↦ by
    simp [g₁, eulerPullback_def, baryCoord_fin3]
  have hf2 : ∀ u : Fin 2 → ℝ, g₂ (u 0) 0 (u 1) = F ![1 - u 0 - u 1, u 0, 0, u 1] 2 := fun u ↦ by
    simp [g₂, eulerPullback_def, baryCoord_fin3]
  have hf3 : ∀ u : Fin 2 → ℝ, g₃ (u 0) (u 1) 0 = F ![1 - u 0 - u 1, u 0, u 1, 0] 3 := fun u ↦ by
    simp [g₃, eulerPullback_def, baryCoord_fin3]
  simp_rw [hsl, hf1, hf2, hf3, integral_neg]; ring

/-- Indexed-sum form of `integral_eulerPullback_stdSimplexSet_three` using `Fin.insertNth` and
`baryCoord`. -/
theorem integral_eulerPullback_stdSimplexSet_three_sum :
    (∫ u in stdSimplexSet 3,
        (dg₁ (u 0) (u 1) (u 2) + dg₂ (u 0) (u 1) (u 2) + dg₃ (u 0) (u 1) (u 2))) =
      -∑ i : Fin 4, ∫ u in stdSimplexSet 2, F (Fin.insertNth i 0 (baryCoord u)) i := by
  rw [integral_eulerPullback_stdSimplexSet_three hF hdg₁ hdg₂ hdg₃ hderiv₁ hderiv₂ hderiv₃]
  have hcont0 : ContinuousOn (fun u : Fin 2 → ℝ ↦ F ![0, u 0, u 1, 1 - u 0 - u 1] 0)
      (stdSimplexSet 2) :=
    (continuousOn_slanted_three (f := fun x y z ↦ F (baryCoord ![x, y, z]) 0)
      (by simpa [eta_fin3] using hF 0)).congr fun _ _ ↦ by simp [baryCoord_fin3]
  have hbary : ∀ u : Fin 2 → ℝ, baryCoord u = ![1 - u 0 - u 1, u 0, u 1] := fun u ↦ by
    simpa [eta_fin2 u] using baryCoord_fin2 (u 0) (u 1)
  rw [← setIntegral_stdSimplexSet_two_reparam_cycle (g := fun a b c ↦ F ![0, a, b, c] 0) hcont0,
    Fin.sum_univ_four]
  refine congrArg (-·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) <;>
    exact setIntegral_congr_fun (measurableSet_stdSimplexSet 2) fun u _ ↦ by
      rw [hbary u]; congr 1; ext j; fin_cases j <;> rfl

end EulerThree

/-! ### One-dimensional hyperbolic edge integral -/

/-- Exact evaluation of the one-dimensional hyperbolic edge integral for `0 < ℓ`:
`∫ t in 0..1, (t ^ 2 + 2 * t * (1 - t) * cosh ℓ + (1 - t) ^ 2)⁻¹ = ℓ / sinh ℓ`. -/
theorem integral_inv_edgeQuad_cosh {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t in (0 : ℝ)..1,
        (t ^ 2 + 2 * t * (1 - t) * Real.cosh ℓ + (1 - t) ^ 2)⁻¹) = ℓ / Real.sinh ℓ := by
  let ep := Real.exp (ℓ / 2); let em := Real.exp (-(ℓ / 2))
  have hep_em : ep * em = 1 := by simp [ep, em, ← Real.exp_add]
  have hep_sq : ep ^ 2 = Real.exp ℓ := by rw [sq, ← Real.exp_add]; ring_nf
  have hem_sq : em ^ 2 = Real.exp (-ℓ) := by rw [sq, ← Real.exp_add]; ring_nf
  have hcosh_eq : 2 * Real.cosh ℓ = ep ^ 2 + em ^ 2 := by rw [Real.cosh_eq, hep_sq, hem_sq]; ring
  have hsinh_eq : 2 * Real.sinh ℓ = ep ^ 2 - em ^ 2 := by rw [Real.sinh_eq, hep_sq, hem_sq]; ring
  let a : ℝ → ℝ := fun t ↦ t * ep + (1 - t) * em
  let b : ℝ → ℝ := fun t ↦ t * em + (1 - t) * ep
  have hfactor : ∀ t : ℝ, a t * b t = t ^ 2 + 2 * t * (1 - t) * Real.cosh ℓ + (1 - t) ^ 2 :=
    fun t ↦ by
      rw [show a t * b t = t ^ 2 * (ep * em) + t * (1 - t) * (ep ^ 2 + em ^ 2) +
        (1 - t) ^ 2 * (ep * em) by dsimp [a, b]; ring, hep_em, ← hcosh_eq]; ring
  have hpos_lin : ∀ {p q t : ℝ}, 0 < p → 0 < q → t ∈ Set.Icc (0 : ℝ) 1 →
      t * p + (1 - t) * q ≠ 0 := fun hp hq ht ↦
    (ht.1.eq_or_lt.elim (fun h ↦ by subst h; simpa using hq) fun hpos ↦
      add_pos_of_pos_of_nonneg (mul_pos hpos hp) (mul_nonneg (sub_nonneg.mpr ht.2) hq.le)).ne'
  have hda_gen : ∀ (p q t : ℝ), HasDerivAt (fun x ↦ x * p + (1 - x) * q) (p - q) t := fun p q t ↦
    (((hasDerivAt_id t).mul_const p).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const q)).congr_deriv (by ring)
  have hsinh_pos : 0 < Real.sinh ℓ := Real.sinh_pos_iff.mpr hℓ
  let G : ℝ → ℝ := fun t ↦ (2 * Real.sinh ℓ)⁻¹ * (Real.log (a t) - Real.log (b t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((t ^ 2 + 2 * t * (1 - t) * Real.cosh ℓ + (1 - t) ^ 2)⁻¹) t := by
    intro t ht; rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ha_ne : a t ≠ 0 := hpos_lin (Real.exp_pos _) (Real.exp_pos _) ht
    have hb_ne : b t ≠ 0 := hpos_lin (Real.exp_pos _) (Real.exp_pos _) ht
    have hda : HasDerivAt a (ep - em) t := hda_gen ep em t
    have hdb : HasDerivAt b (em - ep) t := hda_gen em ep t
    refine (((hda.log ha_ne).sub (hdb.log hb_ne)).const_mul (2 * Real.sinh ℓ)⁻¹).congr_deriv ?_
    rw [← hfactor t]
    have h2s : 2 * Real.sinh ℓ ≠ 0 := by positivity
    have hnum : (ep - em) * b t - (em - ep) * a t = 2 * Real.sinh ℓ := by
      rw [hsinh_eq]; dsimp [a, b]; ring
    field_simp [ha_ne, hb_ne, h2s]; linarith [hnum]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (t ^ 2 + 2 * t * (1 - t) * Real.cosh ℓ + (1 - t) ^ 2)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [← hfactor t]
      exact mul_ne_zero (hpos_lin (Real.exp_pos _) (Real.exp_pos _) ht)
        (hpos_lin (Real.exp_pos _) (Real.exp_pos _) ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  dsimp [G, a, b, ep, em]
  simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add, Real.log_exp]
  have h2s : Real.sinh ℓ ≠ 0 := hsinh_pos.ne'
  field_simp [h2s]; ring

/-- Corollary of `integral_inv_edgeQuad_cosh` in terms of `c > 1` via `Real.arcosh`. -/
theorem integral_inv_edgeQuad {c : ℝ} (hc : 1 < c) :
    (∫ t in (0 : ℝ)..1, (t ^ 2 + 2 * t * (1 - t) * c + (1 - t) ^ 2)⁻¹) =
      Real.arcosh c / Real.sqrt (c ^ 2 - 1) := by
  have h := integral_inv_edgeQuad_cosh (Real.arcosh_pos hc)
  rw [Real.cosh_arcosh hc.le, Real.sinh_arcosh hc.le] at h; exact h

/-- Degenerate `c = 1` (`ℓ = 0`) case of the one-dimensional edge integral. -/
theorem integral_inv_edgeQuad_one :
    (∫ t in (0 : ℝ)..1, (t ^ 2 + 2 * t * (1 - t) + (1 - t) ^ 2)⁻¹) = 1 := by
  simp [show ∀ t : ℝ, (t ^ 2 + 2 * t * (1 - t) + (1 - t) ^ 2)⁻¹ = 1 from fun t ↦ by
    rw [show t ^ 2 + 2 * t * (1 - t) + (1 - t) ^ 2 = 1 by ring, inv_one]]

end TauCeti.Hyperboloid
