module

public import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
public import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution

import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Order.Basic

/-!
# Schaefer–Perron–Frobenius Spectral Theory for Quasicompact Substitutions

This module develops the Schaefer–Perron–Frobenius spectral theory for the substitution operator
`substOp ρ hρ : C(A, ℝ) →L[ℝ] C(A, ℝ)` associated to a continuous, non-erasing, primitive
substitution `ρ : A → List A` on a nontrivial compact Hausdorff alphabet `A` whose normalized
complexification `T.complexify := ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify`
is quasi-compact (`T.complexify.essentialSpectralRadiusReal < 1`):

1. **Resolvent pole order and positive eigenfunctions**:
   Proves `1 ∈ spectrum ℂ T.complexify` from spectral-radius maximality and pointwise monotonicity
   of `w ↦ |w|`, extracts the limiting resolvent projection `B_ℝ = lim_{t → 1⁺} (t - 1)^ν R(t)` on
   `C(A, ℝ)`, establishes simple pole order `ν = 1`, constructs a strictly positive natural length
   function `ℓ` with `substOp ρ hρ ℓ = gelfandRadius (substOp ρ hρ) • ℓ`, and shows uniqueness of
   the `gelfandRadius`-eigenspace and positivity of any nonnegative eigenvector eigenvalue.
2. **Dual eigenfunctional and peripheral spectral triviality**:
   Constructs a strictly positive normalized dual eigenvector `φ : StrongDual ℝ C(A, ℝ)` with
   `precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ`, proves that `1` is the sole
   spectral point of `T.complexify` with modulus `≥ 1`, and proves uniqueness of the dual
   `gelfandRadius`-eigenspace.
3. **Exponential convergence (`Schaefer–Perron–Frobenius` spectral gap)**:
   Isolates `{1}` outside `ρ₀ < 1` via `outerRieszProjection` and deduces geometric operator-norm
   convergence `‖T ^ n f - (φ f / φ ℓ) • ℓ‖ ≤ C * r_in ^ n * ‖f‖` with `0 ≤ r_in < 1`.

## Main declarations

* `SymbolicDynamics.FullShift.one_mem_spectrum_complexify_normalizedSubstOp`
* `SymbolicDynamics.FullShift.peripheralSpectrum_complexify_normalizedSubstOp`
* `SymbolicDynamics.FullShift.exists_isNaturalLengthFunction_substOp`
* `SymbolicDynamics.FullShift.exists_unique_scaling_of_nonneg_eigenvector_substOp`
* `SymbolicDynamics.FullShift.exists_smul_eq_of_substOp_eq`
* `SymbolicDynamics.FullShift.exists_strictly_pos_dual_eigenvector_substOp`
* `SymbolicDynamics.FullShift.eq_smul_of_precomp_substOp_eq`
* `SymbolicDynamics.FullShift.norm_pow_normalizedSubstOp_sub_smul_le`
* `SymbolicDynamics.FullShift.exists_spectral_pair_substOp`
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti TauCeti.Complexification
open scoped ENNReal Topology

namespace SymbolicDynamics.FullShift

section PositivityAndPrimitivity

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

private lemma substOp_pow_nonneg (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) {f : C(A, ℝ)}
    (hf : ∀ a, 0 ≤ f a) (a : A) : 0 ≤ ((substOp ρ hρ ^ k) f) a := by
  rw [substOp_pow_apply]
  exact List.sum_nonneg fun _ hx ↦ let ⟨b, _, hb⟩ := List.mem_map.mp hx; hb ▸ hf b

private lemma substOp_pow_mono (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) {f g : C(A, ℝ)}
    (hfg : ∀ a, f a ≤ g a) (a : A) : ((substOp ρ hρ ^ k) f) a ≤ ((substOp ρ hρ ^ k) g) a := by
  have hnn : 0 ≤ ((substOp ρ hρ ^ k) (g - f)) a :=
    substOp_pow_nonneg ρ hρ k (fun b ↦ sub_nonneg.mpr (hfg b)) a
  rw [map_sub, ContinuousMap.sub_apply, sub_nonneg] at hnn; exact hnn

private lemma normalizedSubstOp_pow_nonneg (ρ : A → List A) (hρ : Continuous ρ) {c : ℝ}
    (hc : 0 ≤ c) (k : ℕ) {f : C(A, ℝ)} (hf : ∀ a, 0 ≤ f a) (a : A) :
    0 ≤ (((c • substOp ρ hρ) ^ k) f) a := by
  rw [smul_pow, smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (pow_nonneg hc k) (substOp_pow_nonneg ρ hρ k hf a)

private lemma normalizedSubstOp_pow_mono (ρ : A → List A) (hρ : Continuous ρ) {c : ℝ}
    (hc : 0 ≤ c) (k : ℕ) {f g : C(A, ℝ)} (hfg : ∀ a, f a ≤ g a) (a : A) :
    (((c • substOp ρ hρ) ^ k) f) a ≤ (((c • substOp ρ hρ) ^ k) g) a := by
  simp only [smul_pow, smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (substOp_pow_mono ρ hρ k hfg a) (pow_nonneg hc k)

private lemma apply_le_sum_map {α : Type*} {w : List α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {b : α} (hb : b ∈ w) : f b ≤ (w.map f).sum := by
  induction w with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hxs : 0 ≤ (xs.map f).sum :=
        List.sum_nonneg fun _ hy ↦ by rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; exact hf c
      linarith
    · linarith [ih hb', hf x]

private lemma exists_pow_pos_of_isPrimitive {ρ : A → List A} (hρ : Continuous ρ)
    (hprim : IsPrimitiveSubstitution ρ) {f : C(A, ℝ)} (hf : ∀ a, 0 ≤ f a) (hf_ne : f ≠ 0) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ a : A, c ≤ ((substOp ρ hρ ^ k) f) a := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : A, f x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (ContinuousMap.ext hall)
  have hfx₀ : 0 < f x₀ := lt_of_le_of_ne (hf x₀) hx₀.symm
  let U : Set A := {b : A | f x₀ / 2 < f b}
  obtain ⟨k, hk⟩ := hprim U (isOpen_lt continuous_const f.continuous) ⟨x₀, by simp [U, hfx₀]⟩
  refine ⟨k, f x₀ / 2, half_pos hfx₀, fun a ↦ ?_⟩
  obtain ⟨b, hbU, hbin⟩ := hk a
  rw [substOp_pow_apply]; exact (le_of_lt hbU).trans (apply_le_sum_map hf hbin)

private lemma gelfandRadius_normalizedSubstOp [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) :
    gelfandRadius ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) = 1 := by
  have hr_pos : 0 < gelfandRadius (substOp ρ hρ) :=
    lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  rw [gelfandRadius_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
    inv_mul_cancel₀ hr_pos.ne']

omit [CompactSpace A] in
private lemma nontrivial_continuousMap_real [Nonempty A] : Nontrivial C(A, ℝ) :=
  ⟨⟨1, 0, fun h ↦ by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    simpa using congrArg (fun f : C(A, ℝ) ↦ f a₀) h⟩⟩

omit [CompactSpace A] in
private lemma nontrivial_complexification_continuousMap_real [Nonempty A] :
    Nontrivial (Complexification C(A, ℝ)) :=
  have hnt := nontrivial_continuousMap_real (A := A)
  ⟨⟨ofReal 1, 0, fun h ↦ by simpa using congrArg re h⟩⟩

private lemma nontrivial_end_complexification_continuousMap_real [Nonempty A] :
    Nontrivial (Complexification C(A, ℝ) →L[ℂ] Complexification C(A, ℝ)) := by
  have hnt := nontrivial_complexification_continuousMap_real (A := A)
  exact ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun L : Complexification C(A, ℝ) →L[ℂ] _ ↦ L (ofReal 1)) h
    simp only [one_apply_eq_self, zero_apply] at h0
    simpa using congrArg re h0⟩⟩

private def coordComplex (w : Complexification C(A, ℝ)) (a : A) : ℂ := ⟨w.re a, w.im a⟩

omit [CompactSpace A] in
private lemma coordComplex_smul (c : ℂ) (w : Complexification C(A, ℝ)) (a : A) :
    coordComplex (c • w) a = c * coordComplex w a := by
  apply Complex.ext <;> simp [coordComplex]; ring

private lemma sum_map_complex_re_im {α : Type*} (l : List α) (g : α → ℂ) :
    ((l.map g).sum).re = (l.map fun b ↦ (g b).re).sum ∧
      ((l.map g).sum).im = (l.map fun b ↦ (g b).im).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im,
      ih.1, ih.2, and_self]

private lemma coordComplex_complexify_substOp (ρ : A → List A) (hρ : Continuous ρ)
    (w : Complexification C(A, ℝ)) (a : A) :
    coordComplex ((substOp ρ hρ).complexify w) a = ((ρ a).map (coordComplex w)).sum := by
  have hsum := sum_map_complex_re_im (ρ a) (coordComplex w)
  apply Complex.ext
  · simp only [coordComplex, ContinuousLinearMap.complexify_apply_re, substOp_apply, hsum.1]
  · simp only [coordComplex, ContinuousLinearMap.complexify_apply_im, substOp_apply, hsum.2]

omit [CompactSpace A] in
private lemma continuous_coordComplex (w : Complexification C(A, ℝ)) :
    Continuous (coordComplex w) :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (w.re.continuous.prodMk w.im.continuous)).congr fun _ ↦ Complex.ext rfl rfl

private def absComplexMap (w : Complexification C(A, ℝ)) : C(A, ℝ) where
  toFun a := ‖coordComplex w a‖
  continuous_toFun := (continuous_coordComplex w).norm

omit [CompactSpace A] in
private lemma absComplexMap_apply (w : Complexification C(A, ℝ)) (a : A) :
    absComplexMap w a = ‖coordComplex w a‖ := rfl

omit [CompactSpace A] in
private lemma absComplexMap_nonneg (w : Complexification C(A, ℝ)) (a : A) :
    0 ≤ absComplexMap w a := by
  rw [absComplexMap_apply]; exact norm_nonneg _

omit [CompactSpace A] in
private lemma absComplexMap_ne_zero {w : Complexification C(A, ℝ)} (hw : w ≠ 0) :
    absComplexMap w ≠ 0 := by
  intro h0; apply hw; ext a
  · exact congrArg Complex.re (norm_eq_zero.mp (congrArg (fun f : C(A, ℝ) ↦ f a) h0))
  · exact congrArg Complex.im (norm_eq_zero.mp (congrArg (fun f : C(A, ℝ) ↦ f a) h0))

private lemma norm_sum_map_le_sum_map_norm {α : Type*} (l : List α) (g : α → ℂ) :
    ‖(l.map g).sum‖ ≤ (l.map fun b ↦ ‖g b‖).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private lemma absComplexMap_le_normalizedSubstOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) [Nonempty A] {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {w : Complexification C(A, ℝ)}
    (hw : ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify w = ζ • w) (a : A) :
    absComplexMap w a ≤
      ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) (absComplexMap w) a := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  have h1 : ‖coordComplex (ζ • w) a‖ = absComplexMap w a := by
    rw [coordComplex_smul, norm_mul, hζ, one_mul, absComplexMap_apply]
  rw [← h1, ← hw, ContinuousLinearMap.complexify_smul, smul_apply, coordComplex_smul,
    coordComplex_complexify_substOp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  change r⁻¹ * ‖((ρ a).map (coordComplex w)).sum‖ ≤ r⁻¹ * ((ρ a).map (absComplexMap w)).sum
  exact mul_le_mul_of_nonneg_left (norm_sum_map_le_sum_map_norm (ρ a) (coordComplex w))
    (inv_nonneg.mpr hr_pos.le)

end PositivityAndPrimitivity

section EigenvectorUniqueness

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nontrivial A]

/-- Uniqueness of `gelfandRadius`-eigenvectors of `substOp ρ hρ` relative to any natural length
function `ℓ`. -/
theorem exists_smul_eq_of_substOp_eq {ρ : A → List A} (hρ : Continuous ρ)
    (hprim : IsPrimitiveSubstitution ρ) {v ℓ : C(A, ℝ)}
    (hv_eig : substOp ρ hρ v = gelfandRadius (substOp ρ hρ) • v)
    (hℓ : IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ) :
    ∃ c : ℝ, v = c • ℓ := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  let q : C(A, ℝ) :=
    { toFun := fun a ↦ v a / ℓ a
      continuous_toFun := v.continuous.div ℓ.continuous fun a ↦ (hℓ.2.1 a).ne' }
  obtain ⟨a_max, _, ha_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty q.continuous.continuousOn
  let c : ℝ := q a_max; let diff : C(A, ℝ) := c • ℓ - v
  have hdiff_nn : ∀ a, 0 ≤ diff a := fun a ↦ by
    have hmul := (div_le_iff₀ (hℓ.2.1 a)).mp (ha_max (Set.mem_univ a))
    change 0 ≤ c * ℓ a - v a; linarith
  have hdiff_eig : substOp ρ hρ diff = r • diff := by
    dsimp [diff]; rw [map_sub, map_smul, hℓ.substOp_eq hρ, hv_eig, smul_sub, smul_comm c r ℓ]
  have hMpow_diff : ∀ k : ℕ, (substOp ρ hρ ^ k) diff = r ^ k • diff := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hdiff_eig, smul_smul, ← pow_succ]
  have hdiff_zero : diff = 0 := by
    by_contra hne
    obtain ⟨k, d₀, hd₀, hdk⟩ := exists_pow_pos_of_isPrimitive hρ hprim hdiff_nn hne
    have hcontra := hdk a_max
    rw [hMpow_diff k, ContinuousMap.smul_apply, smul_eq_mul] at hcontra
    have ha_zero : diff a_max = 0 := by
      change c * ℓ a_max - v a_max = 0
      dsimp [c, q]; rw [div_mul_cancel₀ _ (hℓ.2.1 a_max).ne', sub_self]
    rw [ha_zero, mul_zero] at hcontra; linarith
  exact ⟨c, (sub_eq_zero.mp hdiff_zero).symm⟩

/-- Uniqueness of nonnegative eigenvalues and eigenvectors of `substOp ρ hρ` up to positive
scaling. -/
theorem exists_unique_scaling_of_nonneg_eigenvector_substOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    {lam : ℝ} {v : C(A, ℝ)} (hv_ne : v ≠ 0) (hv_nn : ∀ a, 0 ≤ v a)
    (hv_eig : substOp ρ hρ v = lam • v) :
    lam = gelfandRadius (substOp ρ hρ) ∧
      ∀ ℓ : C(A, ℝ), IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ →
        ∃ c : ℝ, 0 < c ∧ v = c • ℓ := by
  have hMpow_v : ∀ k : ℕ, (substOp ρ hρ ^ k) v = lam ^ k • v := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eig, smul_smul, ← pow_succ]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, 0 < v a₀ := by
    by_contra hno; push Not at hno
    exact hv_ne (ContinuousMap.ext fun a ↦ le_antisymm (hno a) (hv_nn a))
  have hlam_pos : 0 < lam := by
    obtain ⟨k, c, hc, hck⟩ := exists_pow_pos_of_isPrimitive hρ hprim hv_nn hv_ne
    have h1 := congrArg (fun g : C(A, ℝ) ↦ g a₀) hv_eig
    rw [ContinuousMap.smul_apply, smul_eq_mul] at h1
    have hlam_nn : 0 ≤ lam := nonneg_of_mul_nonneg_left
      (by simpa [pow_one, h1] using substOp_pow_nonneg ρ hρ 1 hv_nn a₀) ha₀
    have hck_a := hck a₀; rw [hMpow_v k, ContinuousMap.smul_apply, smul_eq_mul] at hck_a
    have hpow_pos : 0 < lam ^ k := pos_of_mul_pos_left (hc.trans_le hck_a) ha₀.le
    rcases eq_or_lt_of_le hlam_nn with rfl | hpos
    · have hk0 : k = 0 := by
        by_contra hk; rw [zero_pow hk] at hpow_pos; exact lt_irrefl 0 hpow_pos
      subst hk0; have hM_zero : substOp ρ hρ v = 0 := by simpa using hv_eig
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil (ρ a₀) (hρ_ne a₀)
      have hbc : c ≤ v b := by simpa using hck b
      have hle : v b ≤ substOp ρ hρ v a₀ := by
        rw [substOp_apply]; exact apply_le_sum_map hv_nn hb
      rw [hM_zero, ContinuousMap.coe_zero, Pi.zero_apply] at hle; linarith
    · exact hpos
  have hv_pos : ∀ a, 0 < v a := by
    obtain ⟨k, c, hc, hck⟩ := exists_pow_pos_of_isPrimitive hρ hprim hv_nn hv_ne
    intro a; have hle := hck a; rw [hMpow_v k, ContinuousMap.smul_apply, smul_eq_mul] at hle
    exact pos_of_mul_pos_right (hc.trans_le hle) (pow_nonneg hlam_pos.le k)
  have hv_nat : IsNaturalLengthFunction ρ lam v :=
    ⟨hlam_pos, hv_pos, fun a ↦ by
      simpa [substOp_apply] using congrArg (fun g : C(A, ℝ) ↦ g a) hv_eig⟩
  have hlam_eq : lam = gelfandRadius (substOp ρ hρ) := (hv_nat.gelfandRadius_substOp_eq hρ).symm
  refine ⟨hlam_eq, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_substOp_eq hρ hprim (hlam_eq ▸ hv_eig) hℓ
  have ha0 := ha₀; rw [ContinuousMap.smul_apply, smul_eq_mul] at ha0
  exact ⟨c, pos_of_mul_pos_left ha0 (hℓ.2.1 a₀).le, rfl⟩

end EigenvectorUniqueness

section SpectralResolution

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nontrivial A]

private lemma inv_one_sub_norm_le {E : Type*} [NormedRing E] [NormOneClass E] [CompleteSpace E]
    {x : E} (hx : ‖x‖ ≤ 1 / 2) :
    IsUnit (1 - x) ∧ ‖Ring.inverse (1 - x)‖ ≤ 2 := by
  have hu : IsUnit (1 - x) := isUnit_one_sub_of_norm_lt_one (hx.trans_lt (by norm_num))
  refine ⟨hu, ?_⟩
  obtain ⟨u, hu_eq⟩ := hu
  have hinv : ((u⁻¹ : Eˣ) : E) = Ring.inverse (1 - x) := by rw [← hu_eq, Ring.inverse_unit]
  have hid : ((u⁻¹ : Eˣ) : E) = 1 + ((u⁻¹ : Eˣ) : E) * x := by
    have hmul : ((u⁻¹ : Eˣ) : E) * (1 - x) = 1 := by rw [← hu_eq, Units.inv_mul]
    rw [mul_sub, mul_one] at hmul; exact eq_add_of_sub_eq hmul
  have hnorm : ‖((u⁻¹ : Eˣ) : E)‖ ≤ 1 + (1 / 2 : ℝ) * ‖((u⁻¹ : Eˣ) : E)‖ := by
    calc ‖((u⁻¹ : Eˣ) : E)‖ = ‖1 + ((u⁻¹ : Eˣ) : E) * x‖ := congrArg norm hid
      _ ≤ ‖(1 : E)‖ + ‖((u⁻¹ : Eˣ) : E) * x‖ := norm_add_le _ _
      _ ≤ 1 + ‖((u⁻¹ : Eˣ) : E)‖ * ‖x‖ := by rw [norm_one]; gcongr; exact norm_mul_le _ _
      _ ≤ 1 + ‖((u⁻¹ : Eˣ) : E)‖ * (1 / 2) := by gcongr
      _ = 1 + (1 / 2 : ℝ) * ‖((u⁻¹ : Eˣ) : E)‖ := by ring
  rw [← hinv]; linarith

private lemma geom_sum_operator {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (T : E) {t : ℝ} (ht : t ≠ 0) (N : ℕ) :
    (t • (1 : E) - T) * (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) =
      1 - (t⁻¹ • T) ^ N := by
  induction N with | zero => simp | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hinv_eq : t * (t ^ (N + 1))⁻¹ = (t ^ N)⁻¹ := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    rw [show (t • (1 : E) - T) * ((t ^ (N + 1))⁻¹ • (T ^ N)) =
        (t⁻¹ • T) ^ N - (t⁻¹ • T) ^ (N + 1) by
      rw [smul_pow, smul_pow, inv_pow, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm,
        smul_smul, hinv_eq, ← pow_succ', inv_pow]]; abel

private lemma tendsto_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {s : Finset ℕ} {f : ℕ → ι → E} {a : ℕ → E}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

omit [T2Space A] [Nontrivial A] in
private lemma continuous_eval_at (a : A) : Continuous (fun g : C(A, ℝ) ↦ g a) :=
  continuous_iff_continuousAt.mpr fun _ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun _ hy ↦
      (ContinuousMap.dist_apply_le_dist a).trans_lt hy⟩

private lemma tendsto_inv_smul_pow_zero {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (T : E) (hT : gelfandRadius T = 1) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun N : ℕ ↦ (t⁻¹ • T) ^ N) atTop (𝓝 0) := by
  have hgrad_lt : gelfandRadius (t⁻¹ • T) < (t⁻¹ + 1) / 2 := by
    rw [gelfandRadius_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), hT, mul_one]
    linarith [inv_lt_one_of_one_lt₀ ht]
  obtain ⟨C₀, _, hC₀⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (t⁻¹ • T) hgrad_lt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hC₀ <| by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by linarith [inv_lt_one_of_one_lt₀ ht])).const_mul C₀

omit [T2Space A] [Nontrivial A] in
private lemma essentialSpectralRadiusReal_normalized_lt_one {ρ : A → List A} (hρ : Continuous ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    (((gelfandRadius (substOp ρ hρ))⁻¹ •
      substOp ρ hρ).complexify).essentialSpectralRadiusReal < 1 :=
  ContinuousLinearMap.isQuasiCompactOperator_iff.mp hqc

omit [T2Space A] in
private lemma mem_resolventSet_gt_one {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) {t : ℝ} (ht : 1 < t) :
    (t : ℂ) ∈ resolventSet ℂ (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify) := by
  by_contra hnot
  have hle := ContinuousLinearMap.norm_le_gelfandRadius_of_mem_spectrum_complexify (hnot :
    (t : ℂ) ∈ spectrum ℂ (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify))
  rw [gelfandRadius_normalizedSubstOp ρ hρ hρ_ne, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hle; linarith

omit [T2Space A] in
private lemma mem_resolventSet_real_gt_one {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) {t : ℝ} (ht : 1 < t) :
    t ∈ resolventSet ℝ ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) := by
  have htℂ := mem_resolventSet_gt_one hρ hρ_ne ht
  by_contra hnot
  have hmem : t ∈ spectrum ℝ ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) := hnot
  rw [← ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff] at hmem
  exact (spectrum.mem_iff.mp hmem) htℂ

/-- `1` belongs to `spectrum ℂ T.complexify` for the normalized substitution operator `T`. -/
theorem one_mem_spectrum_complexify_normalizedSubstOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ [])
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    (1 : ℂ) ∈ spectrum ℂ (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify) := by
  have hnt₁ := nontrivial_complexification_continuousMap_real (A := A)
  have hnt₂ := nontrivial_end_complexification_continuousMap_real (A := A)
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have hess_one : T.complexify.essentialSpectralRadiusReal < 1 :=
    essentialSpectralRadiusReal_normalized_lt_one hρ hqc
  have hT_rad : gelfandRadius T = 1 := gelfandRadius_normalizedSubstOp ρ hρ hρ_ne
  obtain ⟨ζ, hζ_spec, hζ_nnnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T.complexify
  rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius, hT_rad,
    ENNReal.ofReal_one, ← ENNReal.coe_one, ENNReal.coe_inj] at hζ_nnnorm
  have hζ_norm : ‖ζ‖ = 1 := by simpa [coe_nnNorm] using congrArg NNReal.toReal hζ_nnnorm
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    ContinuousLinearMap.exists_eigenvector_of_essentialSpectralRadius_lt hζ_spec
      (hζ_norm.symm ▸ hess_one)
  let g : C(A, ℝ) := absComplexMap w
  have hg_ne : g ≠ 0 := absComplexMap_ne_zero hw_ne
  have hg_nn : ∀ a, 0 ≤ g a := absComplexMap_nonneg w
  have hg_le : ∀ a, g a ≤ T g a := absComplexMap_le_normalizedSubstOp hρ hρ_ne hζ_norm hw_eig
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  have hg_pow : ∀ n : ℕ, ∀ a : A, g a ≤ ((T ^ n) g) a := fun n ↦ by
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a; rw [pow_succ', mul_apply_eq_comp]
      exact (hg_le a).trans (normalizedSubstOp_pow_mono ρ hρ (inv_nonneg.mpr hr_pos.le) 1
        (by simpa using ih) a)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, 0 < g a₀ := by
    by_contra hno; push Not at hno
    exact hg_ne (ContinuousMap.ext fun a ↦ le_antisymm (hno a) (hg_nn a))
  by_contra h1_not
  have h1_real : (1 : ℝ) ∉ spectrum ℝ T :=
    (ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff T 1).not.mp h1_not
  have h1_unit : IsUnit ((1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not] at h1_real
    exact h1_real
  let R₁ : C(A, ℝ) →L[ℝ] C(A, ℝ) := Ring.inverse ((1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T)
  have hR₁_mul : ((1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T) * R₁ = 1 :=
    Ring.mul_inverse_cancel _ h1_unit
  have hmul_R₁ : R₁ * ((1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T) = 1 :=
    Ring.inverse_mul_cancel _ h1_unit
  let δ₁ : ℝ := 1 / (4 * (‖R₁‖ + 1))
  let δ₂ : ℝ := g a₀ / (16 * (‖R₁‖ + 1) * (‖g‖ + 1))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let t : ℝ := 1 + δ
  have ht_gt : 1 < t := by linarith
  have ht_ne : t ≠ 0 := by linarith
  have ht_sub : t - 1 = δ := by dsimp [t]; ring
  have hx_norm : ‖-((t - 1) • R₁)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), ht_sub]
    calc δ * ‖R₁‖ ≤ δ₁ * ‖R₁‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg R₁)
      _ ≤ (1 / (4 * (‖R₁‖ + 1))) * (‖R₁‖ + 1) := by gcongr; linarith
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨hinv_u, hinv_norm⟩ := inv_one_sub_norm_le hx_norm
  let M_inv : C(A, ℝ) →L[ℝ] C(A, ℝ) := Ring.inverse (1 + (t - 1) • R₁)
  let R_t : C(A, ℝ) →L[ℝ] C(A, ℝ) := M_inv * R₁
  have hM_mul : M_inv * ((1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) + (t - 1) • R₁) = 1 := by
    change Ring.inverse (1 + (t - 1) • R₁) * (1 + (t - 1) • R₁) = 1
    rw [show (1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) + (t - 1) • R₁ = 1 - -((t - 1) • R₁) from
      (sub_neg_eq_add _ _).symm]
    exact Ring.inverse_mul_cancel _ hinv_u
  have hR_t_left : R_t * (t • (1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T) = 1 := by
    have hsplit : t • (1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T =
        (1 - T) * (1 + (t - 1) • R₁) := by
      rw [mul_add, mul_one, mul_smul_comm, hR₁_mul, sub_smul, one_smul]; abel
    rw [hsplit, show R_t * ((1 - T) * (1 + (t - 1) • R₁)) =
        M_inv * ((R₁ * (1 - T)) * (1 + (t - 1) • R₁)) by simp only [R_t, mul_assoc],
      hmul_R₁, one_mul, hM_mul]
  have hR_t_norm : ‖R_t‖ ≤ 2 * ‖R₁‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (by change ‖Ring.inverse (1 + (t - 1) • R₁)‖ ≤ 2; rw [← sub_neg_eq_add]; exact hinv_norm)
    (norm_nonneg R₁))
  have hlim_op : Tendsto (fun N : ℕ ↦ ‖(t⁻¹ • T) ^ N‖) atTop (𝓝 0) :=
    (tendsto_inv_smul_pow_zero T hT_rad ht_gt).norm.trans (by simp)
  have hlim_t : Tendsto (fun N : ℕ ↦ t⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ht_gt)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 hlim_op).2 1 zero_lt_one)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 hlim_t).2 (1 / 2) (by norm_num))
  let N : ℕ := max N₁ N₂
  have hSN : (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) = R_t * (1 - (t⁻¹ • T) ^ N) := by
    calc (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n))
        = (R_t * (t • 1 - T)) * (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) := by
          rw [hR_t_left, one_mul]
      _ = R_t * (1 - (t⁻¹ • T) ^ N) := by rw [mul_assoc, geom_sum_operator T ht_ne N]
  have hsum_ge : (t - 1)⁻¹ / 2 ≤ ∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ := by
    have hgeom : (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹) =
        t⁻¹ * ∑ n ∈ Finset.range N, (t⁻¹) ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [inv_pow, pow_succ', mul_inv]
    have halg : t⁻¹ * ((t⁻¹ ^ N - 1) / (t⁻¹ - 1)) = (1 - t⁻¹ ^ N) / (t - 1) := by
      have hti : t⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr ht_gt.ne')
      field_simp [ht_ne, show t - 1 ≠ 0 by linarith, hti]
      rw [div_eq_iff (show 1 - t ≠ 0 by linarith)]; ring
    rw [hgeom, geom_sum_eq (inv_ne_one.mpr ht_gt.ne'), halg]
    calc (t - 1)⁻¹ / 2 = (1 / 2) / (t - 1) := by ring
      _ ≤ (1 - t⁻¹ ^ N) / (t - 1) :=
          div_le_div_of_nonneg_right (by linarith [hN₂ N (le_max_right _ _)]) (by linarith)
  have hlo : (t - 1)⁻¹ / 2 * g a₀ ≤ (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) g a₀ := by
    rw [sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_right hsum_ge ha₀.le).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hg_pow n a₀) (by positivity)
  have hhi : (∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) g a₀ ≤ 4 * ‖R₁‖ * ‖g‖ := by
    have hnorm_le : ‖(∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) g‖ ≤ 4 * ‖R₁‖ * ‖g‖ := by
      rw [hSN, mul_apply_eq_comp]
      calc ‖R_t ((1 - (t⁻¹ • T) ^ N) g)‖ ≤ ‖R_t‖ * ‖(1 - (t⁻¹ • T) ^ N) g‖ := R_t.le_opNorm _
        _ ≤ (2 * ‖R₁‖) * ((1 + 1) * ‖g‖) := by
          refine mul_le_mul hR_t_norm ((ContinuousLinearMap.le_opNorm _ g).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))) (norm_nonneg _) (by positivity)
          exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
            (hN₁ N (le_max_left _ _)).le)
        _ = 4 * ‖R₁‖ * ‖g‖ := by ring
    have hnc := ContinuousMap.norm_coe_le_norm
      ((∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)) g) a₀
    rw [Real.norm_eq_abs] at hnc; exact (le_abs_self _).trans (hnc.trans hnorm_le)
  have hcontr : 8 * ‖R₁‖ * ‖g‖ < (t - 1)⁻¹ * g a₀ := by
    rw [ht_sub, lt_inv_mul_iff₀ hδ_pos]
    calc δ * (8 * ‖R₁‖ * ‖g‖) ≤ δ₂ * (8 * ‖R₁‖ * ‖g‖) := by gcongr; exact min_le_right _ _
      _ ≤ (g a₀ / (16 * (‖R₁‖ + 1) * (‖g‖ + 1))) * (8 * (‖R₁‖ + 1) * (‖g‖ + 1)) := by
          gcongr <;> linarith [norm_nonneg R₁, norm_nonneg g]
      _ = g a₀ / 2 := by field_simp; ring
      _ < g a₀ := half_lt_self ha₀
  linarith

private lemma exists_sub_one_pow_eq_zero {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [FiniteDimensional ℂ M] {S : M →L[ℂ] M} (hspec : spectrum ℂ S = {1}) :
    ∃ ν : ℕ, 1 ≤ ν ∧ (S - 1) ^ ν = 0 ∧ (S - 1) ^ (ν - 1) ≠ 0 := by
  have hfin_pow : ∃ p : ℕ, (S - (1 : M →L[ℂ] M)) ^ p = 0 := by
    obtain ⟨p, hp⟩ := Module.End.exists_stable_genEigenspace_genEigenrange S.toLinearMap 1
    have hcompl := Module.End.isCompl_maxGenEigenspace_genEigenrange_top S.toLinearMap 1
    set R := Module.End.genEigenrange S.toLinearMap 1 ⊤
    have hR_bot : R = ⊥ := by
      by_contra hne
      have hntR : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hR_inv : ∀ x ∈ R, S.toLinearMap x ∈ R := fun x hx ↦
        (Module.End.genEigenrange_mem_invtSubmodule S.toLinearMap 1 ⊤) hx
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (S.toLinearMap.restrict hR_inv)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hSv : S (v : M) = μ • (v : M) := congrArg Subtype.val hv_mem
      have hμ1 : μ = 1 := Set.mem_singleton_iff.mp <| hspec ▸ by
        by_contra hnot
        have hres : μ ∈ resolventSet ℂ S := not_not.mp hnot
        obtain ⟨u, hu⟩ := hres
        have h1 := DFunLike.congr_fun u.inv_mul (v : M)
        simp only [mul_apply_eq_comp, hu, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
          one_apply_eq_self, hSv, sub_self, map_zero] at h1
        exact hv_ne (Subtype.ext h1.symm)
      rw [hμ1, one_smul] at hSv
      have hker : (S.toLinearMap - (1 : ℂ) • (1 : Module.End ℂ M)).restrict
          (Module.End.mapsTo_sub_smul_genEigenrange_top S.toLinearMap 1) v = 0 :=
        Subtype.ext (by change S (v : M) - (1 : ℂ) • (v : M) = 0; rw [hSv, one_smul, sub_self])
      exact hv_ne ((Module.End.bijective_restrict_sub_smul_genEigenrange_top
        S.toLinearMap 1).injective (hker.trans (map_zero _).symm))
    have htop : Module.End.maxGenEigenspace S.toLinearMap 1 = ⊤ := by
      have hcod := hcompl.codisjoint.eq_top; rwa [hR_bot, sup_bot_eq] at hcod
    have hgen_top : Module.End.genEigenspace S.toLinearMap 1 p = ⊤ := by rw [← hp.2.2.1, htop]
    have hcoe : ∀ k (x : M), ((S - (1 : M →L[ℂ] M)) ^ k) x =
        ((S.toLinearMap - (1 : Module.End ℂ M)) ^ k) x := fun k ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
    refine ⟨p, ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hmem := Module.End.mem_genEigenspace_nat.mp (hgen_top ▸ Submodule.mem_top : x ∈ _)
    rw [LinearMap.mem_ker, one_smul] at hmem; rw [hcoe p x, hmem]; rfl
  classical
  let ν : ℕ := Nat.find hfin_pow
  have hν_eq : (S - (1 : M →L[ℂ] M)) ^ ν = 0 := Nat.find_spec hfin_pow
  have hν_pos : 1 ≤ ν := by
    by_contra h0; have hν0 : ν = 0 := by omega
    rw [hν0, pow_zero] at hν_eq
    have hsub : Subsingleton (M →L[ℂ] M) := subsingleton_of_zero_eq_one hν_eq.symm
    have h1_mem : (1 : ℂ) ∈ spectrum ℂ S := hspec ▸ Set.mem_singleton 1
    exact (spectrum.mem_iff.mp h1_mem)
      ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  exact ⟨ν, hν_pos, hν_eq, Nat.find_min hfin_pow (by omega)⟩

omit [T2Space A] [Nontrivial A] in
private lemma resolvent_real_eq_complexify {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} {t : ℝ}
    (ht : t ∈ resolventSet ℝ T) :
    ((Ring.inverse (algebraMap ℝ (C(A, ℝ) →L[ℝ] C(A, ℝ)) t - T)).complexify) =
      (T.complexify.toLinearMap.toPMap ⊤).resolvent (t : ℂ) := by
  let R : C(A, ℝ) →L[ℝ] C(A, ℝ) := Ring.inverse (algebraMap ℝ _ t - T)
  have htℂ : (t : ℂ) ∈ resolventSet ℂ T.complexify := by
    by_contra hnot
    have hmem : (t : ℂ) ∈ spectrum ℂ T.complexify := hnot
    rw [ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff] at hmem
    exact (spectrum.mem_iff.mp hmem) ht
  rw [ContinuousLinearMap.resolvent_toPMap_top T.complexify htℂ]
  have h_alg : algebraMap ℂ (Complexification C(A, ℝ) →L[ℂ] Complexification C(A, ℝ)) (t : ℂ) -
      T.complexify = (algebraMap ℝ (C(A, ℝ) →L[ℝ] C(A, ℝ)) t - T).complexify := by
    apply ContinuousLinearMap.ext; intro x; ext a <;> simp [Algebra.algebraMap_eq_smul_one]
  have hunit : (algebraMap ℂ (Complexification C(A, ℝ) →L[ℂ] Complexification C(A, ℝ)) (t : ℂ) -
      T.complexify) * R.complexify = 1 := by
    rw [h_alg, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.complexify_comp,
      ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ ht,
      ContinuousLinearMap.one_def, ContinuousLinearMap.complexify_id,
      ← ContinuousLinearMap.one_def]
  obtain ⟨u, hu⟩ := htℂ
  change R.complexify = Ring.inverse (algebraMap ℂ _ (t : ℂ) - T.complexify)
  rw [← hu, Ring.inverse_unit]
  have h2 : (u : Complexification C(A, ℝ) →L[ℂ] Complexification C(A, ℝ)) * R.complexify = 1 :=
    hu ▸ hunit
  have h3 := congrArg (fun X ↦ ((u⁻¹ : _ˣ) : _ →L[ℂ] _) * X) h2
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using h3

private lemma nonneg_resolvent_real_of_gt_one {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) {t : ℝ} (ht : 1 < t) {f : C(A, ℝ)} (hf : ∀ a, 0 ≤ f a) (a : A) :
    0 ≤ (Ring.inverse (algebraMap ℝ (C(A, ℝ) →L[ℝ] C(A, ℝ)) t -
      ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ)) f) a := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  have ht_res : t ∈ resolventSet ℝ T := mem_resolventSet_real_gt_one hρ hρ_ne ht
  let R_t : C(A, ℝ) →L[ℝ] C(A, ℝ) := Ring.inverse (algebraMap ℝ _ t - T)
  let S : ℕ → C(A, ℝ) →L[ℝ] C(A, ℝ) := fun N ↦ ∑ n ∈ Finset.range N, (t ^ (n + 1))⁻¹ • (T ^ n)
  have hS_eq : ∀ N : ℕ, S N = R_t * (1 - (t⁻¹ • T) ^ N) := fun N ↦ by
    calc S N = (R_t * (t • 1 - T)) * S N := by
          rw [show t • (1 : C(A, ℝ) →L[ℝ] C(A, ℝ)) - T = algebraMap ℝ _ t - T from
            by rw [Algebra.algebraMap_eq_smul_one], Ring.inverse_mul_cancel _ ht_res, one_mul]
      _ = R_t * (1 - (t⁻¹ • T) ^ N) := by rw [mul_assoc, geom_sum_operator T (by linarith) N]
  have hlim_pow := tendsto_inv_smul_pow_zero T (gelfandRadius_normalizedSubstOp ρ hρ hρ_ne) ht
  have hlim_S : Tendsto (fun N : ℕ ↦ S N f) atTop (𝓝 (R_t f)) := by
    rw [show (fun N : ℕ ↦ S N f) = fun N ↦ R_t f - R_t (((t⁻¹ • T) ^ N) f) from
      funext fun N ↦ by rw [hS_eq N, mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]]
    have hcont := R_t.continuous.comp (ContinuousLinearMap.apply ℝ C(A, ℝ) f).continuous
    have h0 : Tendsto (fun N ↦ R_t (((t⁻¹ • T) ^ N) f)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_apply, map_zero] using
        (hcont.tendsto 0).comp hlim_pow
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine ge_of_tendsto (((continuous_eval_at a).tendsto _).comp hlim_S)
    (Eventually.of_forall fun N ↦ ?_)
  change 0 ≤ (S N f) a; dsimp only [S]
  rw [sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity)
    (normalizedSubstOp_pow_nonneg ρ hρ (inv_nonneg.mpr hr_pos.le) n hf a)

private lemma resolvent_range_proj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} {C : TauCeti.Contour.Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {1} C) (ν : ℕ)
    (hν : (LinearPMap.spectralPartOnRange hC - 1) ^ ν = 0) {z : ℂ} (hz1 : z ≠ 1)
    (hzR : z ∈ resolventSet ℂ T)
    (y : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    (T.toLinearMap.toPMap ⊤).resolvent z (y : E) =
      ((∑ j ∈ Finset.range ν, ((z - 1) ^ (j + 1))⁻¹ •
        (LinearPMap.spectralPartOnRange hC - 1) ^ j) y : E) := by
  let T₁ := LinearPMap.spectralPartOnRange hC
  let S := ∑ j ∈ Finset.range ν, ((z - 1) ^ (j + 1))⁻¹ • (T₁ - 1) ^ j
  have hmul : (z • (1 : _ →L[ℂ] _) - T₁) * S = 1 := by
    have hsplit : z • (1 : _ →L[ℂ] _) - T₁ = (z - 1) • 1 - (T₁ - 1) := by
      rw [sub_smul, one_smul]; abel
    rw [hsplit, Finset.mul_sum]
    have hteles : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        ((z - 1) • (1 : _ →L[ℂ] _) - (T₁ - 1)) * (((z - 1) ^ (j + 1))⁻¹ • (T₁ - 1) ^ j) =
        1 - ((z - 1) ^ n)⁻¹ • (T₁ - 1) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have hinv_eq : (z - 1) * ((z - 1) ^ (n + 1))⁻¹ = ((z - 1) ^ n)⁻¹ := by
          rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
        have hterm : ((z - 1) • (1 : _ →L[ℂ] _) - (T₁ - 1)) *
            (((z - 1) ^ (n + 1))⁻¹ • (T₁ - 1) ^ n) =
            ((z - 1) ^ n)⁻¹ • (T₁ - 1) ^ n - ((z - 1) ^ (n + 1))⁻¹ • (T₁ - 1) ^ (n + 1) := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, hinv_eq, ← pow_succ']
        rw [hterm]; abel
    rw [hteles ν, hν, smul_zero, sub_zero]
  have hT₁_S : z • (S y : E) - T (S y : E) = (y : E) := by
    have hcoe : (T₁ (S y) : E) = T (S y : E) := by
      rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
    have heq := DFunLike.congr_fun hmul y
    rw [mul_apply_eq_comp, one_apply_eq_self, sub_apply, smul_apply, one_apply_eq_self] at heq
    have heq' := congrArg Subtype.val heq
    rwa [Submodule.coe_sub, SetLike.val_smul, hcoe] at heq'
  rw [ContinuousLinearMap.resolvent_toPMap_top T hzR]
  obtain ⟨u, hu⟩ := hzR
  have hL : (algebraMap ℂ _ z - T) (S y : E) = (y : E) := by
    rwa [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self]
  change Ring.inverse (algebraMap ℂ _ z - T) (y : E) = (S y : E)
  rw [← hu, Ring.inverse_unit]
  have h3 := congrArg (fun L : E →L[ℂ] E ↦ L (S y : E)) u.inv_mul
  simp only [mul_apply_eq_comp, one_apply_eq_self, hu] at h3
  rw [← h3, hL]

private lemma tendsto_comp_clm_sandwich {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} {l : Filter ι} (L₁ : F →L[ℂ] G) (L₂ : E →L[ℂ] F)
    {M : ι → F →L[ℂ] F} {M₀ : F →L[ℂ] F} (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun t ↦ L₁.comp ((M t).comp L₂)) l (𝓝 (L₁.comp (M₀.comp L₂))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hM ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa only [zero_mul, mul_zero] using (hM.const_mul ‖L₁‖).mul_const ‖L₂‖)
  have heq : L₁.comp ((M t).comp L₂) - L₁.comp (M₀.comp L₂) = L₁.comp ((M t - M₀).comp L₂) := by
    ext x; simp
  rw [heq]
  exact ((L₁.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((M t - M₀).opNorm_comp_le L₂) (norm_nonneg L₁))).trans_eq (by ring)

end SpectralResolution

section WitnessStructures

private structure SubstSpectralWitness (A : Type*) [TopologicalSpace A] [CompactSpace A]
    (ρ : A → List A) (hρ : Continuous ρ) where
  u : C(A, ℝ)
  φ : StrongDual ℝ C(A, ℝ)
  P : C(A, ℝ) →L[ℝ] C(A, ℝ)
  hu_pos : ∀ a, 0 < u a
  hu_eig : substOp ρ hρ u = gelfandRadius (substOp ρ hρ) • u
  hφ1 : φ 1 = 1
  hφu : φ u = 1
  hφ_pos : ∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < φ f
  hφ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ
  hP_idem : P * P = P
  hP_apply : ∀ f : C(A, ℝ), P f = φ f • u
  hP_complexify : P.complexify =
    (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify.toLinearMap.toPMap
      ⊤).pointRieszProjection 1

private structure ResolventPoleData (A : Type*) [TopologicalSpace A] [CompactSpace A]
    (ρ : A → List A) (hρ : Continuous ρ) where
  C : TauCeti.Contour.Cycle
  hC : (((((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).toLinearMap.toPMap
    ⊤)).IsSpectralCycle {1} C
  ν : ℕ
  B_ℝ : C(A, ℝ) →L[ℝ] C(A, ℝ)
  hν_pos : 1 ≤ ν
  hB_ne : B_ℝ ≠ 0
  hB_nn : ∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → ∀ a, 0 ≤ (B_ℝ f) a
  hTB : ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) * B_ℝ = B_ℝ
  hBT : B_ℝ * ((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) = B_ℝ
  hν_eq : (LinearPMap.spectralPartOnRange hC - 1) ^ ν = 0
  hν_min : (LinearPMap.spectralPartOnRange hC - 1) ^ (ν - 1) ≠ 0
  hB_ℂ : B_ℝ.complexify =
    (LinearMap.range (((((gelfandRadius (substOp ρ hρ))⁻¹ •
      substOp ρ hρ).complexify).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL.comp
      (((LinearPMap.spectralPartOnRange hC - 1) ^ (ν - 1)).comp
        (((((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).toLinearMap.toPMap
          ⊤).rieszProjection C |>.codRestrict _ (fun x ↦ ⟨x, rfl⟩)))

end WitnessStructures

section SpectralResolutionWitness

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nontrivial A]

private lemma exists_substSpectralWitness_resolvent {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ [])
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    Nonempty (ResolventPoleData A ρ hρ) := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ T.complexify :=
    one_mem_spectrum_complexify_normalizedSubstOp hρ hρ_ne hqc
  have hess_one : T.complexify.essentialSpectralRadiusReal < 1 :=
    essentialSpectralRadiusReal_normalized_lt_one hρ hqc
  let A_T := T.complexify.toLinearMap.toPMap ⊤
  have hiso : A_T.IsIsolatedSpectralPoint 1 :=
    ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt h1_spec
      (by simpa using hess_one)
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  let P_C := A_T.rieszProjection C
  have hP₁_eq : A_T.pointRieszProjection 1 = P_C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  let M_C := LinearMap.range P_C.toLinearMap
  have hM_fin : FiniteDimensional ℂ M_C := by
    have h1 :=
      ContinuousLinearMap.finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt
        h1_spec (by simpa using hess_one)
    change FiniteDimensional ℂ (LinearMap.range (A_T.pointRieszProjection 1).toLinearMap) at h1
    rwa [hP₁_eq] at h1
  let T₁ : M_C →L[ℂ] M_C := LinearPMap.spectralPartOnRange hC
  obtain ⟨ν, hν_pos, hν_eq, hν_min⟩ :=
    exists_sub_one_pow_eq_zero (LinearPMap.spectrum_spectralPartOnRange hC)
  let N_C := LinearMap.ker P_C.toLinearMap
  have hcsN : CompleteSpace N_C := (LinearPMap.isClosed_ker_rieszProjection A_T C).completeSpace_coe
  let P_M : Complexification C(A, ℝ) →L[ℂ] M_C := P_C.codRestrict M_C fun x ↦ ⟨x, rfl⟩
  let Q_N : Complexification C(A, ℝ) →L[ℂ] N_C :=
    (1 - P_C).codRestrict N_C fun x ↦ by
      change P_C (x - P_C x) = 0; rw [map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
  let B_M : M_C →L[ℂ] M_C := (T₁ - 1) ^ (ν - 1)
  let B_ℂ : Complexification C(A, ℝ) →L[ℂ] Complexification C(A, ℝ) :=
    M_C.subtypeL.comp (B_M.comp P_M)
  have hB_ℂ_ne : B_ℂ ≠ 0 := by
    intro h0; apply hν_min; apply ContinuousLinearMap.ext; intro y
    have hy := DFunLike.congr_fun h0 (y : Complexification C(A, ℝ))
    have hPy : P_M (y : Complexification C(A, ℝ)) = y := Subtype.ext <| by
      obtain ⟨z, hz⟩ := y.2; change P_C (y : Complexification C(A, ℝ)) = _
      rw [← show P_C z = (y : Complexification C(A, ℝ)) from hz,
        LinearPMap.rieszProjection_apply_idem hC]
    change (B_M (P_M (y : Complexification C(A, ℝ))) : Complexification C(A, ℝ)) = 0 at hy
    rw [hPy] at hy; exact Subtype.ext <| show (B_M y : Complexification C(A, ℝ)) = 0 from hy
  let S_M (t : ℝ) : M_C →L[ℂ] M_C :=
    ((t : ℂ) - 1) ^ ν • (∑ j ∈ Finset.range ν, (((t : ℂ) - 1) ^ (j + 1))⁻¹ • (T₁ - 1) ^ j)
  have hlim_M : Tendsto S_M (𝓝[>] (1 : ℝ)) (𝓝 B_M) := by
    have hrew : S_M =ᶠ[𝓝[>] (1 : ℝ)]
        fun t : ℝ ↦ ∑ j ∈ Finset.range ν, ((t : ℂ) - 1) ^ (ν - 1 - j) • (T₁ - 1) ^ j := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htz : ((t : ℂ) - 1) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (ht : 1 < t)))
      dsimp only [S_M]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < ν := Finset.mem_range.mp hj
      rw [smul_smul]; conv_lhs => lhs; rw [show ν = (ν - 1 - j) + (j + 1) by omega, pow_add]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ htz), mul_one]
    refine Tendsto.congr' hrew.symm ?_
    have hsum_lim : Tendsto (fun t : ℝ ↦
          ∑ j ∈ Finset.range ν, ((t : ℂ) - 1) ^ (ν - 1 - j) • (T₁ - 1) ^ j)
        (𝓝[>] (1 : ℝ))
        (𝓝 (∑ j ∈ Finset.range ν, (if j = ν - 1 then (1 : ℂ) else 0) • (T₁ - 1) ^ j)) :=
      tendsto_finset_sum_aux fun j hj ↦ by
        have hj_lt : j < ν := Finset.mem_range.mp hj
        by_cases hjeq : j = ν - 1
        · subst hjeq; simp only [Nat.sub_self, pow_zero, ↓reduceIte]; exact tendsto_const_nhds
        · have h1 : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) ^ (ν - 1 - j)) (𝓝 (1 : ℝ))
              (𝓝 ((((1 : ℝ) : ℂ) - 1) ^ (ν - 1 - j))) :=
            ((Complex.continuous_ofReal.sub continuous_const).pow _).continuousAt.tendsto
          rw [Complex.ofReal_one, sub_self, zero_pow (by omega : ν - 1 - j ≠ 0)] at h1
          simpa [hjeq] using (h1.mono_left nhdsWithin_le_nhds).smul_const ((T₁ - 1) ^ j)
    have hsum_eq : (∑ j ∈ Finset.range ν, (if j = ν - 1 then (1 : ℂ) else 0) • (T₁ - 1) ^ j) =
        B_M := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range,
        show ν - 1 < ν by omega, ↓reduceIte, B_M]
    rwa [hsum_eq] at hsum_lim
  have hA_N_res : (1 : ℂ) ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).resolventSet := by
    by_contra hnot
    have hspec : (1 : ℂ) ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (LinearPMap.mem_spectrum_iff _ _).mpr hnot
    rw [LinearPMap.spectrum_spectralPartOnKer hC] at hspec; exact hspec.2 rfl
  let S_N (t : ℝ) : N_C →L[ℂ] N_C :=
    ((t : ℂ) - 1) ^ ν • (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).resolvent (t : ℂ)
  have hlim_N : Tendsto S_N (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    dsimp only [S_N, N_C, P_C]
    have hcont := (TauCeti.LinearPMap.analyticAt_resolvent hA_N_res).continuousAt
    have h1 : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) ^ ν) (𝓝 (1 : ℝ))
        (𝓝 ((((1 : ℝ) : ℂ) - 1) ^ ν)) :=
      ((Complex.continuous_ofReal.sub continuous_const).pow _).continuousAt.tendsto
    rw [Complex.ofReal_one, sub_self, zero_pow (by omega : ν ≠ 0)] at h1
    have hres_t := (hcont.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_one).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have hlim_prod := (h1.mono_left nhdsWithin_le_nhds).smul hres_t
    rw [zero_smul] at hlim_prod
    exact hlim_prod
  have hlim_res : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 B_ℂ) := by
    have hsplit : (fun t : ℝ ↦ ((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        fun t : ℝ ↦
          M_C.subtypeL.comp ((S_M t).comp P_M) + N_C.subtypeL.comp ((S_N t).comp Q_N) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htℂ := mem_resolventSet_gt_one hρ hρ_ne (ht : 1 < t)
      have ht1 : (t : ℂ) ≠ 1 := fun heq ↦ ne_of_gt (ht : 1 < t) (Complex.ofReal_eq_one.mp heq)
      have htA_T :=
        (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T.complexify (t : ℂ)).mpr htℂ
      apply ContinuousLinearMap.ext; intro x
      have hx_split : x = (P_M x : Complexification C(A, ℝ)) +
          (Q_N x : Complexification C(A, ℝ)) := by change x = P_C x + (x - P_C x); abel
      rw [smul_apply, add_apply]; conv_lhs =>
        rw [hx_split, map_add, resolvent_range_proj_eq hC ν hν_eq ht1 htℂ (P_M x),
          (LinearPMap.coe_resolvent_spectralPartOnKer_apply
            hC.isIn_resolventSet htA_T (Q_N x)).symm]
      simp only [S_M, S_N, T₁, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        smul_add]; rfl
    refine Tendsto.congr' hsplit.symm ?_
    have hsum := (tendsto_comp_clm_sandwich M_C.subtypeL P_M hlim_M).add
      (tendsto_comp_clm_sandwich N_C.subtypeL Q_N hlim_N)
    have h0 : N_C.subtypeL.comp ((0 : N_C →L[ℂ] N_C).comp Q_N) = 0 := by
      apply ContinuousLinearMap.ext; intro x; simp
    simpa only [h0, add_zero] using hsum
  let B_ℝ : C(A, ℝ) →L[ℝ] C(A, ℝ) :=
    (reCLM C(A, ℝ)).comp ((B_ℂ.restrictScalars ℝ).comp (ofRealLI C(A, ℝ)).toContinuousLinearMap)
  have hB_ℂ_eq : B_ℂ = B_ℝ.complexify := by
    rw [ContinuousLinearMap.eq_complexify_iff]; intro f
    have him : Tendsto (fun t : ℝ ↦ (((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ) (ofReal f)).im)
        (𝓝[>] (1 : ℝ)) (𝓝 (B_ℂ (ofReal f)).im) := by
      have h1 := ((imCLM C(A, ℝ)).continuous.tendsto (B_ℂ (ofReal f))).comp
        (((ContinuousLinearMap.apply ℂ _ (ofReal f)).continuous.tendsto B_ℂ).comp hlim_res)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply, imCLM_apply]
        using h1
    have him0 : (fun t : ℝ ↦ (((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ) (ofReal f)).im)
        =ᶠ[𝓝[>] (1 : ℝ)] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← resolvent_real_eq_complexify (mem_resolventSet_real_gt_one hρ hρ_ne ht),
        ContinuousLinearMap.complexify_ofReal,
        show ((t : ℂ) - 1) ^ ν = (((t - 1) ^ ν : ℝ) : ℂ) by push_cast; rfl,
        Complex.coe_smul, real_smul_im, ofReal_im, smul_zero]
    have him_z : (B_ℂ (ofReal f)).im = 0 :=
      tendsto_nhds_unique him (tendsto_const_nhds.congr' him0.symm)
    exact Complexification.ext (by simp [B_ℝ]) (by simp [him_z])
  have hB_ℝ_ne : B_ℝ ≠ 0 := fun h0 ↦ hB_ℂ_ne
    (by rw [hB_ℂ_eq, h0, ContinuousLinearMap.complexify_zero])
  have hB_ℝ_nonneg : ∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → ∀ a, 0 ≤ (B_ℝ f) a := fun f hf a ↦ by
    have hB_def : (B_ℂ (ofReal f)).re = B_ℝ f := by simp [B_ℝ]
    have h1 : Tendsto (fun t : ℝ ↦ (((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ) (ofReal f)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (B_ℝ f)) := by
      have h' := ((reCLM C(A, ℝ)).continuous.tendsto (B_ℂ (ofReal f))).comp
        (((ContinuousLinearMap.apply ℂ _ (ofReal f)).continuous.tendsto B_ℂ).comp hlim_res)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply, reCLM_apply,
        hB_def] using h'
    refine ge_of_tendsto (((continuous_eval_at a).tendsto _).comp h1) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ (((t : ℂ) - 1) ^ ν • A_T.resolvent (t : ℂ) (ofReal f)).re a
    rw [← resolvent_real_eq_complexify (mem_resolventSet_real_gt_one hρ hρ_ne ht),
      ContinuousLinearMap.complexify_ofReal,
      show ((t : ℂ) - 1) ^ ν = (((t - 1) ^ ν : ℝ) : ℂ) by push_cast; rfl,
      Complex.coe_smul, real_smul_re, ofReal_re, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt ht)) ν)
      (nonneg_resolvent_real_of_gt_one hρ hρ_ne ht hf a)
  have hTB_ℂ : T.complexify * B_ℂ = B_ℂ := by
    apply ContinuousLinearMap.ext; intro x
    have hx0 := congrArg (fun L : M_C →L[ℂ] M_C ↦ (L (P_M x) : Complexification C(A, ℝ)))
      (show (T₁ - 1) * B_M = 0 by
        dsimp only [B_M]; rw [← pow_succ', Nat.sub_add_cancel hν_pos, hν_eq])
    have hcoe : (T₁ (B_M (P_M x)) : Complexification C(A, ℝ)) =
        T.complexify (B_M (P_M x) : Complexification C(A, ℝ)) := by
      rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
    change T.complexify (B_M (P_M x) : Complexification C(A, ℝ)) = _; rw [← hcoe]
    exact sub_eq_zero.mp (by
      change (((T₁ - 1) (B_M (P_M x)) : M_C) : Complexification C(A, ℝ)) = 0; simpa using hx0)
  have hBT_ℂ : B_ℂ * T.complexify = B_ℂ := by
    apply ContinuousLinearMap.ext; intro x
    have hcomm : P_C (A_T ⟨x, Submodule.mem_top⟩) = A_T ⟨P_C x, Submodule.mem_top⟩ :=
      LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩
    have hPM : P_M (T.complexify x) = T₁ (P_M x) := Subtype.ext <| by
      change P_C (A_T ⟨x, Submodule.mem_top⟩) = (T₁ (P_M x) : Complexification C(A, ℝ))
      rw [LinearPMap.coe_spectralPartOnRange_apply]; exact hcomm
    have hx0 := DFunLike.congr_fun
      (show B_M * (T₁ - 1) = 0 by
        dsimp only [B_M]; rw [← pow_succ, Nat.sub_add_cancel hν_pos, hν_eq]) (P_M x)
    rw [mul_apply_eq_comp, zero_apply] at hx0
    have hsub_val : B_M (P_M (T.complexify x)) - B_M (P_M x) = 0 := by
      rw [← ContinuousLinearMap.map_sub, ← show (T₁ - 1) (P_M x) = P_M (T.complexify x) - P_M x
        from by rw [sub_apply, one_apply_eq_self, hPM]]
      exact hx0
    exact congrArg Subtype.val (sub_eq_zero.mp hsub_val)
  have hTB_ℝ : T * B_ℝ = B_ℝ := by
    rw [← (ContinuousLinearMap.complexifyₗᵢ C(A, ℝ) C(A, ℝ)).injective.eq_iff,
      ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexifyₗᵢ_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.complexify_comp,
      ← ContinuousLinearMap.mul_def, ← hB_ℂ_eq]; exact hTB_ℂ
  have hBT_ℝ : B_ℝ * T = B_ℝ := by
    rw [← (ContinuousLinearMap.complexifyₗᵢ C(A, ℝ) C(A, ℝ)).injective.eq_iff,
      ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexifyₗᵢ_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.complexify_comp,
      ← ContinuousLinearMap.mul_def, ← hB_ℂ_eq]; exact hBT_ℂ
  exact ⟨⟨C, hC, ν, B_ℝ, hν_pos, hB_ℝ_ne, hB_ℝ_nonneg, hTB_ℝ, hBT_ℝ, hν_eq, hν_min, hB_ℂ_eq.symm⟩⟩

private lemma exists_substSpectralWitness {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    Nonempty (SubstSpectralWitness A ρ hρ) := by
  obtain ⟨d⟩ := exists_substSpectralWitness_resolvent hρ hρ_ne hqc
  let C := d.C; have hC := d.hC; let ν := d.ν; let B_ℝ := d.B_ℝ
  have hν_pos := d.hν_pos; have hB_ℝ_ne := d.hB_ne; have hB_ℝ_nonneg := d.hB_nn
  have hTB_ℝ := d.hTB; have hBT_ℝ := d.hBT; have hν_min := d.hν_min; have hB_ℂ_eq := d.hB_ℂ
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  let A_T := T.complexify.toLinearMap.toPMap ⊤
  have hiso : A_T.IsIsolatedSpectralPoint 1 :=
    ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt
      (one_mem_spectrum_complexify_normalizedSubstOp hρ hρ_ne hqc)
      (by simpa only [norm_one] using
        (show T.complexify.essentialSpectralRadiusReal < 1 from
          essentialSpectralRadiusReal_normalized_lt_one hρ hqc))
  let P_C := A_T.rieszProjection C
  have hP₁_eq : A_T.pointRieszProjection 1 = P_C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  let M_C := LinearMap.range P_C.toLinearMap
  let T₁ : M_C →L[ℂ] M_C := LinearPMap.spectralPartOnRange hC
  let P_M : Complexification C(A, ℝ) →L[ℂ] M_C := P_C.codRestrict M_C fun x ↦ ⟨x, rfl⟩
  let u : C(A, ℝ) := B_ℝ 1
  have hu_nn : ∀ a, 0 ≤ u a := hB_ℝ_nonneg 1 fun _ ↦ zero_le_one
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hB_ℝ_ne; ext f a
    have h1 := hB_ℝ_nonneg (‖f‖ • (1 : C(A, ℝ)) - f)
      (fun b ↦ sub_nonneg.mpr (by simpa using f.apply_le_norm b)) a
    have h2 := hB_ℝ_nonneg (f - (-‖f‖) • (1 : C(A, ℝ)))
      (fun b ↦ sub_nonneg.mpr (by simpa using f.neg_norm_le_apply b)) a
    simp only [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at h1 h2
    have hu0a : B_ℝ 1 a = 0 := congrArg (fun g : C(A, ℝ) ↦ g a) hu0
    rw [hu0a] at h1 h2
    change d.B_ℝ f a = 0; linarith
  have hTu : T u = u := by change (T * B_ℝ) 1 = B_ℝ 1; rw [hTB_ℝ]
  have hMu : substOp ρ hρ u = r • u := by
    have h := congrArg (r • ·) hTu; simpa [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'] using h
  have hMpow_u : ∀ k : ℕ, (substOp ρ hρ ^ k) u = r ^ k • u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hMu, smul_smul, ← pow_succ]
  have hu_pos : ∀ a, 0 < u a := by
    obtain ⟨k, c, hc, hck⟩ := exists_pow_pos_of_isPrimitive hρ hprim hu_nn hu_ne
    intro a; have hle := hck a; rw [hMpow_u k, ContinuousMap.smul_apply, smul_eq_mul] at hle
    exact pos_of_mul_pos_right (hc.trans_le hle) (pow_nonneg hr_pos.le k)
  obtain ⟨a_min, _, ha_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
  let u_min : ℝ := u a_min; have hu_min_pos : 0 < u_min := hu_pos a_min
  have hT_pow_bound : ∀ (n : ℕ) (f : C(A, ℝ)), ‖(T ^ n) f‖ ≤ (‖f‖ / u_min) * ‖u‖ := fun n f ↦ by
    have hTn_u : (T ^ n) u = u := by
      induction n with | zero => simp | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hTu]
    have h1 := normalizedSubstOp_pow_mono ρ hρ (inv_nonneg.mpr hr_pos.le) n
      (f := f) (g := (‖f‖ / u_min) • u) (fun a ↦ by
        have hmul := mul_le_mul_of_nonneg_left (ha_min (Set.mem_univ a))
          (div_nonneg (norm_nonneg f) hu_min_pos.le)
        change ‖f‖ / u_min * u_min ≤ ((‖f‖ / u_min) • u) a at hmul
        rw [div_mul_cancel₀ _ hu_min_pos.ne'] at hmul; exact (f.apply_le_norm a).trans hmul)
    have h2 := normalizedSubstOp_pow_mono ρ hρ (inv_nonneg.mpr hr_pos.le) n
      (f := -(‖f‖ / u_min) • u) (g := f) (fun a ↦ by
        have := f.neg_norm_le_apply a
        have hmul := mul_le_mul_of_nonneg_left (ha_min (Set.mem_univ a))
          (div_nonneg (norm_nonneg f) hu_min_pos.le)
        rw [div_mul_cancel₀ _ hu_min_pos.ne'] at hmul
        change -(‖f‖ / u_min) * u a ≤ f a; linarith)
    rw [ContinuousMap.norm_le _ (by positivity)]; intro a; have h1a := h1 a; have h2a := h2 a
    change (((T ^ n) f) a) ≤ (((T ^ n) ((‖f‖ / u_min) • u)) a) at h1a
    change (((T ^ n) (-(‖f‖ / u_min) • u)) a) ≤ (((T ^ n) f) a) at h2a
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hTn_u] at h1a
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hTn_u] at h2a
    have hunn := (hu_pos a).le; have hle_norm := u.apply_le_norm a
    have hpos_coef : 0 ≤ ‖f‖ / u_min := div_nonneg (norm_nonneg f) hu_min_pos.le
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
  have hν_one : ν = 1 := by
    by_contra hne; have hν2 : 2 ≤ ν := by omega
    let v_ℂ : Complexification C(A, ℝ) := M_C.subtypeL (((T₁ - 1) ^ (ν - 2)) (P_M (ofReal 1)))
    have hv_eq : (T.complexify - 1) v_ℂ = ofReal u := by
      have h1 : (T₁ - 1) (((T₁ - 1) ^ (ν - 2)) (P_M (ofReal 1))) =
          ((T₁ - 1) ^ (ν - 1)) (P_M (ofReal 1)) := by
        rw [← mul_apply_eq_comp, ← pow_succ', show (ν - 2) + 1 = ν - 1 by omega]
      have h2 : (((T₁ - 1) ^ (ν - 1)) (P_M (ofReal 1)) : Complexification C(A, ℝ)) = ofReal u := by
        simpa only [ContinuousLinearMap.complexify_ofReal, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply] using (DFunLike.congr_fun hB_ℂ_eq (ofReal 1)).symm
      rw [← h2, ← h1]
      change T.complexify v_ℂ - v_ℂ = (T₁ (((T₁ - 1) ^ (ν - 2)) (P_M (ofReal 1))) :
        Complexification C(A, ℝ)) - v_ℂ
      rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
    let v : C(A, ℝ) := v_ℂ.re
    have hTv : T v = v + u := by
      have hre := congrArg re hv_eq
      rw [sub_apply, one_apply_eq_self, sub_re, ContinuousLinearMap.complexify_apply_re,
        ofReal_re] at hre
      rw [add_comm]; exact eq_add_of_sub_eq hre
    have hTn_v : ∀ n : ℕ, (T ^ n) v = v + (n : ℝ) • u := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hTv, hTu,
          Nat.cast_succ, add_smul, one_smul]; abel
    obtain ⟨n, hn⟩ := exists_nat_gt (((‖v‖ / u_min) * ‖u‖ + ‖v‖) / ‖u‖)
    have h_gt := (div_lt_iff₀ (norm_pos_iff.mpr hu_ne)).mp hn
    have h_le : (n : ℝ) * ‖u‖ ≤ (‖v‖ / u_min) * ‖u‖ + ‖v‖ := by
      calc (n : ℝ) * ‖u‖ = ‖(n : ℝ) • u‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
        _ = ‖(T ^ n) v - v‖ := congrArg norm (eq_sub_of_add_eq' (hTn_v n).symm)
        _ ≤ ‖(T ^ n) v‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ (‖v‖ / u_min) * ‖u‖ + ‖v‖ := by gcongr; exact hT_pow_bound n v
    linarith
  have hB_eq_P₁ : B_ℝ.complexify = A_T.pointRieszProjection 1 := by
    rw [hB_ℂ_eq, hP₁_eq]; apply ContinuousLinearMap.ext; intro x
    change ((((T₁ - 1) ^ (ν - 1)) (P_M x)) : Complexification C(A, ℝ)) = P_C x
    rw [hν_one, Nat.sub_self, pow_zero]; rfl
  have hB_idem_ℝ : B_ℝ * B_ℝ = B_ℝ := by
    rw [← (ContinuousLinearMap.complexifyₗᵢ C(A, ℝ) C(A, ℝ)).injective.eq_iff,
      ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexifyₗᵢ_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.complexify_comp, hB_eq_P₁]
    exact LinearPMap.pointRieszProjection_mul_self hiso
  have hu_nat : IsNaturalLengthFunction ρ r u :=
    ⟨hr_pos, hu_pos, fun a ↦ by simpa [substOp_apply] using congrArg (fun g : C(A, ℝ) ↦ g a) hMu⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  let eval_a₀ : C(A, ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f a₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun f ↦ by simpa using f.norm_coe_le_norm a₀)
  let φ : StrongDual ℝ C(A, ℝ) := ((u a₀)⁻¹ • eval_a₀).comp B_ℝ
  have hB_apply : ∀ f : C(A, ℝ), B_ℝ f = φ f • u := fun f ↦ by
    have hMf : substOp ρ hρ (B_ℝ f) = r • B_ℝ f := by
      have h := congrArg (r • ·) (show T (B_ℝ f) = B_ℝ f by change (T * B_ℝ) f = B_ℝ f; rw [hTB_ℝ])
      simpa [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'] using h
    obtain ⟨c, hc⟩ := exists_smul_eq_of_substOp_eq hρ hprim hMf hu_nat
    have hφf : φ f = c := by
      have hc0 := congrArg (fun g : C(A, ℝ) ↦ g a₀) hc
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at hc0
      change (u a₀)⁻¹ * B_ℝ f a₀ = c; rw [hc0]; field_simp [(hu_pos a₀).ne']
    rw [hc, hφf]
  have hφ_of_eq : ∀ {g : C(A, ℝ)}, B_ℝ g = u → φ g = 1 := fun {g} hg ↦ by
    have h1a := congrArg (fun h : C(A, ℝ) ↦ h a₀) (hg ▸ hB_apply g)
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at h1a
    exact mul_left_cancel₀ (hu_pos a₀).ne' (by linarith)
  have hφ1 : φ 1 = 1 := hφ_of_eq rfl
  have hφu : φ u = 1 := hφ_of_eq (by change (B_ℝ * B_ℝ) 1 = B_ℝ 1; rw [hB_idem_ℝ])
  have hφ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = r • φ := by
    ext f; rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul]
    have hBTfa := congrArg (fun g : C(A, ℝ) ↦ g a₀) <|
      (hB_apply (T f) ▸ hB_apply f ▸ show B_ℝ (T f) = B_ℝ f by
        change (B_ℝ * T) f = B_ℝ f; rw [hBT_ℝ])
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at hBTfa
    rw [show substOp ρ hρ f = r • T f by simp [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'],
      map_smul, smul_eq_mul, mul_right_cancel₀ (hu_pos a₀).ne' hBTfa]
  have hφ_pos : ∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < φ f := fun f hf hf_ne ↦ by
    obtain ⟨k, c, hc, hck⟩ := exists_pow_pos_of_isPrimitive hρ hprim hf hf_ne
    have hTpow_ge : ∀ a, (r ^ k)⁻¹ * c ≤ ((T ^ k) f) a := fun a ↦ by
      rw [smul_pow, inv_pow, smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hck a) (by positivity)
    have hB_le : (((r ^ k)⁻¹ * c) • u) a₀ ≤ B_ℝ ((T ^ k) f) a₀ := by
      have h0 := hB_ℝ_nonneg ((T ^ k) f - ((r ^ k)⁻¹ * c) • (1 : C(A, ℝ)))
        (fun a ↦ sub_nonneg.mpr (by simpa using hTpow_ge a)) a₀
      rw [map_sub, map_smul, ContinuousMap.sub_apply, sub_nonneg] at h0; exact h0
    have hBTk : B_ℝ ((T ^ k) f) = B_ℝ f := by
      clear hck hTpow_ge hB_le; induction k with | zero => simp | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact (show B_ℝ (T ((T ^ k) f)) = B_ℝ ((T ^ k) f) by
          change (B_ℝ * T) ((T ^ k) f) = B_ℝ ((T ^ k) f); rw [hBT_ℝ]).trans ih
    rw [hBTk, hB_apply f, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      smul_eq_mul] at hB_le
    have hcoef : (r ^ k)⁻¹ * c ≤ φ f := by
      by_contra hlt; push Not at hlt; have := mul_lt_mul_of_pos_right hlt (hu_pos a₀); linarith
    exact lt_of_lt_of_le (by positivity) hcoef
  exact ⟨⟨u, φ, B_ℝ, hu_pos, hMu, hφ1, hφu, hφ_pos, hφ_eig, hB_idem_ℝ, hB_apply, hB_eq_P₁⟩⟩

end SpectralResolutionWitness

section PublicSpectralTheory

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nontrivial A]

/-- Existence of a natural length function `ℓ` for a primitive quasicompact substitution `ρ`
with scaling factor `gelfandRadius (substOp ρ hρ)`. -/
theorem exists_isNaturalLengthFunction_substOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    ∃ ℓ : C(A, ℝ), IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ := by
  obtain ⟨w⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  exact ⟨w.u, lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne), w.hu_pos,
    fun a ↦ by simpa [substOp_apply] using congrArg (fun g : C(A, ℝ) ↦ g a) w.hu_eig⟩

/-- Existence of a strictly positive normalized dual eigenvector `φ` for `substOp ρ hρ` with
eigenvalue `gelfandRadius (substOp ρ hρ)`. -/
theorem exists_strictly_pos_dual_eigenvector_substOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    ∃ φ : StrongDual ℝ C(A, ℝ), φ 1 = 1 ∧
      (∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < φ f) ∧
      ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ :=
  let ⟨w⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  ⟨w.φ, w.hφ1, w.hφ_pos, w.hφ_eig⟩

/-- Unit-circle peripheral spectrum triviality: `1` is the sole point in
`spectrum ℂ T.complexify` with modulus `≥ 1`. -/
theorem peripheralSpectrum_complexify_normalizedSubstOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    spectrum ℂ (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify) ∩
        {z : ℂ | 1 ≤ ‖z‖} = {1} := by
  obtain ⟨sw⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have hT_rad : gelfandRadius T = 1 := gelfandRadius_normalizedSubstOp ρ hρ hρ_ne
  have hess_one : T.complexify.essentialSpectralRadiusReal < 1 := by
    change (((gelfandRadius (substOp ρ hρ))⁻¹ •
      substOp ρ hρ).complexify).essentialSpectralRadiusReal < 1
    exact ContinuousLinearMap.isQuasiCompactOperator_iff.mp hqc
  ext ζ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hζ_spec, hζ_ge⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hζ_le : ‖ζ‖ ≤ 1 := by
      simpa [hT_rad] using ContinuousLinearMap.norm_le_gelfandRadius_of_mem_spectrum_complexify
        (T := T) hζ_spec
    have hζ_norm : ‖ζ‖ = 1 := le_antisymm hζ_le hζ_ge
    obtain ⟨w, hw_ne, hw_eig⟩ :=
      ContinuousLinearMap.exists_eigenvector_of_essentialSpectralRadius_lt hζ_spec
        (hζ_norm.symm ▸ hess_one)
    let g : C(A, ℝ) := absComplexMap w
    have hg_ne : g ≠ 0 := absComplexMap_ne_zero hw_ne
    have hg_nn : ∀ a, 0 ≤ g a := absComplexMap_nonneg w
    have hg_le : ∀ a, g a ≤ T g a := absComplexMap_le_normalizedSubstOp hρ hρ_ne hζ_norm hw_eig
    have hφ_Tg : sw.φ (T g) = sw.φ g := by
      have h1 := congrArg (fun ψ : StrongDual ℝ C(A, ℝ) ↦ ψ g) sw.hφ_eig
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_eq_mul, show substOp ρ hρ g = r • T g by
          simp [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'], map_smul, smul_eq_mul] at h1
      exact mul_left_cancel₀ hr_pos.ne' h1
    have hTg_eq : T g = g := by
      by_contra hne
      have hpos := sw.hφ_pos (T g - g) (fun a ↦ sub_nonneg.mpr (hg_le a)) (sub_ne_zero.mpr hne)
      rw [map_sub, hφ_Tg, sub_self] at hpos; exact lt_irrefl 0 hpos
    have hMg_eq : substOp ρ hρ g = r • g := by
      simpa [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'] using congrArg (r • ·) hTg_eq
    have hsw_nat : IsNaturalLengthFunction ρ r sw.u :=
      ⟨hr_pos, sw.hu_pos, fun a ↦ by
        simpa [substOp_apply] using congrArg (fun f : C(A, ℝ) ↦ f a) sw.hu_eig⟩
    obtain ⟨c, hc_pos, hc_eq⟩ :=
      (exists_unique_scaling_of_nonneg_eigenvector_substOp hρ hρ_ne hprim hg_ne hg_nn hMg_eq).2
        sw.u hsw_nat
    have hg_pos : ∀ a, 0 < g a := fun a ↦ by
      rw [hc_eq, ContinuousMap.smul_apply, smul_eq_mul]; exact mul_pos hc_pos (sw.hu_pos a)
    let θ : A → ℂ := fun a ↦ coordComplex w a / (g a : ℂ)
    have hθ_cont : Continuous θ :=
      (continuous_coordComplex w).div (Complex.continuous_ofReal.comp g.continuous)
        fun a ↦ Complex.ofReal_ne_zero.mpr (hg_pos a).ne'
    have hθ_norm : ∀ a : A, ‖θ a‖ = 1 := fun a ↦ by
      dsimp only [θ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hg_pos a).le,
        ← absComplexMap_apply w a, div_self (hg_pos a).ne']
    have hθ_step : ∀ a : A, ∀ b ∈ ρ a, θ b = ζ * θ a := fun a b hb ↦ by
      have hsum_w : (r⁻¹ : ℂ) * ((ρ a).map (coordComplex w)).sum = ζ * (g a : ℂ) * θ a := by
        calc (r⁻¹ : ℂ) * ((ρ a).map (coordComplex w)).sum
            = coordComplex (T.complexify w) a := by
              rw [ContinuousLinearMap.complexify_smul, smul_apply, coordComplex_smul,
                coordComplex_complexify_substOp, Complex.ofReal_inv]
          _ = ζ * ((g a : ℂ) * θ a) := by
              rw [hw_eig, coordComplex_smul]
              congr 1; simp [θ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hg_pos a).ne')]
          _ = ζ * (g a : ℂ) * θ a := by ring
      have hsum_g : r⁻¹ * ((ρ a).map g).sum = g a := by
        simpa [T, substOp_apply] using congrArg (fun f : C(A, ℝ) ↦ f a) hTg_eq
      let z₀ : ℂ := (ζ * θ a)⁻¹
      have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀, hζ_norm, hθ_norm a]
      have hzero_c : ((ρ a).map fun x ↦ ((r⁻¹ * g x : ℝ) : ℂ) * (1 - z₀ * θ x)).sum = 0 := by
        have hmap_sub : ∀ l : List A,
            (l.map fun x ↦ ((r⁻¹ * g x : ℝ) : ℂ) * (1 - z₀ * θ x)).sum =
            ((l.map fun x ↦ ((r⁻¹ * g x : ℝ) : ℂ)).sum) -
              z₀ * (r⁻¹ : ℂ) * ((l.map fun x ↦ ((g x : ℝ) : ℂ) * θ x).sum) := fun l ↦ by
          induction l with | nil => simp | cons _ _ ih =>
            simp only [List.map_cons, List.sum_cons]; rw [ih]; push_cast; ring
        have h1 : ∀ l : List A, (l.map fun x ↦ ((r⁻¹ * g x : ℝ) : ℂ)).sum =
            ((r⁻¹ * (l.map g).sum : ℝ) : ℂ) := fun l ↦ by
          induction l with | nil => simp | cons _ _ ih =>
            simp only [List.map_cons, List.sum_cons]; rw [ih]; push_cast; ring
        have hw_c : ((ρ a).map fun x ↦ ((g x : ℝ) : ℂ) * θ x).sum =
            ((ρ a).map (coordComplex w)).sum :=
          congrArg List.sum <| List.map_congr_left fun x _ ↦ by
            simp [θ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hg_pos x).ne')]
        rw [hmap_sub, h1 (ρ a), congrArg (fun x : ℝ ↦ (x : ℂ)) hsum_g, hw_c,
          mul_assoc z₀ (r⁻¹ : ℂ) _, hsum_w]
        have hζne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
        have hθne : θ a ≠ 0 := norm_pos_iff.mp (by rw [hθ_norm a]; exact zero_lt_one)
        rw [show z₀ * (ζ * (g a : ℂ) * θ a) = (g a : ℂ) from by
          dsimp only [z₀]; field_simp [hζne, hθne], sub_self]
      have hre_sum : ((ρ a).map fun x ↦ (r⁻¹ * g x) * (1 - (z₀ * θ x).re)).sum = 0 := by
        have hre := congrArg Complex.re hzero_c; rw [(sum_map_complex_re_im (ρ a) _).1] at hre
        simpa only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.sub_re, Complex.one_re] using hre
      have hterm_nn : ∀ x : A, 0 ≤ (r⁻¹ * g x) * (1 - (z₀ * θ x).re) := fun x ↦
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hr_pos.le) (hg_pos x).le) <| by
          have hle1 := Complex.re_le_norm (z₀ * θ x)
          rw [norm_mul, hz₀_norm, hθ_norm x, mul_one] at hle1; linarith
      have hre_one : (z₀ * θ b).re = 1 := by
        have hle0 := apply_le_sum_map (f := fun x ↦ (r⁻¹ * g x) * (1 - (z₀ * θ x).re)) hterm_nn hb
        rw [hre_sum] at hle0
        have hpos_coeff : 0 < r⁻¹ * g b := mul_pos (inv_pos.mpr hr_pos) (hg_pos b)
        have hle1 := Complex.re_le_norm (z₀ * θ b)
        rw [norm_mul, hz₀_norm, hθ_norm b, mul_one] at hle1; nlinarith
      have him_zero : (z₀ * θ b).im = 0 := by
        have hsq := congrArg (· ^ 2) (show ‖z₀ * θ b‖ = 1 by
          rw [norm_mul, hz₀_norm, hθ_norm b, mul_one])
        rw [Complex.sq_norm, Complex.normSq_apply, hre_one, one_pow] at hsq
        nlinarith [sq_nonneg (z₀ * θ b).im]
      have hζne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hθne : θ a ≠ 0 := norm_pos_iff.mp (by rw [hθ_norm a]; exact zero_lt_one)
      have hz_one : z₀ * θ b = 1 := Complex.ext hre_one him_zero
      have hmul_z₀ := congrArg ((ζ * θ a) * ·) hz_one
      dsimp only [z₀] at hmul_z₀
      rwa [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hζne hθne), one_mul, mul_one] at hmul_z₀
    have hθ_iter : ∀ (k : ℕ) (a : A), ∀ b ∈ substIter ρ k a, θ b = ζ ^ k * θ a := fun k ↦ by
      induction k with
      | zero => intro a b hb; simp only [substIter_zero, List.mem_singleton] at hb; simp [hb]
      | succ k ih =>
        intro a b hb; rw [substIter_succ, List.mem_flatMap] at hb
        obtain ⟨c, hca, hbc⟩ := hb; rw [hθ_step c b hbc, ih a c hca, pow_succ']; ring
    by_contra hζ_ne
    have hδ_pos : 0 < ‖ζ - 1‖ / 3 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)]
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    obtain ⟨k, hk⟩ := hprim {b : A | ‖θ b - θ a₀‖ < ‖ζ - 1‖ / 3}
      (isOpen_lt (hθ_cont.sub continuous_const).norm continuous_const) ⟨a₀, by simpa using hδ_pos⟩
    obtain ⟨b₁, hb₁U, hb₁⟩ := hk a₀
    obtain ⟨a₁, ha₁⟩ := List.exists_mem_of_ne_nil (ρ a₀) (hρ_ne a₀)
    obtain ⟨b₂, hb₂U, hb₂⟩ := hk a₁
    have hb₂_succ : b₂ ∈ substIter ρ (k + 1) a₀ := by
      rw [show k + 1 = 1 + k by omega, substIter_add, List.mem_flatMap]
      exact ⟨a₁, by simpa [substIter_one] using ha₁, hb₂⟩
    have h1 : ‖ζ ^ k - 1‖ < ‖ζ - 1‖ / 3 := by
      change ‖θ b₁ - θ a₀‖ < ‖ζ - 1‖ / 3 at hb₁U
      simpa only [hθ_iter k a₀ b₁ hb₁, ← sub_one_mul, norm_mul, hθ_norm a₀, mul_one] using hb₁U
    have h2 : ‖ζ ^ (k + 1) - 1‖ < ‖ζ - 1‖ / 3 := by
      change ‖θ b₂ - θ a₀‖ < ‖ζ - 1‖ / 3 at hb₂U
      simpa only [hθ_iter (k + 1) a₀ b₂ hb₂_succ, ← sub_one_mul, norm_mul, hθ_norm a₀,
        mul_one] using hb₂U
    have hdiff : ‖ζ - 1‖ = ‖ζ ^ (k + 1) - ζ ^ k‖ := by
      rw [pow_succ', ← sub_one_mul, norm_mul, norm_pow, hζ_norm, one_pow, mul_one]
    have htri : ‖ζ ^ (k + 1) - ζ ^ k‖ ≤ ‖ζ ^ (k + 1) - 1‖ + ‖ζ ^ k - 1‖ := by
      simpa only [show ζ ^ (k + 1) - ζ ^ k = (ζ ^ (k + 1) - 1) - (ζ ^ k - 1) by ring] using
        norm_sub_le (ζ ^ (k + 1) - 1) (ζ ^ k - 1)
    linarith
  · subst h
    exact ⟨one_mem_spectrum_complexify_normalizedSubstOp hρ hρ_ne hqc, by norm_num⟩

private lemma exists_spectral_gap_aux {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    (sw : SubstSpectralWitness A ρ hρ) :
    ∃ r_in : ℝ, 0 ≤ r_in ∧ r_in < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : C(A, ℝ)),
      ‖(((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) ^ n) f - sw.φ f • sw.u‖ ≤
        C * r_in ^ n * ‖f‖ := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have hess_one : T.complexify.essentialSpectralRadiusReal < 1 :=
    essentialSpectralRadiusReal_normalized_lt_one hρ hqc
  let r_mid : ℝ := (T.complexify.essentialSpectralRadiusReal + 1) / 2
  have hr_mid_gt : T.complexify.essentialSpectralRadiusReal < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt : r_mid < 1 := by dsimp [r_mid]; linarith
  have hfin := T.complexify.finite_spectrum_inter_gt_essentialSpectralRadius hr_mid_gt
  let S₁ : Finset ℂ := hfin.toFinset.erase 1
  have hper := peripheralSpectrum_complexify_normalizedSubstOp hρ hρ_ne hprim hqc
  have hS₁_lt : ∀ z ∈ S₁, ‖z‖ < 1 := fun z hz ↦ by
    have hmem := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hz)
    by_contra hge; push Not at hge
    exact Finset.ne_of_mem_erase hz (Set.mem_singleton_iff.mp (hper ▸ ⟨hmem.1, hge⟩))
  classical
  let ρ₀ : ℝ := if hS : S₁.Nonempty then (max r_mid (S₁.sup' hS norm) + 1) / 2 else (r_mid + 1) / 2
  have hρ₀_gt_mid : r_mid < ρ₀ := by
    dsimp [ρ₀]; split_ifs with hS
    · linarith [le_max_left r_mid (S₁.sup' hS norm), (Finset.sup'_lt_iff hS).mpr hS₁_lt]
    · linarith
  have hρ₀_gt : T.complexify.essentialSpectralRadiusReal < ρ₀ := hr_mid_gt.trans hρ₀_gt_mid
  have hρ₀_lt : ρ₀ < 1 := by
    dsimp [ρ₀]; split_ifs with hS
    · linarith [max_lt hr_mid_lt ((Finset.sup'_lt_iff hS).mpr hS₁_lt)]
    · linarith
  have hspec_outer : spectrum ℂ T.complexify ∩ {z : ℂ | ρ₀ < ‖z‖} = {1} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzS, hz_gt⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne1
      have hz_S₁ : z ∈ S₁ :=
        Finset.mem_erase.mpr ⟨hne1, hfin.mem_toFinset.mpr ⟨hzS, hρ₀_gt_mid.trans hz_gt⟩⟩
      have hne : S₁.Nonempty := ⟨z, hz_S₁⟩
      have hρ₀_ge : S₁.sup' hne norm < ρ₀ := by
        dsimp [ρ₀]; rw [dite_eq_left hne]
        linarith [le_max_right r_mid (S₁.sup' hne norm),
          max_lt hr_mid_lt ((Finset.sup'_lt_iff hne).mpr hS₁_lt)]
      linarith [Finset.le_sup' norm hz_S₁]
    · subst h; exact ⟨one_mem_spectrum_complexify_normalizedSubstOp hρ hρ_ne hqc,
        by simpa using hρ₀_lt⟩
  have houter_eq : T.complexify.outerRieszProjection ρ₀ = sw.P.complexify := by
    rw [ContinuousLinearMap.outerRieszProjection_eq_sum T.complexify hρ₀_gt]
    have htoFin : (T.complexify.finite_spectrum_inter_gt_essentialSpectralRadius hρ₀_gt).toFinset =
        {1} := by ext z; simp [hspec_outer]
    rw [htoFin, Finset.sum_singleton, sw.hP_complexify]
  let r_in : ℝ := (ρ₀ + 1) / 2
  have hr_in_nn : 0 ≤ r_in := by
    dsimp [r_in]; linarith [T.complexify.essentialSpectralRadiusReal_nonneg, hρ₀_gt]
  have hr_in_lt : r_in < 1 := by dsimp [r_in]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ContinuousLinearMap.exists_norm_pow_innerSpectralPart_le
    T.complexify hρ₀_gt (r := r_in) ((ContinuousLinearMap.gelfandRadius_innerSpectralPart_le
      T.complexify hρ₀_gt).trans_lt (by dsimp [r_in]; linarith [hρ₀_lt]))
  let C : ℝ := C₀ * (1 + ‖sw.P‖)
  refine ⟨r_in, hr_in_nn, hr_in_lt, C, mul_pos hC₀_pos (by linarith [norm_nonneg sw.P]),
    fun n f ↦ ?_⟩
  have hTP : T * sw.P = sw.P := by
    ext g a; change T (sw.P g) a = sw.P g a
    have hTu : T sw.u = sw.u := by
      simpa [T, r, smul_smul, inv_mul_cancel₀ hr_pos.ne'] using congrArg (r⁻¹ • ·) sw.hu_eig
    rw [sw.hP_apply g, map_smul, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hTu]; rfl
  have hTnP : ∀ m : ℕ, (T ^ m) (sw.P f) = sw.P f := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]; exact DFunLike.congr_fun hTP f
  let g : C(A, ℝ) := f - sw.P f
  have hdiff_eq : (T ^ n) f - sw.φ f • sw.u = (T ^ n) g := by
    rw [← sw.hP_apply f]; dsimp [g]; rw [map_sub, hTnP n]
  let z : Complexification C(A, ℝ) := ofReal g
  have hz_ker : z ∈ LinearMap.ker (T.complexify.outerRieszProjection ρ₀).toLinearMap := by
    rw [houter_eq]; change sw.P.complexify (ofReal (f - sw.P f)) = 0
    rw [ContinuousLinearMap.complexify_ofReal, map_sub]
    have hPP : sw.P (sw.P f) = sw.P f := by change (sw.P * sw.P) f = sw.P f; rw [sw.hP_idem]
    rw [hPP, sub_self, ofReal_zero]
  have hpow_z : ((T.complexify.innerSpectralPart ρ₀ hρ₀_gt ^ n) ⟨z, hz_ker⟩ :
      Complexification C(A, ℝ)) = ofReal ((T ^ n) g) := by
    have hcoe : ∀ m : ℕ, (((T.complexify.innerSpectralPart ρ₀ hρ₀_gt) ^ m) ⟨z, hz_ker⟩ :
          Complexification C(A, ℝ)) = (T.complexify ^ m) z := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          ContinuousLinearMap.coe_innerSpectralPart_apply, ih]
    rw [hcoe n, ← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_ofReal]
  have hz_norm : ‖z‖ ≤ (1 + ‖sw.P‖) * ‖f‖ := by
    dsimp [z, g]; rw [norm_ofReal]
    calc ‖f - sw.P f‖ ≤ ‖f‖ + ‖sw.P f‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖sw.P‖ * ‖f‖ := by gcongr; exact sw.P.le_opNorm f
      _ = (1 + ‖sw.P‖) * ‖f‖ := by ring
  calc ‖(T ^ n) f - sw.φ f • sw.u‖ = ‖(T ^ n) g‖ := congrArg norm hdiff_eq
    _ = ‖((T.complexify.innerSpectralPart ρ₀ hρ₀_gt ^ n) ⟨z, hz_ker⟩ :
          Complexification C(A, ℝ))‖ := by rw [hpow_z, norm_ofReal]
    _ ≤ ‖(T.complexify.innerSpectralPart ρ₀ hρ₀_gt) ^ n‖ * ‖z‖ :=
          ((T.complexify.innerSpectralPart ρ₀ hρ₀_gt) ^ n).le_opNorm ⟨z, hz_ker⟩
    _ ≤ (C₀ * r_in ^ n) * ((1 + ‖sw.P‖) * ‖f‖) :=
          mul_le_mul (hC₀ n) hz_norm (norm_nonneg _) (mul_nonneg hC₀_pos.le (pow_nonneg hr_in_nn n))
    _ = C * r_in ^ n * ‖f‖ := by dsimp [C]; ring

/-- Uniqueness of the `gelfandRadius`-eigenfunctional of `substOp ρ hρ` up to scaling by `ψ 1`. -/
theorem eq_smul_of_precomp_substOp_eq {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {φ ψ : StrongDual ℝ C(A, ℝ)} (hφ1 : φ 1 = 1)
    (hφ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ)
    (hψ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) ψ = gelfandRadius (substOp ρ hρ) • ψ) :
    ∀ f : C(A, ℝ), ψ f = ψ 1 * φ f := by
  obtain ⟨sw⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  obtain ⟨r_in, hr_in_nn, hr_in_lt, C, _, hC⟩ := exists_spectral_gap_aux hρ hρ_ne hprim hqc sw
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  have hT_inv : ∀ (χ : StrongDual ℝ C(A, ℝ)),
      ContinuousLinearMap.precomp ℝ (substOp ρ hρ) χ = r • χ →
      ∀ (n : ℕ) (f : C(A, ℝ)), χ ((T ^ n) f) = χ f := fun χ hχ n ↦ by
    have h1 : ∀ f : C(A, ℝ), χ (T f) = χ f := fun f ↦ by
      have hf := DFunLike.congr_fun hχ f
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, smul_apply,
        smul_eq_mul, show substOp ρ hρ f = r • T f by
          simp [T, smul_smul, mul_inv_cancel₀ hr_pos.ne'], map_smul, smul_eq_mul] at hf
      exact mul_left_cancel₀ hr_pos.ne' hf
    induction n with
    | zero => intro _; simp
    | succ n ih => intro f; rw [pow_succ', mul_apply_eq_comp, h1, ih]
  have hlim : ∀ (χ : StrongDual ℝ C(A, ℝ)),
      ContinuousLinearMap.precomp ℝ (substOp ρ hρ) χ = r • χ →
      ∀ f : C(A, ℝ), χ f = χ 1 * sw.φ f := fun χ hχ f ↦ by
    have htend_conv : ∀ g : C(A, ℝ), Tendsto (fun n : ℕ ↦ (T ^ n) g) atTop (𝓝 (sw.φ g • sw.u)) :=
      fun g ↦ (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hC n g) <| by simpa only [mul_zero, zero_mul] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_in_nn hr_in_lt).const_mul C).mul_const ‖g‖)
    have hval : ∀ g : C(A, ℝ), χ g = sw.φ g * χ sw.u := fun g ↦ by
      have ht := (χ.continuous.tendsto _).comp (htend_conv g)
      rw [show (⇑χ ∘ fun n : ℕ ↦ (T ^ n) g) = fun _ ↦ χ g from
        funext fun n ↦ hT_inv χ hχ n g] at ht
      simpa [map_smul, smul_eq_mul] using (tendsto_nhds_unique ht tendsto_const_nhds).symm
    have h1eq : χ 1 = χ sw.u := by have h := hval 1; rwa [sw.hφ1, one_mul] at h
    rw [hval f, ← h1eq, mul_comm]
  intro f; rw [hlim ψ hψ_eig f, hlim φ hφ_eig f, hφ1, one_mul]

/-- Exponential convergence of normalized powers `T ^ n f` toward `(φ f / φ ℓ) • ℓ` in `C(A, ℝ)`. -/
theorem norm_pow_normalizedSubstOp_sub_smul_le {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {ℓ : C(A, ℝ)} (hℓ : IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ)
    {φ : StrongDual ℝ C(A, ℝ)} (hφ1 : φ 1 = 1)
    (hφ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ) :
    ∃ r_in : ℝ, 0 ≤ r_in ∧ r_in < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : C(A, ℝ)),
      ‖(((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) ^ n) f - (φ f / φ ℓ) • ℓ‖ ≤
        C * r_in ^ n * ‖f‖ := by
  obtain ⟨sw⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    exact (hℓ.2.1 a₀).ne' (by simpa using congrArg (fun g : C(A, ℝ) ↦ g a₀) h0)
  have hsw_nat : IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) sw.u :=
    ⟨lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne), sw.hu_pos,
      fun a ↦ by simpa [substOp_apply] using congrArg (fun g : C(A, ℝ) ↦ g a) sw.hu_eig⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := (exists_unique_scaling_of_nonneg_eigenvector_substOp hρ hρ_ne hprim
    hℓ_ne (fun a ↦ (hℓ.2.1 a).le) (hℓ.substOp_eq hρ)).2 sw.u hsw_nat
  have hφ_eq : ∀ f : C(A, ℝ), φ f = sw.φ f := fun f ↦ by
    simpa [hφ1] using eq_smul_of_precomp_substOp_eq hρ hρ_ne hprim hqc sw.hφ1 sw.hφ_eig hφ_eig f
  have hφℓ_eq : φ ℓ = c := by rw [hφ_eq ℓ, hc_eq, map_smul, smul_eq_mul, sw.hφu, mul_one]
  have hsmul_eq : ∀ f : C(A, ℝ), (φ f / φ ℓ) • ℓ = sw.φ f • sw.u := fun f ↦ by
    rw [hφ_eq f, hφℓ_eq, hc_eq, smul_smul, div_mul_cancel₀ _ hc_pos.ne']
  simpa only [hsmul_eq] using exists_spectral_gap_aux hρ hρ_ne hprim hqc sw

/-- Joint Schaefer–Perron–Frobenius spectral package yielding normalized `ℓ` and `φ` with
`φ 1 = 1`, `φ ℓ = 1`, and geometric convergence `‖T ^ n f - φ f • ℓ‖ ≤ C * r_in ^ n * ‖f‖`. -/
theorem exists_spectral_pair_substOp {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    ∃ (ℓ : C(A, ℝ)) (φ : StrongDual ℝ C(A, ℝ)),
      IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ ∧
      φ 1 = 1 ∧ φ ℓ = 1 ∧ (∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < φ f) ∧
      ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ ∧
      ∃ r_in : ℝ, 0 ≤ r_in ∧ r_in < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : C(A, ℝ)),
        ‖(((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) ^ n) f - φ f • ℓ‖ ≤
          C * r_in ^ n * ‖f‖ := by
  obtain ⟨sw⟩ := exists_substSpectralWitness hρ hρ_ne hprim hqc
  exact ⟨sw.u, sw.φ, ⟨lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne),
    sw.hu_pos, fun a ↦ by simpa [substOp_apply] using congrArg (fun g : C(A, ℝ) ↦ g a) sw.hu_eig⟩,
    sw.hφ1, sw.hφu, sw.hφ_pos, sw.hφ_eig, exists_spectral_gap_aux hρ hρ_ne hprim hqc sw⟩

end PublicSpectralTheory
end SymbolicDynamics.FullShift
