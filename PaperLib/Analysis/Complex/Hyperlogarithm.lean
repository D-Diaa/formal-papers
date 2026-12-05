module

public import PaperLib.Analysis.Complex.UnipotentMonodromy
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.Perm.Fin

/-!
# Antisymmetric Hyperlogarithms on Punctured Planes

Logarithmic `1`-forms `dz / (z - σ_k)` on `ℂ \ Σ`, period nondegeneracy and linear independence
for distinct punctures, injectivity of iterated integrals on `ℂ \ Σ`, exterior-to-tensor
antisymmetrization, antisymmetric hyperlogarithms `AI_Σ^m` (`m = 1, 2, 3`, nonvanishing,
permutation equivariance), and web pullback identifications along holomorphic maps `Y → ℂ \ Σ_i`.

## Main declarations

* `Complex.antisymPureTensor`, `Complex.exteriorToTensorPower`,
  `Complex.exteriorToTensorPower_ιMulti`, `Complex.exteriorToTensorPower_map`,
  `Complex.exteriorToTensorPower_injective`
* `Complex.hyperlogFormSpace`, `Complex.hyperlogFormSpace_def`,
  `Complex.dlogOnPuncturedPlane_mem_hyperlogFormSpace`, `Complex.mem_hyperlogFormSpace_iff`
* `Complex.exists_lasso_loop_dlog`, `Complex.hyperlogFormSpace_periodNondegenerate`,
  `Complex.linearIndependent_dlogOnPuncturedPlane`, `Complex.hyperlogFormBasis`,
  `Complex.finrank_hyperlogFormSpace`
* `Complex.hyperlogGerm_injective`, `Complex.hyperlogPureWedge`,
  `Complex.antisymHyperlogTensor`, `Complex.antisymHyperlogLocal`, `Complex.antisymHyperlog`,
  `Complex.antisymHyperlog_ne_zero`, `Complex.antisymHyperlog_perm`
* `Complex.antisymHyperlogLocal_one_eq_log`, `Complex.antisymHyperlog_one_eq_log`,
  `Complex.hasDerivAt_antisymHyperlogLocal_two`, `Complex.antisymHyperlogLocal_two_eq_integral`,
  `Complex.antisymHyperlogLocal_three_eq`
* `Complex.webPullbackFormSpace`, `Complex.isClosedForm_of_mem_webPullbackFormSpace`,
  `Complex.wedgeZero_of_mem_webPullbackFormSpace`, `Complex.webPullbackPureWedge`,
  `Complex.mem_subTensorSpace_webPullback`,
  `Complex.iteratedIntegralLocal_webPullback_eventuallyEq`,
  `Complex.iteratedIntegralGerm_webPullback_eq_comp`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff DirectSum Interval Manifold TensorProduct

noncomputable section

namespace Complex

private lemma ite_then {P : Prop} [Decidable P] {α : Type*} {a b : α} (hp : P) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma dite_then {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : α} (hp : P) :
    (if h : P then a h else b) = a hp := by split_ifs; rfl

private lemma contDiff_seg (c d : ℂ) : ContDiff ℝ 1 (fun t : ℝ ↦ c + (t : ℂ) * (d - c)) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.of_le le_top).smul contDiff_const)

private lemma hasDerivAt_seg (y₀ z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y₀ + (s : ℂ) * (z - y₀)) (z - y₀) t := by
  simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (z - y₀)).const_add y₀

/-! ### Exterior-to-tensor antisymmetrization -/

section ExteriorToTensor

/-- Antisymmetrized pure tensor `(w!)⁻¹ • ∑ ν, sgn(ν) • tprod (v ∘ ν)` in `⨂[ℂ]^w M`. -/
def antisymPureTensor {M : Type*} [AddCommGroup M] [Module ℂ M] {w : ℕ} (v : Fin w → M) :
    ⨂[ℂ]^w M :=
  ((w.factorial : ℂ)⁻¹) • ∑ ν : Equiv.Perm (Fin w),
    ((Equiv.Perm.sign ν : ℤ) : ℂ) • PiTensorProduct.tprod ℂ (v ∘ ν)

/-- Antisymmetrization embedding `(⋀[ℂ]^w M) →ₗ[ℂ] ⨂[ℂ]^w M` normalized by `(w!)⁻¹`. -/
def exteriorToTensorPower (M : Type*) [AddCommGroup M] [Module ℂ M] (w : ℕ) :
    (⋀[ℂ]^w M) →ₗ[ℂ] ⨂[ℂ]^w M :=
  ((w.factorial : ℂ)⁻¹) • exteriorPower.toTensorPower ℂ M w

/-- Definitional unfolding of `exteriorToTensorPower`. -/
theorem exteriorToTensorPower_def (M : Type*) [AddCommGroup M] [Module ℂ M] (w : ℕ) :
    exteriorToTensorPower M w = ((w.factorial : ℂ)⁻¹) • exteriorPower.toTensorPower ℂ M w := rfl

@[simp]
theorem exteriorToTensorPower_ιMulti (M : Type*) [AddCommGroup M] [Module ℂ M] (w : ℕ)
    (v : Fin w → M) :
    exteriorToTensorPower M w (exteriorPower.ιMulti ℂ w v) = antisymPureTensor v := by
  simp only [exteriorToTensorPower, LinearMap.smul_apply, exteriorPower.toTensorPower_apply_ιMulti,
    antisymPureTensor, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]; rfl

/-- Naturality of `exteriorToTensorPower` with respect to `ℂ`-linear maps. -/
theorem exteriorToTensorPower_map {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) (w : ℕ) :
    (PiTensorProduct.map fun _ : Fin w ↦ f) ∘ₗ exteriorToTensorPower M w =
      exteriorToTensorPower N w ∘ₗ exteriorPower.map w f := by
  apply exteriorPower.linearMap_ext; ext v
  simp [exteriorPower.map_apply_ιMulti, antisymPureTensor, map_smul, map_sum,
    PiTensorProduct.map_tprod]; rfl

/-- The antisymmetrization map `exteriorToTensorPower M w` is injective. -/
theorem exteriorToTensorPower_injective (M : Type*) [AddCommGroup M] [Module ℂ M] (w : ℕ) :
    Function.Injective (exteriorToTensorPower M w) := by
  let q : (⨂[ℂ]^w M) →ₗ[ℂ] ⋀[ℂ]^w M :=
    PiTensorProduct.lift (exteriorPower.ιMulti ℂ w).toMultilinearMap
  refine Function.LeftInverse.injective (g := q) fun x ↦ ?_
  have hx : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ w)) :=
    (exteriorPower.ιMulti_span ℂ w M).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hx' =>
    rcases hx' with ⟨v, rfl⟩
    rw [exteriorToTensorPower_ιMulti, antisymPureTensor, map_smul, map_sum]
    have hterm (ν : Equiv.Perm (Fin w)) :
        q (((Equiv.Perm.sign ν : ℤ) : ℂ) • PiTensorProduct.tprod ℂ (v ∘ ν)) =
          exteriorPower.ιMulti ℂ w v := by
      rw [map_smul]; dsimp only [q]; rw [PiTensorProduct.lift.tprod]
      change ((Equiv.Perm.sign ν : ℤ) : ℂ) • (exteriorPower.ιMulti ℂ w) (v ∘ ν) = _
      rw [(exteriorPower.ιMulti ℂ w).map_perm v ν, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
        smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
        one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos w).ne' : (w.factorial : ℂ) ≠ 0),
      one_smul]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c _ _ ha => rw [map_smul, map_smul, ha]

private lemma map_antisymPureTensor {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) {w : ℕ} (v : Fin w → M) :
    (PiTensorProduct.map fun _ : Fin w ↦ f) (antisymPureTensor v) =
      ((w.factorial : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin w),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) • PiTensorProduct.tprod ℂ (fun k ↦ f (v (τ k))) := by
  rw [antisymPureTensor, map_smul, map_sum]; congr 1
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_smul, PiTensorProduct.map_tprod]; rfl

private lemma directSum_of_tprod_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    {n m : ℕ} (h : n = m) (g : Fin n → M) (f : Fin m → M)
    (hgf : ∀ i : Fin n, g i = f ⟨i, h ▸ i.2⟩) :
    DirectSum.of (fun w ↦ ⨂[ℂ]^w M) n (PiTensorProduct.tprod ℂ g) =
      DirectSum.of (fun w ↦ ⨂[ℂ]^w M) m (PiTensorProduct.tprod ℂ f) := by
  subst h; congr 1; exact congrArg (PiTensorProduct.tprod ℂ) (funext hgf)

end ExteriorToTensor

/-! ### Logarithmic form spaces on `ℂ \ Σ` -/

section HyperlogFormSpace

/-- The `ℂ`-subspace of `HolomorphicOneForm ℂ (puncturedPlaneOpens σ)` spanned by
`dlogOnPuncturedPlane σ`. -/
def hyperlogFormSpace {m : ℕ} (σ : Fin m → ℂ) :
    Submodule ℂ (HolomorphicOneForm ℂ (puncturedPlaneOpens σ)) :=
  Submodule.span ℂ (Set.range (dlogOnPuncturedPlane σ))

/-- Definitional unfolding of `hyperlogFormSpace`. -/
theorem hyperlogFormSpace_def {m : ℕ} (σ : Fin m → ℂ) :
    hyperlogFormSpace σ = Submodule.span ℂ (Set.range (dlogOnPuncturedPlane σ)) := rfl

@[simp]
theorem dlogOnPuncturedPlane_mem_hyperlogFormSpace {m : ℕ} (σ : Fin m → ℂ) (k : Fin m) :
    dlogOnPuncturedPlane σ k ∈ hyperlogFormSpace σ := Submodule.subset_span ⟨k, rfl⟩

/-- Elements of `hyperlogFormSpace σ` are `ℂ`-linear combinations of `dlogOnPuncturedPlane σ`. -/
theorem mem_hyperlogFormSpace_iff {m : ℕ} (σ : Fin m → ℂ)
    (η : HolomorphicOneForm ℂ (puncturedPlaneOpens σ)) :
    η ∈ hyperlogFormSpace σ ↔
      ∃ c : Fin m → ℂ, η = ∑ k : Fin m, c k • dlogOnPuncturedPlane σ k := by
  rw [hyperlogFormSpace_def, Submodule.mem_span_range_iff_exists_fun]; simp only [eq_comm (a := η)]

/-- The punctured plane `puncturedPlaneOpens σ` is nonempty for any `σ : Fin m → ℂ`. -/
theorem puncturedPlaneOpens_nonempty {m : ℕ} (σ : Fin m → ℂ) :
    Nonempty (puncturedPlaneOpens σ) :=
  let ⟨z, hz⟩ := (Set.finite_range σ).infinite_compl.nonempty; ⟨⟨z, hz⟩⟩

/-- Every logarithmic `1`-form `dlogOnPuncturedPlane σ k` is closed. -/
theorem dlogOnPuncturedPlane_isClosedForm {m : ℕ} (σ : Fin m → ℂ) (k : Fin m) :
    IsClosedForm (dlogOnPuncturedPlane σ k) := isClosedForm_of_finrank_le_one (by simp) _

/-- Any two logarithmic `1`-forms on `puncturedPlaneOpens σ` satisfy `WedgeZero`. -/
theorem dlogOnPuncturedPlane_wedgeZero {m : ℕ} (σ : Fin m → ℂ) (k₁ k₂ : Fin m) :
    WedgeZero (dlogOnPuncturedPlane σ k₁) (dlogOnPuncturedPlane σ k₂) :=
  wedgeZero_of_finrank_le_one (by simp) _ _

private lemma dlog_list_isClosedForm {m : ℕ} (σ : Fin m → ℂ) (ws : List (Fin m)) :
    ∀ η ∈ ws.map (dlogOnPuncturedPlane σ), IsClosedForm η := fun _ hη ↦
  let ⟨k, _, hk⟩ := List.mem_map.mp hη; hk ▸ dlogOnPuncturedPlane_isClosedForm σ k

private lemma dlog_list_wedgeZero {m : ℕ} (σ : Fin m → ℂ) (ws : List (Fin m)) :
    (ws.map (dlogOnPuncturedPlane σ)).Pairwise WedgeZero := by
  rw [List.pairwise_iff_get]; intro _ _ _; exact wedgeZero_of_finrank_le_one (by simp) _ _

end HyperlogFormSpace

/-! ### Part (i): Period nondegeneracy, linear independence, and basis -/

section PeriodNondegeneracy

private lemma contMDiffOn_puncturedPlaneOpens {m : ℕ} (σ : Fin m → ℂ)
    {δ : ℝ → puncturedPlaneOpens σ} {a b : ℝ}
    (hδ : ContDiffOn ℝ 1 (Subtype.val ∘ δ) (Icc a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 δ (Icc a b) := fun t ht ↦ by
  rw [contMDiffWithinAt_iff]
  refine ⟨(continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hδ.continuousOn) _))
    t ht, ?_⟩
  rw [show (↑(extChartAt 𝓘(ℝ, ℂ) (δ t)) ∘ δ ∘ ↑(extChartAt 𝓘(ℝ, ℝ) t).symm) = Subtype.val ∘ δ from
    funext fun s ↦ puncturedPlaneOpens_extChartAt_apply σ (δ t) (δ s)]
  simpa using hδ.contDiffWithinAt ht

private lemma pathPullback_puncturedPlaneOpens {m : ℕ} (σ : Fin m → ℂ)
    {γ : ℝ → puncturedPlaneOpens σ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) (k : Fin m) :
    pathPullback γ (dlogOnPuncturedPlane σ k) t =
      ((γ t).1 - σ k)⁻¹ * deriv (fun s ↦ (γ s).1) t := by
  rw [pathPullback_eq_inChartAt (γ t) (dlogOnPuncturedPlane σ k) hγ (mem_extChartAt_source _),
    puncturedPlaneOpens_extChartAt_apply, dlogOnPuncturedPlane_inChartAt σ k (γ t) (γ t).2]; rfl

private lemma exists_avoiding_midpoint {m : ℕ} (σ : Fin m → ℂ) {a b : ℂ}
    (ha : a ∈ (puncturedPlaneOpens σ : Set ℂ)) (hb : b ∈ (puncturedPlaneOpens σ : Set ℂ))
    (hab : a ≠ b) : ∃ w : ℂ,
      (∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * (w - a) ∈ (puncturedPlaneOpens σ : Set ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, w + (t : ℂ) * (b - w) ∈ (puncturedPlaneOpens σ : Set ℂ)) := by
  let w (θ : ℝ) : ℂ := (1 / 2 : ℂ) * (a + b) + (θ : ℂ) * I * (b - a)
  let bad₁ (k : Fin m) : ℝ := ((σ k - a) / (b - a)).im / (2 * ((σ k - a) / (b - a)).re)
  let bad₂ (k : Fin m) : ℝ := -((b - σ k) / (b - a)).im / (2 * ((b - σ k) / (b - a)).re)
  obtain ⟨θ, hθ⟩ := (Set.finite_range bad₁ |>.union (Set.finite_range bad₂)).infinite_compl.nonempty
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨w θ, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_puncturedPlaneOpens_iff]; intro k heq
    have ht0 : t ≠ 0 := fun h ↦ (mem_puncturedPlaneOpens_iff σ a).mp ha k (by simpa [h] using heq)
    have hdiv : (σ k - a) / (b - a) = (t : ℂ) * ((1 / 2 : ℂ) + (θ : ℂ) * I) := by
      rw [show σ k - a = (t : ℂ) * (w θ - a) by linear_combination -heq,
        show w θ - a = (b - a) * ((1 / 2 : ℂ) + (θ : ℂ) * I) by simp only [w]; ring,
        mul_left_comm, mul_div_cancel_left₀ _ hba]
    exact hθ (Or.inl ⟨k, by
      simp [bad₁, hdiv, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
      field_simp [ht0]⟩)
  · rw [SetLike.mem_coe, mem_puncturedPlaneOpens_iff]; intro k heq
    have ht1 : 1 - t ≠ 0 := fun h ↦ (mem_puncturedPlaneOpens_iff σ b).mp hb k
      (by simpa [show t = 1 by linarith] using heq)
    have hdiv : (b - σ k) / (b - a) = ((1 - t : ℝ) : ℂ) * ((1 / 2 : ℂ) - (θ : ℂ) * I) := by
      have h1 : b - σ k = ((1 - t : ℝ) : ℂ) * (b - w θ) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination heq
      rw [h1, show b - w θ = (b - a) * ((1 / 2 : ℂ) - (θ : ℂ) * I) by simp only [w]; ring,
        mul_left_comm, mul_div_cancel_left₀ _ hba]
    exact hθ (Or.inr ⟨k, by
      simp [bad₂, hdiv, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im]
      field_simp [ht1]⟩)

private lemma exists_piecewise_path_puncturedPlaneOpens {m : ℕ} (σ : Fin m → ℂ)
    (a b : puncturedPlaneOpens σ) : ∃ α : ℝ → puncturedPlaneOpens σ,
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 α 0 1 ∧ α 0 = a ∧ α 1 = b := by
  classical
  by_cases hab : a.1 = b.1
  · exact ⟨fun _ ↦ a, .of_contMDiffOn zero_lt_one contMDiffOn_const, rfl, Subtype.ext hab⟩
  · obtain ⟨w, hw₁, hw₂⟩ := exists_avoiding_midpoint σ a.2 b.2 hab
    let mk : ℂ → puncturedPlaneOpens σ := fun z ↦
      if h : z ∈ (puncturedPlaneOpens σ : Set ℂ) then ⟨z, h⟩
      else (puncturedPlaneOpens_nonempty σ).some
    have hmk {z} (hz : z ∈ (puncturedPlaneOpens σ : Set ℂ)) : mk z = ⟨z, hz⟩ := dite_then hz
    have hpw (c d : ℂ) (hw : ∀ t ∈ Icc (0 : ℝ) 1,
        c + (t : ℂ) * (d - c) ∈ (puncturedPlaneOpens σ : Set ℂ)) :
        TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1
          (fun t ↦ mk (c + (t : ℂ) * (d - c))) 0 1 :=
      .of_contMDiffOn zero_lt_one (contMDiffOn_puncturedPlaneOpens σ
        ((contDiff_seg c d).contDiffOn.congr fun t ht ↦ by
          change (mk (c + (t : ℂ) * (d - c))).1 = _; rw [hmk (hw t ht)]))
    have hw_mem : w ∈ (puncturedPlaneOpens σ : Set ℂ) := by simpa using hw₁ 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨pathConcat (fun t ↦ mk (a.1 + (t : ℂ) * (w - a.1)))
        (fun t ↦ mk (w + (t : ℂ) * (b.1 - w))),
      isPiecewiseContMDiffOn_pathConcat (hpw a.1 w hw₁) (hpw w b.1 hw₂) (by simp [hmk hw_mem]),
      by simp [pathConcat_zero, hmk a.2], by simp [pathConcat_one, hmk b.2]⟩

private lemma integral_circle_dlog {c p₀ σk : ℂ} (hp₀ : p₀ ≠ c)
    (hmem : ∀ t : ℝ, c + (p₀ - c) * Complex.exp (2 * Real.pi * I * t) - σk ≠ 0)
    (hcase : σk = c ∨ ‖p₀ - c‖ < ‖c - σk‖) :
    ∫ t in (0 : ℝ)..1, (c + (p₀ - c) * Complex.exp (2 * Real.pi * I * t) - σk)⁻¹ *
        (2 * Real.pi * I * (p₀ - c) * Complex.exp (2 * Real.pi * I * t)) =
      if σk = c then 2 * Real.pi * I else 0 := by
  let cloop : ℝ → ℂ := fun t ↦ c + (p₀ - c) * Complex.exp (2 * Real.pi * I * t)
  split_ifs with hkc
  · subst hkc
    have hconst (t : ℝ) : (σk + (p₀ - σk) * Complex.exp (2 * Real.pi * I * t) - σk)⁻¹ *
        (2 * Real.pi * I * (p₀ - σk) * Complex.exp (2 * Real.pi * I * t)) = 2 * Real.pi * I := by
      rw [add_sub_cancel_left]
      field_simp [hp₀, Complex.exp_ne_zero _]
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  · have hnorm_lt := hcase.resolve_left hkc
    let u : ℂ := (p₀ - c) / (c - σk)
    have hσjk : c - σk ≠ 0 := sub_ne_zero.mpr (Ne.symm hkc)
    have hu_norm : ‖u‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hσjk)).mpr hnorm_lt
    have hd1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * I : ℂ) * s) (2 * Real.pi * I) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (2 * Real.pi * I : ℂ)
    have hF_deriv (t : ℝ) : HasDerivAt
        (fun s : ℝ ↦ Complex.log (1 + u * Complex.exp (2 * Real.pi * I * s)))
        ((cloop t - σk)⁻¹ *
          (2 * Real.pi * I * (p₀ - c) * Complex.exp (2 * Real.pi * I * t))) t := by
      have hF_slit : 1 + u * Complex.exp (2 * Real.pi * I * t) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one <| by
          rw [norm_mul, show (2 : ℂ) * Real.pi * I * t = ((2 * Real.pi * t : ℝ) : ℂ) * I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu_norm
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + u * Complex.exp (2 * Real.pi * I * s))
          (u * (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * t))) t :=
        ((((hd1 t).cexp).const_mul u).const_add 1).congr_deriv (by ring)
      refine (HasDerivAt.comp t (Complex.hasDerivAt_log hF_slit) hd2).congr_deriv ?_
      rw [show 1 + u * Complex.exp (2 * Real.pi * I * t) = (cloop t - σk) / (c - σk) by
        simp only [cloop, u]; field_simp [hσjk]; ring]
      simp only [u]; field_simp [hσjk, hmem t]
    have hcont : Continuous cloop := continuous_const.add
      (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hint : IntervalIntegrable (fun t : ℝ ↦ (cloop t - σk)⁻¹ *
        (2 * Real.pi * I * (p₀ - c) * Complex.exp (2 * Real.pi * I * t))) volume 0 1 :=
      ((hcont.sub continuous_const).inv₀ hmem |>.mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t) hint]
    simp [Complex.exp_two_pi_mul_I]

/-- **Part (i) period lasso lemma**: for distinct punctures `σ`, basepoint `y₀`, and index `j`,
there is a piecewise-`C¹` loop `γ` at `y₀` with `∫_γ dlog(z - σ_k) = 2πi` iff `k = j`. -/
theorem exists_lasso_loop_dlog {m : ℕ} (σ : Fin m → ℂ) (hσ : Function.Injective σ)
    (y₀ : puncturedPlaneOpens σ) (j : Fin m) :
    ∃ γ : ℝ → puncturedPlaneOpens σ,
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 γ 0 1 ∧ γ 0 = y₀ ∧ γ 1 = y₀ ∧
      ∀ k : Fin m, iteratedIntegralList γ [dlogOnPuncturedPlane σ k] 1 =
        if k = j then 2 * Real.pi * I else 0 := by
  let S : Finset (Fin m) := Finset.univ.erase j
  let d : ℝ := if hS : S.Nonempty then min ‖y₀.1 - σ j‖ (S.inf' hS fun k ↦ ‖σ k - σ j‖)
    else ‖y₀.1 - σ j‖
  have hyj : 0 < ‖y₀.1 - σ j‖ :=
    norm_sub_pos_iff.mpr ((mem_puncturedPlaneOpens_iff σ y₀.1).mp y₀.2 j)
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with hS
    · exact lt_min hyj ((Finset.lt_inf'_iff hS).mpr fun k hk ↦
        norm_sub_pos_iff.mpr (hσ.ne (Finset.ne_of_mem_erase hk)))
    · exact hyj
  let ρ : ℝ := d / 2
  have hρ_pos : 0 < ρ := half_pos hd_pos
  have hρ_lt_k (k : Fin m) (hkj : k ≠ j) : ρ < ‖σ k - σ j‖ := by
    have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hle : d ≤ ‖σ k - σ j‖ := by
      dsimp only [d]; split_ifs with hS
      · exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ ‖σ k - σ j‖) hkS)
      · exact (hS ⟨k, hkS⟩).elim
    dsimp only [ρ]; linarith
  let p : ℂ := σ j + (ρ : ℂ) * ((y₀.1 - σ j) / ‖y₀.1 - σ j‖)
  have hnorm_pj : ‖p - σ j‖ = ρ := by
    rw [show p - σ j = (ρ : ℂ) * ((y₀.1 - σ j) / ‖y₀.1 - σ j‖) by simp [p], norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self hyj.ne', mul_one]
  let cloop : ℝ → ℂ := fun t ↦ σ j + (p - σ j) * Complex.exp (2 * Real.pi * I * t)
  have hcloop_mem (t : ℝ) : cloop t ∈ (puncturedPlaneOpens σ : Set ℂ) := by
    rw [SetLike.mem_coe, mem_puncturedPlaneOpens_iff]; intro k heq
    have hnorm : ‖cloop t - σ j‖ = ρ := by
      rw [show cloop t - σ j = (p - σ j) * Complex.exp (2 * Real.pi * I * t) by simp [cloop],
        norm_mul, show (2 : ℂ) * Real.pi * I * t = ((2 * Real.pi * t : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, hnorm_pj]
    by_cases hkj : k = j
    · subst hkj; rw [heq, sub_self, norm_zero] at hnorm; linarith
    · linarith [hρ_lt_k k hkj, show ‖σ k - σ j‖ = ρ from heq ▸ hnorm]
  let pj : puncturedPlaneOpens σ := ⟨p, by simpa [cloop] using hcloop_mem 0⟩
  obtain ⟨α, hα_pw, hα0, hα1⟩ := exists_piecewise_path_puncturedPlaneOpens σ y₀ pj
  let β : ℝ → puncturedPlaneOpens σ := fun t ↦ ⟨cloop t, hcloop_mem t⟩
  have hcloop_diff : ContDiff ℝ 1 cloop := contDiff_const.add
    (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)))
  have hβ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 β 0 1 :=
    .of_contMDiffOn zero_lt_one (contMDiffOn_puncturedPlaneOpens σ hcloop_diff.contDiffOn)
  have hjoin₁ : α 1 = β 0 := hα1.trans (Subtype.ext (by simp [β, cloop, pj])).symm
  have hjoin₂ : pathConcat α β 1 = pathReverse α 0 := by
    rw [pathConcat_one, pathReverse_zero, hα1]
    exact Subtype.ext (by simp [β, cloop, pj, mul_one, Complex.exp_two_pi_mul_I])
  refine ⟨pathConcat (pathConcat α β) (pathReverse α),
    isPiecewiseContMDiffOn_pathConcat (isPiecewiseContMDiffOn_pathConcat hα_pw hβ_pw hjoin₁)
      (isPiecewiseContMDiffOn_pathReverse hα_pw) hjoin₂,
    by rw [pathConcat_zero, pathConcat_zero, hα0],
    by rw [pathConcat_one, pathReverse_one, hα0], fun k ↦ ?_⟩
  have hcat1 := iteratedIntegralList_chen_concat
    (isPiecewiseContMDiffOn_pathConcat hα_pw hβ_pw hjoin₁)
    (isPiecewiseContMDiffOn_pathReverse hα_pw) hjoin₂ [dlogOnPuncturedPlane σ k]
  have hcat2 := iteratedIntegralList_chen_concat hα_pw hβ_pw hjoin₁ [dlogOnPuncturedPlane σ k]
  simp only [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.take_zero, List.take_succ_cons, List.drop_zero, List.drop_succ_cons,
    iteratedIntegralList_nil, one_mul, mul_one] at hcat1 hcat2
  rw [hcat1, hcat2, iteratedIntegralList_pathReverse_singleton hα_pw,
    show ∀ x y : ℂ, x + y + -x = y from fun _ _ ↦ by ring, iteratedIntegralList_cons]
  simp_rw [iteratedIntegralList_nil, mul_one]
  have hpb (t : ℝ) : pathPullback β (dlogOnPuncturedPlane σ k) t =
      (cloop t - σ k)⁻¹ * (2 * Real.pi * I * (p - σ j) * Complex.exp (2 * Real.pi * I * t)) := by
    have hβt_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) β t := by
      rw [mdifferentiableAt_iff]
      exact ⟨tendsto_subtype_rng.mpr hcloop_diff.continuous.continuousAt,
        (hcloop_diff.differentiable (by decide) t).differentiableWithinAt⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * I : ℂ) * s) (2 * Real.pi * I) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (2 * Real.pi * I : ℂ)
    have hd : HasDerivAt cloop
        (2 * Real.pi * I * (p - σ j) * Complex.exp (2 * Real.pi * I * t)) t :=
      ((hasDerivAt_const t (σ j)).add (((hd1.cexp).const_mul (p - σ j)))).congr_deriv (by ring)
    rw [pathPullback_puncturedPlaneOpens σ hβt_md k, hd.deriv]
  simp_rw [hpb]
  have hp_ne : p ≠ σ j := sub_ne_zero.mp (by rw [← norm_ne_zero_iff, hnorm_pj]; exact hρ_pos.ne')
  have hmem (t : ℝ) : cloop t - σ k ≠ 0 :=
    sub_ne_zero.mpr ((mem_puncturedPlaneOpens_iff σ _).mp (hcloop_mem t) k)
  have hcase : σ k = σ j ∨ ‖p - σ j‖ < ‖σ j - σ k‖ := by
    by_cases hkj : k = j
    · exact Or.inl (congrArg σ hkj)
    · exact Or.inr (by rw [hnorm_pj, norm_sub_rev]; exact hρ_lt_k k hkj)
  rw [integral_circle_dlog hp_ne hmem hcase]
  simp [hσ.eq_iff]

private lemma iteratedIntegralList_finset_sum_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → HolomorphicOneForm E Y) :
    iteratedIntegralList γ [∑ k ∈ s, c k • f k] 1 =
      ∑ k ∈ s, c k * iteratedIntegralList γ [f k] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedIntegralList_cons]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, iteratedIntegralList_cons,
      iteratedIntegralList_cons, iteratedIntegralList_cons]
    simp only [iteratedIntegralList_nil, mul_one, pathPullback_add, pathPullback_smul]
    rw [intervalIntegral.integral_add ((intervalIntegrable_pathPullback (f a) hγ).const_mul (c a))
      (intervalIntegrable_pathPullback (∑ k ∈ s, c k • f k) hγ),
      intervalIntegral.integral_const_mul]

private lemma coeff_eq_zero_of_lasso_sum {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ)
    (y₀ : puncturedPlaneOpens σ) (s : Finset (Fin m)) (c : Fin m → ℂ) {j : Fin m} (hj : j ∈ s)
    (hloop : ∀ γ : ℝ → puncturedPlaneOpens σ,
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 γ 0 1 → γ 0 = y₀ → γ 1 = y₀ →
        iteratedIntegralList γ [∑ k ∈ s, c k • dlogOnPuncturedPlane σ k] 1 = 0) :
    c j = 0 := by
  obtain ⟨γ, hγ_pw, hγ0, hγ1, hγ_int⟩ := exists_lasso_loop_dlog σ hσ y₀ j
  have h0 := hloop γ hγ_pw hγ0 hγ1
  rw [iteratedIntegralList_finset_sum_singleton hγ_pw, Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [hγ_int k, hkj]) (fun h ↦ (h hj).elim)] at h0
  simp only [hγ_int j, ite_true] at h0
  exact (mul_eq_zero.mp h0).resolve_right two_pi_I_ne_zero

/-- For distinct punctures `σ`, `hyperlogFormSpace σ` is period-nondegenerate at every `y₀`. -/
theorem hyperlogFormSpace_periodNondegenerate {m : ℕ} {σ : Fin m → ℂ}
    (hσ : Function.Injective σ) (y₀ : puncturedPlaneOpens σ) :
    PeriodNondegenerate (hyperlogFormSpace σ) y₀ := by
  intro η hη hloops; obtain ⟨c, rfl⟩ := (mem_hyperlogFormSpace_iff σ η).mp hη
  suffices ∀ j : Fin m, c j = 0 by simp [this]
  exact fun j ↦ coeff_eq_zero_of_lasso_sum hσ y₀ Finset.univ c (Finset.mem_univ j) hloops

/-- For distinct punctures `σ`, `dlogOnPuncturedPlane σ k` are `ℂ`-linearly independent. -/
theorem linearIndependent_dlogOnPuncturedPlane {m : ℕ} {σ : Fin m → ℂ}
    (hσ : Function.Injective σ) : LinearIndependent ℂ (dlogOnPuncturedPlane σ) := by
  rw [linearIndependent_iff']; intro s c hsum j hj; obtain ⟨y₀⟩ := puncturedPlaneOpens_nonempty σ
  exact coeff_eq_zero_of_lasso_sum hσ y₀ s c hj fun γ _ _ _ ↦ by
    rw [hsum]; simp [iteratedIntegralList_cons]

/-- Basis of `hyperlogFormSpace σ` formed by `dlogOnPuncturedPlane σ k` when `σ` is injective. -/
def hyperlogFormBasis {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ) :
    Module.Basis (Fin m) ℂ (hyperlogFormSpace σ) :=
  Module.Basis.span (linearIndependent_dlogOnPuncturedPlane hσ)

@[simp]
theorem hyperlogFormBasis_apply {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ) (k : Fin m) :
    (hyperlogFormBasis hσ k : HolomorphicOneForm ℂ (puncturedPlaneOpens σ)) =
      dlogOnPuncturedPlane σ k :=
  congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_dlogOnPuncturedPlane hσ) k)

/-- For injective `σ : Fin m → ℂ`, `hyperlogFormSpace σ` has complex dimension `m`. -/
theorem finrank_hyperlogFormSpace {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ) :
    Module.finrank ℂ (hyperlogFormSpace σ) = m := by
  rw [Module.finrank_eq_card_basis (hyperlogFormBasis hσ), Fintype.card_fin]

end PeriodNondegeneracy

/-! ### Part (ii): Antisymmetrization, `AI_Σ^m`, nonvanishing, and permutation equivariance -/

section AntisymHyperlog

/-- For distinct `σ`, `iteratedIntegralGerm` on `⨁ w, (hyperlogFormSpace σ)^⊗w` is injective. -/
theorem hyperlogGerm_injective {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ)
    (y₀ : puncturedPlaneOpens σ) :
    Function.Injective
      (iteratedIntegralGerm (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ (hyperlogFormSpace σ)) y₀) :=
  iteratedIntegralGerm_injective_of_periodNondegenerate
    (fun _ η _ ↦ isClosedForm_of_finrank_le_one (by simp) η.1)
    (fun _ η₁ _ η₂ _ ↦ wedgeZero_of_finrank_le_one (by simp) η₁.1 η₂.1)
    y₀ (hyperlogFormSpace_periodNondegenerate hσ y₀)

/-- The pure wedge `ω₀ ∧ ⋯ ∧ ω_{m-1}` in `⋀[ℂ]^m (hyperlogFormSpace σ)`. -/
def hyperlogPureWedge {m : ℕ} (σ : Fin m → ℂ) : ⋀[ℂ]^m (hyperlogFormSpace σ) :=
  exteriorPower.ιMulti ℂ m
    fun k ↦ ⟨dlogOnPuncturedPlane σ k, dlogOnPuncturedPlane_mem_hyperlogFormSpace σ k⟩

/-- The antisymmetrized pure tensor `Θ_Σ` in `⨂[ℂ]^m (hyperlogFormSpace σ)`. -/
def antisymHyperlogTensor {m : ℕ} (σ : Fin m → ℂ) : ⨂[ℂ]^m (hyperlogFormSpace σ) :=
  antisymPureTensor
    fun k ↦ ⟨dlogOnPuncturedPlane σ k, dlogOnPuncturedPlane_mem_hyperlogFormSpace σ k⟩

/-- `antisymHyperlogTensor σ` equals `exteriorToTensorPower` applied to `hyperlogPureWedge σ`. -/
theorem antisymHyperlogTensor_eq_exteriorToTensorPower {m : ℕ} (σ : Fin m → ℂ) :
    antisymHyperlogTensor σ =
      exteriorToTensorPower (hyperlogFormSpace σ) m (hyperlogPureWedge σ) :=
  (exteriorToTensorPower_ιMulti (hyperlogFormSpace σ) m _).symm

/-- Every tensor in `⨂[ℂ]^w H` lies in `subTensorSpace (fun _ : Unit ↦ ⊤) w`. -/
theorem mem_subTensorSpace_unit_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    {H : Submodule ℂ (HolomorphicOneForm E Y)} {w : ℕ} (x : ⨂[ℂ]^w H) :
    x ∈ subTensorSpace (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ H) w := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c ws =>
    refine Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem ()
      ⟨PiTensorProduct.tprod ℂ fun k ↦ ⟨ws k, trivial⟩, by rw [PiTensorProduct.map_tprod]; rfl⟩)
  | add a b ha hb => exact Submodule.add_mem _ ha hb

/-- Radial iterated integral of `dlogOnPuncturedPlane σ k` along the segment from `y₀` to `z`. -/
def hyperlogRayIntegral {m : ℕ} (σ : Fin m → ℂ) (y₀ z : ℂ) : List (Fin m) → ℝ → ℂ
  | [], _ => 1
  | k :: rest, t => ∫ s in (0 : ℝ)..t,
      ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s

@[simp] theorem hyperlogRayIntegral_nil {m : ℕ} (σ : Fin m → ℂ) (y₀ z : ℂ) (t : ℝ) :
    hyperlogRayIntegral σ y₀ z [] t = 1 := rfl

@[simp] theorem hyperlogRayIntegral_cons {m : ℕ} (σ : Fin m → ℂ) (y₀ z : ℂ) (k : Fin m)
    (rest : List (Fin m)) (t : ℝ) :
    hyperlogRayIntegral σ y₀ z (k :: rest) t = ∫ s in (0 : ℝ)..t,
      ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s := rfl

private lemma hyperlogRayIntegral_self {m : ℕ} (σ : Fin m → ℂ) (y₀ : ℂ) (ws : List (Fin m))
    (t : ℝ) : hyperlogRayIntegral σ y₀ y₀ ws t = if ws = [] then 1 else 0 := by cases ws <;> simp

private lemma hyperlogRayIntegral_map {m n : ℕ} (σ : Fin m → ℂ) (f : Fin n → Fin m) (y₀ z : ℂ)
    (ws : List (Fin n)) (t : ℝ) :
    hyperlogRayIntegral (σ ∘ f) y₀ z ws t = hyperlogRayIntegral σ y₀ z (ws.map f) t := by
  induction ws generalizing t with
  | nil => simp
  | cons k rest ih =>
    simp only [List.map_cons, hyperlogRayIntegral_cons, Function.comp_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [ih s]

private lemma iteratedIntegralList_seg_dlog_eq {m : ℕ} (σ : Fin m → ℂ)
    {y₀ z : ℂ} (ws : List (Fin m)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (γ : ℝ → puncturedPlaneOpens σ)
    (hγ_val : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = y₀ + (s : ℂ) * (z - y₀)) :
    iteratedIntegralList γ (ws.map (dlogOnPuncturedPlane σ)) t =
      hyperlogRayIntegral σ y₀ z ws t := by
  induction ws generalizing t with
  | nil => simp
  | cons k rest ih =>
    simp only [List.map_cons, iteratedIntegralList_cons, hyperlogRayIntegral_cons]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs1 hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hseg_d := hasDerivAt_seg y₀ z s
    have hev : (fun r : ℝ ↦ (γ r).1) =ᶠ[𝓝 s] fun r : ℝ ↦ y₀ + (r : ℂ) * (z - y₀) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 (lt_of_le_of_ne hs01.2 hs1)) fun r hr ↦
        hγ_val r (Ioo_subset_Icc_self hr)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s := by
      rw [mdifferentiableAt_iff]
      refine ⟨tendsto_subtype_rng.mpr (hseg_d.continuousAt.congr hev.symm), ?_⟩
      change DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) s γ)
        (range ↑𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) s s)
      rw [show writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) s γ = fun r ↦ (γ r).1 from
        funext fun r ↦ puncturedPlaneOpens_extChartAt_apply σ (γ s) (γ r)]
      exact (hseg_d.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
    rw [pathPullback_puncturedPlaneOpens σ hγ_md k, hγ_val s hs01,
      show deriv (fun r ↦ (γ r).1) s = z - y₀ by rw [hev.deriv_eq]; exact hseg_d.deriv, ih hs01]

/-- Local representative of `AI_Σ^m` on `puncturedPlaneOpens σ` by radial integration. -/
def antisymHyperlogLocal {m : ℕ} (σ : Fin m → ℂ) (y₀ z : puncturedPlaneOpens σ) : ℂ := by
  classical
  exact if ∀ s ∈ Icc (0 : ℝ) 1, y₀.1 + (s : ℂ) * (z.1 - y₀.1) ∈ (puncturedPlaneOpens σ : Set ℂ)
    then ((m.factorial : ℂ)⁻¹) * ∑ τ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * hyperlogRayIntegral σ y₀.1 z.1 (List.ofFn τ) 1
    else 0

/-- The antisymmetric hyperlogarithm `AI_Σ^m` at `y₀ : puncturedPlaneOpens σ` as a germ. -/
def antisymHyperlog {m : ℕ} (σ : Fin m → ℂ) (y₀ : puncturedPlaneOpens σ) :
    Filter.Germ (𝓝 y₀) ℂ :=
  iteratedIntegralGerm (fun _ : Unit ↦ ⊤) y₀
    (DirectSum.of
      (fun w ↦ subTensorSpace (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ (hyperlogFormSpace σ)) w)
      m ⟨antisymHyperlogTensor σ, mem_subTensorSpace_unit_top _⟩)

/-- Inside the chart ball around `y₀`, `antisymHyperlogLocal σ y₀` coincides with
`iteratedIntegralLocal y₀` evaluated on `antisymHyperlogTensor σ`. -/
theorem antisymHyperlogLocal_eq_iteratedIntegralLocal {m : ℕ} (σ : Fin m → ℂ)
    (y₀ : puncturedPlaneOpens σ) {z : puncturedPlaneOpens σ}
    (hz : z ∈ (extChartAt 𝓘(ℂ, ℂ) y₀).symm '' chartBall ℂ y₀) :
    antisymHyperlogLocal σ y₀ z =
      iteratedIntegralLocal y₀
        (subTensorToFull (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ (hyperlogFormSpace σ))
          (DirectSum.of _ m ⟨antisymHyperlogTensor σ, mem_subTensorSpace_unit_top _⟩)) z := by
  classical
  have hz_ball : z.1 ∈ chartBall ℂ y₀ := (chartBall_image_eq (E := ℂ) y₀ ▸ hz).2
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      y₀.1 + (s : ℂ) * (z.1 - y₀.1) ∈ (puncturedPlaneOpens σ : Set ℂ) := fun s hs ↦ by
    have hmem := ball_chartBallRadius_subset y₀
      (convex_chartBall_mem y₀ (mem_ball_self (chartBallRadius_pos y₀)) hz_ball hs)
    rwa [puncturedPlaneOpens_extChartAt_target] at hmem
  dsimp only [antisymHyperlogLocal]; rw [ite_then hseg, subTensorToFull_of]
  change _ = iteratedIntegralLocal y₀
    (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ (puncturedPlaneOpens σ))) m
      ((PiTensorProduct.map fun _ : Fin m ↦ (hyperlogFormSpace σ).subtype)
        (antisymHyperlogTensor σ))) z
  rw [antisymHyperlogTensor, map_antisymPureTensor, map_smul, map_sum]
  simp_rw [map_smul, DirectSum.lof_eq_of]
  rw [map_sum, Pi.smul_apply, smul_eq_mul]; congr 1; simp only [Finset.sum_apply]
  let γ : ℝ → puncturedPlaneOpens σ := fun s ↦
    (extChartAt 𝓘(ℂ, ℂ) y₀).symm (y₀.1 + (s : ℂ) • (z.1 - y₀.1))
  have hγ_val (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (γ s).1 = y₀.1 + (s : ℂ) * (z.1 - y₀.1) := by
    simpa [γ] using puncturedPlaneOpens_extChartAt_symm_val σ y₀ (hseg s hs)
  have hγ_ball : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (extChartAt 𝓘(ℂ, ℂ) y₀).symm '' chartBall ℂ y₀ :=
    fun s hs ↦ ⟨_, convex_chartBall_mem y₀ (mem_ball_self (chartBallRadius_pos y₀)) hz_ball hs, rfl⟩
  have hγ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 γ 0 1 :=
    .of_contMDiffOn zero_lt_one (contMDiffOn_puncturedPlaneOpens σ
      ((contDiff_seg y₀.1 z.1).contDiffOn.congr hγ_val))
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  have hL := iteratedIntegralList_eq_iteratedIntegralLocal y₀ hγ_pw
    (Subtype.ext (by simpa using hγ_val 0 ⟨le_rfl, zero_le_one⟩)) hγ_ball
    ((List.ofFn τ).map (dlogOnPuncturedPlane σ)) (dlog_list_isClosedForm σ _)
    (dlog_list_wedgeZero σ _) ⟨zero_le_one, le_rfl⟩
  rw [show γ 1 = z from Subtype.ext (by simpa using hγ_val 1 ⟨zero_le_one, le_rfl⟩),
    directSum_of_tprod_eq (by rw [List.length_map, List.length_ofFn]) _
    (fun k ↦ (hyperlogFormSpace σ).subtype
      ⟨dlogOnPuncturedPlane σ (τ k), dlogOnPuncturedPlane_mem_hyperlogFormSpace σ (τ k)⟩)
    (fun _ ↦ by simp)] at hL
  rw [← hL, iteratedIntegralList_seg_dlog_eq σ (List.ofFn τ) ⟨zero_le_one, le_rfl⟩ γ hγ_val]

/-- `antisymHyperlog σ y₀` equals the germ of `antisymHyperlogLocal σ y₀` at `y₀`. -/
theorem antisymHyperlog_eq_coe_local {m : ℕ} (σ : Fin m → ℂ) (y₀ : puncturedPlaneOpens σ) :
    antisymHyperlog σ y₀ = (antisymHyperlogLocal σ y₀ : Filter.Germ (𝓝 y₀) ℂ) := by
  rw [antisymHyperlog, iteratedIntegralGerm_apply]; symm; refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [(isOpen_chartBall_image (E := ℂ) y₀).mem_nhds (self_mem_chartBall_image y₀)]
    with z hz using antisymHyperlogLocal_eq_iteratedIntegralLocal σ y₀ hz

/-- Nonvanishing of `antisymHyperlogTensor σ` for distinct punctures `σ`. -/
theorem antisymHyperlogTensor_ne_zero {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ) :
    antisymHyperlogTensor σ ≠ 0 := by
  intro hcoord0
  let b := hyperlogFormBasis hσ
  let Φ : (⨂[ℂ]^m (hyperlogFormSpace σ)) →ₗ[ℂ] ℂ := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compLinearMap fun k ↦ b.coord k)
  have hΦ : Φ (antisymHyperlogTensor σ) = ((m.factorial : ℂ)⁻¹) := by
    rw [antisymHyperlogTensor, antisymPureTensor, map_smul, map_sum]
    have hbk (k : Fin m) : (⟨dlogOnPuncturedPlane σ k,
        dlogOnPuncturedPlane_mem_hyperlogFormSpace σ k⟩ : hyperlogFormSpace σ) = b k :=
      Subtype.ext (hyperlogFormBasis_apply hσ k).symm
    have hsum : ∑ τ : Equiv.Perm (Fin m),
        Φ (((Equiv.Perm.sign τ : ℤ) : ℂ) • PiTensorProduct.tprod ℂ
          ((fun k ↦ (⟨dlogOnPuncturedPlane σ k,
            dlogOnPuncturedPlane_mem_hyperlogFormSpace σ k⟩ : hyperlogFormSpace σ)) ∘ τ)) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul,
          Equiv.Perm.coe_one, Function.comp_id, Φ, PiTensorProduct.lift.tprod,
          MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
        exact Finset.prod_eq_one fun k _ ↦ by simp [hbk k]
      · intro τ _ hτ1
        rw [map_smul]; dsimp only [Φ]; rw [PiTensorProduct.lift.tprod]
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Function.comp_apply, smul_eq_mul]
        obtain ⟨k, hk⟩ : ∃ k : Fin m, τ k ≠ k := by
          by_contra h; push Not at h; exact hτ1 (Equiv.ext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [hbk (τ k), b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hk.symm]), mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ 1)).elim
    rw [hsum, smul_eq_mul, mul_one]
  rw [hcoord0, map_zero] at hΦ
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne') hΦ.symm

/-- For distinct punctures `σ` and any basepoint `y₀`, `antisymHyperlog σ y₀ ≠ 0`. -/
theorem antisymHyperlog_ne_zero {m : ℕ} {σ : Fin m → ℂ} (hσ : Function.Injective σ)
    (y₀ : puncturedPlaneOpens σ) : antisymHyperlog σ y₀ ≠ 0 := by
  intro hzero
  rw [antisymHyperlog, ← map_zero
    (iteratedIntegralGerm (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ (hyperlogFormSpace σ)) y₀)]
    at hzero
  have hcoord0 := congrArg (fun S : ⨁ w : ℕ,
      subTensorSpace (fun _ : Unit ↦ ⊤ : Unit → Submodule ℂ (hyperlogFormSpace σ)) w ↦
      (S m : ⨂[ℂ]^m (hyperlogFormSpace σ))) (hyperlogGerm_injective hσ y₀ hzero)
  rw [DirectSum.of_eq_same, DirectSum.zero_apply, Submodule.coe_zero] at hcoord0
  exact antisymHyperlogTensor_ne_zero hσ hcoord0

/-- Canonical identification `puncturedPlaneOpens σ → puncturedPlaneOpens (σ ∘ τ)`. -/
def permPuncturedPlane {m : ℕ} (σ : Fin m → ℂ) (τ : Equiv.Perm (Fin m)) :
    puncturedPlaneOpens σ → puncturedPlaneOpens (σ ∘ τ) :=
  fun z ↦ ⟨z.1, (mem_puncturedPlaneOpens_iff (σ ∘ τ) z.1).mpr fun k ↦
    (mem_puncturedPlaneOpens_iff σ z.1).mp z.2 (τ k)⟩

@[simp]
theorem permPuncturedPlane_coe {m : ℕ} (σ : Fin m → ℂ) (τ : Equiv.Perm (Fin m))
    (z : puncturedPlaneOpens σ) : (permPuncturedPlane σ τ z : ℂ) = z.1 := rfl

/-- The permutation identification `permPuncturedPlane σ τ` is continuous. -/
theorem continuous_permPuncturedPlane {m : ℕ} (σ : Fin m → ℂ) (τ : Equiv.Perm (Fin m)) :
    Continuous (permPuncturedPlane σ τ) := continuous_subtype_val.subtype_mk _

/-- Permuting `σ` by `τ` multiplies `antisymHyperlogLocal` by `Equiv.Perm.sign τ`. -/
theorem antisymHyperlogLocal_comp_perm {m : ℕ} (σ : Fin m → ℂ) (τ : Equiv.Perm (Fin m))
    (y₀ z : puncturedPlaneOpens σ) :
    antisymHyperlogLocal (σ ∘ τ) (permPuncturedPlane σ τ y₀) (permPuncturedPlane σ τ z) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * antisymHyperlogLocal σ y₀ z := by
  classical
  have hiff : (∀ s ∈ Icc (0 : ℝ) 1,
      y₀.1 + (s : ℂ) * (z.1 - y₀.1) ∈ (puncturedPlaneOpens (σ ∘ τ) : Set ℂ)) ↔
      (∀ s ∈ Icc (0 : ℝ) 1, y₀.1 + (s : ℂ) * (z.1 - y₀.1) ∈ (puncturedPlaneOpens σ : Set ℂ)) :=
    forall₂_congr fun _ _ ↦ by
      simp only [SetLike.mem_coe, mem_puncturedPlaneOpens_iff, Function.comp_apply]
      exact ⟨fun h k ↦ by simpa using h (τ.symm k), fun h k ↦ h (τ k)⟩
  simp only [antisymHyperlogLocal, permPuncturedPlane_coe, hiff]
  split_ifs with h
  · have hray (π : Equiv.Perm (Fin m)) : hyperlogRayIntegral (σ ∘ τ) y₀.1 z.1 (List.ofFn π) 1 =
        hyperlogRayIntegral σ y₀.1 z.1 (List.ofFn (τ * π)) 1 := by
      rw [hyperlogRayIntegral_map, List.map_ofFn]; rfl
    simp_rw [hray]
    rw [mul_left_comm ((Equiv.Perm.sign τ : ℤ) : ℂ) ((m.factorial : ℂ)⁻¹)]; congr 1
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π ↦ ?_
    have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
    rw [← mul_assoc ((Equiv.Perm.sign τ : ℤ) : ℂ), hsq, one_mul]
  · ring

/-- Permuting `σ` by `τ : Equiv.Perm (Fin m)` multiplies `antisymHyperlog σ y₀` by `sgn τ`. -/
theorem antisymHyperlog_perm {m : ℕ} (σ : Fin m → ℂ) (τ : Equiv.Perm (Fin m))
    (y₀ : puncturedPlaneOpens σ) :
    (antisymHyperlog (σ ∘ τ) (permPuncturedPlane σ τ y₀)).compTendsto
        (permPuncturedPlane σ τ) (continuous_permPuncturedPlane σ τ).continuousAt.tendsto =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • antisymHyperlog σ y₀ := by
  rw [antisymHyperlog_eq_coe_local, antisymHyperlog_eq_coe_local]
  change ((antisymHyperlogLocal (σ ∘ τ) (permPuncturedPlane σ τ y₀) ∘
      permPuncturedPlane σ τ : puncturedPlaneOpens σ → ℂ) : Filter.Germ (𝓝 y₀) ℂ) = _
  rw [show (antisymHyperlogLocal (σ ∘ τ) (permPuncturedPlane σ τ y₀) ∘ permPuncturedPlane σ τ) =
    (fun z ↦ ((Equiv.Perm.sign τ : ℤ) : ℂ) * antisymHyperlogLocal σ y₀ z) from
    funext fun z ↦ antisymHyperlogLocal_comp_perm σ τ y₀ z]; rfl

/-- Positive non-vacuity witness: `m = 1`, `σ = ![0]`, `y₀ = 1`. -/
theorem hyperlogFormSpace_nonempty_witness :
    let σ : Fin 1 → ℂ := ![0]
    let y₀ : puncturedPlaneOpens σ := ⟨1, (mem_puncturedPlaneOpens_iff σ 1).mpr fun i ↦ by
      fin_cases i; dsimp [σ]; norm_num⟩
    PeriodNondegenerate (hyperlogFormSpace σ) y₀ ∧ antisymHyperlog σ y₀ ≠ 0 :=
  have hinj : Function.Injective (![0] : Fin 1 → ℂ) := fun a b _ ↦ Subsingleton.elim a b
  ⟨hyperlogFormSpace_periodNondegenerate hinj _, antisymHyperlog_ne_zero hinj _⟩

/-- Negative sharpness witness: for `σ = ![0, 0]`, `dlogOnPuncturedPlane σ` is linearly
dependent and `antisymHyperlogTensor σ = 0`. -/
theorem hyperlogFormSpace_not_injective_witness :
    let σ : Fin 2 → ℂ := ![0, 0]
    ¬ LinearIndependent ℂ (dlogOnPuncturedPlane σ) ∧ antisymHyperlogTensor σ = 0 := by
  refine ⟨fun hli ↦ ?_, ?_⟩
  · exact absurd (hli.injective (HolomorphicOneForm.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ by
      simp : dlogOnPuncturedPlane (![0, 0] : Fin 2 → ℂ) 0 = dlogOnPuncturedPlane ![0, 0] 1))
      (by decide)
  · rw [antisymHyperlogTensor_eq_exteriorToTensorPower, hyperlogPureWedge]
    have h01 : (⟨dlogOnPuncturedPlane (![0, 0] : Fin 2 → ℂ) 0,
        dlogOnPuncturedPlane_mem_hyperlogFormSpace _ 0⟩ : hyperlogFormSpace ![0, 0]) =
        ⟨dlogOnPuncturedPlane ![0, 0] 1, dlogOnPuncturedPlane_mem_hyperlogFormSpace _ 1⟩ :=
      Subtype.ext (HolomorphicOneForm.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp)
    rw [AlternatingMap.map_eq_zero_of_eq _ _ h01 (by decide), map_zero]

end AntisymHyperlog

/-! ### Part (iii): Explicit formulas for weights `m = 1, 2, 3` -/

section ExplicitWeights

private lemma ball_seg_mem {y₀ z : ℂ} {r : ℝ} (hz : z ∈ ball y₀ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : y₀ + (s : ℂ) * (z - y₀) ∈ ball y₀ r := by
  have hz' : ‖z - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
  rw [mem_ball, dist_eq_norm, show y₀ + (s : ℂ) * (z - y₀) - y₀ = (s : ℂ) * (z - y₀) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hz'

private lemma ball_punctured_segment {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (k : Fin m) : y₀ + (s : ℂ) * (z - y₀) - σ k ≠ 0 := by
  rw [← norm_pos_iff]
  have h1 : ‖y₀ + (s : ℂ) * (z - y₀) - y₀‖ < r := by
    simpa [mem_ball, dist_eq_norm] using ball_seg_mem hz hs
  have htri : ‖y₀ - σ k‖ ≤ ‖y₀ + (s : ℂ) * (z - y₀) - σ k‖ + ‖y₀ + (s : ℂ) * (z - y₀) - y₀‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_sub_le (y₀ + (s : ℂ) * (z - y₀) - σ k) (y₀ + (s : ℂ) * (z - y₀) - y₀)
  linarith [hσ k]

/-- Any open ball around `y₀` of radius `r ≤ dist y₀ (σ k)` lies in `puncturedPlaneOpens σ`. -/
theorem ball_punctured_mem {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r) :
    z ∈ (puncturedPlaneOpens σ : Set ℂ) := by
  rw [SetLike.mem_coe, mem_puncturedPlaneOpens_iff]
  exact fun k heq ↦ ball_punctured_segment σ hσ hz ⟨zero_le_one, le_rfl⟩ k (by simp [heq])

private lemma ball_punctured_slitPlane {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r) (k : Fin m) :
    (z - σ k) / (y₀ - σ k) ∈ Complex.slitPlane := by
  have hyk : y₀ - σ k ≠ 0 := by rw [← norm_pos_iff]; linarith [hσ k]
  rw [show (z - σ k) / (y₀ - σ k) = 1 + (z - y₀) / (y₀ - σ k) by field_simp [hyk]; ring]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  have hz' : ‖z - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
  rw [norm_div, div_lt_one (lt_of_lt_of_le hr (hσ k))]; exact hz'.trans_le (hσ k)

private lemma log_div_self_zero {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) (k : Fin m) :
    Complex.log ((y₀ - σ k) / (y₀ - σ k)) = 0 := by
  have hyk : y₀ - σ k ≠ 0 := by rw [← norm_pos_iff]; linarith [hσ k]
  simp [div_self hyk]

private lemma hasDerivAt_log_punctured {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r) (k : Fin m) :
    HasDerivAt (fun u ↦ Complex.log ((u - σ k) / (y₀ - σ k))) (z - σ k)⁻¹ z := by
  have hyk : y₀ - σ k ≠ 0 := by rw [← norm_pos_iff]; linarith [hσ k]
  have hzk : z - σ k ≠ 0 := by simpa using ball_punctured_segment σ hσ hz ⟨zero_le_one, le_rfl⟩ k
  have hd : HasDerivAt (fun u ↦ (u - σ k) / (y₀ - σ k)) (y₀ - σ k)⁻¹ z := by
    simpa using (((hasDerivAt_id z).sub_const (σ k)).div_const (y₀ - σ k))
  refine (HasDerivAt.comp z (Complex.hasDerivAt_log (ball_punctured_slitPlane σ hr hσ hz k))
    hd).congr_deriv ?_; field_simp [hyk, hzk]

private lemma inv_seg_contOn {m : ℕ} (σ : Fin m → ℂ) {y₀ z : ℂ} {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) (hz : z ∈ ball y₀ r) (k : Fin m) :
    ContinuousOn (fun s : ℝ ↦ (y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹) (Icc 0 1) :=
  ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
    continuous_const).continuousOn.inv₀ (fun _ hs ↦ ball_punctured_segment σ hσ hz hs k)

private lemma hyperlogRayIntegral_stretch {m : ℕ} (σ : Fin m → ℂ) (y₀ z : ℂ)
    (ws : List (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    hyperlogRayIntegral σ y₀ z ws t = hyperlogRayIntegral σ y₀ (y₀ + (t : ℂ) * (z - y₀)) ws 1 := by
  induction ws generalizing z t with
  | nil => simp
  | cons k rest ih =>
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · simp only [hyperlogRayIntegral_cons]
      have h := intervalIntegral.integral_comp_mul_left (fun s ↦
        ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s)
        ht_pos.ne' (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one] at h
      have hsub : (∫ s in (0 : ℝ)..t,
          ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s) =
          t • ∫ r in (0 : ℝ)..1,
            ((y₀ + ((t * r : ℝ) : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) *
              hyperlogRayIntegral σ y₀ z rest (t * r) := by
        rw [h, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      rw [hsub, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le zero_le_one] at hr
      have harg : y₀ + ((t * r : ℝ) : ℂ) * (z - y₀) =
          y₀ + (r : ℂ) * (y₀ + (t : ℂ) * (z - y₀) - y₀) := by push_cast; ring
      rw [ih z (mul_nonneg ht_pos.le hr.1), ih (y₀ + (t : ℂ) * (z - y₀)) hr.1, harg,
        Complex.real_smul]; ring

private lemma hyperlogRayIntegral_singleton {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r) (k : Fin m) :
    hyperlogRayIntegral σ y₀ z [k] 1 = Complex.log ((z - σ k) / (y₀ - σ k)) := by
  simp only [hyperlogRayIntegral_cons, hyperlogRayIntegral_nil, mul_one]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ Complex.log ((y₀ + (t : ℂ) * (z - y₀) - σ k) / (y₀ - σ k)))
      ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) s := fun s hs ↦ by
    have hf : HasDerivAt (fun u ↦ Complex.log ((u - σ k) / (y₀ - σ k)))
        (y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ (y₀ + (s : ℂ) * (z - y₀)) :=
      hasDerivAt_log_punctured σ hr hσ (ball_seg_mem hz hs) k
    refine ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
      (hasDerivAt_seg y₀ z s)).congr_deriv ?_; simp [smul_eq_mul]; ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) volume 0 1 :=
    ((inv_seg_contOn σ hσ hz k).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
    hderiv s (by simpa [uIcc_of_le zero_le_one] using hs)) hint]
  simp [log_div_self_zero σ hr hσ k]

private def rayDerivRHS {m : ℕ} (σ : Fin m → ℂ) (y₀ z : ℂ) : List (Fin m) → ℝ → ℂ
  | [], _ => 0
  | k :: rest, t => (t : ℂ) * (y₀ + (t : ℂ) * (z - y₀) - σ k)⁻¹ *
      hyperlogRayIntegral σ y₀ z rest t

private lemma continuousOn_hyperlogRayIntegral_pt {m : ℕ} (σ : Fin m → ℂ) {y₀ z : ℂ} {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) (hz : z ∈ ball y₀ r) (ws : List (Fin m)) :
    ContinuousOn (fun t : ℝ ↦ hyperlogRayIntegral σ y₀ z ws t) (Icc 0 1) := by
  induction ws with
  | nil => exact continuousOn_const
  | cons k rest ih =>
    have hint : IntervalIntegrable (fun s : ℝ ↦
        ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s)
        volume 0 1 :=
      (((inv_seg_contOn σ hσ hz k).mul continuousOn_const).mul ih).intervalIntegrable_of_Icc
        zero_le_one
    change ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
        ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ * (z - y₀)) * hyperlogRayIntegral σ y₀ z rest s)
      (Icc 0 1)
    simpa only [uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : (0 : ℝ) ∈ [[0, 1]])

private lemma hasDerivAt_hyperlogRayIntegral_aux {m : ℕ} (σ : Fin m → ℂ) (y₀ : ℂ) {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) (ws : List (Fin m)) :
    (∀ z ∈ ball y₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ hyperlogRayIntegral σ y₀ u ws t) (rayDerivRHS σ y₀ z ws t) z) ∧
    ContinuousOn (fun p : ℂ × ℝ ↦ hyperlogRayIntegral σ y₀ p.1 ws p.2) (ball y₀ r ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℂ × ℝ ↦ rayDerivRHS σ y₀ p.1 ws p.2) (ball y₀ r ×ˢ Icc 0 1) := by
  have hseg_cont : Continuous (fun p : ℂ × ℝ ↦ y₀ + (p.2 : ℂ) * (p.1 - y₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_fst.sub continuous_const))
  have hinv_cont (k : Fin m) : ContinuousOn
      (fun p : ℂ × ℝ ↦ (y₀ + (p.2 : ℂ) * (p.1 - y₀) - σ k)⁻¹) (ball y₀ r ×ˢ Icc 0 1) :=
    ((hseg_cont.sub continuous_const).continuousOn).inv₀
      fun p hp ↦ ball_punctured_segment σ hσ hp.1 hp.2 k
  induction ws with
  | nil =>
    exact ⟨fun z _ t _ ↦ by simpa [rayDerivRHS] using hasDerivAt_const z (1 : ℂ),
      continuousOn_const, continuousOn_const⟩
  | cons k rest ih =>
    rcases ih with ⟨ih_deriv, ih_cont, ih_ray_cont⟩
    let F : ℂ → ℝ → ℂ := fun u s ↦
      ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ * (u - y₀)) * hyperlogRayIntegral σ y₀ u rest s
    let F' : ℂ → ℝ → ℂ := fun u s ↦
      ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ * (u - y₀)) * rayDerivRHS σ y₀ u rest s +
        ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ - (s : ℂ) * (u - y₀) *
          ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ ^ 2)) * hyperlogRayIntegral σ y₀ u rest s
    have hF_deriv (u : ℂ) (hu : u ∈ ball y₀ r) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun y ↦ F y s) (F' u s) u := by
      have hne := ball_punctured_segment σ hσ hu hs k
      have hlin : HasDerivAt (fun y : ℂ ↦ y₀ + (s : ℂ) * (y - y₀) - σ k) (s : ℂ) u := by
        simpa using ((((hasDerivAt_id u).sub_const y₀).const_mul (s : ℂ)).const_add y₀).sub_const
          (σ k)
      have h2 : HasDerivAt (fun y : ℂ ↦ (y₀ + (s : ℂ) * (y - y₀) - σ k)⁻¹ * (y - y₀))
          ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ - (s : ℂ) * (u - y₀) *
            ((y₀ + (s : ℂ) * (u - y₀) - σ k)⁻¹ ^ 2)) u :=
        ((hlin.fun_inv hne).mul ((hasDerivAt_id u).sub_const y₀)).congr_deriv
          (by simp only [id_eq]; field_simp [hne]; ring)
      exact (h2.mul (ih_deriv u hu s hs)).congr_deriv (by dsimp only [F']; ring)
    have hF_cont : ContinuousOn F.uncurry (ball y₀ r ×ˢ Icc 0 1) :=
      ((hinv_cont k).mul (continuous_fst.sub continuous_const).continuousOn).mul ih_cont
    have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (ball y₀ r ×ˢ Icc 0 1) :=
      (((hinv_cont k).mul (continuous_fst.sub continuous_const).continuousOn).mul ih_ray_cont).add
        ((((hinv_cont k).sub (((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
          (continuous_fst.sub continuous_const).continuousOn).mul ((hinv_cont k).pow 2)))).mul
          ih_cont)
    have hderiv_cons (z : ℂ) (hz : z ∈ ball y₀ r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun u ↦ hyperlogRayIntegral σ y₀ u (k :: rest) t)
          (rayDerivRHS σ y₀ z (k :: rest) t) z := by
      have hsub : ball y₀ r ×ˢ [[0, t]] ⊆ ball y₀ r ×ˢ Icc 0 1 :=
        prod_mono Subset.rfl (by simpa [uIcc_of_le ht.1] using Icc_subset_Icc_right ht.2)
      have hF₃ : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ F y p.2) p.1)
          (ball y₀ r ×ˢ [[0, t]]) :=
        (((ContinuousLinearMap.smulRightL ℂ ℂ ℂ
          (ContinuousLinearMap.id ℂ ℂ)).continuous.comp_continuousOn
          (hF'_cont.mono hsub))).congr fun p hp ↦ by
            rw [(hF_deriv p.1 hp.1 p.2 (hsub hp).2).hasFDerivAt.fderiv]; rfl
      have hfd := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
        (isOpen_ball.mem_nhds hz) (hF_cont.mono hsub) (fun s hs u hu ↦
          (hF_deriv u hu s (hsub (mk_mem_prod hu hs)).2).differentiableAt.differentiableWithinAt)
        hF₃).hasDerivAt
      have hF'z_int : IntervalIntegrable (fun s ↦ fderiv ℂ (fun x ↦ F x s) z) volume 0 t :=
        ((hF₃.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun s hs ↦ ⟨hz, by simpa [uIcc_of_le ht.1] using hs⟩)).intervalIntegrable_of_Icc ht.1
      have happly : (∫ s in (0 : ℝ)..t, fderiv ℂ (fun x ↦ F x s) z) 1 =
          ∫ s in (0 : ℝ)..t, F' z s := by
        change (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
          (∫ s in (0 : ℝ)..t, fderiv ℂ (fun x ↦ F x s) z) = _
        rw [← (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).intervalIntegral_comp_comm hF'z_int]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [(hF_deriv z hz s (hsub (mk_mem_prod hz hs)).2).hasFDerivAt.fderiv]; simp
      rw [happly] at hfd
      let Φ : ℝ → ℂ := fun s ↦ (s : ℂ) * (y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ *
        hyperlogRayIntegral σ y₀ z rest s
      have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
        (((Complex.continuous_ofReal.continuousOn.mul (inv_seg_contOn σ hσ hz k)).mul
          (continuousOn_hyperlogRayIntegral_pt σ hσ hz rest)).mono (Icc_subset_Icc_right ht.2))
      have hF'z_val_int : IntervalIntegrable (fun s ↦ F' z s) volume 0 t :=
        ((hF'_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun s hs ↦ ⟨hz, hs⟩).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hΦ_deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt Φ (F' z s) s := by
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hne := ball_punctured_segment σ hσ hz hs01 k
        have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * (y₀ + (r : ℂ) * (z - y₀) - σ k)⁻¹)
            ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ - (s : ℂ) * (z - y₀) *
              ((y₀ + (s : ℂ) * (z - y₀) - σ k)⁻¹ ^ 2)) s := by
          refine ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul
            (((hasDerivAt_seg y₀ z s).sub_const (σ k)).fun_inv hne)).congr_deriv ?_
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; field_simp [hne]; ring
        have hrest_d : HasDerivAt (fun r ↦ hyperlogRayIntegral σ y₀ z rest r)
            (match rest with
              | [] => 0
              | k' :: rest' => ((y₀ + (s : ℂ) * (z - y₀) - σ k')⁻¹ * (z - y₀)) *
                  hyperlogRayIntegral σ y₀ z rest' s) s := by
          cases rest with
          | nil => simp [hasDerivAt_const]
          | cons k' rest' =>
            have hc : ContinuousOn (fun r : ℝ ↦
                ((y₀ + (r : ℂ) * (z - y₀) - σ k')⁻¹ * (z - y₀)) *
                  hyperlogRayIntegral σ y₀ z rest' r) (Icc 0 1) :=
              ((inv_seg_contOn σ hσ hz k').mul continuousOn_const).mul
                (continuousOn_hyperlogRayIntegral_pt σ hσ hz rest')
            exact intervalIntegral.integral_hasDerivAt_right
              ((hc.intervalIntegrable_of_Icc zero_le_one).mono_set
                (uIcc_subset_uIcc (by simp) (by simpa [uIcc_of_le zero_le_one] using hs01)))
              ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
                ⟨hs.1, hs.2.trans_le ht.2⟩)
              (hc.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        refine (h1.mul hrest_d).congr_deriv ?_
        cases rest with | nil => simp [F', rayDerivRHS] | cons => dsimp only [F', rayDerivRHS]; ring
      have heq_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hΦ_cont hΦ_deriv
        hF'z_val_int
      rw [show Φ 0 = 0 by simp [Φ], sub_zero] at heq_int; exact hfd.congr_deriv heq_int
    have hcont1 : ContinuousOn (fun u ↦ hyperlogRayIntegral σ y₀ u (k :: rest) 1) (ball y₀ r) :=
      fun u hu ↦ (hderiv_cons u hu 1 ⟨zero_le_one, le_rfl⟩).continuousAt.continuousWithinAt
    exact ⟨hderiv_cons,
      (hcont1.comp hseg_cont.continuousOn
        (fun p (hp : p ∈ ball y₀ r ×ˢ Icc 0 1) ↦ ball_seg_mem hp.1 hp.2)).congr
        (fun p (hp : p ∈ ball y₀ r ×ˢ Icc 0 1) ↦
          hyperlogRayIntegral_stretch σ y₀ p.1 (k :: rest) hp.2.1),
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul (hinv_cont k)).mul ih_cont⟩

private lemma hasDerivAt_hyperlogRayIntegral_one {m : ℕ} (σ : Fin m → ℂ) {y₀ : ℂ} {r : ℝ}
    (hσ : ∀ k, r ≤ ‖y₀ - σ k‖) {z : ℂ} (hz : z ∈ ball y₀ r)
    (k : Fin m) (rest : List (Fin m)) :
    HasDerivAt (fun u ↦ hyperlogRayIntegral σ y₀ u (k :: rest) 1)
      ((z - σ k)⁻¹ * hyperlogRayIntegral σ y₀ z rest 1) z := by
  simpa [rayDerivRHS] using
    (hasDerivAt_hyperlogRayIntegral_aux σ y₀ hσ (k :: rest)).1 z hz 1 ⟨zero_le_one, le_rfl⟩

private lemma antisymHyperlogLocal_on_ball {m : ℕ} (σ : Fin m → ℂ) (y₀ : puncturedPlaneOpens σ)
    {r : ℝ} (hσ : ∀ k, r ≤ ‖y₀.1 - σ k‖) {z : ℂ} (hz : z ∈ ball y₀.1 r) :
    antisymHyperlogLocal σ y₀ ⟨z, ball_punctured_mem σ hσ hz⟩ =
      ((m.factorial : ℂ)⁻¹) * ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * hyperlogRayIntegral σ y₀.1 z (List.ofFn τ) 1 := by
  classical
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      y₀.1 + (s : ℂ) * (z - y₀.1) ∈ (puncturedPlaneOpens σ : Set ℂ) := fun s hs ↦ by
    rw [SetLike.mem_coe, mem_puncturedPlaneOpens_iff]
    exact fun k heq ↦ ball_punctured_segment σ hσ hz hs k (by simp [heq])
  exact ite_then hseg

/-- On `ball y₀.1 r`, `antisymHyperlogLocal σ y₀ z` equals `log ((z - σ 0) / (y₀.1 - σ 0))`. -/
theorem antisymHyperlogLocal_one_eq_log (σ : Fin 1 → ℂ) (y₀ : puncturedPlaneOpens σ) {r : ℝ}
    (hr : 0 < r) (hσ : ∀ k, r ≤ ‖y₀.1 - σ k‖) {z : ℂ} (hz : z ∈ ball y₀.1 r) :
    antisymHyperlogLocal σ y₀ ⟨z, ball_punctured_mem σ hσ hz⟩ =
      Complex.log ((z - σ 0) / (y₀.1 - σ 0)) := by
  rw [antisymHyperlogLocal_on_ball σ y₀ hσ hz, Fintype.sum_unique,
    show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Equiv.Perm.sign_one,
    Units.val_one, Int.cast_one, show List.ofFn (1 : Equiv.Perm (Fin 1)) = [0] from by decide]
  exact hyperlogRayIntegral_singleton σ hr hσ hz 0

/-- `antisymHyperlog σ y₀` equals the germ of `z ↦ log ((z - σ 0) / (y₀.1 - σ 0))` at `y₀`. -/
theorem antisymHyperlog_one_eq_log (σ : Fin 1 → ℂ) (y₀ : puncturedPlaneOpens σ) :
    antisymHyperlog σ y₀ =
      ((fun z : puncturedPlaneOpens σ ↦ Complex.log ((z.1 - σ 0) / (y₀.1 - σ 0))) :
        Filter.Germ (𝓝 y₀) ℂ) := by
  rw [antisymHyperlog_eq_coe_local]; refine Filter.Germ.coe_eq.mpr ?_
  let r : ℝ := ‖y₀.1 - σ 0‖
  have hr : 0 < r := norm_sub_pos_iff.mpr ((mem_puncturedPlaneOpens_iff σ y₀.1).mp y₀.2 0)
  have hσ : ∀ k : Fin 1, r ≤ ‖y₀.1 - σ k‖ := fun k ↦ by fin_cases k; exact le_rfl
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_self hr))] with z hz
  exact antisymHyperlogLocal_one_eq_log σ y₀ hr hσ hz

private lemma sum_perm_fin2 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 2) → α) :
    ∑ τ : Equiv.Perm (Fin 2), f τ = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
    Finset.sum_pair (by decide)]

/-- Inside `ball y₀.1 r`, `antisymHyperlogLocal` for `m = 2` has logarithmic derivative. -/
theorem hasDerivAt_antisymHyperlogLocal_two (σ : Fin 2 → ℂ) (y₀ : puncturedPlaneOpens σ) {r : ℝ}
    (hr : 0 < r) (hσ : ∀ k, r ≤ ‖y₀.1 - σ k‖) {z : ℂ} (hz : z ∈ ball y₀.1 r) :
    HasDerivAt (Function.extend Subtype.val (antisymHyperlogLocal σ y₀) 0)
      ((1 / 2 : ℂ) * (Complex.log ((z - σ 1) / (y₀.1 - σ 1)) / (z - σ 0) -
        Complex.log ((z - σ 0) / (y₀.1 - σ 0)) / (z - σ 1))) z := by
  let g : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) *
    (hyperlogRayIntegral σ y₀.1 u [0, 1] 1 - hyperlogRayIntegral σ y₀.1 u [1, 0] 1)
  have hev : Function.extend Subtype.val (antisymHyperlogLocal σ y₀) 0 =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu
    have hmem : u ∈ puncturedPlaneOpens σ := ball_punctured_mem σ hσ hu
    change Function.extend Subtype.val (antisymHyperlogLocal σ y₀) 0
      (⟨u, hmem⟩ : ↥(puncturedPlaneOpens σ)).1 = g u
    rw [Subtype.val_injective.extend_apply, antisymHyperlogLocal_on_ball σ y₀ hσ hu, sum_perm_fin2,
      show List.ofFn (1 : Equiv.Perm (Fin 2)) = [0, 1] from by decide,
      show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] from by decide,
      Equiv.Perm.sign_one, show Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 from by decide]
    norm_num [g]; ring
  have hd0 := hasDerivAt_hyperlogRayIntegral_one σ hσ hz 0 [1]
  have hd1 := hasDerivAt_hyperlogRayIntegral_one σ hσ hz 1 [0]
  rw [hyperlogRayIntegral_singleton σ hr hσ hz 1] at hd0
  rw [hyperlogRayIntegral_singleton σ hr hσ hz 0] at hd1
  refine ((hd0.sub hd1).const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp only [div_eq_mul_inv]; ring

/-- On `ball y₀.1 r`, `antisymHyperlogLocal` for `m = 2` equals the radial log integral. -/
theorem antisymHyperlogLocal_two_eq_integral (σ : Fin 2 → ℂ) (y₀ : puncturedPlaneOpens σ) {r : ℝ}
    (hr : 0 < r) (hσ : ∀ k, r ≤ ‖y₀.1 - σ k‖) {z : ℂ} (hz : z ∈ ball y₀.1 r) :
    antisymHyperlogLocal σ y₀ ⟨z, ball_punctured_mem σ hσ hz⟩ =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1, (z - y₀.1) *
        (Complex.log ((y₀.1 + (s : ℂ) * (z - y₀.1) - σ 1) / (y₀.1 - σ 1)) /
            (y₀.1 + (s : ℂ) * (z - y₀.1) - σ 0) -
          Complex.log ((y₀.1 + (s : ℂ) * (z - y₀.1) - σ 0) / (y₀.1 - σ 0)) /
            (y₀.1 + (s : ℂ) * (z - y₀.1) - σ 1)) := by
  rw [antisymHyperlogLocal_on_ball σ y₀ hσ hz, sum_perm_fin2,
    show List.ofFn (1 : Equiv.Perm (Fin 2)) = [0, 1] from by decide,
    show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] from by decide,
    Equiv.Perm.sign_one, show Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 from by decide]
  have hsingle_s (k : Fin 2) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      hyperlogRayIntegral σ y₀.1 z [k] s =
        Complex.log ((y₀.1 + (s : ℂ) * (z - y₀.1) - σ k) / (y₀.1 - σ k)) := by
    rw [hyperlogRayIntegral_stretch σ y₀.1 z [k] hs.1]
    exact hyperlogRayIntegral_singleton σ hr hσ (ball_seg_mem hz hs) k
  have hint_fn (a b : Fin 2) : IntervalIntegrable (fun s : ℝ ↦
      ((y₀.1 + (s : ℂ) * (z - y₀.1) - σ a)⁻¹ * (z - y₀.1)) *
        hyperlogRayIntegral σ y₀.1 z [b] s) volume 0 1 :=
    (((inv_seg_contOn σ hσ hz a).mul continuousOn_const).mul
      (continuousOn_hyperlogRayIntegral_pt σ hσ hz [b])).intervalIntegrable_of_Icc zero_le_one
  rw [hyperlogRayIntegral_cons, hyperlogRayIntegral_cons,
    show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat, Units.val_one, Int.cast_one, one_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (hint_fn 0 1) (hint_fn 1 0),
    show ((2 : ℂ)⁻¹) = 1 / 2 by norm_num]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [hsingle_s 1 s hs, hsingle_s 0 s hs, div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma fin3_perm_sum_identity (A : Fin 3 → ℂ) (B : Fin 3 → Fin 3 → ℂ) :
    (1 / 6 : ℂ) * ∑ τ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * A (τ 0) * B (τ 1) (τ 2) =
      (1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * A k *
        ((1 / 2 : ℂ) * (B (k.succAbove 0) (k.succAbove 1) -
          B (k.succAbove 1) (k.succAbove 0))) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_three]
  have hs :
      (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 ∧ (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧
        (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧ (1 : Equiv.Perm (Fin 3)) 2 = 2) ∧
      (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 ∧ (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧
        (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧ (Equiv.swap (1 : Fin 3) 2) 2 = 1) ∧
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧ (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧
        (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1) 2 = 2) ∧
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 ∧
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1) ∧
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2) ∧
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0)) ∧
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2) = 1 ∧
        ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 2) ∧
        ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 0) ∧
        ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1)) ∧
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 ∧ (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧
        (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧ (Equiv.swap (0 : Fin 3) 2) 2 = 0) := by decide
  simp only [hs, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
  norm_num [Fin.succAbove]; ring

/-- On `ball y₀.1 r`, `antisymHyperlogLocal` for `m = 3` expands into `log` times `m = 2`. -/
theorem antisymHyperlogLocal_three_eq (σ : Fin 3 → ℂ) (y₀ : puncturedPlaneOpens σ) {r : ℝ}
    (hr : 0 < r) (hσ : ∀ k, r ≤ ‖y₀.1 - σ k‖) {z : ℂ} (hz : z ∈ ball y₀.1 r) :
    antisymHyperlogLocal σ y₀ ⟨z, ball_punctured_mem σ hσ hz⟩ =
      (1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) *
        Complex.log ((z - σ k) / (y₀.1 - σ k)) *
        antisymHyperlogLocal (σ ∘ Fin.succAbove k) ⟨y₀.1, (mem_puncturedPlaneOpens_iff _ _).mpr
          fun j ↦ (mem_puncturedPlaneOpens_iff σ y₀.1).mp y₀.2 (k.succAbove j)⟩
          ⟨z, ball_punctured_mem (σ ∘ Fin.succAbove k) (fun j ↦ hσ (k.succAbove j)) hz⟩ := by
  classical
  let yk (k : Fin 3) : puncturedPlaneOpens (σ ∘ Fin.succAbove k) :=
    ⟨y₀.1, (mem_puncturedPlaneOpens_iff _ _).mpr fun j ↦
      (mem_puncturedPlaneOpens_iff σ y₀.1).mp y₀.2 (k.succAbove j)⟩
  let g₂ (k : Fin 3) : ℂ → ℂ := fun u ↦ if hu : u ∈ ball y₀.1 r then
    antisymHyperlogLocal (σ ∘ Fin.succAbove k) (yk k)
      ⟨u, ball_punctured_mem (σ ∘ Fin.succAbove k) (fun j ↦ hσ (k.succAbove j)) hu⟩ else 0
  let F : ℂ → ℂ := fun u ↦ if hu : u ∈ ball y₀.1 r then
    antisymHyperlogLocal σ y₀ ⟨u, ball_punctured_mem σ hσ hu⟩ else 0
  let G : ℂ → ℂ := fun u ↦ (1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) *
    Complex.log ((u - σ k) / (y₀.1 - σ k)) * g₂ k u
  have hg₂_eq (k : Fin 3) {u} (hu : u ∈ ball y₀.1 r) : g₂ k u = (1 / 2 : ℂ) *
      (hyperlogRayIntegral σ y₀.1 u [k.succAbove 0, k.succAbove 1] 1 -
        hyperlogRayIntegral σ y₀.1 u [k.succAbove 1, k.succAbove 0] 1) := by
    dsimp only [g₂]; rw [dite_then hu,
      antisymHyperlogLocal_on_ball (σ ∘ Fin.succAbove k) (yk k) (fun j ↦ hσ (k.succAbove j)) hu,
      sum_perm_fin2, show List.ofFn (1 : Equiv.Perm (Fin 2)) = [0, 1] from by decide,
      show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] from by decide,
      Equiv.Perm.sign_one, show Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 from by decide,
      hyperlogRayIntegral_map, hyperlogRayIntegral_map]
    simp [Nat.factorial]; ring
  have hF_deriv {u} (hu : u ∈ ball y₀.1 r) :
      HasDerivAt F ((1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (u - σ k)⁻¹ * g₂ k u) u := by
    have hev : F =ᶠ[𝓝 u] fun v ↦ (1 / 6 : ℂ) * ∑ τ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * hyperlogRayIntegral σ y₀.1 v (List.ofFn τ) 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
        dsimp only [F]; rw [dite_then hv, antisymHyperlogLocal_on_ball σ y₀ hσ hv]; norm_num
    have hperm_deriv (τ : Equiv.Perm (Fin 3)) : HasDerivAt
        (fun v ↦ ((Equiv.Perm.sign τ : ℤ) : ℂ) * hyperlogRayIntegral σ y₀.1 v (List.ofFn τ) 1)
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * (u - σ (τ 0))⁻¹ *
          hyperlogRayIntegral σ y₀.1 u [τ 1, τ 2] 1) u := by
      have hl : List.ofFn τ = [τ 0, τ 1, τ 2] := by simp [List.ofFn_succ]
      simpa only [← hl, mul_assoc] using
        (hasDerivAt_hyperlogRayIntegral_one σ hσ hu (τ 0) [τ 1, τ 2]).const_mul
          ((Equiv.Perm.sign τ : ℤ) : ℂ)
    have hsum_d : HasDerivAt (fun v ↦ (1 / 6 : ℂ) * ∑ τ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * hyperlogRayIntegral σ y₀.1 v (List.ofFn τ) 1)
        ((1 / 6 : ℂ) * ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (u - σ (τ 0))⁻¹ * hyperlogRayIntegral σ y₀.1 u [τ 1, τ 2] 1) u :=
      ((HasDerivAt.sum (u := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
        fun τ _ ↦ hperm_deriv τ).const_mul (1 / 6 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by simp only [Finset.sum_apply])
    refine (hsum_d.congr_of_eventuallyEq hev).congr_deriv ?_
    simp_rw [hg₂_eq _ hu]
    exact fin3_perm_sum_identity (fun i ↦ (u - σ i)⁻¹)
      (fun a b ↦ hyperlogRayIntegral σ y₀.1 u [a, b] 1)
  have hG_deriv {u} (hu : u ∈ ball y₀.1 r) :
      HasDerivAt G ((1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (u - σ k)⁻¹ * g₂ k u) u := by
    have hterm (k : Fin 3) : HasDerivAt
        (fun v ↦ (-1 : ℂ) ^ (k : ℕ) * Complex.log ((v - σ k) / (y₀.1 - σ k)) * g₂ k v)
        ((-1 : ℂ) ^ (k : ℕ) * (u - σ k)⁻¹ * g₂ k u +
          (-1 : ℂ) ^ (k : ℕ) * Complex.log ((u - σ k) / (y₀.1 - σ k)) *
            ((1 / 2 : ℂ) * (Complex.log ((u - σ (k.succAbove 1)) / (y₀.1 - σ (k.succAbove 1))) /
                (u - σ (k.succAbove 0)) -
              Complex.log ((u - σ (k.succAbove 0)) / (y₀.1 - σ (k.succAbove 0))) /
                (u - σ (k.succAbove 1))))) u := by
      have hl := (hasDerivAt_log_punctured σ hr hσ hu k).const_mul ((-1 : ℂ) ^ (k : ℕ))
      have hg := hasDerivAt_antisymHyperlogLocal_two (σ ∘ Fin.succAbove k) (yk k) hr
        (fun j ↦ hσ (k.succAbove j)) hu
      dsimp only [yk, Function.comp_apply] at hg
      have hg' : HasDerivAt (g₂ k) _ u := hg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
          have hv_mem := ball_punctured_mem (σ ∘ Fin.succAbove k) (fun j ↦ hσ (k.succAbove j)) hv
          dsimp only [g₂]; rw [dite_then hv]
          exact (Subtype.val_injective.extend_apply
            (antisymHyperlogLocal (σ ∘ Fin.succAbove k) (yk k)) 0 ⟨v, hv_mem⟩).symm)
      exact (hl.mul hg').congr_deriv (by ring)
    have hsum : HasDerivAt G ((1 / 3 : ℂ) * ∑ k : Fin 3,
        ((-1 : ℂ) ^ (k : ℕ) * (u - σ k)⁻¹ * g₂ k u +
          (-1 : ℂ) ^ (k : ℕ) * Complex.log ((u - σ k) / (y₀.1 - σ k)) *
            ((1 / 2 : ℂ) * (Complex.log ((u - σ (k.succAbove 1)) / (y₀.1 - σ (k.succAbove 1))) /
                (u - σ (k.succAbove 0)) -
              Complex.log ((u - σ (k.succAbove 0)) / (y₀.1 - σ (k.succAbove 0))) /
                (u - σ (k.succAbove 1)))))) u :=
      ((HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
        fun k _ ↦ hterm k).const_mul (1 / 3 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by simp only [G, Finset.sum_apply])
    refine hsum.congr_deriv ?_
    have hcancel : ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * Complex.log ((u - σ k) / (y₀.1 - σ k)) *
        ((1 / 2 : ℂ) * (Complex.log ((u - σ (k.succAbove 1)) / (y₀.1 - σ (k.succAbove 1))) /
            (u - σ (k.succAbove 0)) -
          Complex.log ((u - σ (k.succAbove 0)) / (y₀.1 - σ (k.succAbove 0))) /
            (u - σ (k.succAbove 1)))) = 0 := by
      rw [Fin.sum_univ_three]; norm_num [Fin.succAbove]; ring
    simp only [Finset.sum_add_distrib, hcancel, add_zero]
  let H : ℝ → ℂ := fun t ↦ F (y₀.1 + (t : ℂ) * (z - y₀.1)) - G (y₀.1 + (t : ℂ) * (z - y₀.1))
  have heq_seg : (0 : ℂ) = H 1 - H 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        have ht_ball := ball_seg_mem hz (by simpa [uIcc_of_le (zero_le_one' ℝ)] using ht)
        exact ((((hF_deriv ht_ball).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
          (hasDerivAt_seg y₀.1 z t)).sub (((hG_deriv ht_ball).hasFDerivAt.restrictScalars ℝ
          ).comp_hasDerivAt t (hasDerivAt_seg y₀.1 z t))).congr_deriv (sub_self _))
      (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume 0 1)
    simpa [H] using h
  have hH0 : H 0 = 0 := by
    have hy0_ball : y₀.1 ∈ ball y₀.1 r := mem_ball_self hr
    have hF0 : F y₀.1 = 0 := by
      dsimp only [F]; rw [dite_then hy0_ball, antisymHyperlogLocal_on_ball σ y₀ hσ hy0_ball]
      simp [hyperlogRayIntegral_self]
    have hG0 : G y₀.1 = 0 := by simp [G, log_div_self_zero σ hr hσ]
    simp [H, hF0, hG0]
  have hH1 : H 1 = 0 := by linear_combination -heq_seg + hH0
  have hF_z : F z = antisymHyperlogLocal σ y₀ ⟨z, ball_punctured_mem σ hσ hz⟩ := dite_then hz
  have hG_z : G z = (1 / 3 : ℂ) * ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) *
      Complex.log ((z - σ k) / (y₀.1 - σ k)) *
      antisymHyperlogLocal (σ ∘ Fin.succAbove k) (yk k)
        ⟨z, ball_punctured_mem (σ ∘ Fin.succAbove k) (fun j ↦ hσ (k.succAbove j)) hz⟩ := by
    dsimp only [G, g₂]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_then hz]
  rw [← hF_z, ← hG_z]; exact sub_eq_zero.mp (by simpa [H] using hH1)

end ExplicitWeights

/-! ### Web pullback identifications -/

private lemma contMDiffAt_restrictScalars_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    {f : Y → Z} {y : Y} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f y) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f y := by
  have hmd := contMDiffAt_iff.mp hf
  have hc' : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) y f)
      ((extChartAt 𝓘(ℂ, E) y) y) := contDiffWithinAt_univ.mp (by simpa using hmd.2)
  exact contMDiffAt_iff.mpr
    ⟨hmd.1, by simpa using ((hc'.restrict_scalars ℝ).of_le le_top).contDiffWithinAt⟩

section WebPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

/-- Submodule of `HolomorphicOneForm E Y` spanned by `(dlogOnPuncturedPlane σ k).pullback hφ`. -/
def webPullbackFormSpace {m : ℕ} {σ : Fin m → ℂ} {φ : Y → puncturedPlaneOpens σ}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) : Submodule ℂ (HolomorphicOneForm E Y) :=
  Submodule.span ℂ (Set.range fun k : Fin m ↦ (dlogOnPuncturedPlane σ k).pullback hφ)

/-- Definitional unfolding of `webPullbackFormSpace`. -/
theorem webPullbackFormSpace_def {m : ℕ} {σ : Fin m → ℂ} {φ : Y → puncturedPlaneOpens σ}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) :
    webPullbackFormSpace hφ =
      Submodule.span ℂ (Set.range fun k : Fin m ↦ (dlogOnPuncturedPlane σ k).pullback hφ) := rfl

/-- Each pullback form `(dlogOnPuncturedPlane σ k).pullback hφ` lies in `webPullbackFormSpace`. -/
theorem dlogPullback_mem_webPullbackFormSpace {m : ℕ} {σ : Fin m → ℂ}
    {φ : Y → puncturedPlaneOpens σ} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) (k : Fin m) :
    (dlogOnPuncturedPlane σ k).pullback hφ ∈ webPullbackFormSpace hφ :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Every form in `webPullbackFormSpace hφ` is closed. -/
theorem isClosedForm_of_mem_webPullbackFormSpace {m : ℕ} {σ : Fin m → ℂ}
    {φ : Y → puncturedPlaneOpens σ} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ)
    {η : HolomorphicOneForm E Y} (hη : η ∈ webPullbackFormSpace hφ) : IsClosedForm η := by
  induction hη using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨k, rfl⟩; exact isClosedForm_pullback_of_finrank_le_one (by simp) hφ _
  | zero => exact isClosedForm_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact ha.smul c

/-- Any two forms in `webPullbackFormSpace hφ` satisfy `WedgeZero`. -/
theorem wedgeZero_of_mem_webPullbackFormSpace {m : ℕ} {σ : Fin m → ℂ}
    {φ : Y → puncturedPlaneOpens σ} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ)
    {η₁ η₂ : HolomorphicOneForm E Y} (h₁ : η₁ ∈ webPullbackFormSpace hφ)
    (h₂ : η₂ ∈ webPullbackFormSpace hφ) : WedgeZero η₁ η₂ := by
  have hleft : ∀ α, (∀ β ∈ Set.range fun k : Fin m ↦ (dlogOnPuncturedPlane σ k).pullback hφ,
      WedgeZero α β) → ∀ β ∈ webPullbackFormSpace hφ, WedgeZero α β := by
    intro α hα β hβ
    induction hβ using Submodule.span_induction with
    | mem _ hx => exact hα _ hx
    | zero => intro y v w; simp
    | add _ _ _ _ ha hb => intro y v w; simp [mul_add, ha y v w, hb y v w]
    | smul c _ _ ha =>
      intro y v w; simp only [HolomorphicOneForm.smul_apply, smul_apply, smul_eq_mul]
      linear_combination c * ha y v w
  refine hleft η₁ (fun β hβ ↦ ?_) η₂ h₂; rcases hβ with ⟨k₂, rfl⟩
  refine (hleft ((dlogOnPuncturedPlane σ k₂).pullback hφ) (fun α hα ↦ ?_) η₁ h₁).symm
  rcases hα with ⟨k₁, rfl⟩; exact wedgeZero_pullback_of_finrank_le_one (by simp) hφ _ _

/-- The pure wedge `φ^* ω₀ ∧ ⋯ ∧ φ^* ω_{m-1}` in `⋀[ℂ]^m (webPullbackFormSpace hφ)`. -/
def webPullbackPureWedge {m : ℕ} {σ : Fin m → ℂ} {φ : Y → puncturedPlaneOpens σ}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) : ⋀[ℂ]^m (webPullbackFormSpace hφ) :=
  exteriorPower.ιMulti ℂ m fun k ↦
    ⟨(dlogOnPuncturedPlane σ k).pullback hφ, dlogPullback_mem_webPullbackFormSpace hφ k⟩

/-- Antisymmetrized pure tensors from a summand `Hsub i` lie in `subTensorSpace Hsub m`. -/
theorem mem_subTensorSpace_webPullback {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H} {i : ι} {m : ℕ} (ws : Fin m → Hsub i) :
    antisymPureTensor (fun k ↦ (ws k : H)) ∈ subTensorSpace Hsub m := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ ?_)
  refine Submodule.mem_iSup_of_mem i ⟨PiTensorProduct.tprod ℂ (fun k ↦ ws (τ k)), ?_⟩
  rw [PiTensorProduct.map_tprod]; rfl

/-- Local `EventuallyEq` identification of `iteratedIntegralLocal` on web pullbacks. -/
theorem iteratedIntegralLocal_webPullback_eventuallyEq {m : ℕ} {σ : Fin m → ℂ}
    {φ : Y → puncturedPlaneOpens σ} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) (y₀ : Y) :
    (fun y ↦ iteratedIntegralLocal y₀
      (DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) m
        ((PiTensorProduct.map fun _ : Fin m ↦ (webPullbackFormSpace hφ).subtype)
          (exteriorToTensorPower (webPullbackFormSpace hφ) m
            (webPullbackPureWedge hφ)))) y) =ᶠ[𝓝 y₀]
    (fun y ↦ antisymHyperlogLocal σ (φ y₀) (φ y)) := by
  have h1 : IsManifold 𝓘(ℝ, E) 1 Y :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω Y)).of_le le_top
  have h2 : IsManifold 𝓘(ℝ, ℂ) 1 (puncturedPlaneOpens σ) :=
    (IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, ℂ) ω (puncturedPlaneOpens σ))).of_le le_top
  let e := extChartAt 𝓘(ℂ, E) y₀
  let V : Set (puncturedPlaneOpens σ) := (extChartAt 𝓘(ℂ, ℂ) (φ y₀)).symm '' chartBall ℂ (φ y₀)
  have h_pre : (φ ∘ e.symm) ⁻¹' V ∈ 𝓝 (e y₀) := by
    have he_symm_cont : ContinuousAt e.symm (e y₀) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) y₀).continuousAt
        ((isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀))
    exact ((hφ y₀).continuousAt.comp_of_eq he_symm_cont (by simp [e])).preimage_mem_nhds
      ((isOpen_chartBall_image (E := ℂ) (φ y₀)).mem_nhds
        (by simpa [e] using self_mem_chartBall_image (E := ℂ) (φ y₀)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds (mem_ball_self (chartBallRadius_pos (E := E) y₀))) h_pre)
  have hU_mem : e.source ∩ e ⁻¹' ball (e y₀) δ ∈ 𝓝 y₀ :=
    inter_mem (extChartAt_source_mem_nhds y₀)
      ((continuousAt_extChartAt y₀).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
  filter_upwards [hU_mem] with y ⟨hy_src, hy_ball⟩
  change iteratedIntegralLocal y₀
    (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) m _) y = _
  rw [webPullbackPureWedge, exteriorToTensorPower_ιMulti, map_antisymPureTensor, map_smul, map_sum]
  simp_rw [map_smul, DirectSum.lof_eq_of]
  rw [map_sum, Pi.smul_apply, smul_eq_mul]
  have hy_V : φ y ∈ V := by
    have hmem : φ (e.symm (e y)) ∈ V := (hδ_sub hy_ball).2; rwa [e.left_inv hy_src] at hmem
  rw [antisymHyperlogLocal_eq_iteratedIntegralLocal σ (φ y₀) hy_V, subTensorToFull_of]
  change _ = iteratedIntegralLocal (φ y₀)
    (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm ℂ (puncturedPlaneOpens σ))) m _) (φ y)
  rw [antisymHyperlogTensor, map_antisymPureTensor, map_smul, map_sum]
  simp_rw [map_smul, DirectSum.lof_eq_of]
  rw [map_sum, Pi.smul_apply, smul_eq_mul]; congr 1; simp only [Finset.sum_apply]
  let γ : ℝ → Y := fun s ↦ e.symm (e y₀ + (s : ℂ) • (e y - e y₀))
  have hseg_sub (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      e y₀ + (s : ℂ) • (e y - e y₀) ∈ ball (e y₀) δ := by
    rw [show e y₀ + (s : ℂ) • (e y - e y₀) = (1 - s) • e y₀ + s • e y by
      rw [Complex.coe_smul]; module]
    exact convex_ball _ _ (mem_ball_self hδ_pos) hy_ball (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
  have hγ_ball : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ e.symm '' chartBall E y₀ := fun s hs ↦
    ⟨_, (hδ_sub (hseg_sub s hs)).1, rfl⟩
  have hφγ_ball : ∀ s ∈ Icc (0 : ℝ) 1, φ (γ s) ∈ V := fun s hs ↦ (hδ_sub (hseg_sub s hs)).2
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) := by
    have hline : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
        (fun s : ℝ ↦ e y₀ + (s : ℂ) • (e y - e y₀)) (Icc 0 1) :=
      (contDiff_const.add
        ((Complex.ofRealCLM.contDiff.of_le le_top).smul contDiff_const)).contMDiff.contMDiffOn
    have he_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm e.target := fun w hw ↦
      (contMDiffAt_restrictScalars_one ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E))
        (n := (ω : WithTop ℕ∞)) y₀ w hw).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hw))).contMDiffWithinAt
    exact he_symm.comp hline fun s hs ↦ ball_chartBallRadius_subset y₀ (hδ_sub (hseg_sub s hs)).1
  have hγ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 :=
    .of_contMDiffOn zero_lt_one hγ_cd
  have hφ_r : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 φ := fun x ↦ contMDiffAt_restrictScalars_one (hφ x)
  have hφγ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 (φ ∘ γ) 0 1 :=
    .of_contMDiffOn zero_lt_one (hφ_r.comp_contMDiffOn hγ_cd)
  have hγ0 : γ 0 = y₀ := by simp [γ, e]
  have hγ1 : γ 1 = y := by
    simp only [γ, Complex.ofReal_one, one_smul, add_sub_cancel]; exact e.left_inv hy_src
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, map_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  have hL₁ := iteratedIntegralList_eq_iteratedIntegralLocal y₀ hγ_pw hγ0 hγ_ball
    ((List.ofFn τ).map fun k ↦ (dlogOnPuncturedPlane σ k).pullback hφ)
    (fun η hη ↦ let ⟨k, _, hk⟩ := List.mem_map.mp hη
      hk ▸ isClosedForm_pullback_of_finrank_le_one (by simp) hφ _)
    (by
      rw [List.pairwise_iff_get]; intro a b _; simp only [List.get_eq_getElem, List.getElem_map]
      exact wedgeZero_pullback_of_finrank_le_one (by simp) hφ _ _)
    ⟨zero_le_one, le_rfl⟩
  have hL₂ := iteratedIntegralList_eq_iteratedIntegralLocal (φ y₀) hφγ_pw (congrArg φ hγ0)
    hφγ_ball ((List.ofFn τ).map (dlogOnPuncturedPlane σ)) (dlog_list_isClosedForm σ _)
    (dlog_list_wedgeZero σ _) ⟨zero_le_one, le_rfl⟩
  have hpb := iteratedIntegralList_pullback hφ hγ_pw
    ((List.ofFn τ).map (dlogOnPuncturedPlane σ)) ⟨zero_le_one, le_rfl⟩
  rw [List.map_map] at hpb
  have hpb' : iteratedIntegralList γ
      ((List.ofFn τ).map fun k ↦ (dlogOnPuncturedPlane σ k).pullback hφ) 1 =
      iteratedIntegralList (φ ∘ γ) ((List.ofFn τ).map (dlogOnPuncturedPlane σ)) 1 := hpb
  rw [hL₁, hL₂] at hpb'; dsimp only [Function.comp_apply] at hpb'; rw [hγ1] at hpb'
  rw [directSum_of_tprod_eq (by rw [List.length_map, List.length_ofFn]) _
    (fun k ↦ (webPullbackFormSpace hφ).subtype
      ⟨(dlogOnPuncturedPlane σ (τ k)).pullback hφ,
        dlogPullback_mem_webPullbackFormSpace hφ (τ k)⟩)
    (fun _ ↦ by simp), directSum_of_tprod_eq (by rw [List.length_map, List.length_ofFn]) _
    (fun k ↦ (hyperlogFormSpace σ).subtype
      ⟨dlogOnPuncturedPlane σ (τ k),
        dlogOnPuncturedPlane_mem_hyperlogFormSpace σ (τ k)⟩)
    (fun _ ↦ by simp)] at hpb'
  exact hpb'

/-- Germ identification of `iteratedIntegralGerm` on a web-pullback antisymmetric tensor. -/
theorem iteratedIntegralGerm_webPullback_eq_comp
    {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*} {Hsub : ι → Submodule ℂ H} {i : ι}
    {m : ℕ} {σ : Fin m → ℂ} {φ : Y → puncturedPlaneOpens σ}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ) (ws : Fin m → Hsub i)
    (hws : ∀ k, ((ws k : H) : HolomorphicOneForm E Y) = (dlogOnPuncturedPlane σ k).pullback hφ)
    (y₀ : Y) :
    iteratedIntegralGerm Hsub y₀
      (DirectSum.of (fun w ↦ subTensorSpace Hsub w) m
        ⟨antisymPureTensor (fun k ↦ (ws k : H)), mem_subTensorSpace_webPullback ws⟩) =
      (antisymHyperlog σ (φ y₀)).compTendsto φ (hφ y₀).continuousAt.tendsto := by
  rw [iteratedIntegralGerm_apply, subTensorToFull_of, antisymHyperlog_eq_coe_local]
  have hmap : (PiTensorProduct.map fun _ : Fin m ↦ H.subtype)
      (antisymPureTensor (fun k ↦ (ws k : H))) =
      (PiTensorProduct.map fun _ : Fin m ↦ (webPullbackFormSpace hφ).subtype)
        (exteriorToTensorPower (webPullbackFormSpace hφ) m (webPullbackPureWedge hφ)) := by
    rw [webPullbackPureWedge, exteriorToTensorPower_ιMulti,
      map_antisymPureTensor, map_antisymPureTensor]
    congr 2; funext τ; congr 2; funext k; exact hws (τ k)
  rw [hmap]
  exact Filter.Germ.coe_eq.mpr (iteratedIntegralLocal_webPullback_eventuallyEq hφ y₀)

end WebPullback

end Complex

end
