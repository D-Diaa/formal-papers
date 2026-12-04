module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Euclidean Coordinate Splitting, Schwartz Slicing, and Fubini Lifting

Under standard Lean axioms, this file develops block-coordinate splitting of finite-dimensional
Euclidean spaces `ℝ^(k + l) ≃ ℝ^k × ℝ^l`, horizontal slicing of Schwartz functions, the partial
inverse Fourier transform formula for slices, cylindrical frequency support restriction, and Fubini
lifting of `ℓ^p(L^p)` decoupling inequalities.

## Main definitions

* `PaperLib.MeasureTheory.euclidSplitLIE`: linear isometric equivalence splitting `ℝ^(k + l)` into
  `WithLp 2 (ℝ^k × ℝ^l)`.
* `PaperLib.MeasureTheory.euclidSplitCLE`: continuous linear equivalence splitting `ℝ^(k + l)` into
  `ℝ^k × ℝ^l`.
* `PaperLib.MeasureTheory.schwartzSlice`: horizontal restriction `x ↦ f(x, y)` of a Schwartz
  function `f` on `ℝ^(k + l)` to a Schwartz function on `ℝ^k`.

## Main results

* `PaperLib.MeasureTheory.euclidSplitCLE_inner`: block-orthogonal inner product identity for
  `(euclidSplitCLE k l).symm`.
* `PaperLib.MeasureTheory.measurePreserving_euclidSplitCLE_symm`,
  `PaperLib.MeasureTheory.measurePreserving_euclidSplitCLE`: Lebesgue measure preservation for the
  coordinate splitting equivalence and its inverse.
* `PaperLib.MeasureTheory.fourier_schwartzSlice`: partial inverse Fourier transform formula for a
  horizontal Schwartz slice.
* `PaperLib.MeasureTheory.tsupport_fourier_schwartzSlice_subset`: cylindrical frequency support
  `S × ℝ^l` restricts to frequency support in `S` on every slice.
* `PaperLib.MeasureTheory.eLpNorm_sum_prod_lift`: Fubini lifting of `ℓ^p(L^p)` decoupling
  inequalities from `ℝ^k` to `ℝ^(k + l)` with identical constant.

## References

* J. Bourgain and C. Demeter, *The proof of the `l^2` Decoupling Conjecture*, Annals of
  Mathematics 182 (2015), 351–389, DOI: 10.4007/annals.2015.182.1.9.
* J. Bourgain and C. Demeter, *A study guide for the `l^2` decoupling theorem*, Chinese Annals of
  Mathematics, Series B 38 (2017), 173–200, DOI: 10.1007/s11401-016-1066-1.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge University Press,
  2019, DOI: 10.1017/9781108584401.
* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, DOI: 10.1007/978-1-4939-1194-3.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993,
  DOI: 10.1515/9781400883929.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open Complex Real

/-- Linear isometric equivalence splitting `ℝ^(k + l)` into `WithLp 2 (ℝ^k × ℝ^l)`. -/
@[expose]
noncomputable def euclidSplitLIE (k l : ℕ) :
    EuclideanSpace ℝ (Fin (k + l)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2
        (WithLp.toLp 2 fun i : Fin k ↦ x (Fin.castAdd l i),
         WithLp.toLp 2 fun j : Fin l ↦ x (Fin.natAdd k j))
      invFun := fun p ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ p.ofLp.1 i) (fun j ↦ p.ofLp.2 j))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext i <;> rfl
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        ext i <;> rfl
      left_inv := fun x ↦ by
        ext i
        refine Fin.addCases ?_ ?_ i
        · intro a; simp
        · intro b; simp
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        · simp
        · simp }
  norm_map' := fun x ↦ by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castAdd l i)),
        WithLp.toLp 2 (fun j : Fin l ↦ x (Fin.natAdd k j)))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castAdd l i)),
        WithLp.toLp 2 (fun j : Fin l ↦ x (Fin.natAdd k j)))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      rfl
    have h1 : 0 ≤ ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castAdd l i)),
        WithLp.toLp 2 (fun j : Fin l ↦ x (Fin.natAdd k j)))‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

/-- Continuous linear equivalence splitting `ℝ^(k + l)` into `ℝ^k × ℝ^l`. -/
@[expose]
noncomputable def euclidSplitCLE (k l : ℕ) :
    EuclideanSpace ℝ (Fin (k + l)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) :=
  (euclidSplitLIE k l).toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv

/-- First-block coordinate projection of `euclidSplitCLE k l x`. -/
@[simp]
lemma euclidSplitCLE_fst (k l : ℕ) (x : EuclideanSpace ℝ (Fin (k + l))) (i : Fin k) :
    (euclidSplitCLE k l x).1 i = x (Fin.castAdd l i) := rfl

/-- Second-block coordinate projection of `euclidSplitCLE k l x`. -/
@[simp]
lemma euclidSplitCLE_snd (k l : ℕ) (x : EuclideanSpace ℝ (Fin (k + l))) (j : Fin l) :
    (euclidSplitCLE k l x).2 j = x (Fin.natAdd k j) := rfl

/-- Evaluation of `(euclidSplitCLE k l).symm (x, y)` on the first `k` coordinates. -/
@[simp]
lemma euclidSplitCLE_symm_castAdd (k l : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin l)) (i : Fin k) :
    (euclidSplitCLE k l).symm (x, y) (Fin.castAdd l i) = x i := by
  change Fin.addCases (fun a ↦ x a) (fun b ↦ y b) (Fin.castAdd l i) = x i
  simp

/-- Evaluation of `(euclidSplitCLE k l).symm (x, y)` on the last `l` coordinates. -/
@[simp]
lemma euclidSplitCLE_symm_natAdd (k l : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin l)) (j : Fin l) :
    (euclidSplitCLE k l).symm (x, y) (Fin.natAdd k j) = y j := by
  change Fin.addCases (fun a ↦ x a) (fun b ↦ y b) (Fin.natAdd k j) = y j
  simp

/-- Block-orthogonal inner product formula for `(euclidSplitCLE k l).symm`. -/
lemma euclidSplitCLE_inner (k l : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin k))
    (y₁ y₂ : EuclideanSpace ℝ (Fin l)) :
    ⟪(euclidSplitCLE k l).symm (x₁, y₁), (euclidSplitCLE k l).symm (x₂, y₂)⟫ =
      ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_add,
    euclidSplitCLE_symm_castAdd, euclidSplitCLE_symm_natAdd]

/-- `(euclidSplitCLE k l).symm` preserves Lebesgue measure from `ℝ^k × ℝ^l` to `ℝ^(k + l)`. -/
lemma measurePreserving_euclidSplitCLE_symm (k l : ℕ) :
    MeasurePreserving (euclidSplitCLE k l).symm (volume.prod volume) volume :=
  (euclidSplitLIE k l).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l)))

/-- `euclidSplitCLE k l` preserves Lebesgue measure from `ℝ^(k + l)` to `ℝ^k × ℝ^l`. -/
lemma measurePreserving_euclidSplitCLE (k l : ℕ) :
    MeasurePreserving (euclidSplitCLE k l) volume (volume.prod volume) :=
  (measurePreserving_euclidSplitCLE_symm k l).symm
    (euclidSplitCLE k l).symm.toHomeomorph.toMeasurableEquiv

/-- Restricting a Schwartz function on `ℝ^(k + l)` to the horizontal slice `x ↦ f(x, y)`. -/
@[expose]
noncomputable def schwartzSlice {k l : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ))
    (y : EuclideanSpace ℝ (Fin l)) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + l)) :=
    fun x ↦ (euclidSplitCLE k l).symm (x, y)
  have hg_eq : g = fun x ↦ (euclidSplitCLE k l).symm (x, 0) +
      (euclidSplitCLE k l).symm (0, y) := by
    ext x i
    refine Fin.addCases ?_ ?_ i <;> simp [g]
  have hL : (fun x : EuclideanSpace ℝ (Fin k) ↦
      (euclidSplitCLE k l).symm (x, 0)).HasTemperateGrowth :=
    ((euclidSplitCLE k l).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin l)))).hasTemperateGrowth
  have hg_temp : g.HasTemperateGrowth := by
    rw [hg_eq]
    exact hL.add (Function.HasTemperateGrowth.const _)
  have hg_anti : AntilipschitzWith 1 g := by
    refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hdiff : g x₁ - g x₂ = (euclidSplitCLE k l).symm (x₁ - x₂, 0) := by
      ext i; refine Fin.addCases ?_ ?_ i <;> simp [g]
    rw [hdiff]
    have hsq : ‖(euclidSplitCLE k l).symm (x₁ - x₂, 0)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      simp [euclidSplitCLE_symm_castAdd, euclidSplitCLE_symm_natAdd]
    nlinarith [norm_nonneg ((euclidSplitCLE k l).symm (x₁ - x₂, 0)), norm_nonneg (x₁ - x₂)]
  SchwartzMap.compCLMOfAntilipschitz ℂ hg_temp hg_anti f

/-- Pointwise evaluation of the horizontal Schwartz slice `schwartzSlice f y`. -/
@[simp]
lemma schwartzSlice_apply {k l : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ))
    (y : EuclideanSpace ℝ (Fin l)) (x : EuclideanSpace ℝ (Fin k)) :
    schwartzSlice f y x = f ((euclidSplitCLE k l).symm (x, y)) := rfl

/-- Fourier transform of a horizontal slice `schwartzSlice f y` as a partial inverse transform. -/
lemma fourier_schwartzSlice {k l : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ))
    (y : EuclideanSpace ℝ (Fin l)) (ξ : EuclideanSpace ℝ (Fin k)) :
    𝓕 (schwartzSlice f y : EuclideanSpace ℝ (Fin k) → ℂ) ξ =
      ∫ η : EuclideanSpace ℝ (Fin l),
        𝐞 ⟪y, η⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
          ((euclidSplitCLE k l).symm (ξ, η)) := by
  let g : EuclideanSpace ℝ (Fin k) → ℂ := fun ξ' ↦
    ∫ η : EuclideanSpace ℝ (Fin l),
      𝐞 ⟪y, η⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
        ((euclidSplitCLE k l).symm (ξ', η))
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
      𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p))
      (volume.prod volume) := by
    have hS : Integrable (⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ))) volume :=
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ)).integrable
    rw [SchwartzMap.fourier_coe] at hS
    exact (measurePreserving_euclidSplitCLE_symm k l).integrable_comp_emb
      (euclidSplitCLE k l).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding |>.mpr hS
  have hF_mod_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
      𝐞 ⟪y, p.2⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p))
      (volume.prod volume) := by
    refine hF_int.norm.mono ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
          𝐞 ⟪y, p.2⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
            ((euclidSplitCLE k l).symm p)) := by
        have hFc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
        exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
          (hFc.comp (euclidSplitCLE k l).symm.continuous)
      exact hcont.aestronglyMeasurable
    · simp [Circle.norm_smul]
  have hg_int : Integrable g volume := hF_mod_int.integral_prod_left
  have hinv : ∀ x : EuclideanSpace ℝ (Fin k), 𝓕⁻ g x = schwartzSlice f y x := by
    intro x
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
        𝐞 ⟪x, p.1⟫ • (𝐞 ⟪y, p.2⟫ •
          𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p)))
        (volume.prod volume) := by
      refine hF_int.norm.mono ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · have hFc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
            𝐞 ⟪x, p.1⟫ • (𝐞 ⟪y, p.2⟫ •
              𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p))) :=
          (Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst)).smul
            ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
              (hFc.comp (euclidSplitCLE k l).symm.continuous))
        exact hcont.aestronglyMeasurable
      · simp [Circle.norm_smul]
    calc 𝓕⁻ g x = ∫ ξ' : EuclideanSpace ℝ (Fin k),
            𝐞 ⟪x, ξ'⟫ • ∫ η : EuclideanSpace ℝ (Fin l),
              𝐞 ⟪y, η⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
                ((euclidSplitCLE k l).symm (ξ', η)) := by
          simp only [Real.fourierInv_eq, g]
          congr 1 with ξ'
          rw [real_inner_comm]
      _ = ∫ ξ' : EuclideanSpace ℝ (Fin k), ∫ η : EuclideanSpace ℝ (Fin l),
            𝐞 ⟪x, ξ'⟫ • (𝐞 ⟪y, η⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (ξ', η))) := by
          congr 1 with ξ'
          simp_rw [Circle.smul_def]
          exact (integral_const_mul _ _).symm
      _ = ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l),
            𝐞 ⟪(euclidSplitCLE k l).symm (x, y), (euclidSplitCLE k l).symm p⟫ •
              𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p) := by
          rw [← integral_prod _ hprod_int]
          congr 1 with p
          rw [smul_smul, ← AddChar.map_add_eq_mul, euclidSplitCLE_inner]
      _ = ∫ ζ : EuclideanSpace ℝ (Fin (k + l)),
            𝐞 ⟪(euclidSplitCLE k l).symm (x, y), ζ⟫ •
              𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ζ := by
          exact (measurePreserving_euclidSplitCLE_symm k l).integral_comp
            (euclidSplitCLE k l).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
            (fun ζ ↦ 𝐞 ⟪(euclidSplitCLE k l).symm (x, y), ζ⟫ •
              𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ζ)
      _ = 𝓕⁻ (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) ((euclidSplitCLE k l).symm (x, y)) := by
          simp only [Real.fourierInv_eq]
          congr 1 with ζ
          rw [real_inner_comm]
      _ = schwartzSlice f y x := by
          rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
            FourierTransform.fourierInv_fourier_eq]
          rfl
  have hinv_eq : 𝓕⁻ g = (schwartzSlice f y : EuclideanSpace ℝ (Fin k) → ℂ) := funext hinv
  have hg_cont : Continuous g := by
    have hFc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
    -- Dominated convergence for continuity of `ξ' ↦ ∫ η, 𝐞 ⟪y, η⟫ • 𝓕 f (ξ', η)`.
    rw [continuous_iff_continuousAt]
    intro ξ₀
    have hbound : ∀ ξ' η, ‖𝐞 ⟪y, η⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
        ((euclidSplitCLE k l).symm (ξ', η))‖ ≤
        (2 ^ (l + 1) * (Finset.Iic (l + 1, 0)).sup
          (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 f)) *
          (1 + ‖η‖) ^ (-((l + 1 : ℕ) : ℝ)) := by
      intro ξ' η
      rw [Circle.norm_smul, ← SchwartzMap.fourier_coe]
      have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (l + 1, 0))
        le_rfl le_rfl (𝓕 f) ((euclidSplitCLE k l).symm (ξ', η))
      rw [norm_iteratedFDeriv_zero] at hsem
      have hη_le : ‖η‖ ≤ ‖(euclidSplitCLE k l).symm (ξ', η)‖ := by
        have hsq : ‖η‖ ^ 2 ≤ ‖(euclidSplitCLE k l).symm (ξ', η)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
          simp only [euclidSplitCLE_symm_castAdd, euclidSplitCLE_symm_natAdd]
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖ξ'.ofLp i‖]
        nlinarith [norm_nonneg η, norm_nonneg ((euclidSplitCLE k l).symm (ξ', η))]
      have hpos : 0 < (1 + ‖η‖) ^ (l + 1) := by positivity
      have hmul : (1 + ‖η‖) ^ (l + 1) * ‖(𝓕 f) ((euclidSplitCLE k l).symm (ξ', η))‖ ≤
          2 ^ (l + 1) * (Finset.Iic (l + 1, 0)).sup
            (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 f) := by
        calc (1 + ‖η‖) ^ (l + 1) * ‖(𝓕 f) ((euclidSplitCLE k l).symm (ξ', η))‖
            ≤ (1 + ‖(euclidSplitCLE k l).symm (ξ', η)‖) ^ (l + 1) *
                ‖(𝓕 f) ((euclidSplitCLE k l).symm (ξ', η))‖ := by
              gcongr
          _ ≤ _ := hsem
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ hpos).mpr (by linarith)
    refine continuousAt_of_dominated (bound := fun η ↦
      (2 ^ (l + 1) * (Finset.Iic (l + 1, 0)).sup
        (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 f)) *
        (1 + ‖η‖) ^ (-((l + 1 : ℕ) : ℝ))) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun ξ' ↦
        ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul
          (hFc.comp ((euclidSplitCLE k l).symm.continuous.comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ' ↦ Filter.Eventually.of_forall fun η ↦ hbound ξ' η
    · have h1 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) : ℝ) < ((l + 1 : ℕ) : ℝ) := by
        simp
      exact (integrable_one_add_norm h1).const_mul _
    · exact Filter.Eventually.of_forall fun η ↦
        ((Real.continuous_fourierChar.comp continuous_const).smul
          (hFc.comp ((euclidSplitCLE k l).symm.continuous.comp
            (continuous_id.prodMk continuous_const)))).continuousAt
  have hinv_int : Integrable (𝓕⁻ g) volume := by
    rw [hinv_eq]
    exact (schwartzSlice f y).integrable
  have hFg_int : Integrable (𝓕 g) volume := by
    have hneg : 𝓕 g = fun x ↦ 𝓕⁻ g (-x) := by
      ext x
      simp only [Real.fourier_eq, Real.fourierInv_eq, inner_neg_right]
    rw [hneg]
    exact hinv_int.comp_neg
  have hfg : 𝓕 (𝓕⁻ g) ξ = g ξ := hg_int.fourier_fourierInv_eq hFg_int hg_cont.continuousAt
  simpa [hinv_eq] using hfg

/-- Cylindrical frequency support `S × ℝ^l` of `f` restricts to support in `S` on each slice. -/
lemma tsupport_fourier_schwartzSlice_subset {k l : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ)) (y : EuclideanSpace ℝ (Fin l))
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsClosed S)
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) ⊆
      (euclidSplitCLE k l).symm '' (S ×ˢ Set.univ)) :
    tsupport (𝓕 (schwartzSlice f y : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ S := by
  refine closure_minimal ?_ hS
  intro ξ hξ
  rw [Function.mem_support, fourier_schwartzSlice] at hξ
  by_contra hnot
  apply hξ
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hnot_ts : (euclidSplitCLE k l).symm (ξ, η) ∉
      tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
    intro hmem
    rcases hf hmem with ⟨⟨ξ', η'⟩, ⟨hξ', _⟩, heq⟩
    have hpair : (ξ', η') = (ξ, η) := (euclidSplitCLE k l).symm.injective heq
    exact hnot ((Prod.mk.inj hpair).1 ▸ hξ')
  have h0 : 𝓕 (f : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm (ξ, η)) = 0 :=
    image_eq_zero_of_notMem_tsupport hnot_ts
  simp [h0]

/-- Fubini lifting of `ℓ^p(L^p)` decoupling from `ℝ^k` to `ℝ^(k + l)` with identical constant. -/
theorem eLpNorm_sum_prod_lift {ι : Type*} {k l : ℕ} {p C : ℝ} (hp : 0 < p)
    (s : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ))
    (hslice : ∀ y : EuclideanSpace ℝ (Fin l),
      eLpNorm (∑ c ∈ s, (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          (∑ c ∈ s, eLpNorm (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) :
    eLpNorm (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        (∑ c ∈ s, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hsum_cont : Continuous (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
    have heq : (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) =
        fun x ↦ ∑ c ∈ s, f c x := by ext x; simp
    rw [heq]
    exact continuous_finsetSum s fun c _ ↦ (f c).continuous
  have hsum_meas : AEStronglyMeasurable
      (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) volume :=
    hsum_cont.aestronglyMeasurable
  have hpow : ∀ y : EuclideanSpace ℝ (Fin l),
      ∫⁻ x : EuclideanSpace ℝ (Fin k),
          ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ))
            ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p ≤
        ENNReal.ofReal C ^ p *
          ∑ c ∈ s, ∫⁻ x : EuclideanSpace ℝ (Fin k),
            ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := by
    intro y
    have hy := hslice y
    have hsm1 : AEStronglyMeasurable
        (∑ c ∈ s, (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ)) volume := by
      have hc : Continuous
          (∑ c ∈ s, (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ)) := by
        have heq : (∑ c ∈ s, (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ)) =
            fun x ↦ ∑ c ∈ s, schwartzSlice (f c) y x := by ext x; simp
        rw [heq]
        exact continuous_finsetSum s fun c _ ↦ (schwartzSlice (f c) y).continuous
      exact hc.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsm1, hptoReal] at hy
    have hpow_hy := ENNReal.rpow_le_rpow hy hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow_hy
    have hterm : ∀ c ∈ s,
        eLpNorm (schwartzSlice (f c) y : EuclideanSpace ℝ (Fin k) → ℂ)
            (ENNReal.ofReal p) volume ^ p =
          ∫⁻ x : EuclideanSpace ℝ (Fin k),
            ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := fun c _ ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
        (schwartzSlice (f c) y).continuous.aestronglyMeasurable, hptoReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      rfl
    simpa only [Finset.sum_apply, schwartzSlice_apply, Finset.sum_congr rfl hterm] using hpow_hy
  have hlhs_eq : ∫⁻ z : EuclideanSpace ℝ (Fin (k + l)),
        ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) z‖ₑ ^ p =
      ∫⁻ y : EuclideanSpace ℝ (Fin l), ∫⁻ x : EuclideanSpace ℝ (Fin k),
        ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ))
          ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := by
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin (k + l)) ↦
        ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) z‖ₑ ^ p :=
      hsum_cont.eNorm.measurable.pow_const p
    rw [← (measurePreserving_euclidSplitCLE_symm k l).lintegral_comp hm]
    exact lintegral_prod_symm _
      (hm.comp (euclidSplitCLE k l).symm.continuous.measurable).aemeasurable
  have hrhs_eq : ∀ c ∈ s,
      ∫⁻ z : EuclideanSpace ℝ (Fin (k + l)),
          ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ) z‖ₑ ^ p =
        ∫⁻ y : EuclideanSpace ℝ (Fin l), ∫⁻ x : EuclideanSpace ℝ (Fin k),
          ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
            ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := fun c _ ↦ by
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin (k + l)) ↦
        ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ) z‖ₑ ^ p :=
      (f c).continuous.eNorm.measurable.pow_const p
    rw [← (measurePreserving_euclidSplitCLE_symm k l).lintegral_comp hm]
    exact lintegral_prod_symm _
      (hm.comp (euclidSplitCLE k l).symm.continuous.measurable).aemeasurable
  have hint_le : ∫⁻ z : EuclideanSpace ℝ (Fin (k + l)),
        ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) z‖ₑ ^ p ≤
      ENNReal.ofReal C ^ p *
        ∑ c ∈ s, ∫⁻ z : EuclideanSpace ℝ (Fin (k + l)),
          ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ) z‖ₑ ^ p := by
    rw [hlhs_eq]
    calc ∫⁻ y, ∫⁻ x, ‖(∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ))
            ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p
        ≤ ∫⁻ y, ENNReal.ofReal C ^ p *
            ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := lintegral_mono hpow
      _ = ENNReal.ofReal C ^ p *
            ∫⁻ y, ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
      _ = ENNReal.ofReal C ^ p *
            ∑ c ∈ s, ∫⁻ y, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)
              ((euclidSplitCLE k l).symm (x, y))‖ₑ ^ p := by
          congr 1
          refine lintegral_finsetSum s fun c _ ↦ ?_
          have hm : Measurable fun p' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦
              ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ) ((euclidSplitCLE k l).symm p')‖ₑ ^ p :=
            ((f c).continuous.comp (euclidSplitCLE k l).symm.continuous).eNorm.measurable.pow_const
              p
          exact hm.lintegral_prod_left
      _ = ENNReal.ofReal C ^ p *
            ∑ c ∈ s, ∫⁻ z, ‖(f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ) z‖ₑ ^ p := by
          congr 1; exact Finset.sum_congr rfl fun c hc ↦ (hrhs_eq c hc).symm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsum_meas, hptoReal]
  have hroot := ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (f c).continuous.aestronglyMeasurable,
    hptoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

end PaperLib.MeasureTheory
