module

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Polynomial.BernsteinLax

import PaperLib.Analysis.Polynomial.ConjReciprocalRoots

/-!
# Real Trigonometric Polynomials and Complex Fejér–Riesz Spectral Factorization

Real trigonometric polynomial subspace `AddCircle.realTrigPolySubspace (2 * Real.pi) L`, its
conjugate-reciprocal equivalence `AddCircle.realTrigPolyEquivConjRecip`, the closed pointed cone
`AddCircle.nonnegTrigPolyCone`, and the complex Fejér–Riesz spectral factorization theorem.

## Main declarations

* `AddCircle.mem_realTrigPolySubspace_iff_ofReal`, `AddCircle.realTrigPolySubspace_mono`,
  `AddCircle.one_mem_realTrigPolySubspace`, `AddCircle.mul_mem_realTrigPolySubspace`,
  `AddCircle.instFiniteDimensionalRealTrigPolySubspace`, `AddCircle.finrank_realTrigPolySubspace`,
  `AddCircle.fourierCoeff_ofReal_neg`, `AddCircle.ofReal_realTrigPoly_eq_sum_fourierCoeff`,
  `AddCircle.ofReal_realTrigPoly_coe_eq_sum_fourierCoeff`.
* `AddCircle.realTrigPolyEquivConjRecip`, `AddCircle.realTrigPolyEquivConjRecip_apply`,
  `AddCircle.coeff_realTrigPolyEquivConjRecip`,
  `AddCircle.ofReal_apply_eq_exp_mul_eval_realTrigPolyEquivConjRecip`.
* `AddCircle.nonnegTrigPolyCone`, `AddCircle.mem_nonnegTrigPolyCone_iff`,
  `AddCircle.mem_nonnegTrigPolyCone_iff_forall_real`,
  `AddCircle.mem_nonnegTrigPolyCone_iff_forall_nonneg`, `AddCircle.isClosed_nonnegTrigPolyCone`.
* `Polynomial.exists_fejerRiesz_factor_of_conjReciprocal`,
  `AddCircle.trigPolyOfPolyNormSq`, `AddCircle.exists_fejerRiesz_factor`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace AddCircle

local instance instFactTwoPiPosSpectralFactorRealTrigPoly : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### 1. Real Trigonometric Polynomial Subspace on `AddCircle (2 * π)` -/

section RealTrigPoly

private noncomputable def ofRealTrigMap :
    C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℂ) :=
  Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi))

@[simp] private lemma ofRealTrigMap_apply (f : C(AddCircle (2 * Real.pi), ℝ))
    (x : AddCircle (2 * Real.pi)) : ofRealTrigMap f x = (f x : ℂ) := rfl

private lemma fourier_two_pi_coe_apply (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * θ * Complex.I) := by
  rw [fourier_coe_apply]; congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma injOn_exp_Ioo_zero_one :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ioo 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq; obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hm
  have hm0 : m = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.two_le_pi, hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [Real.two_le_pi, hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  subst hm0; simpa using him

private lemma fourier_pow_nat (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) 1 x ^ m = fourier (T := 2 * Real.pi) (m : ℤ) x := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ, ih, ← fourier_add, Nat.cast_add, Nat.cast_one]

private lemma ofReal_realFourierCos_eq (k : ℕ) :
    ofRealTrigMap (realFourierCos (2 * Real.pi) k) = ((1 / 2 : ℝ) : ℂ) •
      (fourier (T := 2 * Real.pi) (k : ℤ) + fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
  ext x; simp only [ofRealTrigMap_apply, realFourierCos_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, fourier_neg]; rw [Complex.add_conj]; push_cast; ring

private lemma ofReal_realFourierSin_eq (k : ℕ) :
    ofRealTrigMap (realFourierSin (2 * Real.pi) k) = (-Complex.I / 2 : ℂ) •
      (fourier (T := 2 * Real.pi) (k : ℤ) - fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
  ext x; simp only [ofRealTrigMap_apply, realFourierSin_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, smul_eq_mul, fourier_neg]; rw [Complex.sub_conj]; push_cast
  linear_combination ((fourier (T := 2 * Real.pi) (k : ℤ) x).im : ℂ) * Complex.I_sq

/-- Hermitian symmetry of the complex Fourier coefficients of a real-valued continuous function on
`AddCircle (2 * Real.pi)`. -/
theorem fourierCoeff_ofReal_neg (f : C(AddCircle (2 * Real.pi), ℝ)) (k : ℤ) :
    fourierCoeff (fun x ↦ (f x : ℂ)) (-k) = star (fourierCoeff (fun x ↦ (f x : ℂ)) k) := by
  simpa [Complex.star_def] using TauCeti.fourierCoeff_star (fun x ↦ (f x : ℂ)) (-k)

private lemma fourierCoeff_ofReal_zero_im (f : C(AddCircle (2 * Real.pi), ℝ)) :
    (fourierCoeff (fun x ↦ (f x : ℂ)) 0).im = 0 := by
  have h0 := fourierCoeff_ofReal_neg f 0; rw [neg_zero] at h0
  have him := congrArg Complex.im h0; rw [Complex.star_def, Complex.conj_im] at him; linarith

private lemma trigPoly_eq_sum_fourierCoeff (L : ℕ)
    {F : C(AddCircle (2 * Real.pi), ℂ)} (hF : F ∈ trigPolySubspace (2 * Real.pi) L) :
    F = ∑ k ∈ Finset.Icc (-(L : ℤ)) L, fourierCoeff F k • fourier (T := 2 * Real.pi) k := by
  let P : trigPolySubspace (2 * Real.pi) L := ⟨F, hF⟩
  have hval := congrArg Subtype.val ((trigPolyBasis (T := 2 * Real.pi) L).sum_repr P).symm
  rw [Submodule.coe_sum] at hval
  simp_rw [SetLike.val_smul, coe_trigPolyBasis, trigPolyBasis_repr_apply] at hval
  exact hval.trans (Finset.sum_coe_sort (Finset.Icc (-(L : ℤ)) L)
    (fun k ↦ fourierCoeff F k • fourier (T := 2 * Real.pi) k))

private lemma sum_Icc_neg_eq_zero_add_sum_pairs {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∀ L : ℕ, ∑ k ∈ Finset.Icc (-(L : ℤ)) L, g k =
      g 0 + ∑ k ∈ Finset.Icc 1 L, (g (k : ℤ) + g (-(k : ℤ)))
  | 0 => by simp
  | L + 1 => by
    have h1 : Finset.Icc (-((L + 1 : ℕ) : ℤ)) (L + 1 : ℕ) = insert ((L + 1 : ℕ) : ℤ)
        (insert (-((L + 1 : ℕ) : ℤ)) (Finset.Icc (-(L : ℤ)) L)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      show Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), sum_Icc_neg_eq_zero_add_sum_pairs g L,
      Finset.sum_add_distrib]; abel

/-- Complexified real trigonometric polynomial characterization: a continuous function `f` on
`AddCircle (2 * Real.pi)` belongs to `AddCircle.realTrigPolySubspace (2 * Real.pi) L` if and only
if its complexification belongs to `AddCircle.trigPolySubspace (2 * Real.pi) L`. -/
theorem mem_realTrigPolySubspace_iff_ofReal {L : ℕ} {f : C(AddCircle (2 * Real.pi), ℝ)} :
    f ∈ realTrigPolySubspace (2 * Real.pi) L ↔
      Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) f ∈
        trigPolySubspace (2 * Real.pi) L := by
  change f ∈ realTrigPolySubspace (2 * Real.pi) L ↔
    ofRealTrigMap f ∈ trigPolySubspace (2 * Real.pi) L
  constructor
  · intro hf; rw [realTrigPolySubspace_def] at hf
    induction hf using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · have hkL : k ≤ L := hk; rw [ofReal_realFourierCos_eq]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (fourier_mem_trigPolySubspace
          (by simp [hkL])) (fourier_mem_trigPolySubspace (by simp [hkL])))
      · have hkL : k ≤ L := hk; rw [ofReal_realFourierSin_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (fourier_mem_trigPolySubspace
          (by simp [hkL])) (fourier_mem_trigPolySubspace (by simp [hkL])))
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih =>
      rw [show ofRealTrigMap (c • x) = (c : ℂ) • ofRealTrigMap x by ext y; simp [Complex.real_smul]]
      exact Submodule.smul_mem _ (c : ℂ) ih
  · intro hF; let c : ℤ → ℂ := fun k ↦ fourierCoeff (fun x ↦ (f x : ℂ)) k
    have hP_sum := trigPoly_eq_sum_fourierCoeff L hF
    change ofRealTrigMap f =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) L, c k • fourier (T := 2 * Real.pi) k at hP_sum
    have hpair : ∀ k : ℕ, c (k : ℤ) • fourier (T := 2 * Real.pi) (k : ℤ) +
          c (-(k : ℤ)) • fourier (T := 2 * Real.pi) (-(k : ℤ)) =
        ofRealTrigMap ((2 * (c (k : ℤ)).re) • realFourierCos (2 * Real.pi) k -
          (2 * (c (k : ℤ)).im) • realFourierSin (2 * Real.pi) k) := fun k ↦ by
      ext x; have hck : c (-(k : ℤ)) = star (c (k : ℤ)) := fourierCoeff_ofReal_neg f k
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ofRealTrigMap_apply,
        ContinuousMap.sub_apply, realFourierCos_apply, realFourierSin_apply, smul_eq_mul,
        hck, fourier_neg]; apply Complex.ext <;> simp <;> ring
    have hzero : c 0 • fourier (T := 2 * Real.pi) 0 =
        ofRealTrigMap ((c 0).re • realFourierCos (2 * Real.pi) 0) := by
      ext x; simp only [ContinuousMap.smul_apply, ofRealTrigMap_apply, realFourierCos_apply,
        smul_eq_mul, fourier_zero, mul_one]
      exact Complex.ext (by simp) (by simpa using fourierCoeff_ofReal_zero_im f)
    let g : C(AddCircle (2 * Real.pi), ℝ) := (c 0).re • realFourierCos (2 * Real.pi) 0 +
      ∑ k ∈ Finset.Icc 1 L, ((2 * (c (k : ℤ)).re) • realFourierCos (2 * Real.pi) k -
        (2 * (c (k : ℤ)).im) • realFourierSin (2 * Real.pi) k)
    have hg_eq : ofRealTrigMap g = ofRealTrigMap f := by
      rw [hP_sum, sum_Icc_neg_eq_zero_add_sum_pairs (fun k ↦ c k • fourier (T := 2 * Real.pi) k) L,
        hzero]
      simp only [g, map_add, map_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hpair k).symm
    have hfg : f = g := ContinuousMap.ext fun x ↦ Complex.ofReal_injective <| by
      simpa [ofRealTrigMap_apply] using DFunLike.congr_fun hg_eq.symm x
    rw [hfg, realTrigPolySubspace_def]; refine Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl ⟨0, Nat.zero_le L, rfl⟩))) (Submodule.sum_mem _ fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; exact Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl ⟨k, hk.2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, hk.2, rfl⟩)))

/-- Degree monotonicity for `AddCircle.realTrigPolySubspace`. -/
theorem realTrigPolySubspace_mono {T : ℝ} {M N : ℕ} (hMN : M ≤ N) :
    realTrigPolySubspace T M ≤ realTrigPolySubspace T N := by
  rw [realTrigPolySubspace_def, realTrigPolySubspace_def]
  exact Submodule.span_mono (Set.union_subset_union
    (Set.image_mono fun _ hk ↦ le_trans hk hMN) (Set.image_mono fun _ hk ↦ le_trans hk hMN))

/-- The constant function `1` belongs to `AddCircle.realTrigPolySubspace (2 * Real.pi) L`. -/
theorem one_mem_realTrigPolySubspace (L : ℕ) :
    (1 : C(AddCircle (2 * Real.pi), ℝ)) ∈ realTrigPolySubspace (2 * Real.pi) L := by
  rw [mem_realTrigPolySubspace_iff_ofReal,
    show Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) 1 = 1 by ext x; simp]
  exact one_mem_trigPolySubspace (2 * Real.pi) L

/-- Pointwise multiplication maps `realTrigPolySubspace (2 * Real.pi) M × realTrigPolySubspace
(2 * Real.pi) N` into `realTrigPolySubspace (2 * Real.pi) (M + N)`. -/
theorem mul_mem_realTrigPolySubspace {M N : ℕ} {T₁ T₂ : C(AddCircle (2 * Real.pi), ℝ)}
    (h₁ : T₁ ∈ realTrigPolySubspace (2 * Real.pi) M)
    (h₂ : T₂ ∈ realTrigPolySubspace (2 * Real.pi) N) :
    T₁ * T₂ ∈ realTrigPolySubspace (2 * Real.pi) (M + N) := by
  rw [mem_realTrigPolySubspace_iff_ofReal] at h₁ h₂ ⊢
  rw [show Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) (T₁ * T₂) =
      Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) T₁ *
        Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) T₂ by ext x; simp]
  exact mul_mem_trigPolySubspace h₁ h₂

/-- Finite-dimensionality of `AddCircle.realTrigPolySubspace (2 * Real.pi) L` over `ℝ`. -/
instance instFiniteDimensionalRealTrigPolySubspace (L : ℕ) :
    FiniteDimensional ℝ (realTrigPolySubspace (2 * Real.pi) L) :=
  (isHaarSubspace_realTrigPolySubspace (T := 2 * Real.pi) L).finiteDimensional

/-- Real dimension `Module.finrank ℝ (realTrigPolySubspace (2 * Real.pi) L) = 2 * L + 1`. -/
theorem finrank_realTrigPolySubspace (L : ℕ) :
    Module.finrank ℝ (realTrigPolySubspace (2 * Real.pi) L) = 2 * L + 1 :=
  (isHaarSubspace_realTrigPolySubspace (T := 2 * Real.pi) L).finrank_eq

/-- Fourier expansion of a complexified element `T ∈ realTrigPolySubspace (2 * Real.pi) L`
in `C(AddCircle (2 * Real.pi), ℂ)`. -/
theorem ofReal_realTrigPoly_eq_sum_fourierCoeff (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) :
    Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) T.1 =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
        fourierCoeff (fun x ↦ (T.1 x : ℂ)) k • fourier (T := 2 * Real.pi) k :=
  trigPoly_eq_sum_fourierCoeff L (mem_realTrigPolySubspace_iff_ofReal.mp T.2)

/-- Pointwise Fourier expansion of `T ∈ realTrigPolySubspace (2 * Real.pi) L` at `θ : ℝ`. -/
theorem ofReal_realTrigPoly_coe_eq_sum_fourierCoeff (L : ℕ)
    (T : realTrigPolySubspace (2 * Real.pi) L) (θ : ℝ) :
    ((T.1 (θ : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
      fourierCoeff (fun x ↦ (T.1 x : ℂ)) k * Complex.exp ((k : ℂ) * θ * Complex.I) := by
  have h := DFunLike.congr_fun (ofReal_realTrigPoly_eq_sum_fourierCoeff L T)
    (θ : AddCircle (2 * Real.pi))
  change ((T.1 (θ : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = _ at h
  rw [h, ContinuousMap.coe_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe_apply]

end RealTrigPoly

/-! ### 2. Equivalence with Conjugate-Reciprocal Polynomials -/

section ConjReciprocalEquiv

private noncomputable def realTrigPolyToConjRecipFun (L : ℕ)
    (T : realTrigPolySubspace (2 * Real.pi) L) : ℂ[X] :=
  ∑ j ∈ Finset.range (2 * L + 1),
    Polynomial.C (fourierCoeff (fun x ↦ (T.1 x : ℂ)) ((j : ℤ) - L)) * Polynomial.X ^ j

private lemma coeff_realTrigPolyToConjRecipFun (L : ℕ)
    (T : realTrigPolySubspace (2 * Real.pi) L) (m : ℕ) :
    (realTrigPolyToConjRecipFun L T).coeff m =
      if m ≤ 2 * L then fourierCoeff (fun x ↦ (T.1 x : ℂ)) ((m : ℤ) - L) else 0 := by
  rw [realTrigPolyToConjRecipFun, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ 2 * L
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [show m ≠ j by omega]

private lemma mem_conjReciprocal_realTrigPolyToConjRecipFun (L : ℕ)
    (T : realTrigPolySubspace (2 * Real.pi) L) :
    realTrigPolyToConjRecipFun L T ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ) := by
  rw [TauCeti.mem_conjReciprocalPolynomials_iff]
  refine ⟨fun n hn ↦ by rw [coeff_realTrigPolyToConjRecipFun, ite_eq_right (by omega)],
    fun i j hij ↦ ?_⟩
  rw [coeff_realTrigPolyToConjRecipFun, ite_eq_left (by omega),
    coeff_realTrigPolyToConjRecipFun, ite_eq_left (by omega),
    show (i : ℤ) - L = -((j : ℤ) - L) by omega, fourierCoeff_ofReal_neg T.1 _, Complex.star_def]

private noncomputable def realTrigPolyToConjRecipLM (L : ℕ) :
    realTrigPolySubspace (2 * Real.pi) L →ₗ[ℝ]
      TauCeti.conjReciprocalPolynomials (2 * L : ℤ) where
  toFun T := ⟨realTrigPolyToConjRecipFun L T, mem_conjReciprocal_realTrigPolyToConjRecipFun L T⟩
  map_add' T₁ T₂ := by
    ext m; dsimp; rw [coeff_realTrigPolyToConjRecipFun,
      coeff_realTrigPolyToConjRecipFun, coeff_realTrigPolyToConjRecipFun]
    split_ifs with hm
    · have hi (T : realTrigPolySubspace (2 * Real.pi) L) :
          MeasureTheory.Integrable (fun x ↦ (T.1 x : ℂ)) (haarAddCircle (T := 2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp T.1.continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [show (fun x ↦ ((T₁ + T₂).1 x : ℂ)) = (fun x ↦ (T₁.1 x : ℂ)) + (fun x ↦ (T₂.1 x : ℂ))
        from funext fun _ ↦ Complex.ofReal_add _ _]
      exact congr_fun (fourierCoeff.add (hi T₁) (hi T₂)) ((m : ℤ) - L)
    · simp
  map_smul' r T := by
    ext m; dsimp; rw [coeff_realTrigPolyToConjRecipFun, coeff_realTrigPolyToConjRecipFun]
    split_ifs with hm
    · rw [show (fun x ↦ ((r • T).1 x : ℂ)) = (r : ℂ) • (fun x ↦ (T.1 x : ℂ))
        from funext fun _ ↦ by simp, fourierCoeff.const_smul, smul_eq_mul]
    · simp

private lemma realTrigPolyToConjRecipLM_injective (L : ℕ) :
    Function.Injective (realTrigPolyToConjRecipLM L) := by
  refine (injective_iff_map_eq_zero _).mpr fun T hT ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    apply Complex.ofReal_injective
    simp only [ZeroMemClass.coe_zero, ContinuousMap.coe_zero, Pi.zero_apply, Complex.ofReal_zero]
    rw [ofReal_realTrigPoly_coe_eq_sum_fourierCoeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; let j : ℕ := (k + L).toNat
    have hc0 : (realTrigPolyToConjRecipFun L T).coeff j = 0 :=
      congrArg (fun p : TauCeti.conjReciprocalPolynomials (2 * L : ℤ) ↦ p.1.coeff j) hT
    rw [coeff_realTrigPolyToConjRecipFun, ite_eq_left (by omega), show (j : ℤ) - L = k by omega]
      at hc0
    rw [hc0, zero_mul]

/-- Explicit `ℝ`-linear equivalence between `AddCircle.realTrigPolySubspace (2 * Real.pi) L`
and `TauCeti.conjReciprocalPolynomials (2 * L : ℤ)` sending `T` to
`∑ j ∈ Finset.range (2 * L + 1), C (fourierCoeff (fun x ↦ (T.1 x : ℂ)) (j - L)) * X ^ j`. -/
def realTrigPolyEquivConjRecip (L : ℕ) :
    realTrigPolySubspace (2 * Real.pi) L ≃ₗ[ℝ]
      TauCeti.conjReciprocalPolynomials (2 * L : ℤ) :=
  (realTrigPolyToConjRecipLM L).linearEquivOfInjective (realTrigPolyToConjRecipLM_injective L)
    (by rw [finrank_realTrigPolySubspace, TauCeti.finrank_conjReciprocalPolynomials]; omega)

/-- Definitional unfolding of `AddCircle.realTrigPolyEquivConjRecip`. -/
theorem realTrigPolyEquivConjRecip_def (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) :
    (realTrigPolyEquivConjRecip L T).1 = ∑ j ∈ Finset.range (2 * L + 1),
      Polynomial.C (fourierCoeff (fun x ↦ (T.1 x : ℂ)) ((j : ℤ) - L)) * Polynomial.X ^ j := by
  rw [realTrigPolyEquivConjRecip, LinearMap.linearEquivOfInjective_apply]; rfl

/-- Explicit polynomial expansion of `AddCircle.realTrigPolyEquivConjRecip L T`. -/
@[grind =]
theorem realTrigPolyEquivConjRecip_apply (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) :
    (realTrigPolyEquivConjRecip L T).1 = ∑ j ∈ Finset.range (2 * L + 1),
      Polynomial.C (fourierCoeff (fun x ↦ (T.1 x : ℂ)) ((j : ℤ) - L)) * Polynomial.X ^ j :=
  realTrigPolyEquivConjRecip_def L T

/-- Coefficient formula for `AddCircle.realTrigPolyEquivConjRecip L T`. -/
@[simp, grind =]
theorem coeff_realTrigPolyEquivConjRecip (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L)
    (j : ℕ) :
    (realTrigPolyEquivConjRecip L T).1.coeff j =
      if j ≤ 2 * L then fourierCoeff (fun x ↦ (T.1 x : ℂ)) ((j : ℤ) - L) else 0 := by
  rw [← coeff_realTrigPolyToConjRecipFun L T j, realTrigPolyEquivConjRecip_apply]; rfl

/-- Laurent polynomial evaluation identity for `AddCircle.realTrigPolyEquivConjRecip`. -/
theorem ofReal_apply_eq_exp_mul_eval_realTrigPolyEquivConjRecip (L : ℕ)
    (T : realTrigPolySubspace (2 * Real.pi) L) (θ : ℝ) :
    ((T.1 (θ : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = Complex.exp (-(L : ℂ) * θ * Complex.I) *
      (realTrigPolyEquivConjRecip L T).1.eval (Complex.exp (θ * Complex.I)) := by
  rw [ofReal_realTrigPoly_coe_eq_sum_fourierCoeff, realTrigPolyEquivConjRecip_apply,
    Polynomial.eval_finsetSum, Finset.mul_sum,
    ← Finset.sum_coe_sort (Finset.Icc (-(L : ℤ)) L)
      (fun k ↦ fourierCoeff (fun x ↦ (T.1 x : ℂ)) k * Complex.exp ((k : ℂ) * θ * Complex.I)),
    ← (finEquivIcc L).sum_comp, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coe_finEquivIcc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← Complex.exp_nat_mul]
  rw [← show Complex.exp (-(L : ℂ) * θ * Complex.I) *
      Complex.exp ((j.1 : ℕ) * ((θ : ℂ) * Complex.I)) =
      Complex.exp ((((j.1 : ℤ) - L : ℤ) : ℂ) * θ * Complex.I) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

end ConjReciprocalEquiv

/-! ### 3. Cone of Nonnegative Trigonometric Polynomials -/

section NonnegCone

/-- The pointed convex cone of pointwise nonnegative degree-`≤ L` real trigonometric polynomials
on `AddCircle (2 * Real.pi)`. -/
def nonnegTrigPolyCone (L : ℕ) : PointedCone ℝ (realTrigPolySubspace (2 * Real.pi) L) where
  carrier := { T | ∀ x : AddCircle (2 * Real.pi), 0 ≤ T.1 x }
  add_mem' hx hy x := add_nonneg (hx x) (hy x)
  zero_mem' _ := le_rfl
  smul_mem' c _ hx x := mul_nonneg c.2 (hx x)

/-- Definitional unfolding of `AddCircle.nonnegTrigPolyCone`. -/
theorem nonnegTrigPolyCone_def (L : ℕ) :
    (nonnegTrigPolyCone L : Set (realTrigPolySubspace (2 * Real.pi) L)) =
      { T | ∀ x : AddCircle (2 * Real.pi), 0 ≤ T.1 x } := by rfl

/-- Pointwise nonnegativity characterization of `AddCircle.nonnegTrigPolyCone`. -/
@[simp, grind =]
theorem mem_nonnegTrigPolyCone_iff {L : ℕ} {T : realTrigPolySubspace (2 * Real.pi) L} :
    T ∈ nonnegTrigPolyCone L ↔ ∀ x : AddCircle (2 * Real.pi), 0 ≤ T.1 x := by rfl

/-- Real-angle characterization of `AddCircle.nonnegTrigPolyCone`. -/
theorem mem_nonnegTrigPolyCone_iff_forall_real {L : ℕ} {T : realTrigPolySubspace (2 * Real.pi) L} :
    T ∈ nonnegTrigPolyCone L ↔ ∀ θ : ℝ, 0 ≤ T.1 (θ : AddCircle (2 * Real.pi)) :=
  ⟨fun h θ ↦ (mem_nonnegTrigPolyCone_iff.mp h) _, fun h ↦ mem_nonnegTrigPolyCone_iff.mpr fun x ↦ by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x; exact h θ⟩

/-- Nonnegative-real-angle characterization of `AddCircle.nonnegTrigPolyCone`. -/
theorem mem_nonnegTrigPolyCone_iff_forall_nonneg {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} :
    T ∈ nonnegTrigPolyCone L ↔ ∀ z : ℝ, 0 ≤ z → 0 ≤ T.1 (z : AddCircle (2 * Real.pi)) :=
  ⟨fun h z _ ↦ (mem_nonnegTrigPolyCone_iff.mp h) _, fun h ↦
    mem_nonnegTrigPolyCone_iff.mpr fun x ↦ by
      let y := equivIco (2 * Real.pi) 0 x
      rw [← coe_equivIco (p := 2 * Real.pi) (a := 0) (y := x)]; exact h y.1 y.2.1⟩

/-- The nonnegative cone `AddCircle.nonnegTrigPolyCone L` is closed in
`AddCircle.realTrigPolySubspace (2 * Real.pi) L`. -/
theorem isClosed_nonnegTrigPolyCone (L : ℕ) :
    IsClosed (nonnegTrigPolyCone L : Set (realTrigPolySubspace (2 * Real.pi) L)) := by
  rw [show (nonnegTrigPolyCone L : Set (realTrigPolySubspace (2 * Real.pi) L)) =
      ⋂ x : AddCircle (2 * Real.pi), { T : realTrigPolySubspace (2 * Real.pi) L | 0 ≤ T.1 x }
    by ext T; simp]
  exact isClosed_iInter fun x ↦ isClosed_le continuous_const
    (((ContinuousMap.evalCLM ℝ x).continuous).comp continuous_subtype_val)

/-- The constant function `1` belongs to `AddCircle.nonnegTrigPolyCone L`. -/
theorem one_mem_nonnegTrigPolyCone (L : ℕ) :
    (⟨1, one_mem_realTrigPolySubspace L⟩ : realTrigPolySubspace (2 * Real.pi) L) ∈
      nonnegTrigPolyCone L := mem_nonnegTrigPolyCone_iff.mpr fun _ ↦ zero_le_one

/-- Salience (pointedness) of `AddCircle.nonnegTrigPolyCone L`. -/
theorem eq_zero_of_mem_nonnegTrigPolyCone_of_neg_mem {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L}
    (hpos : T ∈ nonnegTrigPolyCone L) (hneg : -T ∈ nonnegTrigPolyCone L) : T = 0 := by
  ext x; exact le_antisymm (neg_nonneg.mp ((mem_nonnegTrigPolyCone_iff.mp hneg) x))
    ((mem_nonnegTrigPolyCone_iff.mp hpos) x)

end NonnegCone

end AddCircle

/-! ### 4. Complex Fejér–Riesz Spectral Factorization -/

namespace Polynomial

section ComplexFejerRiesz

private lemma conjReverse_one_X_sub_C (a : ℂ) :
    (X - C a).conjReverse 1 = 1 - C (starRingEnd ℂ a) * X := by
  ext j; rcases j with _ | _ | j <;> simp [coeff_conjReverse, coeff_one, coeff_X, coeff_monomial]

private lemma exp_mul_eval_mul_conjReverse (d : ℕ) (F : ℂ[X]) (hF : F.natDegree ≤ d) (θ : ℝ) :
    Complex.exp (-(d : ℂ) * θ * Complex.I) *
        (F * F.conjReverse d).eval (Complex.exp (θ * Complex.I)) =
      ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  have hdeg : ∀ j > d, F.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hF.trans_lt hj)
  rw [eval_mul, eval_conjReverse_of_norm_eq_one hdeg (Complex.norm_exp_ofReal_mul_I θ)]
  have hpow : Complex.exp (-(d : ℂ) * θ * Complex.I) * Complex.exp (θ * Complex.I) ^ d = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc Complex.exp (-(d : ℂ) * θ * Complex.I) * (F.eval (Complex.exp (θ * Complex.I)) *
        (Complex.exp (θ * Complex.I) ^ d * starRingEnd ℂ (F.eval (Complex.exp (θ * Complex.I)))))
      = (Complex.exp (-(d : ℂ) * θ * Complex.I) * Complex.exp (θ * Complex.I) ^ d) *
          (F.eval (Complex.exp (θ * Complex.I)) *
            starRingEnd ℂ (F.eval (Complex.exp (θ * Complex.I)))) := by ring
    _ = ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
        rw [hpow, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma im_exp_mul_eval_eq_zero {L : ℕ} {R : ℂ[X]}
    (hR : R ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ)) (θ : ℝ) :
    (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).im = 0 := by
  obtain ⟨hdeg, hfix⟩ := mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hR
  have h1 : Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I)) =
      Complex.exp ((L : ℂ) * θ * Complex.I) *
        starRingEnd ℂ (R.eval (Complex.exp (θ * Complex.I))) := by
    conv_lhs => rhs; rw [← hfix]
    rw [eval_conjReverse_of_norm_eq_one hdeg (Complex.norm_exp_ofReal_mul_I θ), ← mul_assoc,
      ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hself : starRingEnd ℂ (Complex.exp (-(L : ℂ) * θ * Complex.I) *
      R.eval (Complex.exp (θ * Complex.I))) =
      Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I)) := by
    calc starRingEnd ℂ (Complex.exp (-(L : ℂ) * θ * Complex.I) *
          R.eval (Complex.exp (θ * Complex.I)))
        = starRingEnd ℂ (Complex.exp ((L : ℂ) * θ * Complex.I) *
            starRingEnd ℂ (R.eval (Complex.exp (θ * Complex.I)))) := congrArg (starRingEnd ℂ) h1
      _ = _ := by rw [map_mul, ← Complex.exp_conj, Complex.conj_conj]; congr 2; simp [mul_comm]
  have him := congrArg Complex.im hself; rw [Complex.conj_im] at him; linarith

private lemma deriv_eval_eq_zero_of_unitCircle_nonneg {L : ℕ} {R : ℂ[X]}
    (hR : R ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ))
    (hnonneg : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re)
    {z : ℂ} (hz : ‖z‖ = 1) (hz0 : R.eval z = 0) : R.derivative.eval z = 0 := by
  let θ₀ : ℝ := z.arg
  have hz_exp : Complex.exp (θ₀ * Complex.I) = z := by
    simpa [θ₀, hz] using Complex.norm_mul_exp_arg_mul_I z
  let f : ℝ → ℝ := fun θ ↦
    (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re
  have hf_min : IsLocalMin f θ₀ := Filter.Eventually.of_forall fun θ ↦ by
    change f θ₀ ≤ f θ; rw [show f θ₀ = 0 by simp [f, hz_exp, hz0]]; exact hnonneg θ
  have hofR : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ)) 1 θ₀ := by
    simpa using (hasDerivAt_id θ₀).ofReal_comp
  let h₁ : ℂ := (-(L : ℂ) * Complex.I) * Complex.exp (-(L : ℂ) * θ₀ * Complex.I)
  let h₂ : ℂ := R.derivative.eval (Complex.exp (θ₀ * Complex.I)) *
    (Complex.I * Complex.exp (θ₀ * Complex.I))
  have hd1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(L : ℂ) * (θ : ℂ) * Complex.I)) h₁ θ₀ := by
    convert ((hofR.const_mul (-(L : ℂ))).mul_const Complex.I).cexp using 1; ring
  have hd2 : HasDerivAt (fun θ : ℝ ↦ R.eval (Complex.exp ((θ : ℂ) * Complex.I))) h₂ θ₀ := by
    have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * Complex.exp (θ₀ * Complex.I)) θ₀ := by
      convert (hofR.mul_const Complex.I).cexp using 1; ring
    exact (R.hasDerivAt (Complex.exp (θ₀ * Complex.I))).comp θ₀ hexp
  have hf_hd : HasDerivAt f 0 θ₀ := by rw [← hf_min.deriv_eq_zero]; exact
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ (hd1.mul hd2)).differentiableAt.hasDerivAt
  have hg_hd0 : HasDerivAt (fun θ : ℝ ↦
      Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))) 0 θ₀ := by
    convert hf_hd.ofReal_comp using 1; ext θ; exact Complex.ext rfl (im_exp_mul_eval_eq_zero hR θ)
  have huniq := (hd1.mul hd2).unique hg_hd0; rw [hz_exp, hz0, mul_zero, zero_add] at huniq
  have hmul0 : R.derivative.eval z *
      (Complex.exp (-(L : ℂ) * θ₀ * Complex.I) * (Complex.I * z)) = 0 := by
    calc _ = Complex.exp (-(L : ℂ) * θ₀ * Complex.I) * h₂ := by simp [h₂, hz_exp]; ring
      _ = 0 := huniq
  exact (mul_eq_zero.mp hmul0).resolve_right (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.mp (by linarith))))

private lemma fejerRiesz_split_eval {L : ℕ} (hL : 1 ≤ L) {R R₁ : ℂ[X]} (z : ℂ)
    (hRR₁ : R = ((X - C z) * (X - C z).conjReverse 1) * R₁) (θ : ℝ) :
    Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I)) =
      ((‖(X - C z).eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-((L - 1 : ℕ) : ℂ) * θ * Complex.I) *
          R₁.eval (Complex.exp (θ * Complex.I))) := by
  have hexp : Complex.exp (-(L : ℂ) * θ * Complex.I) =
      Complex.exp (-((1 : ℕ) : ℂ) * θ * Complex.I) *
        Complex.exp (-((L - 1 : ℕ) : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hL]; push_cast; ring
  rw [← exp_mul_eval_mul_conjReverse 1 (X - C z) (natDegree_X_sub_C_le z) θ,
    hRR₁, eval_mul, eval_mul, hexp]; ring

private lemma fejerRiesz_inductive_step {L : ℕ} (hL : 1 ≤ L) {R R₁ : ℂ[X]} (z : ℂ)
    (hR0 : R ≠ 0) (hR : R ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ))
    (hQ_deg : ((X - C z) * (X - C z).conjReverse 1).natDegree = 2)
    (hRR₁ : R = ((X - C z) * (X - C z).conjReverse 1) * R₁)
    (hnonneg : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re) :
    R₁ ∈ TauCeti.conjReciprocalPolynomials (2 * ((L - 1 : ℕ) : ℤ)) ∧
      ∀ θ : ℝ, 0 ≤ (Complex.exp (-((L - 1 : ℕ) : ℂ) * θ * Complex.I) *
        R₁.eval (Complex.exp (θ * Complex.I))).re := by
  let F : ℂ[X] := X - C z; let Q : ℂ[X] := F * F.conjReverse 1
  have hF_c : ∀ j > 1, F.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C_le z).trans_lt hj)
  have hQ0 : Q ≠ 0 := fun h ↦ hR0 (by rw [hRR₁]; change Q * R₁ = 0; rw [h, zero_mul])
  have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hRR₁, h, mul_zero])
  have hR₁_deg : R₁.natDegree ≤ 2 * (L - 1) := by
    have hR_deg : R.natDegree ≤ 2 * L := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
      (TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).1 m (by exact_mod_cast hm)
    have hnd : R.natDegree = 2 + R₁.natDegree := by rw [hRR₁, natDegree_mul hQ0 hR₁0, hQ_deg]
    omega
  have hR₁_c : ∀ j > 2 * (L - 1), R₁.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hR₁_deg.trans_lt hj)
  have hQ_c : ∀ j > 2, Q.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hQ_deg.le.trans_lt hj)
  have hQ_cr : Q.conjReverse 2 = Q := by dsimp only [Q]; rw [show (2 : ℕ) = 1 + 1 by rfl,
    conjReverse_mul hF_c (fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj),
    conjReverse_conjReverse hF_c, mul_comm]
  have hR₁_cr : R₁.conjReverse (2 * (L - 1)) = R₁ := by
    have hR_cr := (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hR).2
    exact mul_left_cancel₀ hQ0 <| by
      calc Q * R₁.conjReverse (2 * (L - 1))
          = Q.conjReverse 2 * R₁.conjReverse (2 * (L - 1)) := by rw [hQ_cr]
        _ = (Q * R₁).conjReverse (2 + 2 * (L - 1)) := (conjReverse_mul hQ_c hR₁_c).symm
        _ = R.conjReverse (2 * L) := by rw [← hRR₁, show 2 + 2 * (L - 1) = 2 * L by omega]
        _ = Q * R₁ := hR_cr.trans hRR₁
  have hR₁_mem : R₁ ∈ TauCeti.conjReciprocalPolynomials (2 * ((L - 1 : ℕ) : ℤ)) := by
    rw [show (2 * ((L - 1 : ℕ) : ℤ)) = ((2 * (L - 1) : ℕ) : ℤ) by push_cast; rfl,
      mem_conjReciprocalPolynomials_iff_conjReverse_eq_self]; exact ⟨hR₁_c, hR₁_cr⟩
  have hpos_ne : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ≠ z →
      0 ≤ (Complex.exp (-((L - 1 : ℕ) : ℂ) * θ * Complex.I) *
        R₁.eval (Complex.exp (θ * Complex.I))).re := fun θ hne ↦ by
    have hre := congrArg Complex.re (fejerRiesz_split_eval hL z hRR₁ θ)
    rw [Complex.re_ofReal_mul] at hre
    exact nonneg_of_mul_nonneg_right (hre ▸ hnonneg θ)
      (sq_pos_of_pos (norm_pos_iff.mpr (by simpa [sub_eq_zero] using hne)))
  refine ⟨hR₁_mem, fun θ ↦ ?_⟩
  by_cases hne : Complex.exp (θ * Complex.I) ≠ z; · exact hpos_ne θ hne
  have heqz : Complex.exp (θ * Complex.I) = z := not_not.mp hne
  have hs_ne : ∀ n : ℕ, Complex.exp (((θ + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) ≠ z :=
    fun n heq ↦ by
      let t : ℝ := ((n : ℝ) + 2)⁻¹
      have hmul : z * Complex.exp ((t : ℂ) * Complex.I) = z := by
        rw [← heqz, ← Complex.exp_add]; convert heq using 2; dsimp only [t]; push_cast; ring
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
        (mul_left_cancel₀ (heqz ▸ Complex.exp_ne_zero _) (hmul.trans (mul_one z).symm))
      have him : t = (m : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_assoc] using congrArg Complex.im hm
      have hpos : 0 < t := by dsimp only [t]; positivity
      have hlt : t < 2 * Real.pi :=
        (inv_anti₀ (by norm_num) (by linarith) : t ≤ 2⁻¹).trans_lt (by linarith [Real.two_le_pi])
      rcases le_or_gt m 0 with hm0 | hm1
      · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0; nlinarith [Real.two_pi_pos]
      · have hle : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) :=
          le_mul_of_one_le_left Real.two_pi_pos.le (by exact_mod_cast hm1); linarith
  have hs_lim : Filter.Tendsto (fun n : ℕ ↦ θ + ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds θ) := by
    have hseq : (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (· + 1) := by
      ext n; simp only [Function.comp_def, one_div]; push_cast; ring_nf
    simpa using tendsto_const_nhds.add (show Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹)
      Filter.atTop (nhds 0) by
        rw [hseq]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hcont : Continuous fun t : ℝ ↦ (Complex.exp (-((L - 1 : ℕ) : ℂ) * t * Complex.I) *
      R₁.eval (Complex.exp (t * Complex.I))).re :=
    Complex.continuous_re.comp ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (R₁.continuous.comp
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  exact ge_of_tendsto ((hcont.tendsto θ).comp hs_lim)
    (Filter.Eventually.of_forall fun n ↦ hpos_ne _ (hs_ne n))

/-- **Complex Fejér–Riesz spectral factorization theorem** for conjugate-reciprocal polynomials:
for any `L : ℕ` and `R ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ)` whose trigonometric
evaluation `θ ↦ Re (exp (-L i θ) R(e^{iθ}))` is everywhere nonnegative, there exists a complex
polynomial `P : ℂ[X]` of degree at most `L` such that
`Re (exp (-L i θ) R(e^{iθ})) = ‖P(e^{iθ})‖ ^ 2` for all `θ : ℝ`. -/
theorem exists_fejerRiesz_factor_of_conjReciprocal (L : ℕ) :
    ∀ {R : ℂ[X]}, R ∈ TauCeti.conjReciprocalPolynomials (2 * L : ℤ) →
      (∀ θ : ℝ, 0 ≤
        (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re) →
      ∃ P : ℂ[X], P.natDegree ≤ L ∧ ∀ θ : ℝ,
        (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re =
          ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro R hR hnonneg
    by_cases hR0 : R = 0; · exact ⟨0, by simp, fun θ ↦ by simp [hR0]⟩
    rcases Nat.eq_zero_or_pos L with rfl | hL_pos
    · have hRc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero <|
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
          (TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).1 m (by exact_mod_cast hm))
      have him0 : (R.coeff 0).im = 0 := by
        have := congrArg Complex.im ((TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).2 0 0 rfl)
        rw [Complex.conj_im] at this; linarith
      let c₀ : ℝ := (R.coeff 0).re
      have hc₀_eq : R.coeff 0 = (c₀ : ℂ) := Complex.ext rfl (by simpa using him0)
      have hc₀_nn : 0 ≤ c₀ := by have hp := hnonneg 0; rw [hRc, hc₀_eq] at hp; simpa using hp
      refine ⟨C ((Real.sqrt c₀ : ℝ) : ℂ), by simp, fun θ ↦ ?_⟩; rw [hRc, hc₀_eq]
      simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c₀), Real.sq_sqrt hc₀_nn]
    have hR_deg_pos : 0 < R.natDegree := by
      by_contra! h0; have hRc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
      have hc0 : R.coeff 0 = 0 := by
        have hsym := (TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).2 (2 * L) 0 (by simp)
        rw [show R.coeff (2 * L) = 0 by rw [hRc, coeff_C_of_ne_zero (by omega)],
          eq_comm, map_eq_zero] at hsym; exact hsym
      exact hR0 (by rw [hRc, hc0, C_0])
    obtain ⟨z, hz_root⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hR_deg_pos)
    by_cases hz0 : z = 0
    · subst hz0; have hc0 : R.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using hz_root
      have hc2L : R.coeff (2 * L) = 0 := by
        have hsym := (TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).2 (2 * L) 0 (by simp)
        rw [hc0, map_zero] at hsym; exact hsym
      obtain ⟨R₁, hR₁_eq⟩ := dvd_iff_isRoot.mpr hz_root; rw [C_0, sub_zero] at hR₁_eq
      have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁_eq, h, mul_zero])
      have hR_deg_le : R.natDegree ≤ 2 * L - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rcases eq_or_lt_of_le (show 2 * L ≤ m by omega) with rfl | hgt
        · exact hc2L
        · exact (TauCeti.mem_conjReciprocalPolynomials_iff.mp hR).1 m (by exact_mod_cast hgt)
      have hR₁_deg : R₁.natDegree ≤ 2 * (L - 1) := by
        have hnd : R.natDegree = 1 + R₁.natDegree := by rw [hR₁_eq, natDegree_X_mul hR₁0]; omega
        omega
      have hR₁_c : ∀ j > 2 * (L - 1), R₁.coeff j = 0 := fun j hj ↦
        coeff_eq_zero_of_natDegree_lt (hR₁_deg.trans_lt hj)
      have hR₁_cr : R₁.conjReverse (2 * (L - 1)) = R₁ := mul_left_cancel₀ X_ne_zero <| by
        have hR_cr := (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hR).2
        calc X * R₁.conjReverse (2 * (L - 1))
            = (X : ℂ[X]).conjReverse 2 * R₁.conjReverse (2 * (L - 1)) := by rw [conjReverse_two_X]
          _ = (X * R₁).conjReverse (2 + 2 * (L - 1)) := (conjReverse_mul
              (fun j hj ↦ by rw [coeff_X, ite_eq_right (by omega)]) hR₁_c).symm
          _ = R.conjReverse (2 * L) := by rw [← hR₁_eq, show 2 + 2 * (L - 1) = 2 * L by omega]
          _ = X * R₁ := hR_cr.trans hR₁_eq
      have hR₁_mem : R₁ ∈ TauCeti.conjReciprocalPolynomials (2 * ((L - 1 : ℕ) : ℤ)) := by
        rw [show (2 * ((L - 1 : ℕ) : ℤ)) = ((2 * (L - 1) : ℕ) : ℤ) by push_cast; rfl,
          mem_conjReciprocalPolynomials_iff_conjReverse_eq_self]; exact ⟨hR₁_c, hR₁_cr⟩
      have hphase : ∀ θ : ℝ, Complex.exp (-(L : ℂ) * θ * Complex.I) *
            R.eval (Complex.exp (θ * Complex.I)) = Complex.exp (-((L - 1 : ℕ) : ℂ) * θ *
              Complex.I) * R₁.eval (Complex.exp (θ * Complex.I)) := fun θ ↦ by
        rw [hR₁_eq, eval_mul, eval_X, ← mul_assoc, ← Complex.exp_add]
        congr 2; rw [Nat.cast_sub hL_pos]; ring
      obtain ⟨P, hP_deg, hP⟩ := ih (L - 1) (Nat.sub_lt hL_pos zero_lt_one) hR₁_mem
        fun θ ↦ by simpa only [← hphase θ] using hnonneg θ
      exact ⟨P, hP_deg.trans (Nat.sub_le L 1), fun θ ↦ by rw [hphase θ, hP θ]⟩
    · have hcz0 : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz0
      let w : ℂ := if ‖z‖ = 1 then z else (starRingEnd ℂ z)⁻¹
      have hw_prod : starRingEnd ℂ z * w = 1 := by
        by_cases hnorm : ‖z‖ = 1
        · simp only [w, hnorm, ↓reduceIte]; rw [mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
        · simp only [w, hnorm, ↓reduceIte]; exact mul_inv_cancel₀ hcz0
      have hF_rev : (X - C z).conjReverse 1 = -C (starRingEnd ℂ z) * (X - C w) := by
        rw [conjReverse_one_X_sub_C, ← C_1, ← hw_prod, map_mul]; ring
      have hdvd : (X - C z) * (X - C w) ∣ R := by
        by_cases hnorm : ‖z‖ = 1
        · simp only [w, hnorm, ↓reduceIte]
          have hz_d := deriv_eval_eq_zero_of_unitCircle_nonneg hR hnonneg hnorm hz_root
          obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hz_root
          have hd : R.derivative = q + (X - C z) * q.derivative := by
            rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
          obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr
            (by simpa [hz_d] using (congrArg (eval z) hd).symm : q.eval z = 0)
          exact ⟨S, by rw [hq, hS]; ring⟩
        · simp only [w, hnorm, ↓reduceIte]
          have hzw : z ≠ (starRingEnd ℂ z)⁻¹ := fun h ↦ hnorm <| by
            have h1 : z * starRingEnd ℂ z = 1 := by nth_rw 1 [h]; exact inv_mul_cancel₀ hcz0
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
            have hsq : ‖z‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
            nlinarith [norm_nonneg z]
          exact (isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hzw))).mul_dvd (dvd_iff_isRoot.mpr hz_root)
            (dvd_iff_isRoot.mpr (isRoot_inv_conj_of_mem_conjReciprocal hR hz0 hz_root))
      obtain ⟨S, hS⟩ := hdvd; let R₁ : ℂ[X] := -(C (starRingEnd ℂ z)⁻¹) * S
      have hRR₁ : R = ((X - C z) * (X - C z).conjReverse 1) * R₁ := by
        rw [hS, hF_rev, show (X - C z) * (X - C w) * S = (X - C z) *
            (C (starRingEnd ℂ z) * C (starRingEnd ℂ z)⁻¹) * (X - C w) * S by
          rw [← map_mul, mul_inv_cancel₀ hcz0, map_one, mul_one]]
        dsimp only [R₁]; ring
      have hQ_deg : ((X - C z) * (X - C z).conjReverse 1).natDegree = 2 := by
        rw [hF_rev, show (X - C z) * (-C (starRingEnd ℂ z) * (X - C w)) =
            C (-starRingEnd ℂ z) * ((X - C z) * (X - C w)) by simp only [map_neg]; ring,
          natDegree_C_mul (neg_ne_zero.mpr hcz0), (monic_X_sub_C z).natDegree_mul (monic_X_sub_C w),
          natDegree_X_sub_C, natDegree_X_sub_C]
      obtain ⟨hR₁_mem, hR₁_pos⟩ := fejerRiesz_inductive_step hL_pos z hR0 hR hQ_deg hRR₁ hnonneg
      obtain ⟨P₁, hP₁_deg, hP₁⟩ := ih (L - 1) (Nat.sub_lt hL_pos zero_lt_one) hR₁_mem hR₁_pos
      refine ⟨(X - C z) * P₁, natDegree_mul_le.trans
        ((add_le_add (natDegree_X_sub_C_le z) hP₁_deg).trans (by omega)), fun θ ↦ ?_⟩
      have hre := congrArg Complex.re (fejerRiesz_split_eval hL_pos z hRR₁ θ)
      rw [Complex.re_ofReal_mul] at hre; rw [hre, hP₁ θ, eval_mul, norm_mul, mul_pow]

end ComplexFejerRiesz

end Polynomial

namespace AddCircle

local instance instFactTwoPiPosSpectralFactorTrigPolyNormSq : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

section TrigPolyNormSq

private lemma ofReal_normSq_eval_at (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) (w : ℂ) :
    ((‖P.eval w‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
      star (P.coeff j) * P.coeff k * (star w ^ j * w ^ k) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hev : P.eval w = ∑ k ∈ Finset.range (L + 1), P.coeff k * w ^ k :=
    Polynomial.eval_eq_sum_range' (p := P) (Nat.lt_succ_of_le hP) w
  have hconj : starRingEnd ℂ (P.eval w) =
      ∑ j ∈ Finset.range (L + 1), star (P.coeff j) * star w ^ j := by
    rw [hev, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, Complex.star_def]
  rw [hconj, hev, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trigPolyOfPolyNormSq_mem (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    (⟨fun x ↦ ‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2, by fun_prop⟩ :
      C(AddCircle (2 * Real.pi), ℝ)) ∈ realTrigPolySubspace (2 * Real.pi) L := by
  rw [mem_realTrigPolySubspace_iff_ofReal]
  have heq : Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle (2 * Real.pi))
      ⟨fun x ↦ ‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2, by fun_prop⟩ =
      ∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        (star (P.coeff j) * P.coeff k) • fourier (T := 2 * Real.pi) ((k : ℤ) - j) := by
    ext x; change ((‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2 : ℝ) : ℂ) = _
    rw [ContinuousMap.coe_sum, Finset.sum_apply, ofReal_normSq_eval_at L P hP]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      show star (fourier (T := 2 * Real.pi) 1 x) ^ j =
          fourier (T := 2 * Real.pi) (-(j : ℤ)) x by
        rw [Complex.star_def, ← map_pow, fourier_pow_nat, ← fourier_neg],
      fourier_pow_nat, mul_comm (fourier (T := 2 * Real.pi) (-(j : ℤ)) x), ← fourier_add,
      ← sub_eq_add_neg]
  rw [heq]; refine Submodule.sum_mem _ fun j hj ↦ Submodule.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hj hk
  exact Submodule.smul_mem _ _ (fourier_mem_trigPolySubspace (abs_le.mpr ⟨by omega, by omega⟩))

/-- The nonnegative degree-`≤ L` real trigonometric polynomial `θ ↦ ‖P(e^{iθ})‖ ^ 2` associated to
a complex polynomial `P : ℂ[X]` with `P.natDegree ≤ L`. -/
def trigPolyOfPolyNormSq (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    realTrigPolySubspace (2 * Real.pi) L :=
  ⟨⟨fun x ↦ ‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2, by fun_prop⟩,
    trigPolyOfPolyNormSq_mem L P hP⟩

/-- Definitional unfolding of `AddCircle.trigPolyOfPolyNormSq`. -/
theorem trigPolyOfPolyNormSq_def (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    (trigPolyOfPolyNormSq L P hP).1 =
      ⟨fun x ↦ ‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2, by fun_prop⟩ := by rfl

/-- Evaluation of `AddCircle.trigPolyOfPolyNormSq L P hP` at `x : AddCircle (2 * Real.pi)`. -/
theorem trigPolyOfPolyNormSq_apply (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L)
    (x : AddCircle (2 * Real.pi)) :
    (trigPolyOfPolyNormSq L P hP).1 x = ‖P.eval (fourier (T := 2 * Real.pi) 1 x)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `AddCircle.trigPolyOfPolyNormSq L P hP` at a real angle `θ : ℝ`. -/
@[simp, grind =]
theorem trigPolyOfPolyNormSq_coe_apply (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) (θ : ℝ) :
    (trigPolyOfPolyNormSq L P hP).1 (θ : AddCircle (2 * Real.pi)) =
      ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  rw [trigPolyOfPolyNormSq_apply, show fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
    Complex.exp (θ * Complex.I) by simpa using fourier_two_pi_coe_apply 1 θ]

/-- `AddCircle.trigPolyOfPolyNormSq L P hP` lies in `AddCircle.nonnegTrigPolyCone L`. -/
theorem trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    trigPolyOfPolyNormSq L P hP ∈ nonnegTrigPolyCone L := by
  rw [mem_nonnegTrigPolyCone_iff]; intro x; rw [trigPolyOfPolyNormSq_apply]; exact sq_nonneg _

/-- `AddCircle.trigPolyOfPolyNormSq L P hP` vanishes if and only if `P = 0`. -/
@[simp, grind =]
theorem trigPolyOfPolyNormSq_eq_zero_iff (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    trigPolyOfPolyNormSq L P hP = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ext x; simp [trigPolyOfPolyNormSq_apply]⟩
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine ((Set.Ioo_infinite zero_lt_one).image injOn_exp_Ioo_zero_one).mono ?_
  rintro _ ⟨θ, _, rfl⟩; have hθ0 := congrArg (fun T : realTrigPolySubspace (2 * Real.pi) L ↦
    T.1 (θ : AddCircle (2 * Real.pi))) h0
  rw [trigPolyOfPolyNormSq_coe_apply] at hθ0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hθ0)

/-- Coefficient expansion of `AddCircle.trigPolyOfPolyNormSq L P hP` at `θ : ℝ`. -/
theorem ofReal_trigPolyOfPolyNormSq_coe_apply (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) (θ : ℝ) :
    ((trigPolyOfPolyNormSq L P hP).1 (θ : AddCircle (2 * Real.pi)) : ℂ) =
      ∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        star (P.coeff j) * P.coeff k * Complex.exp (((k : ℤ) - j) * θ * Complex.I) := by
  rw [trigPolyOfPolyNormSq_coe_apply, ofReal_normSq_eval_at L P hP]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show star (Complex.exp ((θ : ℂ) * Complex.I)) ^ j = Complex.exp (-(j : ℂ) * θ * Complex.I) by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1; simp; ring,
    show Complex.exp ((θ : ℂ) * Complex.I) ^ k = Complex.exp ((k : ℂ) * θ * Complex.I) by
      rw [← Complex.exp_nat_mul]; ring_nf,
    ← Complex.exp_add]; congr 3; push_cast; ring

/-- Under `AddCircle.realTrigPolyEquivConjRecip L`, `trigPolyOfPolyNormSq L P hP` maps to
`P * P.conjReverse L`. -/
@[simp, grind =]
theorem realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq (L : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ L) :
    (realTrigPolyEquivConjRecip L (trigPolyOfPolyNormSq L P hP)).1 = P * P.conjReverse L := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine ((Set.Ioo_infinite zero_lt_one).image injOn_exp_Ioo_zero_one).mono ?_
  rintro _ ⟨θ, _, rfl⟩; rw [Set.mem_ofPred_eq]
  have h1 := ofReal_apply_eq_exp_mul_eval_realTrigPolyEquivConjRecip L
    (trigPolyOfPolyNormSq L P hP) θ
  rw [trigPolyOfPolyNormSq_coe_apply] at h1
  exact mul_left_cancel₀ (Complex.exp_ne_zero (-(L : ℂ) * θ * Complex.I))
    (h1.symm.trans (Polynomial.exp_mul_eval_mul_conjReverse L P hP θ).symm)

/-- **Complex Fejér–Riesz spectral factorization theorem** on `AddCircle (2 * Real.pi)`: every
`T ∈ AddCircle.nonnegTrigPolyCone L` admits a spectral factor `P : ℂ[X]` with `P.natDegree ≤ L`
satisfying `T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2` for
all `θ : ℝ`. -/
theorem exists_fejerRiesz_factor {L : ℕ} {T : realTrigPolySubspace (2 * Real.pi) L}
    (hT : T ∈ nonnegTrigPolyCone L) :
    ∃ P : ℂ[X], P.natDegree ≤ L ∧ ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  let R := realTrigPolyEquivConjRecip L T
  have hnonneg : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(L : ℂ) * θ * Complex.I) * R.1.eval (Complex.exp (θ * Complex.I))).re := by
    intro θ
    have hre := congrArg Complex.re (ofReal_apply_eq_exp_mul_eval_realTrigPolyEquivConjRecip L T θ)
    rw [Complex.ofReal_re] at hre
    rw [← hre]; exact (mem_nonnegTrigPolyCone_iff.mp hT) (θ : AddCircle (2 * Real.pi))
  obtain ⟨P, hP_deg, hP⟩ := Polynomial.exists_fejerRiesz_factor_of_conjReciprocal L R.2 hnonneg
  refine ⟨P, hP_deg, fun θ ↦ ?_⟩
  have hre := congrArg Complex.re (ofReal_apply_eq_exp_mul_eval_realTrigPolyEquivConjRecip L T θ)
  rw [Complex.ofReal_re] at hre; rw [hre, hP θ]

/-- Identification of any `T ∈ nonnegTrigPolyCone L` with `trigPolyOfPolyNormSq L P hP` given a
spectral factor `P`. -/
theorem eq_trigPolyOfPolyNormSq_of_forall_eq {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} {P : ℂ[X]} (hP : P.natDegree ≤ L)
    (heq : ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2) :
    T = trigPolyOfPolyNormSq L P hP := by
  ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact (heq θ).trans (trigPolyOfPolyNormSq_coe_apply L P hP θ).symm

end TrigPolyNormSq

end AddCircle
