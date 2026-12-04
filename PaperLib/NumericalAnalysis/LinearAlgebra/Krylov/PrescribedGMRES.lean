module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

/-!
# Prescribed GMRES Convergence and Greenbaum--Pták--Strakoš Realization

Constructive realization of arbitrary prescribed GMRES residual-norm histories and nonzero
eigenvalues for any given unitary residual basis (Greenbaum--Pták--Strakoš 1996 /
Duintjer Tebbens--Meurant 2014).

## Main declarations

- `Matrix.exists_matrix_charpoly_eq_and_isNestedResidualBasis`
- `Matrix.exists_matrix_charpoly_eq_and_sq_norm_sub_gmresIterate_eq_sum`
- `Matrix.exists_prescribedGmres_fin_two`
-/

public section

open Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace ComplexOrder

section PrescribedGMRES

private lemma inv_toEuclideanLin_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma injective_toEuclideanLin {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : IsUnit A) : Function.Injective A.toEuclideanLin := fun x y h ↦ by
  have h' := congr_arg A⁻¹.toEuclideanLin h
  rwa [(inv_toEuclideanLin_eq hA x).1, (inv_toEuclideanLin_eq hA y).1] at h'

private lemma toEuclideanLin_conj_intertwine {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {P A : Matrix I I 𝕜} (hP : IsUnit P) :
    P.toEuclideanLin ∘ₗ A.toEuclideanLin = (P * A * P⁻¹).toEuclideanLin ∘ₗ P.toEuclideanLin := by
  ext v; have hid : P * A * P⁻¹ * P = P * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP), Matrix.mul_one]
  simp only [toEuclideanLin, ← toLpLin_mul_same, hid]

private lemma toEuclideanLin_single_eq_toLp {I J 𝕜 : Type*} [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {A : Matrix I J 𝕜} (j : J) :
    A.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun r ↦ A r j) := by
  apply WithLp.ofLp_injective 2; ext r; simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]

private lemma krylovSubspace_eq_span_fin {I 𝕜 : Type*} [RCLike 𝕜]
    (f : Module.End 𝕜 (EuclideanSpace 𝕜 I)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    f.krylovSubspace b k = Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (f ^ (j : ℕ)) b) := by
  rw [Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩⟩

private noncomputable def companionPolyMat {m : ℕ} (p : ℂ[X]) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ if (j : ℕ) + 1 = (i : ℕ) then 1
    else if (j : ℕ) + 1 = m then -p.coeff (i : ℕ) else 0

private lemma companionPolyMat_pow_single_zero {m : ℕ} (hm : 0 < m) (p : ℂ[X]) :
    ∀ j : ℕ, (hj : j < m) →
      ((companionPolyMat p).toLin' ^ j) (Pi.single ⟨0, hm⟩ (1 : ℂ)) = Pi.single ⟨j, hj⟩ 1
  | 0, _ => by simp
  | j + 1, hj => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      companionPolyMat_pow_single_zero hm p j (Nat.lt_of_succ_lt hj)]
    ext i; simp only [toLin'_apply, mulVec, dotProduct, Pi.single_apply, companionPolyMat]
    rw [Finset.sum_eq_single ⟨j, Nat.lt_of_succ_lt hj⟩]
    · simp [Fin.ext_iff, eq_comm, hj.ne.symm]
    · intro k _ hk; simp [hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma companionPolyMat_charpoly {m : ℕ} (hm : 0 < m) {p : ℂ[X]} (hp_monic : p.Monic)
    (hp_deg : p.natDegree = m) : (companionPolyMat (m := m) p).charpoly = p := by
  let Cmat := companionPolyMat (m := m) p; let v₀ : Fin m → ℂ := Pi.single ⟨0, hm⟩ 1
  have hcyc : Module.End.IsCyclicVector Cmat.toLin' v₀ := by
    rw [Module.End.isCyclicVector_def, eq_top_iff]; intro x _
    rw [show x = ∑ j : Fin m, x j • ((Cmat.toLin' ^ (j : ℕ)) v₀) by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · dsimp only [Cmat, v₀]; rw [companionPolyMat_pow_single_zero hm p _ i.2]; simp
      · intro j _ hij; dsimp only [Cmat, v₀]; rw [companionPolyMat_pow_single_zero hm p _ j.2]
        simp [Fin.ext_iff.not.mpr (Fin.val_ne_of_ne hij.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Module.End.pow_apply_mem_krylovSubmodule Cmat.toLin' v₀ j.1)
  have hp_repr : p = X ^ m + ∑ j : Fin m, C (p.coeff (j : ℕ)) * X ^ (j : ℕ) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, hp_deg, map_one, one_mul, add_comm,
      ← Fin.sum_univ_eq_sum_range]
  have haeval_v₀ : aeval Cmat.toLin' p v₀ = 0 := by
    have hm_pow : (Cmat.toLin' ^ m) v₀ = fun i : Fin m ↦ -p.coeff (i : ℕ) := by
      rw [show (Cmat.toLin' ^ m) v₀ = (Cmat.toLin' ^ ((m - 1) + 1)) v₀ by
        rw [Nat.sub_add_cancel hm], pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        companionPolyMat_pow_single_zero hm p (m - 1) (by omega)]
      ext i; simp only [toLin'_apply, mulVec, dotProduct, Pi.single_apply, Cmat, companionPolyMat]
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hm, i.2.ne.symm]
      · intro k _ hk; simp [hk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hsum_pow : (∑ j : Fin m, p.coeff (j : ℕ) • ((Cmat.toLin' ^ (j : ℕ)) v₀)) =
        fun i : Fin m ↦ p.coeff (i : ℕ) := by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · dsimp only [Cmat, v₀]; rw [companionPolyMat_pow_single_zero hm p _ i.2]; simp
      · intro j _ hij; dsimp only [Cmat, v₀]; rw [companionPolyMat_pow_single_zero hm p _ j.2]
        simp [Fin.ext_iff.not.mpr (Fin.val_ne_of_ne hij.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    conv_lhs => rw [hp_repr]
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hm_pow, hsum_pow]; ext i; simp
  have haeval_zero : aeval Cmat.toLin' p = 0 :=
    (Module.End.IsCyclicVector.aeval_eq_zero_iff_krylovEval_eq_zero hcyc).mpr
      (by rwa [Module.End.krylovEval_apply])
  have hdeg_min : (minpoly ℂ Cmat.toLin').natDegree = m := by
    rw [Module.End.IsCyclicVector.natDegree_minpoly_eq_finrank hcyc, Module.finrank_pi,
      Fintype.card_fin]
  have hmin_eq : minpoly ℂ Cmat.toLin' = p := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (LinearMap.isIntegral Cmat.toLin')) hp_monic
    (minpoly.dvd ℂ Cmat.toLin' haeval_zero) (by omega)).symm
  rw [← Matrix.charpoly_toLin', ← Module.End.IsCyclicVector.minpoly_eq_charpoly hcyc, hmin_eq]

private lemma map_krylovSubspace_map_intertwine {I J : Type*}
    {f : Module.End ℂ (EuclideanSpace ℂ I)} {g : Module.End ℂ (EuclideanSpace ℂ J)}
    {φ : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J} (hφ : φ ∘ₗ f = g ∘ₗ φ)
    (v : EuclideanSpace ℂ I) (k : ℕ) :
    ((Module.End.krylovSubspace f v k).map f).map φ =
      (Module.End.krylovSubspace g (φ v) k).map g := by
  have hpow (t : ℕ) : φ ((f ^ t) v) = (g ^ t) (φ v) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
      exact DFunLike.congr_fun hφ _
  rw [krylovSubspace_eq_span_fin, krylovSubspace_eq_span_fin, Submodule.map_span,
    Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
  congr 1; ext y; simp only [Set.mem_range, Function.comp_apply]
  have hstep (j : Fin k) : φ (f ((f ^ (j : ℕ)) v)) = g ((g ^ (j : ℕ)) (φ v)) := by
    simpa only [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply] using hpow ((j : ℕ) + 1)
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (hstep j).symm.trans hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, (hstep j).trans hj⟩⟩

private lemma span_toEuclideanLin_upperTriangular {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsUpperTriangular) (hunit : IsUnit B) (i : ℕ) (hi : i ≤ m) :
    (Submodule.span ℂ (Set.range fun j : Fin i ↦
        (EuclideanSpace.single (Fin.castLE hi j) (1 : ℂ) : EuclideanSpace ℂ (Fin m)))).map
      B.toEuclideanLin =
      Submodule.span ℂ (Set.range fun j : Fin i ↦ EuclideanSpace.single (Fin.castLE hi j) 1) := by
  let S := Submodule.span ℂ (Set.range fun j : Fin i ↦
    (EuclideanSpace.single (Fin.castLE hi j) (1 : ℂ) : EuclideanSpace ℂ (Fin m)))
  have hle : S.map B.toEuclideanLin ≤ S := by
    rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [toEuclideanLin_single_eq_toLp]
    have hvec : WithLp.toLp 2 (fun r ↦ B r (Fin.castLE hi j)) =
        ∑ l : Fin i, B (Fin.castLE hi l) (Fin.castLE hi j) •
          EuclideanSpace.single (Fin.castLE hi l) 1 := by
      apply WithLp.ofLp_injective 2; ext r
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single]
      by_cases hr : (r : ℕ) < i
      · rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro l _ hl
          have hne : Fin.castLE hi l ≠ r := fun h ↦ hl (by ext; simpa using congr_arg Fin.val h)
          simp [hne.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [show B r (Fin.castLE hi j) = 0 from
          hB (Fin.lt_def.mpr (lt_of_lt_of_le j.2 (not_lt.mp hr))), eq_comm, Finset.sum_eq_zero]
        intro l _; have hne : Fin.castLE hi l ≠ r := fun h ↦ by
          rw [Fin.ext_iff] at h; simp at h; omega
        simp [hne.symm]
    rw [hvec]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact Submodule.eq_of_le_of_finrank_eq hle
    (S.equivMapOfInjective B.toEuclideanLin (injective_toEuclideanLin hunit)).finrank_eq.symm

private lemma krylovBreakdownIdx_conj {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (g : EuclideanSpace ℂ (Fin n)) :
    (P * H * P⁻¹).krylovBreakdownIdx (P.toEuclideanLin g) = H.krylovBreakdownIdx g := by
  have hmap := Module.End.map_krylovSubmodule_of_intertwine
    (toEuclideanLin_conj_intertwine (A := H) hP) g
  rw [krylovBreakdownIdx_def, krylovBreakdownIdx_def, ← hmap]
  exact ((Module.End.krylovSubmodule H.toEuclideanLin g).equivMapOfInjective
    P.toEuclideanLin (injective_toEuclideanLin hP)).finrank_eq.symm

private noncomputable def gpsEmbed (m n : ℕ) :
    EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0
  map_add' x y := by apply WithLp.ofLp_injective 2; ext i; by_cases hi : (i : ℕ) < m <;> simp [hi]
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext i; by_cases hi : (i : ℕ) < m <;> simp [hi]

private lemma gpsEmbed_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (gpsEmbed m n) := fun x y h ↦ by
  apply WithLp.ofLp_injective 2; ext j
  simpa [gpsEmbed, j.2] using congr_arg (fun z : EuclideanSpace ℂ (Fin n) ↦ z (Fin.castLE hmn j)) h

private lemma gpsEmbed_single {m n : ℕ} (hmn : m ≤ n) (j : Fin m) :
    gpsEmbed m n (EuclideanSpace.single j 1) = EuclideanSpace.single (Fin.castLE hmn j) 1 := by
  apply WithLp.ofLp_injective 2; ext i; by_cases hi : (i : ℕ) < m
  · simp [gpsEmbed, hi, EuclideanSpace.single, Fin.ext_iff]
  · have hne : i ≠ Fin.castLE hmn j := fun h ↦ by rw [Fin.ext_iff] at h; simp at h; omega
    simp [gpsEmbed, hi, EuclideanSpace.single, hne]

/-- **Greenbaum--Pták--Strakoš (1996) / Duintjer Tebbens--Meurant (2014) realization theorem**:
given $m \le n$, weights $g$ supported on $\{0, \dots, m - 1\}$ with $g_{m-1} \ne 0$
(when $m > 0$), nonzero eigenvalues $\lambda_i \ne 0$, and $W \in U(n, \mathbb{C})$, there exist
invertible $A$ and $b = W g$ with $\chi_A = \prod_i (X - \lambda_i)$, $m(A, b) = m$, and the
first $m$ columns of $W$ forming a nested orthonormal residual basis of $(A, b)$. -/
theorem exists_matrix_charpoly_eq_and_isNestedResidualBasis {n m : ℕ} (hmn : m ≤ n)
    (g : Fin n → ℝ) (hgtail : ∀ i : Fin n, m ≤ i.1 → g i = 0)
    (hm : ∀ h : 0 < m, g ⟨m - 1, (Nat.sub_lt h Nat.zero_lt_one).trans_le hmn⟩ ≠ 0)
    (lam : Fin n → ℂ) (hlam : ∀ i, lam i ≠ 0) (W : unitaryGroup (Fin n) ℂ) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin n)),
      IsUnit A ∧ A.charpoly = ∏ i : Fin n, (X - C (lam i)) ∧
        b = W.1.toEuclideanLin (WithLp.toLp 2 (fun i ↦ (g i : ℂ))) ∧
        A.krylovBreakdownIdx b = m ∧
        A.IsNestedResidualBasis b
          (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn j))) := by
  let g_vec : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ (g i : ℂ))
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨diagonal lam, 0, ?_, charpoly_diagonal lam, ?_, by simp, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i
    · have hg_zero : g_vec = 0 := by
        apply WithLp.ofLp_injective 2; ext i; simp [g_vec, hgtail i (Nat.zero_le _)]
      dsimp only [g_vec] at hg_zero; rw [hg_zero, map_zero]
    · rw [isNestedResidualBasis_def]
      refine ⟨linearIndependent_empty_type, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi; simp
  · let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
    have he_inl (j : Fin m) : e (Sum.inl j) = Fin.castLE hmn j := by ext; simp [e]
    let p : ℂ[X] := ∏ j : Fin m, (X - C (lam (Fin.castLE hmn j)))
    have hp_monic : p.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hp_deg : p.natDegree = m := by
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]; simp
    have hp_eval0 : p.eval 0 ≠ 0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (hlam _)
    let Cmat : Matrix (Fin m) (Fin m) ℂ := companionPolyMat p
    have hC_char : Cmat.charpoly = p := companionPolyMat_charpoly hm_pos hp_monic hp_deg
    have hC_det : Cmat.det ≠ 0 := by
      have hev := Matrix.eval_charpoly Cmat 0
      rw [hC_char, show Matrix.scalar (Fin m) (0 : ℂ) - Cmat = -Cmat by simp,
        Matrix.det_neg, Fintype.card_fin] at hev
      intro hd; apply hp_eval0; rw [hev, hd, mul_zero]
    have hC_unit : IsUnit Cmat := Cmat.isUnit_iff_isUnit_det.mpr hC_det.isUnit
    let v₀ : Fin m → ℂ := Pi.single ⟨0, hm_pos⟩ 1; let v : Fin m → ℂ := Cmat⁻¹ *ᵥ v₀
    have hCv : Cmat *ᵥ v = v₀ := by
      dsimp only [v]; rw [mulVec_mulVec, mul_nonsing_inv Cmat hC_det.isUnit, one_mulVec]
    have hv_last : v ⟨m - 1, by omega⟩ ≠ 0 := by
      have h0 := congr_fun hCv ⟨0, hm_pos⟩
      simp only [v₀, Pi.single_apply, ↓reduceIte, mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩] at h0
      · intro hv0; rw [hv0, mul_zero] at h0; exact one_ne_zero h0.symm
      · intro j _ hj; have hj1 : j.1 + 1 < m := by
          have := j.2; have : j.1 ≠ m - 1 := fun h ↦ hj (Fin.ext h); omega
        simp [Cmat, companionPolyMat, hj1.ne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    let g₁ : Fin m → ℂ := fun i ↦ (g (Fin.castLE hmn i) : ℂ)
    let B : Matrix (Fin m) (Fin m) ℂ := fun i j ↦
      if j.1 + 1 < m then (if i = j then 1 else 0)
      else (v ⟨m - 1, by omega⟩)⁻¹ * (g₁ i - if i.1 + 1 < m then v i else 0)
    have hB_tri : B.IsUpperTriangular := fun i j hji ↦ by
      have hj1 : j.1 + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hji)) i.2
      have hne : i ≠ j := Fin.ne_of_gt hji; simp [B, hj1, hne]
    have hB_diag (i : Fin m) : B i i ≠ 0 := by
      by_cases hi : i.1 + 1 < m
      · simp [B, hi]
      · have hi2 := i.2
        have hieq : i = ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        have hg_ne : g₁ i ≠ 0 := by rw [hieq]; exact Complex.ofReal_ne_zero.mpr (hm hm_pos)
        simp only [B, hi, ↓reduceIte, sub_zero]; exact mul_ne_zero (inv_ne_zero hv_last) hg_ne
    have hB_unit : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hB_tri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hB_diag i
    have hBv : B *ᵥ v = g₁ := by
      ext i; simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hlast : B i ⟨m - 1, by omega⟩ * v ⟨m - 1, by omega⟩ =
          g₁ i - (if i.1 + 1 < m then v i else 0) := by
        simp only [B, Nat.sub_add_cancel hm_pos, lt_self_iff_false, ↓reduceIte]
        rw [mul_assoc, mul_comm (g₁ i - _), ← mul_assoc, inv_mul_cancel₀ hv_last, one_mul]
      have hrest : ∑ j ∈ Finset.univ.erase ⟨m - 1, by omega⟩, B i j * v j =
          if i.1 + 1 < m then v i else 0 := by
        have hterm (j : Fin m) (hj : j ∈ Finset.univ.erase ⟨m - 1, by omega⟩) :
            B i j * v j = if i = j then v i else 0 := by
          have hjne : j ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hj1 : j.1 + 1 < m := by
            have := j.2; have : j.1 ≠ m - 1 := fun h ↦ hjne (Fin.ext h); omega
          simp only [B, hj1, ↓reduceIte]; split_ifs with hij <;> simp [hij]
        rw [Finset.sum_congr rfl hterm]; split_ifs with hi
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro hi'; exfalso; apply hi'; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h; rw [Fin.ext_iff] at h; simp at h; omega
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjne : j ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hne : i ≠ j := fun h ↦ by
            have := i.2; apply hjne; rw [Fin.ext_iff] at h ⊢; simp at h ⊢; omega
          simp [hne]
      rw [hlast, hrest, sub_add_cancel]
    let H₁ : Matrix (Fin m) (Fin m) ℂ := B * Cmat * B⁻¹
    have hH₁_unit : IsUnit H₁ :=
      (hB_unit.mul hC_unit).mul (Matrix.isUnit_nonsing_inv_iff.mpr hB_unit)
    have hH₁_char : H₁.charpoly = p := by
      dsimp only [H₁]; rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hB_unit), Matrix.one_mul, hC_char]
    let D₂ : Matrix (Fin (n - m)) (Fin (n - m)) ℂ := diagonal fun j ↦ lam (e (Sum.inr j))
    have hD₂_det : D₂.det ≠ 0 := by
      rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam _
    let H : Matrix (Fin n) (Fin n) ℂ := reindex e e (fromBlocks H₁ 0 0 D₂)
    have hH_det : H.det ≠ 0 := by
      dsimp only [H]; rw [det_reindex_self, det_fromBlocks_zero₁₂]
      exact mul_ne_zero (H₁.isUnit_iff_isUnit_det.mp hH₁_unit).ne_zero hD₂_det
    have hH_unit : IsUnit H := H.isUnit_iff_isUnit_det.mpr hH_det.isUnit
    have hH_char : H.charpoly = ∏ i : Fin n, (X - C (lam i)) := by
      dsimp only [H]; rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂, hH₁_char, charpoly_diagonal]
      have hprod1 : p = ∏ j : Fin m, (X - C (lam (e (Sum.inl j)))) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [he_inl j]
      rw [hprod1, ← Fintype.prod_sum_type (fun x : Fin m ⊕ Fin (n - m) ↦ X - C (lam (e x)))]
      exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
    have hι_inter : gpsEmbed m n ∘ₗ H₁.toEuclideanLin = H.toEuclideanLin ∘ₗ gpsEmbed m n := by
      apply (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext; intro j
      simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      have hH_col : H.toEuclideanLin (EuclideanSpace.single (Fin.castLE hmn j) 1) =
          WithLp.toLp 2 fun i : Fin n ↦ if hi : (i : ℕ) < m then H₁ ⟨i, hi⟩ j else 0 := by
        rw [toEuclideanLin_single_eq_toLp]; apply WithLp.ofLp_injective 2; ext i
        simp only [← he_inl j, H, reindex_apply, submatrix_apply, e.symm_apply_apply]
        rcases hsi : e.symm i with a | a
        · have hi : (i : ℕ) < m := by
            have := congr_arg (fun z : Fin n ↦ (z : ℕ)) (congr_arg e hsi)
            rw [e.apply_symm_apply, he_inl] at this; dsimp at this; omega
          have ha : a = ⟨i, hi⟩ := by
            ext; have := congr_arg e hsi; rw [e.apply_symm_apply, he_inl] at this
            exact (congr_arg Fin.val this).symm
          simp [hi, ha]
        · have hi : ¬ (i : ℕ) < m := by
            have := congr_arg (fun z : Fin n ↦ (z : ℕ)) (congr_arg e hsi)
            have hval : (e (Sum.inr a) : ℕ) = m + a.1 := by simp [e]
            rw [e.apply_symm_apply] at this; omega
          simp [hi]
      rw [gpsEmbed_single hmn j, hH_col, toEuclideanLin_single_eq_toLp]
      apply WithLp.ofLp_injective 2; ext i; by_cases hi : (i : ℕ) < m <;> simp [gpsEmbed, hi]
    let g₁_eucl : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 g₁
    have hg_eq : g_vec = gpsEmbed m n g₁_eucl := by
      apply WithLp.ofLp_injective 2; ext i; by_cases hi : (i : ℕ) < m
      · simp [g_vec, gpsEmbed, g₁_eucl, g₁, hi]
      · simp [g_vec, gpsEmbed, hi, hgtail i (not_lt.mp hi)]
    have hH₁_pow (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
        (H₁.toEuclideanLin ^ k) g₁_eucl =
          B.toEuclideanLin (EuclideanSpace.single ⟨k - 1, by omega⟩ 1) := by
      have hBC : H₁.toEuclideanLin ∘ₗ B.toEuclideanLin = B.toEuclideanLin ∘ₗ Cmat.toEuclideanLin :=
        (toEuclideanLin_conj_intertwine (A := Cmat) hB_unit).symm
      have hg₁_eq : g₁_eucl = B.toEuclideanLin (WithLp.toLp 2 v) := by
        apply WithLp.ofLp_injective 2; ext r
        simpa [g₁_eucl, toEuclideanLin, toLpLin_apply] using (congr_fun hBv r).symm
      have hpow_BC (t : ℕ) : (H₁.toEuclideanLin ^ t) (B.toEuclideanLin (WithLp.toLp 2 v)) =
          B.toEuclideanLin ((Cmat.toEuclideanLin ^ t) (WithLp.toLp 2 v)) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, ih]; exact DFunLike.congr_fun hBC _
      have hCv_eucl : Cmat.toEuclideanLin (WithLp.toLp 2 v) =
          EuclideanSpace.single ⟨0, hm_pos⟩ 1 := by
        apply WithLp.ofLp_injective 2; ext r
        simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.single,
          PiLp.single_apply, congr_fun hCv r, v₀, Pi.single_apply]
      have hCpow (t : ℕ) (ht : t < m) :
          (Cmat.toEuclideanLin ^ t) (EuclideanSpace.single ⟨0, hm_pos⟩ 1) =
            EuclideanSpace.single ⟨t, ht⟩ 1 := by
        apply WithLp.ofLp_injective 2
        have hpow_toLp (s : ℕ) (x : EuclideanSpace ℂ (Fin m)) :
            ((Cmat.toEuclideanLin ^ s) x).ofLp = (Cmat.toLin' ^ s) x.ofLp := by
          induction s with
          | zero => rfl
          | succ s ihs =>
            rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
              LinearMap.comp_apply, LinearMap.comp_apply, ← ihs]; rfl
        rw [hpow_toLp t (EuclideanSpace.single ⟨0, hm_pos⟩ 1)]
        simpa [EuclideanSpace.single] using companionPolyMat_pow_single_zero hm_pos p t ht
      rw [hg₁_eq, hpow_BC k, show (Cmat.toEuclideanLin ^ k) (WithLp.toLp 2 v) =
        (Cmat.toEuclideanLin ^ ((k - 1) + 1)) (WithLp.toLp 2 v) by rw [Nat.sub_add_cancel hk1],
        pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, hCv_eucl, hCpow (k - 1) (by omega)]
    have hH₁_span (i : ℕ) (hi : i ≤ m) :
        (Module.End.krylovSubspace H₁.toEuclideanLin g₁_eucl i).map H₁.toEuclideanLin =
          Submodule.span ℂ (Set.range fun j : Fin i ↦
            EuclideanSpace.single (Fin.castLE hi j) 1) := by
      rw [krylovSubspace_eq_span_fin, Submodule.map_span, ← Set.range_comp]
      have hrange : Set.range (H₁.toEuclideanLin ∘ fun j : Fin i ↦
          (H₁.toEuclideanLin ^ (j : ℕ)) g₁_eucl) =
          B.toEuclideanLin '' Set.range (fun j : Fin i ↦
            EuclideanSpace.single (Fin.castLE hi j) 1) := by
        ext y; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
        have hstep (j : Fin i) : H₁.toEuclideanLin ((H₁.toEuclideanLin ^ (j : ℕ)) g₁_eucl) =
            B.toEuclideanLin (EuclideanSpace.single (Fin.castLE hi j) 1) := by
          rw [show H₁.toEuclideanLin ((H₁.toEuclideanLin ^ (j : ℕ)) g₁_eucl) =
            (H₁.toEuclideanLin ^ ((j : ℕ) + 1)) g₁_eucl by
              rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply],
            hH₁_pow (j.1 + 1) (Nat.succ_pos _) (lt_of_lt_of_le j.2 hi)]; rfl
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨EuclideanSpace.single (Fin.castLE hi j) 1, ⟨j, rfl⟩,
            (hstep j).symm.trans hj⟩,
          fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, (hstep j).trans hj⟩⟩
      rw [hrange, ← Submodule.map_span]
      exact span_toEuclideanLin_upperTriangular hB_tri hB_unit i hi
    have hH₁_submod : Module.End.krylovSubmodule H₁.toEuclideanLin g₁_eucl = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx_span : x ∈ Submodule.span ℂ
          (Set.range fun j : Fin m ↦ EuclideanSpace.single (Fin.castLE le_rfl j) (1 : ℂ)) := by
        have hvec : x =
            ∑ j : Fin m, x j • EuclideanSpace.single (Fin.castLE le_rfl j) (1 : ℂ) := by
          apply WithLp.ofLp_injective 2; ext r; simp [EuclideanSpace.single, Pi.single_apply]
        rw [hvec]; exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [← hH₁_span m le_rfl] at hx_span
      rcases Submodule.mem_map.mp hx_span with ⟨y, hy, rfl⟩
      exact Module.End.apply_mem_krylovSubmodule
        ((le_iSup (Module.End.krylovSubspace H₁.toEuclideanLin g₁_eucl) m).trans
          (Module.End.iSup_krylovSubspace_eq_krylovSubmodule _ _).le hy)
    have hW_inv : W.1⁻¹ = W.1ᴴ := Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp W.2)
    have hW_unit : IsUnit W.1 := Unitary.isUnit_coe
    let A := W.1 * H * W.1ᴴ; have hA_eq : A = W.1 * H * W.1⁻¹ := by rw [hW_inv]
    refine ⟨A, W.1.toEuclideanLin g_vec, ?_, ?_, rfl, ?_, ?_⟩
    · rw [hA_eq]; exact (hW_unit.mul hH_unit).mul (Matrix.isUnit_nonsing_inv_iff.mpr hW_unit)
    · rw [hA_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        nonsing_inv_mul W.1 (W.1.isUnit_iff_isUnit_det.mp hW_unit), Matrix.one_mul, hH_char]
    · rw [hA_eq, krylovBreakdownIdx_conj hW_unit, krylovBreakdownIdx_def, hg_eq,
        ← Module.End.map_krylovSubmodule_of_intertwine hι_inter g₁_eucl, hH₁_submod,
        ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin m))).equivMapOfInjective
          (gpsEmbed m n) (gpsEmbed_injective hmn)).finrank_eq.symm,
        finrank_top, finrank_euclideanSpace_fin]
    · have hinter_A : W.1.toEuclideanLin ∘ₗ H.toEuclideanLin =
          A.toEuclideanLin ∘ₗ W.1.toEuclideanLin :=
        hA_eq ▸ toEuclideanLin_conj_intertwine (A := H) hW_unit
      have hW_li : LinearIndependent ℂ
          (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn j))) := by
        have hcomp : (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn j))) =
            W.1.toEuclideanLin ∘ fun j : Fin m ↦ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
              (Fin.castLE hmn j) := by
          ext j r
          simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis,
            EuclideanSpace.basisFun_apply]
          exact (congr_arg (fun z : EuclideanSpace ℂ (Fin n) ↦ z r)
            (toEuclideanLin_single_eq_toLp (Fin.castLE hmn j))).symm
        rw [hcomp]
        exact ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.linearIndependent.comp
          (Fin.castLE hmn) (Fin.castLE_injective hmn)).map' W.1.toEuclideanLin
            (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin hW_unit))
      rw [isNestedResidualBasis_def]; refine ⟨hW_li, fun i hi ↦ ?_⟩
      have hspan_H : (Module.End.krylovSubspace H.toEuclideanLin g_vec i).map H.toEuclideanLin =
          Submodule.span ℂ (Set.range fun j : Fin i ↦
            EuclideanSpace.single (Fin.castLE (hi.trans hmn) j) 1) := by
        rw [hg_eq, ← map_krylovSubspace_map_intertwine hι_inter g₁_eucl i,
          hH₁_span i hi, Submodule.map_span, ← Set.range_comp]
        congr 1; ext y; simp [gpsEmbed_single hmn]
      rw [← map_krylovSubspace_map_intertwine hinter_A g_vec i, hspan_H,
        Submodule.map_span, ← Set.range_comp]
      congr 1; ext y; simp only [Set.mem_range, Function.comp_apply]
      have hcol (j : Fin i) : W.1.toEuclideanLin (EuclideanSpace.single
          (Fin.castLE (hi.trans hmn) j) 1) =
          WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn (Fin.castLE hi j))) := by
        rw [toEuclideanLin_single_eq_toLp]; rfl
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ hcol j⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ (hcol j).symm⟩⟩

/-- **Prescribed GMRES residual-norm curve and stepwise drop realization**:
given $m \le n$, nonnegative weights $g$ supported on $\{0, \dots, m - 1\}$ with $g_{m-1} > 0$
(when $m > 0$), nonzero eigenvalues $\lambda_i \ne 0$, and $W \in U(n, \mathbb{C})$, there exist
invertible $A$ and $b = W g$ with $\chi_A = \prod_i (X - \lambda_i)$, $m(A, b) = m$, the first $m$
columns of $W$ forming a nested orthonormal residual basis of $(A, b)$, stepwise residual drops
$\sqrt{\|r_j\|_2^2 - \|r_{j+1}\|_2^2} = g_j$ (for $j < m$, and $0$ for $j \ge m$), and squared
residual norms $\|r_k\|_2^2 = \sum_{j \ge k} g_j^2$ for every $k \in \mathbb{N}$. -/
theorem exists_matrix_charpoly_eq_and_sq_norm_sub_gmresIterate_eq_sum {n m : ℕ} (hmn : m ≤ n)
    (g : Fin n → ℝ) (hg0 : ∀ i, 0 ≤ g i) (hgtail : ∀ i : Fin n, m ≤ i.1 → g i = 0)
    (hm : ∀ h : 0 < m, 0 < g ⟨m - 1, (Nat.sub_lt h Nat.zero_lt_one).trans_le hmn⟩)
    (lam : Fin n → ℂ) (hlam : ∀ i, lam i ≠ 0) (W : unitaryGroup (Fin n) ℂ) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin n)),
      IsUnit A ∧ A.charpoly = ∏ i : Fin n, (X - C (lam i)) ∧
        b = W.1.toEuclideanLin (WithLp.toLp 2 (fun i ↦ (g i : ℂ))) ∧
        A.krylovBreakdownIdx b = m ∧
        A.IsNestedResidualBasis b
          (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn j))) ∧
        (∀ j : ℕ,
          Real.sqrt (‖b - A.toEuclideanLin (A.gmresIterate b 0 j)‖ ^ 2 -
            ‖b - A.toEuclideanLin (A.gmresIterate b 0 (j + 1))‖ ^ 2) =
            if hj : j < m then g ⟨j, hj.trans_le hmn⟩ else 0) ∧
        (∀ k : ℕ,
          ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ^ 2 =
            ∑ j : Fin n, if k ≤ j.1 then g j ^ 2 else 0) := by
  obtain ⟨A, b, hA, hchar, hb, hm_idx, hw_basis⟩ :=
    exists_matrix_charpoly_eq_and_isNestedResidualBasis hmn g hgtail (fun h ↦ (hm h).ne')
      lam hlam W
  let w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace ℂ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun r ↦ W.1 r (Fin.castLE hmn (Fin.cast hm_idx j)))
  have hw_nest : A.IsNestedResidualBasis b w := by
    obtain ⟨hli, hspan⟩ := (isNestedResidualBasis_def A b _).mp hw_basis
    rw [isNestedResidualBasis_def]
    refine ⟨hli.comp (Fin.cast hm_idx) (Fin.cast_injective hm_idx), fun i hi ↦ ?_⟩
    exact hspan i (hi.trans hm_idx.le)
  have hW_ortho : IsWeightedOrthonormalCols (1 : Matrix (Fin n) (Fin n) ℂ) W.1 :=
    (isWeightedOrthonormalCols_one_square_iff_mem_unitaryGroup W.1).mpr W.2
  have hW_inner := (isWeightedOrthonormalCols_iff_weightedInner
    (1 : Matrix (Fin n) (Fin n) ℂ) W.1).mp hW_ortho
  have ho : ∀ i j : Fin (A.krylovBreakdownIdx b),
      (1 : Matrix (Fin n) (Fin n) ℂ).weightedInner (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    rw [show w i = WithLp.toLp 2 fun r ↦ W.1 r (Fin.castLE hmn (Fin.cast hm_idx i)) from rfl,
      show w j = WithLp.toLp 2 fun r ↦ W.1 r (Fin.castLE hmn (Fin.cast hm_idx j)) from rfl,
      hW_inner]
    simp [Fin.ext_iff]
  have hwb (j : Fin (A.krylovBreakdownIdx b)) :
      (1 : Matrix (Fin n) (Fin n) ℂ).weightedInner (w j) b =
        (g (Fin.castLE hmn (Fin.cast hm_idx j)) : ℂ) := by
    have hcol : w j = W.1.toEuclideanLin
        (EuclideanSpace.single (Fin.castLE hmn (Fin.cast hm_idx j)) 1) :=
      (toEuclideanLin_single_eq_toLp (Fin.castLE hmn (Fin.cast hm_idx j))).symm
    rw [hcol, weightedInner_one]
    conv_lhs => rhs; rw [hb]
    rw [← weightedInner_eq_inner_conjTranspose_mul_self (mem_unitaryGroup_iff'.mp W.2).symm,
      weightedInner_one, EuclideanSpace.inner_single_left]
    simp
  refine ⟨A, b, hA, hchar, hb, hm_idx, hw_basis, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hstep := sq_energyNorm_sub_weightedGmresIterate_sub_succ
      (M := (1 : Matrix (Fin n) (Fin n) ℂ)) PosDef.one hA hw_nest ho j
    simp only [energyNorm_one, weightedGmresIterate_one] at hstep
    rw [hstep]
    by_cases hj : j < m
    · have hj' : j < A.krylovBreakdownIdx b := hm_idx ▸ hj
      simp only [hj, hj', ↓reduceDIte, hwb ⟨j, hj'⟩, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hg0 _), Real.sqrt_sq (hg0 _)]
      rfl
    · have hj' : ¬ j < A.krylovBreakdownIdx b := hm_idx ▸ hj
      simp [hj, hj']
  · have hsum := sq_energyNorm_sub_weightedGmresIterate_eq_sum
      (M := (1 : Matrix (Fin n) (Fin n) ℂ)) PosDef.one hA hw_nest ho k
    simp only [energyNorm_one, weightedGmresIterate_one] at hsum
    rw [hsum]
    simp_rw [hwb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
    have htail_zero : ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < m),
        (if k ≤ j.1 then g j ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hmj : m ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      simp [hgtail j hmj]
    rw [htail_zero, add_zero]
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hmn (Fin.cast hm_idx j))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rw [← hm_idx]; exact j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using congr_arg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, hm_idx.symm ▸ (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)

/-- Concrete `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℂ`: complete step-`1` GMRES
stagnation ($\|r_0\|_2 = \|r_1\|_2 = 1$, $\|r_2\|_2 = 0$) despite nonzero eigenvalues $1, 2$. -/
theorem exists_prescribedGmres_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b : EuclideanSpace ℂ (Fin 2)),
      IsUnit A ∧ A.charpoly = (X - C 1) * (X - C 2) ∧ A.krylovBreakdownIdx b = 2 ∧
        ‖b - A.toEuclideanLin (A.gmresIterate b 0 0)‖ = 1 ∧
        ‖b - A.toEuclideanLin (A.gmresIterate b 0 1)‖ = 1 ∧
        ‖b - A.toEuclideanLin (A.gmresIterate b 0 2)‖ = 0 := by
  obtain ⟨A, b, hA, hchar, -, hm, -, -, hcurve⟩ :=
    exists_matrix_charpoly_eq_and_sq_norm_sub_gmresIterate_eq_sum (n := 2) (m := 2) le_rfl
      ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun i hi ↦ by omega)
      (fun _ ↦ by norm_num) ![1, 2] (fun i ↦ by fin_cases i <;> norm_num) 1
  have hr0 : ‖b - A.toEuclideanLin (A.gmresIterate b 0 0)‖ = 1 := by
    have h := hcurve 0; simp [Fin.sum_univ_two] at h
    simpa using h.resolve_right (by linarith [norm_nonneg b])
  have hr1 : ‖b - A.toEuclideanLin (A.gmresIterate b 0 1)‖ = 1 := by
    have h := hcurve 1; simp [Fin.sum_univ_two] at h
    exact h.resolve_right (by linarith [norm_nonneg (b - A.toEuclideanLin (A.gmresIterate b 0 1))])
  have hr2 : ‖b - A.toEuclideanLin (A.gmresIterate b 0 2)‖ = 0 := by
    simpa [Fin.sum_univ_two] using hcurve 2
  refine ⟨A, b, hA, ?_, hm, hr0, hr1, hr2⟩
  · simpa [Fin.prod_univ_two] using hchar

end PrescribedGMRES

end Matrix
