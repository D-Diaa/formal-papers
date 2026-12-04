module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Conjugation Extension for Vectors and Orthonormal Pairs

This module proves the finite-data Gram-conjugation extension theorem and Zhu--Li's Theorem 2.1 on
complete complex Hilbert spaces under standard Lean axioms:

1. **Finite Gram-conjugation extension**: given involutive tuples $v, w \in H^n$
   ($w_i = v_{\sigma(i)}$ for an involution $\sigma$) satisfying
   $\langle w_i, w_j \rangle = \langle v_j, v_i \rangle$, there exists a conjugation $C$ on $H$
   sending $v_i \mapsto w_i$ (`PaperLib.InnerProductSpace.exists_isConjugation_of_gram_conj`).
2. **Single-vector conjugation extension**: for any $x, y \in H$ with $\|x\| = \|y\|$, there
   exists a conjugation $C$ on $H$ with $C x = y$
   (`PaperLib.InnerProductSpace.exists_isConjugation_apply_eq`).
3. **Orthonormal-pair conjugation extension (Zhu--Li 2012, Theorem 2.1)**: for orthonormal pairs
   $(x, a)$ and $(y, b)$ in $H$ satisfying $\langle b, x \rangle = \langle y, a \rangle$
   (equivalently $\langle x, b \rangle = \langle a, y \rangle$), there exists a conjugation $C$
   on $H$ satisfying $C x = y$ and $C a = b$
   (`PaperLib.InnerProductSpace.exists_isConjugation_apply_pair_eq`).

## Main results

- `PaperLib.InnerProductSpace.exists_isConjugation_of_gram_conj`
- `PaperLib.InnerProductSpace.exists_isConjugation_apply_eq`
- `PaperLib.InnerProductSpace.exists_isConjugation_apply_pair_eq`

## References

- Balayan, Levon; Garcia, Stephan Ramon (2010), "Unitary equivalence to a complex symmetric
  matrix: geometric criteria", *Operators and Matrices*, doi:10.7153/oam-04-02.
- Conway, John B. (1999), *A Course in Operator Theory*, Graduate Studies in Mathematics,
  American Mathematical Society, doi:10.1090/gsm/021.
- Garcia, Stephan Ramon; Putinar, Mihai (2005), "Complex symmetric operators and applications",
  *Transactions of the American Mathematical Society*, doi:10.1090/s0002-9947-05-03742-6.
- Halmos, Paul R. (1982), *A Hilbert Space Problem Book*, Graduate Texts in Mathematics,
  Springer, New York, doi:10.1007/978-1-4684-9330-6.
- Wang, Cun; Zhao, Jiayin; Zhu, Sen (2020), "Remarks on the structure of C-normal operators",
  *Linear and Multilinear Algebra*, doi:10.1080/03081087.2020.1771254.
-/

public section

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace
open scoped InnerProductSpace

section GramExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mem_span_range_iff_sum {n : ℕ} (v : Fin n → H) (u : H) :
    u ∈ Submodule.span ℂ (Set.range v) ↔ ∃ c : Fin n → ℂ, ∑ i : Fin n, c i • v i = u :=
  Submodule.mem_span_range_iff_exists_fun ℂ

private lemma norm_sq_sum_conj_smul_eq_norm_sq {n : ℕ} {v w : Fin n → H}
    (hgram : ∀ i j : Fin n, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) (c : Fin n → ℂ) :
    ‖∑ i : Fin n, starRingEnd ℂ (c i) • w i‖ ^ 2 = ‖∑ i : Fin n, c i • v i‖ ^ 2 := by
  have hc : ((‖∑ i : Fin n, starRingEnd ℂ (c i) • w i‖ : ℂ) ^ 2) =
      ((‖∑ i : Fin n, c i • v i‖ : ℂ) ^ 2) := by
    have h1 :
        ((‖∑ i : Fin n, starRingEnd ℂ (c i) • w i‖ : ℂ) ^ 2) =
          ⟪∑ i : Fin n, starRingEnd ℂ (c i) • w i,
            ∑ j : Fin n, starRingEnd ℂ (c j) • w j⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (∑ i : Fin n, starRingEnd ℂ (c i) • w i)).symm
    have h2 :
        ((‖∑ i : Fin n, c i • v i‖ : ℂ) ^ 2) =
          ⟪∑ i : Fin n, c i • v i, ∑ j : Fin n, c j • v j⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (∑ i : Fin n, c i • v i)).symm
    have h2_conj :
        ((‖∑ i : Fin n, c i • v i‖ : ℂ) ^ 2) =
          starRingEnd ℂ ⟪∑ i : Fin n, c i • v i, ∑ j : Fin n, c j • v j⟫_ℂ := by
      rw [← h2, map_pow, Complex.conj_ofReal]
    rw [h1, h2_conj]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_conj,
      map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgram j i, ← inner_conj_symm (v j) (v i)]
    simp only [Complex.conj_conj]
  have hr : ((‖∑ i : Fin n, starRingEnd ℂ (c i) • w i‖ ^ 2 : ℝ) : ℂ) =
      ((‖∑ i : Fin n, c i • v i‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using hc
  exact Complex.ofReal_inj.mp hr

private lemma sum_conj_smul_eq_of_sum_smul_eq {n : ℕ} {v w : Fin n → H}
    (hgram : ∀ i j : Fin n, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) {c c' : Fin n → ℂ}
    (h : ∑ i : Fin n, c i • v i = ∑ i : Fin n, c' i • v i) :
    ∑ i : Fin n, starRingEnd ℂ (c i) • w i = ∑ i : Fin n, starRingEnd ℂ (c' i) • w i := by
  have hzero : ∑ i : Fin n, (c i - c' i) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have hnorm := norm_sq_sum_conj_smul_eq_norm_sq hgram (fun i ↦ c i - c' i)
  rw [hzero, norm_zero, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hnorm
  simp only [map_sub, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at hnorm
  exact hnorm

variable [CompleteSpace H]

/-- **Finite Gram-conjugation extension**: given tuples `v, w : Fin n → H` such that
`w i = v (σ i)` for an involution `σ` (`∀ i, σ (σ i) = i`) and
`⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ` for all `i, j`, there exists a conjugation `C : H ≃ₗᵢ⋆[ℂ] H`
(`IsConjugation C`) satisfying `C (v i) = w i` for all `i`. -/
theorem exists_isConjugation_of_gram_conj {n : ℕ} (v w : Fin n → H)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i : Fin n, σ (σ i) = i) (hw : ∀ i : Fin n, w i = v (σ i))
    (hgram : ∀ i j : Fin n, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ ∀ i : Fin n, C (v i) = w i := by
  classical
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have hw_mem : ∀ i : Fin n, w i ∈ S := fun i ↦ by
    rw [hw i]
    exact Submodule.subset_span ⟨σ i, rfl⟩
  have hcoeff : ∀ x : S, ∃ c : Fin n → ℂ, ∑ i : Fin n, c i • v i = (x : H) :=
    fun x ↦ (mem_span_range_iff_sum v (x : H)).mp x.2
  let Jfun : S → H := fun x ↦ ∑ i : Fin n, starRingEnd ℂ (Classical.choose (hcoeff x) i) • w i
  have hJfun_eq : ∀ (x : S) (c : Fin n → ℂ), ∑ i : Fin n, c i • v i = (x : H) →
      Jfun x = ∑ i : Fin n, starRingEnd ℂ (c i) • w i := by
    intro x c hc
    exact sum_conj_smul_eq_of_sum_smul_eq hgram
      ((Classical.choose_spec (hcoeff x)).trans hc.symm)
  have hJ_mem : ∀ x : S, Jfun x ∈ S := fun x ↦ S.sum_mem fun i _ ↦ S.smul_mem _ (hw_mem i)
  let J : S →ₗ⋆[ℂ] S :=
    { toFun := fun x ↦ ⟨Jfun x, hJ_mem x⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        obtain ⟨cx, hcx⟩ := hcoeff x
        obtain ⟨cy, hcy⟩ := hcoeff y
        have hxy : ∑ i : Fin n, (cx i + cy i) • v i = ((x + y : S) : H) := by
          simp only [add_smul, Finset.sum_add_distrib, hcx, hcy, Submodule.coe_add]
        change Jfun (x + y) = Jfun x + Jfun y
        rw [hJfun_eq (x + y) (fun i ↦ cx i + cy i) hxy, hJfun_eq x cx hcx, hJfun_eq y cy hcy]
        simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        apply Subtype.ext
        obtain ⟨cx, hcx⟩ := hcoeff x
        have hax : ∑ i : Fin n, (a * cx i) • v i = ((a • x : S) : H) := by
          simp only [mul_smul, ← Finset.smul_sum, hcx, Submodule.coe_smul]
        change Jfun (a • x) = starRingEnd ℂ a • Jfun x
        rw [hJfun_eq (a • x) (fun i ↦ a * cx i) hax, hJfun_eq x cx hcx]
        simp [map_mul, mul_smul, ← Finset.smul_sum] }
  have hJ_inv : Function.Involutive J := by
    intro x
    apply Subtype.ext
    obtain ⟨c, hc⟩ := hcoeff x
    have hJx : ∑ j : Fin n, starRingEnd ℂ (c (σ j)) • v j = (J x : H) := by
      change _ = Jfun x
      rw [hJfun_eq x c hc]
      symm
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      rw [hw i, hσ i]
    change Jfun (J x) = (x : H)
    rw [hJfun_eq (J x) (fun j ↦ starRingEnd ℂ (c (σ j))) hJx]
    have hreidx2 :
        ∑ j : Fin n, starRingEnd ℂ (starRingEnd ℂ (c (σ j))) • w j =
          ∑ i : Fin n, c i • v i := by
      simp only [Complex.conj_conj, hw]
      exact Fintype.sum_equiv σ _ _ fun j ↦ rfl
    exact hreidx2.trans hc
  have hJ_norm : ∀ x : S, ‖J x‖ = ‖x‖ := by
    intro x
    obtain ⟨c, hc⟩ := hcoeff x
    change ‖Jfun x‖ = ‖(x : H)‖
    rw [hJfun_eq x c hc, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_sum_conj_smul_eq_norm_sq hgram c, hc]
  let CS : S ≃ₗᵢ⋆[ℂ] S := conjugationOfInvolutiveIsometry J hJ_inv hJ_norm
  have hCS_val : ∀ i : Fin n, (CS ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : H) = w i := by
    intro i
    change Jfun ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = w i
    let c : Fin n → ℂ := fun j ↦ if j = i then 1 else 0
    have hc : ∑ j : Fin n, c j • v j = v i := by simp [c]
    rw [hJfun_eq ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ c hc]
    simp [c]
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have : CompleteSpace Sᗮ := S.isClosed_orthogonal.completeSpace_coe
  obtain ⟨ιp, bp, -⟩ := exists_hilbertBasis ℂ Sᗮ
  let Cp : Sᗮ ≃ₗᵢ⋆[ℂ] Sᗮ := conjConjugation bp.repr.symm (l2CoordConj ιp)
  have hCp : IsConjugation Cp := (isConjugation_l2CoordConj ιp).conjConjugation
  let C : H ≃ₗᵢ⋆[ℂ] H := conjConjugation S.orthogonalDecomposition.symm (prodConjEquiv CS Cp)
  have hC : IsConjugation C :=
    ((isConjugation_conjugationOfInvolutiveIsometry J hJ_inv hJ_norm).prod hCp).conjConjugation
  refine ⟨C, hC, fun i ↦ ?_⟩
  let vi : S := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hdecomp : S.orthogonalDecomposition (v i) = WithLp.toLp 2 (vi, (0 : Sᗮ)) := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (S.orthogonalDecomposition (v i)).fst = vi
      rw [Submodule.fst_orthogonalDecomposition_apply]
      exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr vi.2)
    · change (S.orthogonalDecomposition (v i)).snd = 0
      rw [Submodule.snd_orthogonalDecomposition_apply]
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal S vi.2)
  calc
    C (v i) = S.orthogonalDecomposition.symm
        (prodConjEquiv CS Cp (S.orthogonalDecomposition (v i))) := by
      simp [C, conjConjugation_apply]
    _ = S.orthogonalDecomposition.symm (WithLp.toLp 2 (CS vi, Cp 0)) := by
      rw [hdecomp, prodConjEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    _ = (CS vi : H) := by
      rw [map_zero, Submodule.orthogonalDecomposition_symm_apply]
      simp
    _ = w i := hCS_val i

/-- Every pair of vectors `x, y : H` of equal norm is swapped by a conjugation `C : H ≃ₗᵢ⋆[ℂ] H`.
-/
theorem exists_isConjugation_apply_eq {x y : H} (hnorm : ‖x‖ = ‖y‖) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C x = y := by
  let v : Fin 2 → H := ![x, y]
  let w : Fin 2 → H := ![y, x]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : ∀ i : Fin 2, σ (σ i) = i := fun i ↦ by fin_cases i <;> decide
  have hw : ∀ i : Fin 2, w i = v (σ i) := fun i ↦ by fin_cases i <;> rfl
  have hgram : ∀ i j : Fin 2, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [v, w] <;>
      simp [inner_self_eq_norm_sq_to_K, hnorm]
  obtain ⟨C, hC, hCv⟩ := exists_isConjugation_of_gram_conj v w σ hσ hw hgram
  exact ⟨C, hC, hCv 0⟩

/-- **Zhu--Li Conjugation Extension Theorem (2012, Theorem 2.1)**: given two orthonormal pairs
`(x, a)` and `(y, b)` in a complete complex Hilbert space `H` satisfying
`⟪b, x⟫_ℂ = ⟪y, a⟫_ℂ` (equivalently `⟪x, b⟫_ℂ = ⟪a, y⟫_ℂ`), there exists a conjugation
`C : H ≃ₗᵢ⋆[ℂ] H` such that `C x = y` and `C a = b`. -/
theorem exists_isConjugation_apply_pair_eq {x a y b : H}
    (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hxa : ⟪x, a⟫_ℂ = 0)
    (hy : ‖y‖ = 1) (hb : ‖b‖ = 1) (hyb : ⟪y, b⟫_ℂ = 0)
    (hcross : ⟪b, x⟫_ℂ = ⟪y, a⟫_ℂ) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C x = y ∧ C a = b := by
  have hax : ⟪a, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxa, map_zero]
  have hby : ⟪b, y⟫_ℂ = 0 := by rw [← inner_conj_symm, hyb, map_zero]
  have hcross' : ⟪x, b⟫_ℂ = ⟪a, y⟫_ℂ := by
    rw [← inner_conj_symm x b, hcross, inner_conj_symm]
  let v : Fin 4 → H := ![x, a, y, b]
  let w : Fin 4 → H := ![y, b, x, a]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hσ : ∀ i : Fin 4, σ (σ i) = i := fun i ↦ by fin_cases i <;> decide
  have hw : ∀ i : Fin 4, w i = v (σ i) := fun i ↦ by fin_cases i <;> rfl
  have hgram : ∀ i j : Fin 4, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [v, w] <;>
      simp [inner_self_eq_norm_sq_to_K, hx, ha, hy, hb, hxa, hax, hyb, hby, hcross, hcross']
  obtain ⟨C, hC, hCv⟩ := exists_isConjugation_of_gram_conj v w σ hσ hw hgram
  exact ⟨C, hC, hCv 0, hCv 1⟩

end GramExtension

end PaperLib.InnerProductSpace
