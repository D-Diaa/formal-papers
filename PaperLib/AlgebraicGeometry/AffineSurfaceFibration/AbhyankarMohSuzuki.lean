module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.EpimorphismDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Abhyankar–Moh–Suzuki Epimorphism Theorem and Positive-Characteristic Obstructions

## Main declarations

- `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X`: the 2D Abhyankar–Moh–Suzuki Epimorphism
  Theorem in characteristic zero.
- `MvPolynomial.isCoordinate_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoordinate_of_nonempty_quotient_algEquiv_fin_one`,
  `MvPolynomial.isCoordinate_iff_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoordinate_iff_nonempty_quotient_algEquiv_fin_one`,
  `MvPolynomial.isPolynomialAlgebra_adjoin_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoprimeLinearizable_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isLinearizable_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isPolynomialAlgebra_quotient_linearHypersurface_of_quotient_algEquiv_polynomial`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_linearHypersurface_of_quotient_algEquiv_polynomial`:
  consequences under standard Lean axioms of the 2D Abhyankar–Moh–Suzuki theorem.
- `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X_affine`,
  `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X_parabola`: proved under standard Lean axioms,
  affine and parabolic
  rectification base-case witnesses.
- `MvPolynomial.segreNagataPoly`, `MvPolynomial.segreNagataEpimorphism`,
  `MvPolynomial.segreNagataEpimorphism_surjective`, `MvPolynomial.quotientSegreNagataAlgEquiv`,
  `MvPolynomial.not_isCoordinate_segreNagataPoly`,
  `MvPolynomial.not_exists_algEquiv_comp_eq_aeval_zero_X_segreNagata`,
  `MvPolynomial.nonempty_quotient_segreNagataPoly_fin_three_algEquiv`,
  `MvPolynomial.not_isCoordinate_segreNagataPoly_fin_three`,
  `MvPolynomial.not_exists_algEquiv_comp_eq_aeval_zero_X_cuspidal`: proved in Lean with standard
  axioms, characteristic-2
  Segre–Nagata Frobenius sharpness counterexamples (2D and 3D) and characteristic-0 non-surjective
  cuspidal sharpness witness.

## Source correspondence

- `sec:asf-abhyankar-moh-suzuki` (`AffineSurfaceFibration.tex`): module overview.
- `def:asf-segre-nagata-obstruction` (`AffineSurfaceFibration.tex`):
  `MvPolynomial.segreNagataPoly`, `MvPolynomial.segreNagataPoly_def`,
  `MvPolynomial.aeval_segreNagataPoly`, `MvPolynomial.map_segreNagataPoly`,
  `MvPolynomial.segreNagataEpimorphism`, `MvPolynomial.segreNagataEpimorphism_def`,
  `MvPolynomial.segreNagataEpimorphism_X_zero`, `MvPolynomial.segreNagataEpimorphism_X_one`,
  `MvPolynomial.quotientSegreNagataAlgEquiv`.
- `thm:asf-abhyankar-moh-suzuki` (`AffineSurfaceFibration.tex`):
  `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X`,
  `MvPolynomial.isCoordinate_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoordinate_of_nonempty_quotient_algEquiv_fin_one`,
  `MvPolynomial.isCoordinate_iff_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoordinate_iff_nonempty_quotient_algEquiv_fin_one`,
  `MvPolynomial.isPolynomialAlgebra_adjoin_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isCoprimeLinearizable_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isLinearizable_of_nonempty_quotient_algEquiv_polynomial`,
  `MvPolynomial.isPolynomialAlgebra_quotient_linearHypersurface_of_quotient_algEquiv_polynomial`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_linearHypersurface_of_quotient_algEquiv_polynomial`.
- `prop:asf-ams-witnesses-and-sharpness` (`AffineSurfaceFibration.tex`):
  `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X_affine`,
  `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X_parabola`,
  `MvPolynomial.segreNagataEpimorphism_surjective`,
  `MvPolynomial.not_isCoordinate_segreNagataPoly`,
  `MvPolynomial.not_exists_algEquiv_comp_eq_aeval_zero_X_segreNagata`,
  `MvPolynomial.nonempty_quotient_segreNagataPoly_fin_three_algEquiv`,
  `MvPolynomial.not_isCoordinate_segreNagataPoly_fin_three`,
  `MvPolynomial.not_exists_algEquiv_comp_eq_aeval_zero_X_cuspidal`.
-/

@[expose] public section

universe u
namespace MvPolynomial

open PaperLib.MvPolynomial

/-! ### 1. Under standard Lean axioms, kernel-to-coordinate infrastructure -/

section KernelInfrastructure

private noncomputable def finOnePolynomialEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (aeval fun _ ↦ Polynomial.X) (Polynomial.aeval (X 0))
    (Polynomial.algHom_ext (by simp)) (algHom_ext fun i ↦ by fin_cases i; simp)

private lemma ker_aeval_zero_X (R : Type*) [CommRing R] :
    RingHom.ker
      (aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R).toRingHom =
        Ideal.span {X (0 : Fin 2)} := by
  have hcomp : (aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R) =
      (finOnePolynomialEquiv R).toAlgHom.comp (aeval (Fin.cases 0 X)) :=
    algHom_ext fun i ↦ by
      match i with
      | 0 => simp
      | 1 => simp [finOnePolynomialEquiv, show Fin.cases (0 : MvPolynomial (Fin 1) R) X 1 = X 0
          from rfl]
  rw [hcomp, span_X_zero_eq_ker_aeval R 1]; ext p
  change (finOnePolynomialEquiv R) (aeval (Fin.cases 0 X) p) = 0 ↔ aeval (Fin.cases 0 X) p = 0
  exact map_eq_zero_iff _ (finOnePolynomialEquiv R).injective

private lemma isCoordinate_of_algEquiv_comp_eq_aeval_zero_X {k : Type*} [Field k]
    {f : MvPolynomial (Fin 2) k} {φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k}
    (hker : RingHom.ker φ.toRingHom = Ideal.span {f})
    {σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k}
    (hσ : φ.comp σ.toAlgHom = aeval ![0, Polynomial.X]) : f.IsCoordinate := by
  have hmem_iff : ∀ p, p ∈ Ideal.span {X (0 : Fin 2)} ↔ σ p ∈ Ideal.span {f} := fun p ↦ by
    rw [← ker_aeval_zero_X k, ← hσ, ← hker]; rfl
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp ((hmem_iff (X 0)).mp (Ideal.subset_span rfl))
  obtain ⟨q₂', hq₂'⟩ := Ideal.mem_span_singleton.mp
    ((hmem_iff (σ.symm f)).mpr (by rw [σ.apply_symm_apply]; exact Ideal.subset_span rfl))
  have hq₂ : f = σ (X 0) * σ q₂' := by
    have h := congr_arg σ hq₂'; rwa [σ.apply_symm_apply, map_mul] at h
  have hne : σ (X (0 : Fin 2)) ≠ 0 := fun h0 ↦
    X_ne_zero (0 : Fin 2) (σ.injective (h0.trans (map_zero _).symm))
  have hunit : IsUnit (σ q₂') := IsUnit.of_mul_eq_one q₁ <|
    mul_left_cancel₀ hne (by rw [← mul_assoc, ← hq₂, ← hq₁, mul_one])
  obtain ⟨c, hc_unit, hc_eq⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
  have hf_eq : C c * σ (X 0) + C 0 = f := by rw [C_0, add_zero, mul_comm, ← hc_eq, ← hq₂]
  rw [← hf_eq]; exact isCoordinate_C_mul_add_C ((isCoordinate_X 0).algEquiv σ) hc_unit.ne_zero 0

end KernelInfrastructure

/-! ### 2. Base-case (under standard Lean axioms) rectification witnesses -/

section BaseCaseWitnesses

/-- Under standard Lean axioms, affine base case: over any field `k`, for any `a, c : k` and `b ≠
0`, the affine
epimorphism `(X_0, X_1) ↦ (a, b T + c)` is rectified by an explicit composition of two elementary
automorphisms of `k[X_0, X_1]`. -/
theorem exists_algEquiv_comp_eq_aeval_zero_X_affine {k : Type*} [Field k]
    (a c : k) {b : k} (hb : b ≠ 0) :
    ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      (aeval ![Polynomial.C a, Polynomial.C b * Polynomial.X + Polynomial.C c] :
          MvPolynomial (Fin 2) k →ₐ[k] Polynomial k).comp σ.toAlgHom =
        aeval ![0, Polynomial.X] := by
  let h₀ : (-C a : MvPolynomial (Fin 2) k) ∈
      Algebra.adjoin k ((X : Fin 2 → MvPolynomial (Fin 2) k) '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))) :=
    neg_mem (Subalgebra.algebraMap_mem _ a)
  let h₁ : (-C (b⁻¹ * c) : MvPolynomial (Fin 2) k) ∈
      Algebra.adjoin k ((X : Fin 2 → MvPolynomial (Fin 2) k) '' ({(1 : Fin 2)}ᶜ : Set (Fin 2))) :=
    neg_mem (Subalgebra.algebraMap_mem _ (b⁻¹ * c))
  let σ₀ := elementaryAut (0 : Fin 2) (1 : kˣ) (-C a) h₀
  let σ₁ := elementaryAut (1 : Fin 2) (Units.mk0 b hb)⁻¹ (-C (b⁻¹ * c)) h₁
  refine ⟨σ₀.trans σ₁, algHom_ext fun i ↦ ?_⟩
  match i with
  | 0 =>
    have hσ0 : σ₁ (σ₀ (X 0)) = X 0 - C a := by
      rw [show σ₀ (X 0) = X 0 - C a by simp [σ₀, sub_eq_add_neg], map_sub,
        show σ₁ (C a) = C a by rw [← algebraMap_eq, σ₁.commutes, algebraMap_eq]]
      dsimp only [σ₁]; rw [elementaryAut_apply_X_of_ne (hji := by decide)]
    simp [hσ0]
  | 1 =>
    have hσ1 : σ₁ (σ₀ (X 1)) = C b⁻¹ * X 1 - C (b⁻¹ * c) := by
      dsimp only [σ₀, σ₁]
      rw [elementaryAut_apply_X_of_ne (hji := by decide), elementaryAut_apply_X_self,
        sub_eq_add_neg]; simp
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
      hσ1, map_sub, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hb,
      Polynomial.C_1, one_mul, add_sub_cancel_right]

/-- Under standard Lean axioms, nonlinear parabolic base case: over any commutative ring `R`, the
parabolic evaluation
`(X_0, X_1) ↦ (T^2, T)` is surjective and rectified by a single elementary automorphism. -/
theorem exists_algEquiv_comp_eq_aeval_zero_X_parabola {R : Type*} [CommRing R] :
    Function.Surjective
        (aeval ![Polynomial.X ^ 2, Polynomial.X] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R) ∧
      ∃ σ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R,
        (aeval ![Polynomial.X ^ 2, Polynomial.X] :
            MvPolynomial (Fin 2) R →ₐ[R] Polynomial R).comp σ.toAlgHom =
          aeval ![0, Polynomial.X] := by
  refine ⟨fun P ↦ ⟨Polynomial.aeval (X 1) P, by rw [← Polynomial.aeval_algHom_apply]; simp⟩, ?_⟩
  have hmem : (-(X (1 : Fin 2) ^ 2) : MvPolynomial (Fin 2) R) ∈
      Algebra.adjoin R
        ((X : Fin 2 → MvPolynomial (Fin 2) R) '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))) :=
    neg_mem (pow_mem
      (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (1 : Fin 2) ≠ 0))) 2)
  refine ⟨elementaryAut (0 : Fin 2) (1 : Rˣ) (-(X 1 ^ 2)) hmem, algHom_ext fun i ↦ ?_⟩
  match i with
  | 0 => simp
  | 1 =>
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [elementaryAut_apply_X_of_ne (hji := by decide)]; simp

end BaseCaseWitnesses

/-! ### 3. Abhyankar–Moh–Suzuki Epimorphism Theorem and corollaries -/

section AbhyankarMohSuzuki

private lemma X_mem_adjoin_pair_of_surjective {k : Type*} [Field k]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) (hφ : Function.Surjective φ) :
    Polynomial.X ∈ Algebra.adjoin k ({φ (X 0), φ (X 1)} : Set (Polynomial k)) := by
  have hmem : ∀ P : MvPolynomial (Fin 2) k,
      φ P ∈ Algebra.adjoin k ({φ (X 0), φ (X 1)} : Set (Polynomial k)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (Algebra.subset_adjoin ?_)
      fin_cases i <;> simp
  obtain ⟨P, hP⟩ := hφ Polynomial.X
  exact hP ▸ hmem P

private lemma exists_comp_eq_of_mem_adjoin_singleton {k : Type*} [Field k]
    {q p : Polynomial k} (hp : p ∈ Algebra.adjoin k ({q} : Set (Polynomial k))) :
    ∃ Q : Polynomial k, Q.comp q = p := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨Polynomial.X, Polynomial.X_comp⟩
  · intro r
    exact ⟨Polynomial.C r, by rw [Polynomial.C_comp, Polynomial.algebraMap_eq]⟩
  · rintro x y _ _ ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩
    exact ⟨Q₁ + Q₂, by rw [Polynomial.add_comp, hQ₁, hQ₂]⟩
  · rintro x y _ _ ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩
    exact ⟨Q₁ * Q₂, by rw [Polynomial.mul_comp, hQ₁, hQ₂]⟩

private lemma natDegree_sub_C_mul_pow_lt {k : Type*} [Field k]
    {x y : Polynomial k} {q : ℕ} (hx : 0 < x.natDegree) (hy : 0 < y.natDegree)
    (hdeg : y.natDegree = x.natDegree * q) :
    (y - Polynomial.C (y.leadingCoeff / x.leadingCoeff ^ q) * x ^ q).natDegree < y.natDegree := by
  set c := y.leadingCoeff / x.leadingCoeff ^ q
  set g := Polynomial.C c * x ^ q
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hxc_ne : x.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hx_ne
  have hyc_ne : y.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hy_ne
  have hc_ne : c ≠ 0 := div_ne_zero hyc_ne (pow_ne_zero q hxc_ne)
  have hg_ne : g ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero q hx_ne)
  have hg_deg : g.natDegree = y.natDegree := by
    dsimp only [g]
    rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow, mul_comm, hdeg]
  have hg_lc : g.leadingCoeff = y.leadingCoeff := by
    dsimp only [g, c]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow,
      div_mul_cancel₀ _ (pow_ne_zero q hxc_ne)]
  by_cases h0 : y - g = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hy
  · have hlt := Polynomial.degree_sub_lt_left
      (by rw [Polynomial.degree_eq_natDegree hy_ne, Polynomial.degree_eq_natDegree hg_ne, hg_deg])
      hy_ne hg_lc.symm
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hy_ne] at hlt
    exact WithBot.coe_lt_coe.mp hlt

private lemma exists_algEquiv_of_natDegree_X_zero {k : Type*} [Field k]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) (hφ : Function.Surjective φ)
    (hx0 : (φ (X 0)).natDegree = 0) :
    ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      φ.comp σ.toAlgHom = MvPolynomial.aeval ![0, Polynomial.X] := by
  have ha : φ (X 0) = Polynomial.C ((φ (X 0)).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hx0
  have hX_pair := X_mem_adjoin_pair_of_surjective φ hφ
  have hsub : Algebra.adjoin k ({φ (X 0), φ (X 1)} : Set (Polynomial k)) ≤
      Algebra.adjoin k ({φ (X 1)} : Set (Polynomial k)) := by
    refine Algebra.adjoin_le fun p hp ↦ ?_
    rcases hp with rfl | hp
    · rw [ha, ← Polynomial.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin hp
  obtain ⟨Q, hQ⟩ := exists_comp_eq_of_mem_adjoin_singleton (hsub hX_pair)
  have hmul : Q.natDegree * (φ (X 1)).natDegree = 1 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hdeg
  have hx1_deg : (φ (X 1)).natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hmul
  have hb_ne : (φ (X 1)).coeff 1 ≠ 0 := by
    have hlc : (φ (X 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hx1_deg
    rwa [Polynomial.leadingCoeff, hx1_deg] at hlc
  have hx1_eq : φ (X 1) =
      Polynomial.C ((φ (X 1)).coeff 1) * Polynomial.X + Polynomial.C ((φ (X 1)).coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hx1_deg))
  have hφ_eq : φ = aeval ![Polynomial.C ((φ (X 0)).coeff 0),
      Polynomial.C ((φ (X 1)).coeff 1) * Polynomial.X + Polynomial.C ((φ (X 1)).coeff 0)] := by
    refine algHom_ext fun i ↦ ?_
    fin_cases i
    · simpa using ha
    · simpa using hx1_eq
  rw [hφ_eq]
  exact exists_algEquiv_comp_eq_aeval_zero_X_affine ((φ (X 0)).coeff 0) ((φ (X 1)).coeff 0) hb_ne

private lemma exists_reduction_of_dvd {k : Type*} [Field k]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k)
    (hx : 0 < (φ (X 0)).natDegree) (hy : 0 < (φ (X 1)).natDegree)
    (hdvd : (φ (X 0)).natDegree ∣ (φ (X 1)).natDegree) :
    ∃ τ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      ((φ.comp τ.toAlgHom) (X 0)).natDegree + ((φ.comp τ.toAlgHom) (X 1)).natDegree <
        (φ (X 0)).natDegree + (φ (X 1)).natDegree := by
  obtain ⟨q, hq⟩ := hdvd
  set c := (φ (X 1)).leadingCoeff / (φ (X 0)).leadingCoeff ^ q
  have hmem : (-C c * X (0 : Fin 2) ^ q : MvPolynomial (Fin 2) k) ∈
      Algebra.adjoin k
        ((X : Fin 2 → MvPolynomial (Fin 2) k) '' ({(1 : Fin 2)}ᶜ : Set (Fin 2))) := by
    refine mul_mem (neg_mem (Subalgebra.algebraMap_mem _ c))
      (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (0 : Fin 2) ≠ 1))) q)
  let τ := elementaryAut (1 : Fin 2) (1 : kˣ) (-C c * X 0 ^ q) hmem
  refine ⟨τ, ?_⟩
  have h0 : (φ.comp τ.toAlgHom) (X 0) = φ (X 0) := by
    change φ (τ (X 0)) = φ (X 0)
    dsimp only [τ]
    rw [elementaryAut_apply_X_of_ne (hji := by decide)]
  have h1 : (φ.comp τ.toAlgHom) (X 1) = φ (X 1) - Polynomial.C c * φ (X 0) ^ q := by
    change φ (τ (X 1)) = _
    dsimp only [τ]
    rw [elementaryAut_apply_X_self, Units.val_one, C_1, one_mul, map_add, map_mul, map_neg,
      ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq, map_pow, neg_mul,
      ← sub_eq_add_neg]
  rw [h0, h1]
  exact Nat.add_lt_add_left (natDegree_sub_C_mul_pow_lt hx hy hq) _

/-- **Abhyankar–Moh–Suzuki Epimorphism Theorem**: over any characteristic-zero field `k`,
every surjective `k`-algebra homomorphism `φ : k[X_0, X_1] →ₐ[k] k[T]` can be rectified by a
`k`-algebra automorphism `σ` of `k[X_0, X_1]` so that `φ ∘ σ` sends `X_0 ↦ 0` and `X_1 ↦ T`. -/
theorem exists_algEquiv_comp_eq_aeval_zero_X
    {k : Type u} [Field k] [CharZero k]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) (hφ : Function.Surjective φ) :
    ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      φ.comp σ.toAlgHom = MvPolynomial.aeval ![0, Polynomial.X] := by
  suffices h : ∀ d : ℕ, ∀ (ψ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k),
      Function.Surjective ψ →
      (ψ (X 0)).natDegree + (ψ (X 1)).natDegree = d →
      ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
        ψ.comp σ.toAlgHom = MvPolynomial.aeval ![0, Polynomial.X] from
    h _ φ hφ rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ψ hψ hd
    by_cases hx0 : (ψ (X 0)).natDegree = 0
    · exact exists_algEquiv_of_natDegree_X_zero ψ hψ hx0
    · by_cases hy0 : (ψ (X 1)).natDegree = 0
      · let sw : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k := swapAut 0 1
        have hsw0 : ((ψ.comp sw.toAlgHom) (X 0)).natDegree = 0 := by
          change (ψ (sw (X 0))).natDegree = 0
          simpa [sw] using hy0
        obtain ⟨σ, hσ⟩ := exists_algEquiv_of_natDegree_X_zero (ψ.comp sw.toAlgHom)
          (hψ.comp sw.surjective) hsw0
        refine ⟨σ.trans sw, ?_⟩
        exact (AlgHom.ext fun p ↦ rfl).trans hσ
      · have hx : 0 < (ψ (X 0)).natDegree := Nat.pos_of_ne_zero hx0
        have hy : 0 < (ψ (X 1)).natDegree := Nat.pos_of_ne_zero hy0
        have hdiv := Polynomial.natDegree_dvd_or_dvd_of_X_mem_adjoin hx hy
          (X_mem_adjoin_pair_of_surjective ψ hψ)
        rcases hdiv with hdvd | hdvd
        · obtain ⟨τ, hlt⟩ := exists_reduction_of_dvd ψ hx hy hdvd
          obtain ⟨σ, hσ⟩ := ih _ (hd ▸ hlt) (ψ.comp τ.toAlgHom) (hψ.comp τ.surjective) rfl
          refine ⟨σ.trans τ, ?_⟩
          exact (AlgHom.ext fun p ↦ rfl).trans hσ
        · let sw : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k := swapAut 0 1
          let ψ' := ψ.comp sw.toAlgHom
          have hψ'0 : ψ' (X 0) = ψ (X 1) := by change ψ (sw (X 0)) = _; simp [sw]
          have hψ'1 : ψ' (X 1) = ψ (X 0) := by change ψ (sw (X 1)) = _; simp [sw]
          obtain ⟨τ, hlt⟩ := exists_reduction_of_dvd ψ' (by rwa [hψ'0]) (by rwa [hψ'1])
            (by rwa [hψ'0, hψ'1])
          have hsum_eq : (ψ' (X 0)).natDegree + (ψ' (X 1)).natDegree = d := by
            rw [hψ'0, hψ'1, add_comm, hd]
          obtain ⟨σ, hσ⟩ := ih _ (hsum_eq ▸ hlt) (ψ'.comp τ.toAlgHom)
            ((hψ.comp sw.surjective).comp τ.surjective) rfl
          refine ⟨(σ.trans τ).trans sw, ?_⟩
          exact (AlgHom.ext fun p ↦ rfl).trans hσ

/-- Over a characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then `f` is a
coordinate of `k[X_0, X_1]`. -/
theorem isCoordinate_of_nonempty_quotient_algEquiv_polynomial
    {k : Type u} [Field k] [CharZero k] {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    f.IsCoordinate := by
  rcases hQ with ⟨e⟩
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {f}))
  have hker : RingHom.ker φ.toRingHom = Ideal.span {f} := by
    ext p; change e (Ideal.Quotient.mk (Ideal.span {f}) p) = 0 ↔ p ∈ Ideal.span {f}
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨σ, hσ⟩ :=
    exists_algEquiv_comp_eq_aeval_zero_X φ (e.surjective.comp Ideal.Quotient.mk_surjective)
  exact isCoordinate_of_algEquiv_comp_eq_aeval_zero_X hker hσ

/-- Over a characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[X_0]`, then `f` is a
coordinate of `k[X_0, X_1]`. -/
theorem isCoordinate_of_nonempty_quotient_algEquiv_fin_one
    {k : Type u} [Field k] [CharZero k] {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 1) k)) :
    f.IsCoordinate :=
  isCoordinate_of_nonempty_quotient_algEquiv_polynomial
    (hQ.map fun e ↦ e.trans (finOnePolynomialEquiv k))

/-- Over a characteristic-zero field `k`, a bivariate polynomial `f ∈ k[X_0, X_1]` is a coordinate
if and only if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`. -/
theorem isCoordinate_iff_nonempty_quotient_algEquiv_polynomial
    {k : Type u} [Field k] [CharZero k] (f : MvPolynomial (Fin 2) k) :
    f.IsCoordinate ↔
      Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k) :=
  ⟨fun hf ↦ hf.nonempty_quotient_algEquiv.map fun e ↦ e.trans (finOnePolynomialEquiv k),
    isCoordinate_of_nonempty_quotient_algEquiv_polynomial⟩

/-- Over a characteristic-zero field `k`, a bivariate polynomial `f ∈ k[X_0, X_1]` is a coordinate
if and only if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[X_0]`. -/
theorem isCoordinate_iff_nonempty_quotient_algEquiv_fin_one
    {k : Type u} [Field k] [CharZero k] (f : MvPolynomial (Fin 2) k) :
    f.IsCoordinate ↔
      Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 1) k) :=
  ⟨IsCoordinate.nonempty_quotient_algEquiv, isCoordinate_of_nonempty_quotient_algEquiv_fin_one⟩

/-- Over a characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then `k[X_0, X_1]` is
a univariate polynomial algebra over `k[f]`. -/
theorem isPolynomialAlgebra_adjoin_of_nonempty_quotient_algEquiv_polynomial
    {k : Type u} [Field k] [CharZero k] {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin k ({f} : Set (MvPolynomial (Fin 2) k))) 1 (MvPolynomial (Fin 2) k) := by
  have hf := isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ
  have hQ' : Algebra.IsPolynomialAlgebra k 1
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {MvPolynomial.map (algebraMap k k) f}) := by
    rw [Algebra.algebraMap_self, map_id]; exact hf.nonempty_quotient_algEquiv
  exact IsCoprimeLinearizable.isPolynomialAlgebra_adjoin_of_quotient_baseChange
    (IsCoordinate.isCoprimeLinearizable hf) hQ'

/-- Over a characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then `f` is coprime
linearizable over `k`. -/
theorem isCoprimeLinearizable_of_nonempty_quotient_algEquiv_polynomial
    {k : Type u} [Field k] [CharZero k] {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    IsCoprimeLinearizable f :=
  IsCoordinate.isCoprimeLinearizable (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ)

/-- Over a characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then `f` is
linearizable over `k`. -/
theorem isLinearizable_of_nonempty_quotient_algEquiv_polynomial
    {k : Type u} [Field k] [CharZero k] {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    IsLinearizable f :=
  IsCoordinate.isLinearizable (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ)

/-- Over a characteristic-zero field `k` and finite `σ`, for any `α, h ∈ k[X_σ]` and `f ∈ k[Z_0,
Z_1]` with `k[Z_0, Z_1] ⧸ (f) ≃ₐ[k] k[T]`, the linear-hypersurface quotient
`k[X_σ, Y, Z_0, Z_1] ⧸ (linearHypersurface α f h)` is isomorphic to `k^{[|σ| + 2]}`. -/
theorem isPolynomialAlgebra_quotient_linearHypersurface_of_quotient_algEquiv_polynomial
    {k : Type u} {σ : Type*} [Field k] [CharZero k] [Fintype σ]
    (α : MvPolynomial σ k) {f : MvPolynomial (Fin 2) k} (h : MvPolynomial σ k)
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    Algebra.IsPolynomialAlgebra k (Fintype.card σ + 2)
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) k ⧸ Ideal.span {linearHypersurface α f h}) :=
  isPolynomialAlgebra_quotient_linearHypersurface α
    (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ) h

/-- Over a characteristic-zero field `k` and finite `σ`, for any `α, h ∈ k[X_σ]` and `f ∈ k[Z_0,
Z_1]` with `k[Z_0, Z_1] ⧸ (f) ≃ₐ[k] k[T]`, the linear-hypersurface quotient
`k[X_σ, Y, Z_0, Z_1] ⧸ (linearHypersurface α f h)` is Makar–Limanov trivial over `k`. -/
theorem isMakarLimanovTrivial_quotient_linearHypersurface_of_quotient_algEquiv_polynomial
    {k : Type u} {σ : Type*} [Field k] [CharZero k] [Finite σ]
    (α : MvPolynomial σ k) {f : MvPolynomial (Fin 2) k} (h : MvPolynomial σ k)
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    Algebra.IsMakarLimanovTrivial k
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) k ⧸ Ideal.span {linearHypersurface α f h}) :=
  isMakarLimanovTrivial_quotient_linearHypersurface α
    (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ) h

end AbhyankarMohSuzuki

/-! ### 4. Characteristic-2 Segre–Nagata Frobenius sharpness counterexamples (2D and 3D) -/

section SegreNagataDefinitions
variable (R : Type*) [CommSemiring R]
/-- The **Segre–Nagata polynomial** `X_1^4 + X_0^6 + X_0 ∈ R[X_0, X_1]`, whose zero locus in
characteristic `2` is isomorphic to `𝔸^1` yet fails to be a polynomial coordinate. -/
noncomputable def segreNagataPoly : MvPolynomial (Fin 2) R := X 1 ^ 4 + X 0 ^ 6 + X 0

/-- Definitional unfolding of `MvPolynomial.segreNagataPoly`. -/
theorem segreNagataPoly_def : segreNagataPoly R = X 1 ^ 4 + X 0 ^ 6 + X 0 := rfl

@[simp, grind =]
theorem aeval_segreNagataPoly {S : Type*} [CommSemiring S] [Algebra R S] (v : Fin 2 → S) :
    aeval v (segreNagataPoly R) = v 1 ^ 4 + v 0 ^ 6 + v 0 := by simp [segreNagataPoly_def]

@[simp, grind =]
theorem map_segreNagataPoly {S : Type*} [CommSemiring S] (ψ : R →+* S) :
    map ψ (segreNagataPoly R) = segreNagataPoly S := by simp [segreNagataPoly_def]

/-- The **Segre–Nagata epimorphism** `R[X_0, X_1] →ₐ[R] R[T]` sending `X_0 ↦ T^4` and
`X_1 ↦ T^6 + T`. Over any characteristic-2 ring, this is surjective with kernel
`(segreNagataPoly R)`. -/
noncomputable def segreNagataEpimorphism : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X ^ 4, Polynomial.X ^ 6 + Polynomial.X]

/-- Definitional unfolding of `MvPolynomial.segreNagataEpimorphism`. -/
theorem segreNagataEpimorphism_def :
    segreNagataEpimorphism R = aeval ![Polynomial.X ^ 4, Polynomial.X ^ 6 + Polynomial.X] := rfl

@[simp, grind =]
theorem segreNagataEpimorphism_X_zero :
    segreNagataEpimorphism R (X 0) = Polynomial.X ^ 4 := by simp [segreNagataEpimorphism_def]

@[simp, grind =]
theorem segreNagataEpimorphism_X_one :
    segreNagataEpimorphism R (X 1) = Polynomial.X ^ 6 + Polynomial.X := by
  simp [segreNagataEpimorphism_def]
end SegreNagataDefinitions

section SegreNagataCharTwo

private lemma charTwo_two_eq_zero (A : Type*) [CommSemiring A] [CharP A 2] : (2 : A) = 0 := by
  have h := CharP.cast_eq_zero A 2; simpa only [Nat.cast_ofNat] using h

private lemma charTwo_add_self {A : Type*} [CommSemiring A] [CharP A 2] (x : A) : x + x = 0 := by
  calc x + x = (2 : A) * x := by ring
    _ = 0 := by rw [charTwo_two_eq_zero A, zero_mul]

private lemma charTwo_add_sq {A : Type*} [CommSemiring A] [CharP A 2] (x y : A) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + (2 : A) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [charTwo_two_eq_zero A, zero_mul, add_zero]

private lemma charTwo_add_pow_four {A : Type*} [CommSemiring A] [CharP A 2] (x y : A) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := by rw [charTwo_add_sq, charTwo_add_sq]
    _ = x ^ 4 + y ^ 4 := by ring

private lemma charTwo_eq_of_add_eq_zero {A : Type*} [CommSemiring A] [CharP A 2] {a b : A}
    (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [charTwo_add_self, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

private lemma charP_quotient_of_lift {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [CharP A 2] [CharP B 2] (I : Ideal A) (fwd : (A ⧸ I) →ₐ[R] B) :
    CharP (A ⧸ I) 2 := ⟨fun n ↦ by
  rw [← map_natCast (Ideal.Quotient.mk I)]
  refine ⟨fun h0 ↦ ?_, fun hdvd ↦ by rw [(CharP.cast_eq_zero_iff A 2 n).mpr hdvd, map_zero]⟩
  exact (CharP.cast_eq_zero_iff B 2 n).mp
    (by simpa only [map_natCast, map_zero] using congr_arg fwd h0)⟩

private lemma segreNagata_charTwo_mod_relations {A : Type*} [CommSemiring A] [CharP A 2]
    {x y : A} (hf : y ^ 4 + x ^ 6 + x = 0) :
    let s := y + (y ^ 2 + x ^ 3) ^ 3; s ^ 4 = x ∧ s ^ 6 + s = y := by
  intro s; set u : A := y ^ 2 + x ^ 3
  have hu2 : u ^ 2 = x := charTwo_eq_of_add_eq_zero <| by
    calc u ^ 2 + x = (y ^ 2) ^ 2 + (x ^ 3) ^ 2 + x := by rw [charTwo_add_sq]
      _ = y ^ 4 + x ^ 6 + x := by ring
      _ = 0 := hf
  have hs2 : s ^ 2 = u := by
    calc s ^ 2 = y ^ 2 + (u ^ 3) ^ 2 := charTwo_add_sq y (u ^ 3)
      _ = y ^ 2 + (u ^ 2) ^ 3 := by ring
      _ = u := by rw [hu2]
  exact ⟨by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = x := by rw [hs2, hu2],
    by calc s ^ 6 + s = (s ^ 2) ^ 3 + (y + u ^ 3) := by ring
        _ = (u ^ 3 + u ^ 3) + y := by rw [hs2]; ring
        _ = y := by rw [charTwo_add_self, zero_add]⟩

private lemma segreNagata_charTwo_section_eval {A : Type*} [CommSemiring A] [CharP A 2] (t : A) :
    (t ^ 6 + t) + ((t ^ 6 + t) ^ 2 + (t ^ 4) ^ 3) ^ 3 = t ∧
      (t ^ 6 + t) ^ 4 + (t ^ 4) ^ 6 + t ^ 4 = 0 := by
  have hu : (t ^ 6 + t) ^ 2 + (t ^ 4) ^ 3 = t ^ 2 := by
    rw [charTwo_add_sq]
    calc (t ^ 6) ^ 2 + t ^ 2 + (t ^ 4) ^ 3 = (t ^ 12 + t ^ 12) + t ^ 2 := by ring
      _ = t ^ 2 := by rw [charTwo_add_self, zero_add]
  refine ⟨by rw [hu]; calc t ^ 6 + t + (t ^ 2) ^ 3 = (t ^ 6 + t ^ 6) + t := by ring
      _ = t := by rw [charTwo_add_self, zero_add], ?_⟩
  rw [charTwo_add_pow_four]
  calc (t ^ 6) ^ 4 + t ^ 4 + (t ^ 4) ^ 6 + t ^ 4 = (t ^ 24 + t ^ 24) + (t ^ 4 + t ^ 4) := by ring
    _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]

private lemma segreNagataEpimorphism_apply_section {R : Type*} [CommSemiring R] [CharP R 2] :
    segreNagataEpimorphism R (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) = Polynomial.X := by
  simp only [map_add, map_pow, segreNagataEpimorphism_X_one, segreNagataEpimorphism_X_zero]
  exact (segreNagata_charTwo_section_eval (Polynomial.X : Polynomial R)).1

private lemma segreNagataEpimorphism_apply_segreNagataPoly {R : Type*} [CommSemiring R]
    [CharP R 2] : segreNagataEpimorphism R (segreNagataPoly R) = 0 := by
  rw [segreNagataEpimorphism_def, aeval_segreNagataPoly]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact (segreNagata_charTwo_section_eval (Polynomial.X : Polynomial R)).2

/-- Over any commutative semiring `R` of characteristic `2`, the Segre–Nagata homomorphism
`segreNagataEpimorphism R : R[X_0, X_1] →ₐ[R] R[T]` is surjective. -/
theorem segreNagataEpimorphism_surjective {R : Type*} [CommSemiring R] [CharP R 2] :
    Function.Surjective (segreNagataEpimorphism R) := fun P ↦
  ⟨Polynomial.aeval (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) P, by
    rw [← Polynomial.aeval_algHom_apply, segreNagataEpimorphism_apply_section,
      Polynomial.aeval_X_left, AlgHom.id_apply]⟩

/-- Explicit `R`-algebra isomorphism `R[X_0, X_1] ⧸ (X_1^4 + X_0^6 + X_0) ≃ₐ[R] R[T]` over any
commutative ring `R` of characteristic `2`, induced by `segreNagataEpimorphism R` with explicit
inverse sending `T ↦ X_1 + (X_1^2 + X_0^3)^3`. -/
noncomputable def quotientSegreNagataAlgEquiv (R : Type*) [CommRing R] [CharP R 2] :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {segreNagataPoly R}) ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {segreNagataPoly R}) (segreNagataEpimorphism R) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, segreNagataEpimorphism_apply_segreNagataPoly, zero_mul])
    (Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span {segreNagataPoly R}) (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3)))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X,
        Ideal.Quotient.liftₐ_apply, AlgHom.coe_id, id_eq]
      exact segreNagataEpimorphism_apply_section)
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
      let I := Ideal.span {segreNagataPoly R}
      let fwd : (MvPolynomial (Fin 2) R ⧸ I) →ₐ[R] Polynomial R :=
        Ideal.Quotient.liftₐ I (segreNagataEpimorphism R) fun p hp ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
          rw [map_mul, segreNagataEpimorphism_apply_segreNagataPoly, zero_mul]
      have : CharP (MvPolynomial (Fin 2) R ⧸ I) 2 := charP_quotient_of_lift I fwd
      have hfQ : (Ideal.Quotient.mk I (X 1)) ^ 4 + (Ideal.Quotient.mk I (X 0)) ^ 6 +
          Ideal.Quotient.mk I (X 0) = 0 := by
        simpa only [segreNagataPoly_def, map_add, map_pow] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl) :
            Ideal.Quotient.mk I (segreNagataPoly R) = 0)
      have ⟨hs4, hs6⟩ := segreNagata_charTwo_mod_relations hfQ
      have hms : Ideal.Quotient.mk I (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) = Ideal.Quotient.mk I (X 1) +
          (Ideal.Quotient.mk I (X 1) ^ 2 + Ideal.Quotient.mk I (X 0) ^ 3) ^ 3 := by simp
      match i with
      | 0 =>
        change Polynomial.aeval _ (segreNagataEpimorphism R (X 0)) = _
        rw [segreNagataEpimorphism_X_zero, map_pow, Polynomial.aeval_X, hms]; exact hs4
      | 1 =>
        change Polynomial.aeval _ (segreNagataEpimorphism R (X 1)) = _
        rw [segreNagataEpimorphism_X_one, map_add, map_pow, Polynomial.aeval_X, hms]; exact hs6)

@[simp]
theorem quotientSegreNagataAlgEquiv_mk {R : Type*} [CommRing R] [CharP R 2]
    (p : MvPolynomial (Fin 2) R) :
    quotientSegreNagataAlgEquiv R (Ideal.Quotient.mk (Ideal.span {segreNagataPoly R}) p) =
      segreNagataEpimorphism R p := rfl

@[simp]
theorem quotientSegreNagataAlgEquiv_symm_X {R : Type*} [CommRing R] [CharP R 2] :
    (quotientSegreNagataAlgEquiv R).symm Polynomial.X =
      Ideal.Quotient.mk (Ideal.span {segreNagataPoly R}) (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) := by
  change Polynomial.aeval _ Polynomial.X = _; rw [Polynomial.aeval_X]

/-- Explicit formula for the inverse of `MvPolynomial.quotientSegreNagataAlgEquiv`. -/
theorem quotientSegreNagataAlgEquiv_symm_apply {R : Type*} [CommRing R] [CharP R 2]
    (P : Polynomial R) :
    (quotientSegreNagataAlgEquiv R).symm P =
      Ideal.Quotient.mk (Ideal.span {segreNagataPoly R})
        (Polynomial.aeval (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) P) := by
  let mkA := Ideal.Quotient.mkₐ R (Ideal.span {segreNagataPoly R})
  change Polynomial.aeval (mkA (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3)) P =
    mkA (Polynomial.aeval (X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3) P)
  rw [← Polynomial.aeval_algHom_apply]

private lemma ker_segreNagataEpimorphism {R : Type*} [CommRing R] [CharP R 2] :
    RingHom.ker (segreNagataEpimorphism R).toRingHom = Ideal.span {segreNagataPoly R} := by
  ext p; change segreNagataEpimorphism R p = 0 ↔ p ∈ Ideal.span {segreNagataPoly R}
  rw [← quotientSegreNagataAlgEquiv_mk p,
    map_eq_zero_iff _ (quotientSegreNagataAlgEquiv R).injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma segreNagata_frobenius_identity {A : Type*} [CommRing A] [CharP A 2]
    {P Q tA : A} (hrel : Q ^ 4 + P ^ 6 + P = tA) :
    let U := Q ^ 2 + P ^ 3; let W := Q + U ^ 3 + tA * U
    W ^ 2 + tA * U ^ 4 = U + tA ^ 3 ∧ P = U ^ 2 + tA := by
  intro U W
  have hU2 : U ^ 2 = Q ^ 4 + P ^ 6 := by dsimp only [U]; rw [charTwo_add_sq]; ring
  have hP : P = U ^ 2 + tA := by
    calc P = (Q ^ 4 + P ^ 6) + (Q ^ 4 + P ^ 6 + P) := by
          rw [← add_assoc, charTwo_add_self, zero_add]
      _ = U ^ 2 + tA := by rw [hU2, hrel]
  have h3 : (3 : A) = 1 := by
    calc (3 : A) = 2 + 1 := by norm_num
      _ = 1 := by rw [charTwo_two_eq_zero A, zero_add]
  have hP3 : P ^ 3 = U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3 := by
    rw [hP]
    calc (U ^ 2 + tA) ^ 3 = U ^ 6 + 3 * (tA * U ^ 4) + 3 * (tA ^ 2 * U ^ 2) + tA ^ 3 := by ring
      _ = U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3 := by rw [h3, one_mul, one_mul]
  have hQ2 : Q ^ 2 = U + U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3 := by
    calc Q ^ 2 = Q ^ 2 + (P ^ 3 + P ^ 3) := by rw [charTwo_add_self, add_zero]
      _ = (Q ^ 2 + P ^ 3) + P ^ 3 := by rw [add_assoc]
      _ = U + P ^ 3 := rfl
      _ = U + (U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3) := by rw [hP3]
      _ = U + U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3 := by ring
  have hW2 : W ^ 2 = Q ^ 2 + U ^ 6 + tA ^ 2 * U ^ 2 := by
    dsimp only [W]; rw [charTwo_add_sq, charTwo_add_sq]; ring
  refine ⟨?_, hP⟩
  calc W ^ 2 + tA * U ^ 4
      = (U + U ^ 6 + tA * U ^ 4 + tA ^ 2 * U ^ 2 + tA ^ 3) + U ^ 6 + tA ^ 2 * U ^ 2 +
          tA * U ^ 4 := by rw [hW2, hQ2]
    _ = U + tA ^ 3 + (U ^ 6 + U ^ 6) + (tA * U ^ 4 + tA * U ^ 4) +
          (tA ^ 2 * U ^ 2 + tA ^ 2 * U ^ 2) := by ring
    _ = U + tA ^ 3 := by
        rw [charTwo_add_self, charTwo_add_self, charTwo_add_self, add_zero, add_zero, add_zero]

private lemma fractionRing_X_not_sq {k : Type*} [Field k] (z : FractionRing (Polynomial k)) :
    z ^ 2 ≠ algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X := by
  intro hz; obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap (Polynomial k) (FractionRing (Polynomial k)) b ≠ 0 := fun h0 ↦
    hb0 (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
      (h0.trans (map_zero _).symm))
  have heq : a ^ 2 = Polynomial.X * b ^ 2 :=
    IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) <| by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hbL)] at hz; simpa only [map_mul, map_pow] using hz
  have hdeg := congr_arg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hb0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg; omega

private lemma eq_C_of_segreNagata_eq_C {L : Type*} [Field L] [CharP L 2] {m : ℕ}
    {t : L} (ht : ∀ z : L, z ^ 2 ≠ t) {P Q : MvPolynomial (Fin m) L}
    (hrel : Q ^ 4 + P ^ 6 + P = C t) : (∃ p₀ : L, P = C p₀) ∧ (∃ q₀ : L, Q = C q₀) := by
  classical
  set U : MvPolynomial (Fin m) L := Q ^ 2 + P ^ 3
  set W : MvPolynomial (Fin m) L := Q + U ^ 3 + C t * U
  obtain ⟨hFrob, hP⟩ := segreNagata_frobenius_identity hrel
  change W ^ 2 + C t * U ^ 4 = U + C t ^ 3 at hFrob; change P = U ^ 2 + C t at hP
  have hU_deg : U.totalDegree = 0 := by
    by_contra hdeg_ne
    have hsupp : U.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hdeg_ne (by rw [support_eq_empty.mp h, totalDegree_zero])
    obtain ⟨μ, hμ_mem, hμ_deg⟩ :=
      Finset.exists_mem_eq_sup U.support hsupp (fun s ↦ s.sum fun _ e ↦ e)
    have hμ_sum : μ.sum (fun _ e ↦ e) = U.totalDegree := hμ_deg.symm
    have h4μ_sum : (4 • μ).sum (fun _ e ↦ e) = 4 * U.totalDegree := by
      rw [← hμ_sum, Finsupp.sum_of_support_subset _ (Finsupp.support_smul (b := 4) (g := μ)) _
        (fun _ _ ↦ rfl), Finsupp.sum]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h4μ_ne0 : (4 • μ : Fin m →₀ ℕ) ≠ 0 := fun h0 ↦ by
      rw [h0, Finsupp.sum_zero_index] at h4μ_sum; omega
    have hU_4μ : U.coeff (4 • μ) = 0 := by
      by_contra hne
      have hle : (4 • μ).sum (fun _ e ↦ e) ≤ U.totalDegree :=
        Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
      omega
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin m) L ↦ p.coeff (4 • μ)) hFrob
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul, hU_4μ, ← map_pow, coeff_C, ite_eq_right h4μ_ne0.symm,
      add_zero, show (4 • μ : Fin m →₀ ℕ) = 2 • (2 • μ) by rw [smul_smul]; rfl,
      coeff_sq_two_smul, show U ^ 4 = (U ^ 2) ^ 2 by ring, coeff_sq_two_smul,
      coeff_sq_two_smul] at hcoeff
    have hEq : (W.coeff (2 • μ)) ^ 2 = t * ((U.coeff μ) ^ 2) ^ 2 :=
      charTwo_eq_of_add_eq_zero hcoeff
    refine ht (W.coeff (2 • μ) / (U.coeff μ) ^ 2) ?_
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 (mem_support_iff.mp hμ_mem))), hEq,
      mul_comm]
  set u₀ : L := U.coeff 0
  have hU_C : U = C u₀ := totalDegree_eq_zero_iff_eq_C.mp hU_deg
  have hP_C : P = C (u₀ ^ 2 + t) := by rw [hP, hU_C, ← map_pow, ← map_add]
  have hQ2_C : Q ^ 2 = C (u₀ + (u₀ ^ 2 + t) ^ 3) := by
    calc Q ^ 2 = Q ^ 2 + (P ^ 3 + P ^ 3) := by rw [charTwo_add_self, add_zero]
      _ = (Q ^ 2 + P ^ 3) + P ^ 3 := by rw [add_assoc]
      _ = U + P ^ 3 := rfl
      _ = C (u₀ + (u₀ ^ 2 + t) ^ 3) := by rw [hU_C, hP_C, ← map_pow, ← map_add]
  have hQ_deg : Q.totalDegree = 0 := Finset.sup_eq_zero.mpr fun ν hν ↦ by
    have hν0 : ν = 0 := by
      by_contra hne
      have h2ne : (2 • ν : Fin m →₀ ℕ) ≠ 0 := fun h0 ↦ hne <| by
        ext i; have hi := DFunLike.congr_fun h0 i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
          Pi.zero_apply] at hi; change ν i = 0; omega
      have hc := congr_arg (fun p : MvPolynomial (Fin m) L ↦ p.coeff (2 • ν)) hQ2_C
      rw [coeff_sq_two_smul, coeff_C, ite_eq_right h2ne.symm] at hc
      exact (mem_support_iff.mp hν) (eq_zero_of_pow_eq_zero hc)
    rw [hν0, Finsupp.sum_zero_index]
  exact ⟨⟨u₀ ^ 2 + t, hP_C⟩, ⟨Q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp hQ_deg⟩⟩

private lemma exists_surjective_segreNagata_C {k : Type*} [Field k] [CharP k 2] {n : ℕ}
    (hn : 2 ≤ n + 1)
    (hf : (rename (Fin.castLE hn) (segreNagataPoly k) :
      MvPolynomial (Fin (n + 1)) k).IsCoordinate) :
    let L := FractionRing (Polynomial k)
    ∃ (π : MvPolynomial (Fin (n + 1)) L →ₐ[L] MvPolynomial (Fin n) L) (p₀ q₀ : L),
      Function.Surjective π ∧ π (X ⟨0, by omega⟩) = C p₀ ∧ π (X ⟨1, by omega⟩) = C q₀ := by
  let L := FractionRing (Polynomial k)
  have : CharP L 2 := ⟨fun m ↦ by
    rw [← map_natCast (algebraMap (Polynomial k) L),
      map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) L),
      CharP.cast_eq_zero_iff (Polynomial k) 2]⟩
  let t : L := algebraMap (Polynomial k) L Polynomial.X
  let FL : MvPolynomial (Fin (n + 1)) L := rename (Fin.castLE hn) (segreNagataPoly L)
  have hFL_eq : FL = X ⟨1, by omega⟩ ^ 4 + X ⟨0, by omega⟩ ^ 6 + X ⟨0, by omega⟩ := by
    simp [FL, segreNagataPoly_def, Fin.castLE]
  have hFL : FL.IsCoordinate := by
    simpa only [FL, map_rename, map_segreNagataPoly] using IsCoordinate.map (algebraMap k L) hf
  obtain ⟨e⟩ := (hFL.add_C t).nonempty_quotient_algEquiv
  let π : MvPolynomial (Fin (n + 1)) L →ₐ[L] MvPolynomial (Fin n) L :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ L (Ideal.span {FL + C t}))
  have hπ_rel : π (X ⟨1, by omega⟩) ^ 4 + π (X ⟨0, by omega⟩) ^ 6 + π (X ⟨0, by omega⟩) = C t :=
    charTwo_eq_of_add_eq_zero <| by
      have h0 : π (FL + C t) = 0 := by
        change e (Ideal.Quotient.mk _ (FL + C t)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      simpa only [hFL_eq, map_add, map_pow, ← algebraMap_eq, π.commutes] using h0
  obtain ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩ := eq_C_of_segreNagata_eq_C fractionRing_X_not_sq hπ_rel
  exact ⟨π, p₀, q₀, e.surjective.comp Ideal.Quotient.mk_surjective, hp₀, hq₀⟩

/-- **Segre–Nagata 2D characteristic-2 sharpness**: over EVERY field `k` of characteristic `2`,
`segreNagataPoly k = X_1^4 + X_0^6 + X_0` is NOT a coordinate of `k[X_0, X_1]`, even though
`k[X_0, X_1] ⧸ (segreNagataPoly k) ≃ₐ[k] k[T]`. -/
theorem not_isCoordinate_segreNagataPoly {k : Type*} [Field k] [CharP k 2] :
    ¬ (segreNagataPoly k).IsCoordinate := by
  intro hf
  have hf' : (rename (Fin.castLE (le_refl 2)) (segreNagataPoly k) :
      MvPolynomial (Fin 2) k).IsCoordinate := by
    simpa only [show Fin.castLE (le_refl 2) = id from rfl, rename_id, AlgHom.id_apply] using hf
  obtain ⟨π, p₀, q₀, hπ_surj, hp₀, hq₀⟩ := exists_surjective_segreNagata_C (le_refl 2) hf'
  let L := FractionRing (Polynomial k)
  have hπ_eq : π = (IsScalarTower.toAlgHom L L (MvPolynomial (Fin 1) L)).comp (aeval ![p₀, q₀]) :=
    algHom_ext fun i ↦ by
      match i with
      | 0 => simpa [L, algebraMap_eq] using hp₀
      | 1 => simpa [L, algebraMap_eq] using hq₀
  obtain ⟨g, hg⟩ := hπ_surj (X 0)
  rw [hπ_eq] at hg; have hdeg := congr_arg totalDegree hg
  simp only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    totalDegree_C, totalDegree_X] at hdeg
  exact zero_ne_one hdeg

/-- **Abhyankar–Moh–Suzuki characteristic-zero sharpness**: over EVERY field `k` of characteristic
`2`, the surjective epimorphism `segreNagataEpimorphism k : k[X_0, X_1] →ₐ[k] k[T]` CANNOT be
rectified to `aeval ![0, Polynomial.X]` by any `k`-algebra automorphism of `k[X_0, X_1]`. -/
theorem not_exists_algEquiv_comp_eq_aeval_zero_X_segreNagata {k : Type*} [Field k] [CharP k 2] :
    ¬ ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      (segreNagataEpimorphism k).comp σ.toAlgHom = aeval ![0, Polynomial.X] := by
  rintro ⟨σ, hσ⟩
  exact not_isCoordinate_segreNagataPoly
    (isCoordinate_of_algEquiv_comp_eq_aeval_zero_X ker_segreNagataEpimorphism hσ)

/-- **3D Segre–Nagata quotient isomorphism**: over any commutative ring `R` of characteristic `2`,
embedding `segreNagataPoly R` into `R[X_0, X_1, X_2]` yields a quotient isomorphic to `R[X_0, X_1]`.
-/
theorem nonempty_quotient_segreNagataPoly_fin_three_algEquiv {R : Type*} [CommRing R] [CharP R 2] :
    Nonempty
      ((MvPolynomial (Fin 3) R ⧸
          Ideal.span {rename (Fin.castLE (by decide : 2 ≤ 3)) (segreNagataPoly R)}) ≃ₐ[R]
        MvPolynomial (Fin 2) R) := by
  let F : MvPolynomial (Fin 3) R := rename (Fin.castLE (by decide : 2 ≤ 3)) (segreNagataPoly R)
  let I : Ideal (MvPolynomial (Fin 3) R) := Ideal.span {F}
  let Φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
    aeval ![X 0 ^ 4, X 0 ^ 6 + X 0, X 1]
  have hF_eq : F = X 1 ^ 4 + X 0 ^ 6 + X 0 := by simp [F, segreNagataPoly_def]
  have hΦF : Φ F = 0 := by
    rw [hF_eq, map_add, map_add, map_pow, map_pow]
    simp only [Φ, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (segreNagata_charTwo_section_eval (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).2
  let fwd : (MvPolynomial (Fin 3) R ⧸ I) →ₐ[R] MvPolynomial (Fin 2) R :=
    Ideal.Quotient.liftₐ I Φ fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; rw [map_mul, hΦF, zero_mul]
  let s : MvPolynomial (Fin 3) R := X 1 + (X 1 ^ 2 + X 0 ^ 3) ^ 3
  let inv : MvPolynomial (Fin 2) R →ₐ[R] (MvPolynomial (Fin 3) R ⧸ I) :=
    aeval ![Ideal.Quotient.mk I s, Ideal.Quotient.mk I (X 2)]
  have : CharP (MvPolynomial (Fin 3) R ⧸ I) 2 := charP_quotient_of_lift I fwd
  have hfwd_mk : ∀ p : MvPolynomial (Fin 3) R, fwd (Ideal.Quotient.mk I p) = Φ p := fun _ ↦ rfl
  have hright : fwd.comp inv = AlgHom.id R (MvPolynomial (Fin 2) R) := algHom_ext fun i ↦ by
    match i with
    | 0 =>
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, inv, aeval_X,
        Matrix.cons_val_zero, hfwd_mk, s, Φ, map_add, map_pow, Matrix.cons_val_one]
      exact (segreNagata_charTwo_section_eval (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).1
    | 1 => simp [inv, hfwd_mk, Φ]
  have hleft : inv.comp fwd = AlgHom.id R (MvPolynomial (Fin 3) R ⧸ I) :=
    Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
      have hfQ : (Ideal.Quotient.mk I (X 1)) ^ 4 + (Ideal.Quotient.mk I (X 0)) ^ 6 +
          Ideal.Quotient.mk I (X 0) = 0 := by
        simpa only [hF_eq, map_add, map_pow] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl) : Ideal.Quotient.mk I F = 0)
      have ⟨hs4, hs6⟩ := segreNagata_charTwo_mod_relations hfQ
      have hms : Ideal.Quotient.mk I s = Ideal.Quotient.mk I (X 1) +
          (Ideal.Quotient.mk I (X 1) ^ 2 + Ideal.Quotient.mk I (X 0) ^ 3) ^ 3 := by simp [s]
      fin_cases i
      · change inv (Φ (X 0)) = Ideal.Quotient.mk I (X 0)
        simpa only [Φ, inv, map_pow, aeval_X, Matrix.cons_val_zero, hms] using hs4
      · change inv (Φ (X 1)) = Ideal.Quotient.mk I (X 1)
        simpa only [Φ, inv, map_add, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          hms] using hs6
      · change inv (Φ (X 2)) = Ideal.Quotient.mk I (X 2); simp [Φ, inv]
  exact ⟨AlgEquiv.ofAlgHom fwd inv hright hleft⟩

/-- **3D Segre–Nagata characteristic-2 sharpness**: over EVERY field `k` of characteristic `2`,
embedding `segreNagataPoly k` into `k[X_0, X_1, X_2]` yields a non-coordinate polynomial whose
quotient is nevertheless isomorphic to `k[X_0, X_1]`. -/
theorem not_isCoordinate_segreNagataPoly_fin_three {k : Type*} [Field k] [CharP k 2] :
    ¬ (rename (Fin.castLE (by decide : 2 ≤ 3)) (segreNagataPoly k) :
        MvPolynomial (Fin 3) k).IsCoordinate := by
  intro hF
  obtain ⟨π, p₀, q₀, hπ_surj, hp₀, hq₀⟩ := exists_surjective_segreNagata_C (by decide : 2 ≤ 3) hF
  let L := FractionRing (Polynomial k); let R := π (X 2)
  let ψ : MvPolynomial (Fin 3) L →ₐ[L] Polynomial L :=
    aeval ![Polynomial.C p₀, Polynomial.C q₀, Polynomial.X]
  have hcomp : (Polynomial.aeval R).comp ψ = π := algHom_ext fun i ↦ by
    fin_cases i
    · simpa [ψ, L, algebraMap_eq] using hp₀.symm
    · simpa [ψ, L, algebraMap_eq] using hq₀.symm
    · simp [ψ, R]
  have hR_surj :
      Function.Surjective (Polynomial.aeval R : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L) :=
    fun y ↦ let ⟨g, hg⟩ := hπ_surj y; ⟨ψ g, by rw [← hg, ← hcomp]; rfl⟩
  have hR_inj :
      Function.Injective (Polynomial.aeval R : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L) := by
    rw [injective_iff_map_eq_zero]; intro P hP; by_contra hP_ne
    have hR_int : IsIntegral L R := IsAlgebraic.isIntegral ⟨P, hP_ne, hP⟩
    have h_int : ∀ Q : Polynomial L, IsIntegral L (Polynomial.aeval R Q) := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        exact isIntegral_algebraMap.mul (hR_int.pow n)
    obtain ⟨Q, hQ⟩ := hR_surj (X 0); obtain ⟨M, hM_monic, hM_eval⟩ := hQ ▸ h_int Q
    exact hM_monic.ne_zero (aeval_injective_of_isCoordinate (isCoordinate_X (0 : Fin 2))
      (by simpa only [Polynomial.aeval_def, map_zero] using hM_eval))
  have htr := ((finOnePolynomialEquiv L).trans
    (AlgEquiv.ofBijective (Polynomial.aeval R) ⟨hR_inj, hR_surj⟩)).trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at htr
  norm_cast at htr

end SegreNagataCharTwo

/-! ### 5. Characteristic-0 non-surjective cuspidal sharpness witness -/

section CuspidalSharpness

/-- Dropping surjectivity in characteristic zero: the cuspidal parameterization
`(X_0, X_1) ↦ (T^2, T^3)` on `ℚ[X_0, X_1] →ₐ[ℚ] ℚ[T]` is not surjective and cannot be rectified to
`aeval ![0, Polynomial.X]` by any `ℚ`-algebra automorphism of `ℚ[X_0, X_1]`. -/
theorem not_exists_algEquiv_comp_eq_aeval_zero_X_cuspidal :
    ¬ Function.Surjective
        (aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ) ∧
      ¬ ∃ σ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ,
        (aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] :
            MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ).comp σ.toAlgHom =
          aeval ![0, Polynomial.X] := by
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]
  have hcoeff1 : ∀ p : MvPolynomial (Fin 2) ℚ, (φ p).coeff 1 = 0 := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      have hmon : φ (monomial m c) = Polynomial.C c * Polynomial.X ^ (2 * m 0 + 3 * m 1) := by
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp only [Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← pow_mul, ← pow_add]
      rw [hmon, Polynomial.coeff_C_mul_X_pow]; have hne : 1 ≠ 2 * m 0 + 3 * m 1 := by omega
      simp [hne]
    | add _ _ ih₁ ih₂ => rw [map_add, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  refine ⟨fun hsurj ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hsurj Polynomial.X
    have h1 := hcoeff1 p; rw [hp, Polynomial.coeff_X_one] at h1; exact one_ne_zero h1
  · have h1 := hcoeff1 (σ (X 1))
    rw [show φ (σ (X 1)) = Polynomial.X by simpa [φ] using AlgHom.congr_fun hσ (X 1),
      Polynomial.coeff_X_one] at h1
    exact one_ne_zero h1

end CuspidalSharpness
end MvPolynomial
