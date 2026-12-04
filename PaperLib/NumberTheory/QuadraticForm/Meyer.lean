module

public import PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Algebra.BrauerGroup.Splitting
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates

import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.HilbertSymbol.Pfister
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary

/-!
# Hasse–Minkowski Isotropy, Meyer's Theorem, and Indefinite Integral Forms

This module proves ternary and full Hasse–Minkowski isotropy over number fields (`rk ≥ 3`) and
`ℚ` (all ranks), Meyer's isotropy theorem over `ℚ` and `ℤ` (`rk ≥ 5`), arbitrarily negative
primitive vectors in indefinite integral forms (`rk ≥ 2`, signature `(1, 1)`), and explicit
rank-`5` non-vacuity and rank-`4` sharpness witnesses:

1. **Ternary Hasse–Minkowski & quaternion splitting**: isotropy of `⟨w₀, w₁, w₂⟩` iff
   `ℍ[K, -w₁/w₀, -w₂/w₀]` splits (`not_anisotropic_weightedSumSquares_ternary_iff_isSplittingField`)
   and ternary Hasse–Minkowski over `K : Type` and `ℚ`.
2. **Full Hasse–Minkowski isotropy**: rank `≥ 3` over number fields `K : Type` and all ranks over
   `ℚ` (`QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_rat`).
3. **Meyer's theorem (`rk ≥ 5`, over `ℚ` and `ℤ`)**: indefinite rational forms of rank `≥ 5` are
   isotropic, and symmetric bilinear forms on finite free `ℤ`-modules of rank `≥ 5` whose real
   extension is indefinite (or satisfies `HasHodgeIndexAt`) admit nonzero primitive isotropic
   vectors.
4. **Arbitrarily negative primitive vectors (`rk ≥ 2`, signature `(1, 1)`)**: indefinite integral
   forms of rank `≥ 2` admit primitive vectors `x` with `B x x ≤ -N` for every `N : ℤ`.
5. **Non-vacuity & sharpness witnesses**: indefinite rank-`5` witnesses `meyerRankFiveFormRat` and
   `lorentzForm ℤ 4`, rank-`2` witness `lorentzForm ℤ 1`, and rank-`4` sharpness counterexample
   `sharpnessRankFourFormRat` (`⟨1, -2, 3, -6⟩`, locally anisotropic at `ℚ_3`).

## Main declarations

* `QuadraticForm.not_anisotropic_weightedSumSquares_ternary_iff_isSplittingField`,
  `QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary`,
  `QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_rat`,
  `QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank`,
  `QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_of_three_le_finrank`,
  `QuadraticForm.not_anisotropic_of_isLocallyIsotropic_rat`,
  `QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_rat`.
* `QuadraticForm.exists_pos_neg_iff_exists_pos_neg_baseChange_real`,
  `QuadraticForm.not_anisotropic_atRealPlace_of_exists_pos_neg`,
  `QuadraticForm.not_anisotropic_of_five_le_finrank_of_forall_realPlace`,
  `QuadraticForm.not_anisotropic_of_five_le_finrank_of_indefinite`,
  `QuadraticForm.not_anisotropic_of_five_le_finrank_of_baseChange_real_indefinite`.
* `LinearMap.BilinForm.exists_pos_neg_iff_exists_pos_neg_baseChange_real`,
  `LinearMap.BilinForm.HasHodgeIndexAt.exists_pos_neg`,
  `LinearMap.BilinForm.exists_primitive_isotropic_of_five_le_finrank`,
  `LinearMap.BilinForm.exists_primitive_isotropic_of_five_le_finrank_of_hasHodgeIndexAt`,
  `LinearMap.BilinForm.exists_primitive_le_of_exists_neg`,
  `LinearMap.BilinForm.exists_primitive_le_of_indefinite`,
  `LinearMap.BilinForm.exists_primitive_le_of_hasHodgeIndexAt`.
* `QuadraticForm.meyerRankFiveFormRat`, `QuadraticForm.sharpnessRankFourFormRat`,
  `QuadraticForm.anisotropic_sharpnessRankFourFormRat_atFinitePlace`,
  `QuadraticForm.anisotropic_sharpnessRankFourFormRat`,
  `LinearMap.BilinForm.exists_primitive_isotropic_lorentzForm_four`,
  `LinearMap.BilinForm.exists_primitive_le_lorentzForm_one`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  QuadraticMap TauCeti
open scoped Quaternion TensorProduct

section Helpers

private lemma continuous_baseChange_real {R M ι : Type*} [CommRing R] [Algebra R ℝ]
    [AddCommGroup M] [Module R M] [Fintype ι] (B : LinearMap.BilinForm R M)
    (b : Module.Basis ι R M) :
    Continuous (fun t : ι → ℝ ↦
      (B.baseChange ℝ) (∑ i, t i • (b.baseChange ℝ) i) (∑ i, t i • (b.baseChange ℝ) i)) := by
  have heq : (fun t : ι → ℝ ↦
      (B.baseChange ℝ) (∑ i, t i • (b.baseChange ℝ) i) (∑ i, t i • (b.baseChange ℝ) i)) =
      fun t : ι → ℝ ↦ ∑ i, ∑ j, t j * t i * algebraMap R ℝ (B (b j) (b i)) := by
    ext t
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
      mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]; fun_prop

private lemma exists_rat_basis_mem_open_of_baseChange_real {R M ι : Type*} [CommRing R]
    [Algebra R ℝ] [AddCommGroup M] [Module R M] [Fintype ι] (B : LinearMap.BilinForm R M)
    (b : Module.Basis ι R M) {w : ℝ ⊗[R] M} {P : ℝ → Prop} (hP : IsOpen {r : ℝ | P r})
    (hw : P ((B.baseChange ℝ) w w)) :
    ∃ s : ι → ℚ, P ((B.baseChange ℝ) (∑ i, (s i : ℝ) • (b.baseChange ℝ) i)
      (∑ i, (s i : ℝ) • (b.baseChange ℝ) i)) := by
  let tw : ι → ℝ := fun i ↦ (b.baseChange ℝ).repr w i
  let f : (ι → ℝ) → ℝ := fun t ↦
    (B.baseChange ℝ) (∑ i, t i • (b.baseChange ℝ) i) (∑ i, t i • (b.baseChange ℝ) i)
  have hmem : tw ∈ f ⁻¹' {r : ℝ | P r} := by
    change P ((B.baseChange ℝ) (∑ i, tw i • (b.baseChange ℝ) i) (∑ i, tw i • (b.baseChange ℝ) i))
    rwa [(b.baseChange ℝ).sum_repr w]
  exact (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).exists_mem_open
    (hP.preimage (continuous_baseChange_real B b)) ⟨tw, hmem⟩

private lemma exists_mul_rat_eq_intCast {ι : Type*} [Finite ι] (s : ι → ℚ) :
    ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = (D : ℚ) * s i := by
  let _ := Fintype.ofFinite ι
  let D : ℕ := ∏ i, (s i).den
  refine ⟨D, fun i ↦ ((D / (s i).den : ℕ) : ℤ) * (s i).num,
    Finset.prod_pos fun i _ ↦ (s i).den_pos, fun i ↦ ?_⟩
  have h1 : ((D / (s i).den : ℕ) : ℚ) * (s i).den = D := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))]
  calc (((((D / (s i).den : ℕ) : ℤ) * (s i).num : ℤ) : ℚ)) =
        ((D / (s i).den : ℕ) : ℚ) * (s i).num := by push_cast; rfl
    _ = ((D / (s i).den : ℕ) : ℚ) * (s i * (s i).den) := by rw [Rat.mul_den_eq_num]
    _ = (D : ℚ) * s i := by rw [mul_comm (s i), ← mul_assoc, h1]

private lemma sum_intCast_smul_baseChange {R M ι : Type*} [Ring R] [AddCommGroup M] [Module ℤ M]
    [Fintype ι] (b : Module.Basis ι ℤ M) (k : ι → ℤ) :
    (∑ i, (k i : R) • (b.baseChange R) i) = (1 : R) ⊗ₜ[ℤ] (∑ i, k i • b i) := by
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.baseChange_apply]
  have h1 : (k i : R) • ((1 : R) ⊗ₜ[ℤ] b i) = (k i • (1 : R)) ⊗ₜ[ℤ] b i := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
  have h2 := ((TensorProduct.mk ℤ R M).flip (b i)).toAddMonoidHom.map_zsmul (k i) (1 : R)
  have h3 := (TensorProduct.mk ℤ R M 1).toAddMonoidHom.map_zsmul (k i) (b i)
  exact h1.trans (h2.trans h3.symm)

private noncomputable def padicCompletionRingEquiv (p : Nat.Primes) [Fact p.1.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ ≃+* ℚ_[p.1] :=
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) :=
    instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv

end Helpers

namespace QuadraticForm

/-! ### 1. Ternary Hasse–Minkowski and quaternion splitting -/

section QuaternionTernary

private lemma anisotropic_smul_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {c : K} (hc : c ≠ 0) (Q : _root_.QuadraticForm K V) :
    (c • Q).Anisotropic ↔ Q.Anisotropic :=
  ⟨fun h x hx ↦ h x (by simp [hx]), fun h x hx ↦ h x <| by
    simp only [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at hx; exact hx.resolve_left hc⟩

private lemma weightedSumSquares_ternary_eq_smul {K : Type*} [Field K] (w : Fin 3 → Kˣ) :
    weightedSumSquares K (fun i ↦ (w i : K)) = (w 0 : K) • weightedSumSquares K
      ![1, -((-(w 1 / w 0) : Kˣ) : K), -((-(w 2 / w 0) : Kˣ) : K)] := by
  ext x
  simp only [weightedSumSquares_apply, Fin.sum_univ_three, _root_.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Units.val_neg, Units.val_div_eq_div_val, neg_neg, one_mul]
  field_simp [(w 0).ne_zero]

/-- A regular diagonal ternary form `⟨w₀, w₁, w₂⟩` over a field `K` (`2` invertible) is
isotropic if and only if the quaternion algebra `ℍ[K, -w₁/w₀, -w₂/w₀]` splits over `K`. -/
theorem not_anisotropic_weightedSumSquares_ternary_iff_isSplittingField {K : Type*} [Field K]
    [Invertible (2 : K)] (w : Fin 3 → Kˣ) :
    ¬ (weightedSumSquares K (fun i ↦ (w i : K))).Anisotropic ↔
      TauCeti.Algebra.IsSplittingField K
        ℍ[K, -((w 1 : K) / (w 0 : K)), -((w 2 : K) / (w 0 : K))] K := by
  let a : Kˣ := -(w 1 / w 0); let b : Kˣ := -(w 2 / w 0)
  rw [weightedSumSquares_ternary_eq_smul w, anisotropic_smul_iff (w 0).ne_zero,
    ← TauCeti.BrauerGroup.quaternionClass_eq_one_iff_not_anisotropic_weightedSumSquares a b,
    TauCeti.BrauerGroup.quaternionClass_def,
    TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField]
  have ha : (a : K) = -((w 1 : K) / (w 0 : K)) := by simp [a]
  have hb : (b : K) = -((w 2 : K) / (w 0 : K)) := by simp [b]
  rw [ha, hb]

end QuaternionTernary

section TernaryHasseMinkowski

private lemma exists_sq_sub_mul_sq_of_ternary_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {c₀ c₁ c₂ : F} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {X : Fin 3 → F}
    (hX0 : X ≠ 0) (hX : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) + c₂ * (X 2 * X 2) = 0) :
    ∃ x y : F, -(c₂ / c₀) = x ^ 2 - (-(c₁ / c₀)) * y ^ 2 := by
  by_cases hX2 : X 2 = 0
  · have hX1 : X 1 ≠ 0 := fun h1 ↦ hX0 <| funext fun i ↦ by
      fin_cases i
      · exact (mul_eq_zero.mp (by simpa [h1, hX2] using hX)).elim (absurd · hc₀) mul_self_eq_zero.mp
      · exact h1
      · exact hX2
    have hX0' : X 0 ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (by simpa [h0, hX2] using hX)).elim
      (absurd · hc₁) fun h ↦ hX1 (mul_self_eq_zero.mp h)
    set s : F := X 0 / X 1
    have hs0 : s ≠ 0 := div_ne_zero hX0' hX1
    have hs2 : s ^ 2 = -(c₁ / c₀) := by
      have h01 : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) = 0 := by simpa [hX2] using hX
      simp only [s]; field_simp [hc₀, hX1]; linear_combination h01
    refine ⟨(-(c₂ / c₀) + 1) / 2, (-(c₂ / c₀) - 1) / (2 * s), ?_⟩
    rw [← hs2]; field_simp [h2, hs0]; ring
  · refine ⟨X 0 / X 2, X 1 / X 2, ?_⟩
    field_simp [hc₀, hX2]; linear_combination -hX

private theorem not_anisotropic_presentedForm_three {K : Type} [Field K] [NumberField K]
    (p : RegularFormPresentation K) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) : ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p; dsimp only at hp; subst hp
  rw [isLocallyIsotropic_iff] at hloc
  let d : K := -((w 1 : K) / (w 0 : K))
  let a : Kˣ := -(w 2 / w 0)
  by_cases hd : IsSquare d
  · obtain ⟨s, hs⟩ := hd
    refine (not_anisotropic_iff_exists _).mpr ⟨![s, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
    rw [presentedForm_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, mul_one, add_zero]
    rw [show s * s = -((w 1 : K) / (w 0 : K)) from hs.symm]
    field_simp [(w 0).ne_zero]; ring
  · have hlocal : (∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) (a : K) =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2) ∧
        ∀ u : InfinitePlace K, ∃ x y : u.Completion,
          algebraMap K u.Completion (a : K) =
            x ^ 2 - algebraMap K u.Completion d * y ^ 2 := by
      refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
      · have hv := hloc.1 v
        rw [presentedForm_eq_weightedSumSquares_coe,
          Equivalent.anisotropic_iff ⟨atFinitePlaceWeightedSumSquares v _⟩,
          not_anisotropic_iff_exists] at hv
        obtain ⟨X, hX0, hX⟩ := hv
        rw [weightedSumSquares_apply, Fin.sum_univ_three] at hX
        have : CharZero (v.adicCompletion K) :=
          charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
        have hinj := (algebraMap K (v.adicCompletion K)).injective
        simpa [a, d, map_neg, map_div₀] using exists_sq_sub_mul_sq_of_ternary_zero two_ne_zero
          ((map_ne_zero_iff _ hinj).mpr (w 0).ne_zero)
          ((map_ne_zero_iff _ hinj).mpr (w 1).ne_zero) hX0 (by simpa [smul_eq_mul] using hX)
      · by_cases hur : u.IsReal
        · have hu := hloc.2 ⟨u, hur⟩
          rw [presentedForm_eq_weightedSumSquares_coe,
            Equivalent.anisotropic_iff ⟨atRealPlaceWeightedSumSquares ⟨u, hur⟩ _⟩,
            not_anisotropic_iff_exists] at hu
          obtain ⟨X, hX0, hX⟩ := hu
          rw [weightedSumSquares_apply, Fin.sum_univ_three] at hX
          have hinj := (embedding_of_isReal hur).injective
          obtain ⟨xr, yr, hxy⟩ := exists_sq_sub_mul_sq_of_ternary_zero two_ne_zero
            ((map_ne_zero_iff _ hinj).mpr (w 0).ne_zero)
            ((map_ne_zero_iff _ hinj).mpr (w 1).ne_zero) hX0 (by simpa [smul_eq_mul] using hX)
          let e : u.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hur
          have he_alg (z : K) : e (algebraMap K u.Completion z) = embedding_of_isReal hur z := by
            simp only [e, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
              AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
              Algebra.algebraMap_self_apply]
            exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hur
              (WithAbs.toAbs u.1 z)).trans (by simp)
          refine ⟨e.symm xr, e.symm yr, e.injective ?_⟩
          rw [he_alg, map_sub, map_mul, map_pow, map_pow, he_alg, e.apply_symm_apply,
            e.apply_symm_apply]
          simpa [a, d, map_neg, map_div₀] using hxy
        · let e : u.Completion ≃+* ℂ :=
            InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (InfinitePlace.not_isReal_iff_isComplex.mp hur)
          obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (e (algebraMap K u.Completion (a : K)))
          refine ⟨e.symm z, 0, e.injective ?_⟩
          rw [map_sub, map_mul, map_pow, map_pow, map_zero, e.apply_symm_apply]
          simpa [pow_two] using hz
    obtain ⟨x, y, hxy⟩ :=
      (ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd a).mpr hlocal
    refine (not_anisotropic_iff_exists _).mpr ⟨![x, y, 1], fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
    rw [presentedForm_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one]
    simp only [a, d, Units.val_neg, Units.val_div_eq_div_val] at hxy
    have hxy' : -((w 2 : K) / (w 0 : K)) = x * x - -((w 1 : K) / (w 0 : K)) * (y * y) := by
      simpa [pow_two] using hxy
    field_simp [(w 0).ne_zero] at hxy'; linear_combination -hxy'

/-- **Ternary Hasse–Minkowski isotropy theorem** over any number field `K : Type`: every quadratic
form on a `3`-dimensional `K`-vector space that is isotropic at all finite and real places is
isotropic over `K`. -/
theorem not_anisotropic_of_isLocallyIsotropic_ternary {K : Type} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] (Q : _root_.QuadraticForm K V)
    (hV : Module.finrank K V = 3) (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  by_cases hQ : Q.Nondegenerate
  · obtain ⟨p, ⟨e⟩⟩ := exists_presentedForm_equivalent Q hQ
    rw [Equivalent.anisotropic_iff ⟨e⟩]
    exact not_anisotropic_presentedForm_three p
      (by simpa [hV] using e.toLinearEquiv.finrank_eq.symm)
      ((QuadraticMap.Equivalent.isLocallyIsotropic_iff ⟨e⟩).mp hloc)
  · exact fun hani ↦ hQ (QuadraticMap.Anisotropic.nondegenerate hani)

/-- **Ternary Hasse–Minkowski isotropy theorem over `ℚ`**: every ternary quadratic form over `ℚ`
that is locally isotropic at every `ℚ_p` and `ℝ` is isotropic over `ℚ`. -/
theorem not_anisotropic_of_isLocallyIsotropic_ternary_rat {V : Type*} [AddCommGroup V]
    [Module ℚ V] (Q : _root_.QuadraticForm ℚ V) (hV : Module.finrank ℚ V = 3)
    (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic :=
  not_anisotropic_of_isLocallyIsotropic_ternary Q hV hloc

end TernaryHasseMinkowski

/-! ### 2. Full Hasse–Minkowski isotropy over number fields (rk ≥ 3) and over `ℚ` (all ranks) -/

section FullHasseMinkowski

private theorem not_anisotropic_of_isLocallyIsotropic_of_three_le_aux {K : Type} [Field K]
    [NumberField K] :
    ∀ n : ℕ, 3 ≤ n → ∀ {V : Type} [AddCommGroup V] [Module K V],
      ∀ (Q : _root_.QuadraticForm K V), Module.finrank K V = n → Q.IsLocallyIsotropic →
        ¬ Q.Anisotropic := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ Q hV hloc
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    by_cases hQ : Q.Nondegenerate
    swap
    · exact fun hani ↦ hQ (QuadraticMap.Anisotropic.nondegenerate hani)
    rcases eq_or_lt_of_le hn with rfl | hn4
    · exact not_anisotropic_of_isLocallyIsotropic_ternary Q hV hloc
    rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn5
    · exact not_anisotropic_of_isLocallyIsotropic_quaternary hQ hV hloc
        (fun L _ _ p hp hploc ↦ not_anisotropic_presentedForm_three p hp hploc)
    · refine not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega) hloc ?_
      intro p hp hploc
      exact ih p.1 (by omega) (by omega) (presentedForm p) (Module.finrank_fin_fun K) hploc

/-- **Hasse–Minkowski isotropy theorem (`finrank ≥ 3`)** over any number field `K : Type`: a
quadratic form on a `K`-vector space of dimension at least `3` is isotropic over `K` if it is
locally isotropic at all finite and real places. -/
theorem not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank {K : Type} [Field K]
    [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
    (Q : _root_.QuadraticForm K V) (hV : 3 ≤ Module.finrank K V)
    (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  by_cases hQ : Q.Nondegenerate
  swap
  · exact fun hani ↦ hQ (QuadraticMap.Anisotropic.nondegenerate hani)
  rcases eq_or_lt_of_le hV with h3 | h4
  · exact not_anisotropic_of_isLocallyIsotropic_ternary Q h3.symm hloc
  rcases eq_or_lt_of_le (by omega : 4 ≤ Module.finrank K V) with h4' | h5
  · exact not_anisotropic_of_isLocallyIsotropic_quaternary hQ h4'.symm hloc
      (fun L _ _ p hp hploc ↦ not_anisotropic_presentedForm_three p hp hploc)
  · refine not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega) hloc ?_
    intro p hp hploc
    exact not_anisotropic_of_isLocallyIsotropic_of_three_le_aux p.1 (by omega)
      (presentedForm p) (Module.finrank_fin_fun K) hploc

/-- **Hasse–Minkowski isotropy equivalence (`finrank ≥ 3`)** over any number field `K : Type`: a
quadratic form on a `K`-vector space of dimension at least `3` is isotropic over `K` if and only if
it is locally isotropic at all finite and real places. -/
theorem isLocallyIsotropic_iff_not_anisotropic_of_three_le_finrank {K : Type} [Field K]
    [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
    (Q : _root_.QuadraticForm K V) (hV : 3 ≤ Module.finrank K V) :
    Q.IsLocallyIsotropic ↔ ¬ Q.Anisotropic :=
  ⟨not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank Q hV,
    Q.isLocallyIsotropic_of_not_anisotropic⟩

private lemma isSquare_rat_of_pos_of_forall_padic {q : ℚ} (hq : 0 < q)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], IsSquare (q : ℚ_[p])) : IsSquare q := by
  refine Rat.isSquare_iff_even_factorization.mpr ⟨hq.le, fun p hp ↦ ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := hpadic p
  have hy0 : y ≠ 0 := fun hy0 ↦ by
    rw [hy0, mul_zero] at hy
    exact (Rat.cast_ne_zero.mpr hq.ne') hy
  have hval := congrArg Padic.valuation hy
  rw [Padic.valuation_ratCast, Padic.valuation_mul hy0 hy0] at hval
  exact ⟨Padic.valuation y, by omega⟩

private theorem not_anisotropic_binary_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Q : _root_.QuadraticForm ℚ V) (hQ : Q.Nondegenerate)
    (hV : Module.finrank ℚ V = 2) (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let u : ℚˣ := Additive.toMul (Quotient.out (RegularFormClass.discr (formClass Q hQ)))
  have hu : RegularFormClass.discr (formClass Q hQ) = squareClass u :=
    (squareClass_toMul_out _).symm
  rw [not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two Q hQ hV, hu,
    squareClass_eq_iff_isSquare_mul]
  have hreal : 0 < -((u : ℚ)) := by
    let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    let _ : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    have hloc_w := (isLocallyIsotropic_iff Q).mp hloc |>.2 w
    have hd_w := discr_atRealPlace Q hQ w
    dsimp only at hd_w
    rw [not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two _ (Nondegenerate.atRealPlace hQ w)
      (by simpa using hV)] at hloc_w
    rw [hloc_w, hu, RingHom.squareClassMap_apply, eq_comm,
      squareClass_eq_iff_isSquare_mul] at hd_w
    have hsq : IsSquare (-((u : ℚ) : ℝ)) := by
      simpa [mul_comm, eq_ratCast] using Units.isSquare_coe_iff.mpr hd_w
    rcases lt_or_gt_of_ne (neg_ne_zero.mpr u.ne_zero) with hlt | hgt
    · exfalso; obtain ⟨r, hr⟩ := hsq
      have : (0 : ℝ) ≤ r * r := mul_self_nonneg r
      have : (-((u : ℚ) : ℝ)) < 0 := by exact_mod_cast hlt
      linarith
    · exact hgt
  have hpadic (p : ℕ) [Fact p.Prime] : IsSquare (-((u : ℚ) : ℚ_[p])) := by
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
    let _ : Algebra ℚ (v.adicCompletion ℚ) := instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
    let _ : Invertible (2 : v.adicCompletion ℚ) :=
      (Invertible.map (algebraMap ℚ (v.adicCompletion ℚ)) 2).copy 2 (map_ofNat _ _).symm
    have hloc_v := (isLocallyIsotropic_iff Q).mp hloc |>.1 v
    have hd_v := discr_atFinitePlace Q hQ v
    dsimp only at hd_v
    rw [not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two _ (Nondegenerate.atFinitePlace hQ v)
      (by simpa using hV)] at hloc_v
    rw [hloc_v, hu, RingHom.squareClassMap_apply, eq_comm,
      squareClass_eq_iff_isSquare_mul] at hd_v
    have hsq_v : IsSquare (-(algebraMap ℚ (v.adicCompletion ℚ) (u : ℚ))) := by
      simpa [mul_comm] using Units.isSquare_coe_iff.mpr hd_v
    simpa [padicCompletionRingEquiv, eq_ratCast] using
      hsq_v.map (padicCompletionRingEquiv ⟨p, Fact.out⟩)
  obtain ⟨r, hr⟩ := isSquare_rat_of_pos_of_forall_padic hreal hpadic
  refine Units.isSquare_coe_iff.mp ⟨r, ?_⟩
  simpa [show (-1 : ℚ) * u = -u by ring, mul_comm] using hr

/-- **Full Hasse–Minkowski isotropy theorem over `ℚ`**: every quadratic form on a
finite-dimensional `ℚ`-vector space (of any rank) that is locally isotropic at every `ℚ_p` and `ℝ`
is isotropic over `ℚ`. -/
theorem not_anisotropic_of_isLocallyIsotropic_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Q : _root_.QuadraticForm ℚ V) (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic := by
  by_cases hQ : Q.Nondegenerate
  swap; · exact fun hani ↦ hQ (QuadraticMap.Anisotropic.nondegenerate hani)
  rcases (by omega : 3 ≤ Module.finrank ℚ V ∨ Module.finrank ℚ V = 2 ∨ Module.finrank ℚ V ≤ 1)
    with h3 | h2 | h1
  · exact not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank Q h3 hloc
  · exact not_anisotropic_binary_rat Q hQ h2 hloc
  · exfalso
    let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    let _ : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    exact ((isLocallyIsotropic_iff Q).mp hloc).2 w (QuadraticForm.anisotropic_of_finrank_le_one
      (Q.atRealPlace w) (Nondegenerate.atRealPlace hQ w)
      (by simpa [Module.finrank_baseChange] using h1))

/-- **Full Hasse–Minkowski isotropy equivalence over `ℚ`**: a quadratic form on a
finite-dimensional `ℚ`-vector space is isotropic over `ℚ` if and only if it is locally isotropic
at every `ℚ_p` and `ℝ`. -/
theorem isLocallyIsotropic_iff_not_anisotropic_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Q : _root_.QuadraticForm ℚ V) :
    Q.IsLocallyIsotropic ↔ ¬ Q.Anisotropic :=
  ⟨not_anisotropic_of_isLocallyIsotropic_rat Q, Q.isLocallyIsotropic_of_not_anisotropic⟩

end FullHasseMinkowski

/-! ### 3. Real indefiniteness bridges and Meyer's theorem over `ℚ` -/

section RatMeyer

/-- A rational quadratic form on a finite-dimensional `ℚ`-vector space `V` takes both positive
and negative values on `V` iff `Q.baseChange ℝ` takes both positive and negative values on
`ℝ ⊗[ℚ] V`. -/
theorem exists_pos_neg_iff_exists_pos_neg_baseChange_real {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Q : _root_.QuadraticForm ℚ V) :
    (∃ u v : V, 0 < Q u ∧ Q v < 0) ↔
      ∃ u v : ℝ ⊗[ℚ] V, 0 < Q.baseChange ℝ u ∧ Q.baseChange ℝ v < 0 := by
  constructor
  · rintro ⟨u, v, hu, hv⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℚ] u, (1 : ℝ) ⊗ₜ[ℚ] v, by simpa [baseChange_tmul, eq_ratCast] using hu,
      by simpa [baseChange_tmul, eq_ratCast] using hv⟩
  · rintro ⟨u, v, hu, hv⟩
    let b := Module.finBasis ℚ V
    let B : LinearMap.BilinForm ℚ V := QuadraticMap.polarBilin Q
    have hB_val (x : ℝ ⊗[ℚ] V) :
        (LinearMap.BilinForm.baseChange ℝ B) x x = 2 * Q.baseChange ℝ x := by
      rw [← _root_.QuadraticForm.polarBilin_baseChange Q, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_self, two_smul, two_mul]
    have hfind (w : ℝ ⊗[ℚ] V) (P : ℝ → Prop) (hP : IsOpen {r : ℝ | P r})
        (hw : P ((LinearMap.BilinForm.baseChange ℝ B) w w))
        (hscale : ∀ r : ℝ, P (2 * r) → P r) : ∃ x : V, P (Q x) := by
      obtain ⟨s, hs⟩ := exists_rat_basis_mem_open_of_baseChange_real B b hP hw
      refine ⟨∑ i, s i • b i, ?_⟩
      have hsum_tmul : (∑ i, (s i : ℝ) • (b.baseChange ℝ) i) =
          (1 : ℝ) ⊗ₜ[ℚ] (∑ i, s i • b i) := by
        simp [Module.Basis.baseChange_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
          ← IsScalarTower.algebraMap_smul ℝ, eq_ratCast]
      rw [hsum_tmul, hB_val, baseChange_tmul] at hs
      exact hscale _ (by simpa using hs)
    obtain ⟨u₀, hu₀⟩ := hfind u (fun r ↦ 0 < r) isOpen_Ioi
      (by rw [hB_val]; linarith) (fun _ hr ↦ by linarith)
    obtain ⟨v₀, hv₀⟩ := hfind v (fun r ↦ r < 0) isOpen_Iio
      (by rw [hB_val]; linarith) (fun _ hr ↦ by linarith)
    exact ⟨u₀, v₀, by exact_mod_cast hu₀, by exact_mod_cast hv₀⟩

/-- If `Q : QuadraticForm ℚ V` takes both a positive value and a negative value on `V`, then its
real localization is isotropic at every real place of `ℚ`. -/
theorem not_anisotropic_atRealPlace_of_exists_pos_neg {V : Type*} [AddCommGroup V] [Module ℚ V]
    {Q : _root_.QuadraticForm ℚ V} (h : ∃ u v : V, 0 < Q u ∧ Q v < 0)
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    ¬ (Q.atRealPlace w).Anisotropic := by
  intro _ hani
  obtain ⟨u, v, hu, hv⟩ := h
  obtain ⟨x, hx⟩ := Set.mem_range.mp
    ((represents_iff _ _).mp (((represents_iff _ _).mpr ⟨u, rfl⟩).atRealPlace w))
  obtain ⟨y, hy⟩ := Set.mem_range.mp
    ((represents_iff _ _).mp (((represents_iff _ _).mpr ⟨v, rfl⟩).atRealPlace w))
  have hemb (q : ℚ) : embedding_of_isReal w.2 q = (q : ℝ) := by simp
  rcases (anisotropic_iff_posDef_or_negDef _).mp hani with hpos | hneg
  · have hy0 : y ≠ 0 := fun hy0 ↦ by
      rw [hy0, map_zero, hemb] at hy
      have : ((Q v : ℚ) : ℝ) < 0 := by exact_mod_cast hv
      linarith
    have := hpos y hy0
    have : ((Q v : ℚ) : ℝ) < 0 := by exact_mod_cast hv
    rw [hemb] at hy; linarith
  · have hx0 : x ≠ 0 := fun hx0 ↦ by
      rw [hx0, map_zero, hemb] at hx
      have : (0 : ℝ) < (Q u : ℚ) := by exact_mod_cast hu
      linarith
    have hneg_x := hneg x hx0
    simp only [neg_apply] at hneg_x
    have : (0 : ℝ) < (Q u : ℚ) := by exact_mod_cast hu
    rw [hemb] at hx; linarith

/-- **Generalized Meyer's theorem over any number field `K : Type`**: a quadratic form of rank at
least `5` over `K` that is isotropic at every real place of `K` is isotropic over `K`. -/
theorem not_anisotropic_of_five_le_finrank_of_forall_realPlace {K : Type} [Field K]
    [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
    (Q : _root_.QuadraticForm K V) (hV : 5 ≤ Module.finrank K V)
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ (Q.atRealPlace w).Anisotropic) :
    ¬ Q.Anisotropic :=
  not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank Q (by omega)
    ((isLocallyIsotropic_iff Q).mpr ⟨not_anisotropic_atFinitePlace_of_five_le_finrank Q hV, hreal⟩)

/-- **Meyer's theorem over `ℚ` (rational indefiniteness form)**: any quadratic form on a
`ℚ`-vector space of dimension at least `5` taking both a positive and a negative value is
isotropic over `ℚ`. -/
theorem not_anisotropic_of_five_le_finrank_of_indefinite {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : _root_.QuadraticForm ℚ V) (hV : 5 ≤ Module.finrank ℚ V)
    (hind : ∃ u v : V, 0 < Q u ∧ Q v < 0) : ¬ Q.Anisotropic :=
  not_anisotropic_of_five_le_finrank_of_forall_realPlace Q hV fun w ↦ by
    let _ : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
    exact not_anisotropic_atRealPlace_of_exists_pos_neg hind w

/-- **Meyer's theorem over `ℚ` (real base-change indefiniteness form)**: any quadratic form on a
finite-dimensional `ℚ`-vector space of dimension at least `5` whose real scalar extension
`Q.baseChange ℝ` takes both a positive and a negative value is isotropic over `ℚ`. -/
theorem not_anisotropic_of_five_le_finrank_of_baseChange_real_indefinite {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (Q : _root_.QuadraticForm ℚ V)
    (hV : 5 ≤ Module.finrank ℚ V)
    (hind : ∃ u v : ℝ ⊗[ℚ] V, 0 < Q.baseChange ℝ u ∧ Q.baseChange ℝ v < 0) : ¬ Q.Anisotropic :=
  not_anisotropic_of_five_le_finrank_of_indefinite Q hV
    ((exists_pos_neg_iff_exists_pos_neg_baseChange_real Q).mpr hind)

end RatMeyer

end QuadraticForm

/-! ### 4. Integral Meyer's theorem and arbitrarily negative primitive vectors -/

section IntegralSection

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section IntegralMeyer

private lemma exists_primitive_smul_eq {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {x : M} (hx : x ≠ 0) :
    ∃ (g : ℕ) (y : M), 0 < g ∧ (g : ℤ) • y = x ∧
      y ≠ 0 ∧ ∀ (d : ℤ) (z : M), d • z = y → IsUnit d := by
  let b := Module.Free.chooseBasis ℤ M
  let c := fun i ↦ b.repr x i
  let g : ℕ := Finset.univ.gcd fun i ↦ (c i).natAbs
  have hg_pos : 0 < g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    rw [Finset.gcd_eq_zero_iff] at h0
    apply hx
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [c, Int.natAbs_eq_zero.mp (h0 i hi)]
  have hdvd (i) : (g : ℤ) ∣ c i :=
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let y : M := ∑ i, (c i / (g : ℤ)) • b i
  have hgy : (g : ℤ) • y = x := by
    apply b.repr.injective
    ext i
    simp [y, c, map_sum, Finsupp.single_apply, Int.mul_ediv_cancel' (hdvd i)]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by simp [← hgy, hy0])
  refine ⟨g, y, hg_pos, hgy, hy_ne, fun d z hdz ↦ ?_⟩
  have hcoord (i) : d * b.repr z i = c i / (g : ℤ) := by
    have h1 := congrArg (fun m ↦ b.repr m i) hdz
    rw [LinearMapClass.map_smul_of_tower, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1.trans (by simp [y, map_sum, Finsupp.single_apply])
  have hgdvd : g * d.natAbs ∣ g := by
    refine Finset.dvd_gcd fun i _ ↦ ?_
    have hi : (g : ℤ) * (d * b.repr z i) = c i := by
      rw [hcoord i, Int.mul_ediv_cancel' (hdvd i)]
    have hi_abs : g * (d.natAbs * (b.repr z i).natAbs) = (c i).natAbs := by
      simpa [Int.natAbs_mul, mul_assoc] using congrArg Int.natAbs hi
    exact ⟨(b.repr z i).natAbs, by rw [← hi_abs]; ring⟩
  rcases hgdvd with ⟨k, hk⟩
  have h1 : g * 1 = g * (d.natAbs * k) := by rw [mul_one]; linarith
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos h1⟩)

/-- A symmetric integral bilinear form `B` on a finite free `ℤ`-module `M` takes both positive
and negative values on `M` iff `B.baseChange ℝ` takes both positive and negative values on
`ℝ ⊗[ℤ] M`. -/
theorem exists_pos_neg_iff_exists_pos_neg_baseChange_real {M : Type*} [AddCommGroup M]
    [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M] (B : BilinForm ℤ M) :
    (∃ u v : M, 0 < B u u ∧ B v v < 0) ↔
      ∃ u v : ℝ ⊗[ℤ] M, 0 < B.baseChange ℝ u u ∧ B.baseChange ℝ v v < 0 := by
  constructor
  · rintro ⟨u, v, hu, hv⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] u, (1 : ℝ) ⊗ₜ[ℤ] v, by simpa [baseChange_tmul] using hu,
      by simpa [baseChange_tmul] using hv⟩
  · rintro ⟨u, v, hu, hv⟩
    let b := Module.Free.chooseBasis ℤ M
    have hfind (w : ℝ ⊗[ℤ] M) (P : ℝ → Prop) (hP : IsOpen {r : ℝ | P r})
        (hw : P ((B.baseChange ℝ) w w)) (hscale : ∀ (c r : ℝ), 0 < c → P r → P (c * r)) :
        ∃ x : M, P (B x x : ℝ) := by
      obtain ⟨s, hs⟩ := exists_rat_basis_mem_open_of_baseChange_real B b hP hw
      obtain ⟨D, k, hD_pos, hk⟩ := exists_mul_rat_eq_intCast s
      let x : M := ∑ i, k i • b i
      refine ⟨x, ?_⟩
      have hsum_tmul : (∑ i, (k i : ℝ) • (b.baseChange ℝ) i) = (1 : ℝ) ⊗ₜ[ℤ] x :=
        sum_intCast_smul_baseChange b k
      have hscale_sum : (∑ i, (k i : ℝ) • (b.baseChange ℝ) i) =
          (D : ℝ) • (∑ i, (s i : ℝ) • (b.baseChange ℝ) i) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; exact_mod_cast hk i
      have hval : ((B x x : ℤ) : ℝ) = (D : ℝ) ^ 2 *
          (B.baseChange ℝ) (∑ i, (s i : ℝ) • (b.baseChange ℝ) i)
            (∑ i, (s i : ℝ) • (b.baseChange ℝ) i) := by
        have h1 : (B.baseChange ℝ) ((1 : ℝ) ⊗ₜ[ℤ] x) ((1 : ℝ) ⊗ₜ[ℤ] x) = ((B x x : ℤ) : ℝ) := by
          simp [baseChange_tmul]
        rw [← h1, ← hsum_tmul, hscale_sum]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two]
        ring
      rw [hval]
      exact hscale ((D : ℝ) ^ 2) _ (by positivity) hs
    obtain ⟨u₀, hu₀⟩ := hfind u (fun r ↦ 0 < r) isOpen_Ioi hu fun _ _ hc hr ↦ mul_pos hc hr
    obtain ⟨v₀, hv₀⟩ := hfind v (fun r ↦ r < 0) isOpen_Iio hv fun _ _ hc hr ↦
      mul_neg_of_pos_of_neg hc hr
    exact ⟨u₀, v₀, by exact_mod_cast hu₀, by exact_mod_cast hv₀⟩

/-- Any symmetric real bilinear form satisfying `HasHodgeIndexAt h` on a real space of dimension
at least `2` takes both a positive and a negative value. -/
theorem HasHodgeIndexAt.exists_pos_neg {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {B : BilinForm ℝ W} {h : W} (hH : B.HasHodgeIndexAt h)
    (hW : 2 ≤ Module.finrank ℝ W) : ∃ u v : W, 0 < B u u ∧ B v v < 0 := by
  have hker : 1 ≤ Module.finrank ℝ (B.primitiveSubmodule h) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (B h)
    have hrange : Module.finrank ℝ (LinearMap.range (B h)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    rw [← primitiveSubmodule_def] at hrn
    omega
  have hne : B.primitiveSubmodule h ≠ ⊥ := fun hbot ↦ by simp [hbot] at hker
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨h, v, hH.self_pos, lt_of_le_of_ne (hH.nonpos_of_mem hv_mem)
    fun h0 ↦ hv_ne (hH.eq_zero_of_mem_of_norm_eq_zero hv_mem h0)⟩

/-- **Meyer's theorem over `ℤ`**: any bilinear form `B` on a finite free `ℤ`-module `M` of rank at
least `5` whose real extension `B.baseChange ℝ` is indefinite admits a nonzero **primitive**
isotropic vector `x : M`. -/
theorem exists_primitive_isotropic_of_five_le_finrank {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hM : 5 ≤ Module.finrank ℤ M)
    (hind : ∃ u v : ℝ ⊗[ℤ] M, 0 < B.baseChange ℝ u u ∧ B.baseChange ℝ v v < 0) :
    ∃ x : M, x ≠ 0 ∧ B x x = 0 ∧ ∀ (d : ℤ) (y : M), d • y = x → IsUnit d := by
  obtain ⟨u₀, v₀, hu₀, hv₀⟩ := (exists_pos_neg_iff_exists_pos_neg_baseChange_real B).mpr hind
  let Q : _root_.QuadraticForm ℚ (ℚ ⊗[ℤ] M) := (B.baseChange ℚ).toQuadraticMap
  let b := Module.Free.chooseBasis ℤ M
  have hfin : Module.finrank ℚ (ℚ ⊗[ℤ] M) = Module.finrank ℤ M := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℚ), Module.finrank_eq_card_basis b]
  obtain ⟨z, hz_ne, hz_eq⟩ := (not_anisotropic_iff_exists Q).mp
    (QuadraticForm.not_anisotropic_of_five_le_finrank_of_indefinite Q (hfin ▸ hM)
      ⟨(1 : ℚ) ⊗ₜ[ℤ] u₀, (1 : ℚ) ⊗ₜ[ℤ] v₀, by simpa [Q, baseChange_tmul] using hu₀,
        by simpa [Q, baseChange_tmul] using hv₀⟩)
  let q := fun i ↦ (b.baseChange ℚ).repr z i
  obtain ⟨D, k, hD_pos, hk⟩ := exists_mul_rat_eq_intCast q
  let x₀ : M := ∑ i, k i • b i
  have htmul : (1 : ℚ) ⊗ₜ[ℤ] x₀ = (D : ℚ) • z := by
    calc (1 : ℚ) ⊗ₜ[ℤ] x₀ = ∑ i, ((k i : ℤ) : ℚ) • (b.baseChange ℚ) i :=
          (sum_intCast_smul_baseChange b k).symm
      _ = ∑ i, ((D : ℚ) * q i) • (b.baseChange ℚ) i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hk i]
      _ = (D : ℚ) • ∑ i, q i • (b.baseChange ℚ) i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      _ = (D : ℚ) • z := by rw [(b.baseChange ℚ).sum_repr z]
  have hx₀_ne : x₀ ≠ 0 := fun hx0 ↦ hz_ne <| (smul_eq_zero.mp (by
    rw [← htmul, hx0, TensorProduct.tmul_zero])).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hx₀_eq : B x₀ x₀ = 0 := by
    have hQ0 : Q ((1 : ℚ) ⊗ₜ[ℤ] x₀) = 0 := by
      rw [htmul, QuadraticMap.map_smul, hz_eq, smul_zero]
    simpa [Q, baseChange_tmul] using hQ0
  obtain ⟨g, x, hg_pos, hgx, hx_ne, hx_prim⟩ := exists_primitive_smul_eq hx₀_ne
  refine ⟨x, hx_ne, ?_, hx_prim⟩
  have hgg : (g : ℤ) ^ 2 * B x x = 0 := by
    calc (g : ℤ) ^ 2 * B x x = B ((g : ℤ) • x) ((g : ℤ) • x) := by
          simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hgx, hx₀_eq]
  exact (mul_eq_zero.mp hgg).resolve_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg_pos.ne'))

/-- **Meyer's theorem over `ℤ` (Hodge-index form)**: any bilinear form `B` on a finite free
`ℤ`-module `M` of rank at least `5` whose real extension satisfies `HasHodgeIndexAt` admits a
nonzero primitive isotropic vector `x : M`. -/
theorem exists_primitive_isotropic_of_five_le_finrank_of_hasHodgeIndexAt {M : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M}
    (hM : 5 ≤ Module.finrank ℤ M) (hH : ∃ h : ℝ ⊗[ℤ] M, (B.baseChange ℝ).HasHodgeIndexAt h) :
    ∃ x : M, x ≠ 0 ∧ B x x = 0 ∧ ∀ (d : ℤ) (y : M), d • y = x → IsUnit d := by
  obtain ⟨_, hh⟩ := hH
  let b := Module.Free.chooseBasis ℤ M
  have hfin : Module.finrank ℝ (ℝ ⊗[ℤ] M) = Module.finrank ℤ M := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℝ), Module.finrank_eq_card_basis b]
  exact exists_primitive_isotropic_of_five_le_finrank hM (hh.exists_pos_neg (by omega))

end IntegralMeyer

section IndefinitePrimitiveNegative

private lemma exists_linearMap_apply_eq_one {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {w : M}
    (hw_prim : ∀ (d : ℤ) (y : M), d • y = w → IsUnit d) :
    ∃ ψ : M →ₗ[ℤ] ℤ, ψ w = 1 := by
  let b := Module.Free.chooseBasis ℤ M
  let I : Ideal ℤ := Ideal.span (Set.range fun i ↦ b.repr w i)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hdvd (i) : d ∣ b.repr w i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i, rfl⟩)
  let y : M := ∑ i, (b.repr w i / d) • b i
  have hdy : d • y = w := by
    apply b.repr.injective; ext i
    simp [y, map_sum, Finsupp.single_apply, Int.mul_ediv_cancel' (hdvd i)]
  have h1mem : (1 : ℤ) ∈ I := by
    obtain ⟨u, hu⟩ := (hw_prim d y hdy).exists_right_inv
    rw [← hu, mul_comm]; exact I.smul_mem u (Submodule.IsPrincipal.generator_mem I)
  change (1 : ℤ) ∈ Submodule.span ℤ (Set.range fun i ↦ b.repr w i) at h1mem
  rw [Submodule.mem_span_range_iff_exists_fun] at h1mem
  obtain ⟨c, hc⟩ := h1mem
  exact ⟨∑ i, c i • b.coord i, by simpa [smul_eq_mul, mul_comm] using hc⟩

/-- **Arbitrarily negative primitive vectors**: for any symmetric bilinear form `B` on a finite
free `ℤ`-module `M` of rank at least `2` representing a negative value (`∃ v : M, B v v < 0`),
and every integer `N : ℤ`, there exists a primitive vector `x : M` with `B x x ≤ -N`. -/
theorem exists_primitive_le_of_exists_neg {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    (hM : 2 ≤ Module.finrank ℤ M) (hneg : ∃ v : M, B v v < 0) (N : ℤ) :
    ∃ x : M, x ≠ 0 ∧ B x x ≤ -N ∧ ∀ (d : ℤ) (y : M), d • y = x → IsUnit d := by
  classical
  obtain ⟨v₀, hv₀⟩ := hneg
  obtain ⟨g, v₁, hg_pos, hgv, _, hv₁_prim⟩ :=
    exists_primitive_smul_eq (fun h0 ↦ by simp [h0] at hv₀ : v₀ ≠ 0)
  have hv₁_neg : B v₁ v₁ < 0 := by
    have hsq : (g : ℤ) ^ 2 * B v₁ v₁ = B v₀ v₀ := by
      calc (g : ℤ) ^ 2 * B v₁ v₁ = B ((g : ℤ) • v₁) ((g : ℤ) • v₁) := by
            simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]; ring
        _ = B v₀ v₀ := by rw [hgv]
    nlinarith [sq_pos_of_pos (Int.natCast_pos.mpr hg_pos)]
  obtain ⟨ψ, hψv⟩ := exists_linearMap_apply_eq_one hv₁_prim
  let b := Module.Free.chooseBasis ℤ M
  have hcard : 2 ≤ Fintype.card (Module.Free.ChooseBasisIndex ℤ M) := by
    simpa [← Module.finrank_eq_card_basis b] using hM
  obtain ⟨i₀, i₁, hi_ne⟩ := Fintype.one_lt_card_iff.mp
    (by omega : 1 < Fintype.card (Module.Free.ChooseBasisIndex ℤ M))
  let u_raw : M :=
    if b i₀ - ψ (b i₀) • v₁ ≠ 0 then b i₀ - ψ (b i₀) • v₁ else b i₁ - ψ (b i₁) • v₁
  have hu_raw_ne : u_raw ≠ 0 := by
    dsimp only [u_raw]
    split_ifs with h0
    · exact h0
    · rw [not_not, sub_eq_zero] at h0
      intro h1; rw [sub_eq_zero] at h1
      have h00 : (1 : ℤ) = ψ (b i₀) * b.repr v₁ i₀ := by
        simpa [smul_eq_mul] using congrArg (fun m ↦ b.repr m i₀) h0
      have hi₀ : (0 : ℤ) = ψ (b i₁) * b.repr v₁ i₀ := by
        simpa [hi_ne.symm, smul_eq_mul] using congrArg (fun m ↦ b.repr m i₀) h1
      have hi₁ : (0 : ℤ) = ψ (b i₀) * b.repr v₁ i₁ := by
        simpa [hi_ne, smul_eq_mul] using congrArg (fun m ↦ b.repr m i₁) h0
      have h11 : (1 : ℤ) = ψ (b i₁) * b.repr v₁ i₁ := by
        simpa [smul_eq_mul] using congrArg (fun m ↦ b.repr m i₁) h1
      nlinarith
  have hψu_raw : ψ u_raw = 0 := by dsimp only [u_raw]; split_ifs <;> simp [hψv]
  obtain ⟨g', u₁, hg'_pos, hgu, _, hu₁_prim⟩ := exists_primitive_smul_eq hu_raw_ne
  have hψu₁ : ψ u₁ = 0 := (mul_eq_zero.mp (by
    calc (g' : ℤ) * ψ u₁ = ψ ((g' : ℤ) • u₁) := by rw [LinearMap.map_smul_of_tower, smul_eq_mul]
      _ = 0 := by rw [hgu, hψu_raw])).resolve_left (Int.natCast_ne_zero.mpr hg'_pos.ne')
  obtain ⟨φ, hφu⟩ := exists_linearMap_apply_eq_one hu₁_prim
  let φ' : M →ₗ[ℤ] ℤ := φ - (φ v₁) • ψ
  let k : ℤ := |2 * B u₁ v₁| + |B u₁ u₁| + |N| + 1
  let x : M := u₁ + k • v₁
  have hφ'x : φ' x = 1 := by simp [x, φ', hψv, hφu, hψu₁]; ring
  refine ⟨x, fun hx0 ↦ by rw [hx0, map_zero] at hφ'x; exact one_ne_zero hφ'x.symm, ?_,
    fun d y hdy ↦ ?_⟩
  · have hBxx : B x x = B u₁ u₁ + 2 * k * B u₁ v₁ + k ^ 2 * B v₁ v₁ := by
      simp only [x, map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower,
        LinearMap.smul_apply, smul_eq_mul, hB.eq v₁ u₁]; ring
    have hk_ge1 : 1 ≤ k := by
      dsimp only [k]; linarith [abs_nonneg (2 * B u₁ v₁), abs_nonneg (B u₁ u₁), abs_nonneg N]
    have hk2 : k * |2 * B u₁ v₁| + k * |B u₁ u₁| + k * |N| + k = k ^ 2 := by
      calc k * |2 * B u₁ v₁| + k * |B u₁ u₁| + k * |N| + k
          = k * (|2 * B u₁ v₁| + |B u₁ u₁| + |N| + 1) := by ring
        _ = k ^ 2 := by rw [pow_two]
    have h1 : k ^ 2 * B v₁ v₁ ≤ -k ^ 2 := by nlinarith [show B v₁ v₁ ≤ -1 by omega]
    have h3 : 2 * k * B u₁ v₁ ≤ k * |2 * B u₁ v₁| := by
      rw [show 2 * k * B u₁ v₁ = k * (2 * B u₁ v₁) by ring]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    linarith [le_abs_self (B u₁ u₁), le_abs_self N,
      le_mul_of_one_le_left (abs_nonneg (B u₁ u₁)) hk_ge1,
      le_mul_of_one_le_left (abs_nonneg N) hk_ge1]
  · exact isUnit_iff_exists_inv.mpr ⟨φ' y, by
      calc d * φ' y = φ' (d • y) := by rw [LinearMap.map_smul_of_tower, smul_eq_mul]
        _ = 1 := by rw [hdy]; exact hφ'x⟩

/-- **Signature `(1, 1)` and higher indefinite rank-`≥ 2` primitive negative vectors**: for any
symmetric bilinear form `B` on a finite free `ℤ`-module `M` of rank at least `2` whose real
extension is indefinite, and every `N : ℤ`, there exists a primitive vector `x : M` with
`B x x ≤ -N`. -/
theorem exists_primitive_le_of_indefinite {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    (hM : 2 ≤ Module.finrank ℤ M)
    (hind : ∃ u v : ℝ ⊗[ℤ] M, 0 < B.baseChange ℝ u u ∧ B.baseChange ℝ v v < 0) (N : ℤ) :
    ∃ x : M, x ≠ 0 ∧ B x x ≤ -N ∧ ∀ (d : ℤ) (y : M), d • y = x → IsUnit d := by
  obtain ⟨_, v, _, hv⟩ := (exists_pos_neg_iff_exists_pos_neg_baseChange_real B).mpr hind
  exact exists_primitive_le_of_exists_neg hB hM ⟨v, hv⟩ N

/-- **Hodge-index arbitrarily negative primitive vectors**: for any symmetric bilinear form `B` on
a finite free `ℤ`-module `M` of rank at least `2` (in particular signature `(1, 1)` when rank is
`2`) whose real extension satisfies `HasHodgeIndexAt`, and every `N : ℤ`, there exists a primitive
vector `x : M` with `B x x ≤ -N`. -/
theorem exists_primitive_le_of_hasHodgeIndexAt {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    (hM : 2 ≤ Module.finrank ℤ M) (hH : ∃ h : ℝ ⊗[ℤ] M, (B.baseChange ℝ).HasHodgeIndexAt h)
    (N : ℤ) : ∃ x : M, x ≠ 0 ∧ B x x ≤ -N ∧ ∀ (d : ℤ) (y : M), d • y = x → IsUnit d := by
  obtain ⟨_, hh⟩ := hH
  let b := Module.Free.chooseBasis ℤ M
  have hfin : Module.finrank ℝ (ℝ ⊗[ℤ] M) = Module.finrank ℤ M := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℝ), Module.finrank_eq_card_basis b]
  exact exists_primitive_le_of_indefinite hB hM (hh.exists_pos_neg (by omega)) N

end IndefinitePrimitiveNegative

end LinearMap.BilinForm

end IntegralSection

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

namespace QuadraticForm

/-- Positive rank-`5` witness for Meyer's theorem over `ℚ`: `x₀² + x₁² + x₂² + x₃² - x₄²`. -/
def meyerRankFiveFormRat : _root_.QuadraticForm ℚ (Fin 5 → ℚ) :=
  weightedSumSquares ℚ ![1, 1, 1, 1, -1]

/-- Definitional unfolding of `QuadraticForm.meyerRankFiveFormRat`. -/
theorem meyerRankFiveFormRat_def :
    meyerRankFiveFormRat = weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1, -1] := (rfl)

/-- Coordinate evaluation of `QuadraticForm.meyerRankFiveFormRat`. -/
@[simp, grind =]
theorem meyerRankFiveFormRat_apply (x : Fin 5 → ℚ) :
    meyerRankFiveFormRat x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 4 ^ 2 := by
  simp only [meyerRankFiveFormRat, weightedSumSquares_apply, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, pow_two]
  norm_num [Fin.val_succ]; ring

/-- `meyerRankFiveFormRat` is nondegenerate. -/
theorem nondegenerate_meyerRankFiveFormRat : meyerRankFiveFormRat.Nondegenerate :=
  nondegenerate_weightedSumSquares fun i ↦ isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)

/-- `meyerRankFiveFormRat` is indefinite over `ℚ` (and hence over `ℝ`). -/
theorem indefinite_meyerRankFiveFormRat :
    ∃ u v : Fin 5 → ℚ, 0 < meyerRankFiveFormRat u ∧ meyerRankFiveFormRat v < 0 :=
  ⟨![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], by simp, by simp⟩

/-- `meyerRankFiveFormRat` is isotropic over `ℚ`. -/
theorem not_anisotropic_meyerRankFiveFormRat : ¬ meyerRankFiveFormRat.Anisotropic :=
  not_anisotropic_of_five_le_finrank_of_indefinite meyerRankFiveFormRat
    (by simp) indefinite_meyerRankFiveFormRat

/-- Sharpness counterexample for rank `4`: `⟨1, -2, 3, -6⟩` over `ℚ`, which is regular and
indefinite over `ℝ` yet anisotropic over `ℚ_3` and `ℚ`. -/
def sharpnessRankFourFormRat : _root_.QuadraticForm ℚ (Fin 4 → ℚ) :=
  weightedSumSquares ℚ ![1, -2, 3, -6]

/-- Definitional unfolding of `QuadraticForm.sharpnessRankFourFormRat`. -/
theorem sharpnessRankFourFormRat_def :
    sharpnessRankFourFormRat = weightedSumSquares ℚ ![(1 : ℚ), -2, 3, -6] := (rfl)

/-- Coordinate evaluation of `QuadraticForm.sharpnessRankFourFormRat`. -/
@[simp, grind =]
theorem sharpnessRankFourFormRat_apply (x : Fin 4 → ℚ) :
    sharpnessRankFourFormRat x = x 0 ^ 2 - 2 * x 1 ^ 2 + 3 * x 2 ^ 2 - 6 * x 3 ^ 2 := by
  simp only [sharpnessRankFourFormRat, weightedSumSquares_apply, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, pow_two]
  norm_num [Fin.val_succ]; ring

/-- `sharpnessRankFourFormRat` is nondegenerate. -/
theorem nondegenerate_sharpnessRankFourFormRat : sharpnessRankFourFormRat.Nondegenerate :=
  nondegenerate_weightedSumSquares fun i ↦ isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)

/-- `sharpnessRankFourFormRat` is indefinite over `ℚ`. -/
theorem indefinite_sharpnessRankFourFormRat :
    ∃ u v : Fin 4 → ℚ, 0 < sharpnessRankFourFormRat u ∧ sharpnessRankFourFormRat v < 0 :=
  ⟨![1, 0, 0, 0], ![0, 1, 0, 0], by simp, by simp⟩

/-- `sharpnessRankFourFormRat` is isotropic at the real place of `ℚ`. -/
theorem not_anisotropic_atRealPlace_sharpnessRankFourFormRat
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
    ¬ (sharpnessRankFourFormRat.atRealPlace w).Anisotropic := by
  intro _
  exact not_anisotropic_atRealPlace_of_exists_pos_neg indefinite_sharpnessRankFourFormRat w

/-- `sharpnessRankFourFormRat` is anisotropic at the finite place of `ℚ` above `3`, because it is
the norm form of the quaternion algebra `(2, -3)_3` whose Hilbert symbol is `(2/3) = -1`. -/
theorem anisotropic_sharpnessRankFourFormRat_atFinitePlace (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = 3) :
    (sharpnessRankFourFormRat.atFinitePlace v).Anisotropic := by
  obtain ⟨p, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
  simp only [Equiv.apply_symm_apply] at hv
  have hp3 : p = ⟨3, Nat.prime_three⟩ := Subtype.ext hv
  subst hp3
  let K := ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
    ⟨3, Nat.prime_three⟩).adicCompletion ℚ
  let _ : Algebra ℚ K := instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let a : Kˣ := Units.mk0 2 two_ne_zero
  let b : Kˣ := Units.mk0 (-3) (neg_ne_zero.mpr three_ne_zero)
  have hcoeff : (fun i : Fin 4 ↦ algebraMap ℚ K (![(1 : ℚ), -2, 3, -6] i)) =
      ![(1 : K), -(a : K), -(b : K), (a : K) * b] := by
    funext i; fin_cases i <;> simp [a, b]; ring
  let he := atFinitePlaceWeightedSumSquares
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩) ![(1 : ℚ), -2, 3, -6]
  have hani_eq : (sharpnessRankFourFormRat.atFinitePlace
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩)).Anisotropic ↔
      (weightedSumSquares K fun i ↦ algebraMap ℚ K (![(1 : ℚ), -2, 3, -6] i)).Anisotropic := by
    rw [sharpnessRankFourFormRat_def]
    refine ⟨fun h x hx ↦ he.symm.injective ?_, fun h x hx ↦ he.injective ?_⟩
    · simp only [map_zero]; exact h (he.symm x) (by rw [he.symm.map_app]; exact hx)
    · simp only [map_zero]; exact h (he x) (by rw [he.map_app]; exact hx)
  rw [hani_eq, hcoeff, ← (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares
      (a : K) (b : K)).anisotropic_iff, ← TauCeti.anisotropic_pfisterFormClass_two_iff a b,
    TauCeti.anisotropic_pfisterFormClass_two_iff_hilbertSymbol_eq_neg_one a b,
    ← hilbertSymbol_units_map_ringEquiv (padicCompletionRingEquiv ⟨3, Nat.prime_three⟩)]
  have hsymb := TauCeti.Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast
    (p := 3) (by decide) 0 1 (m := 2) (n := -1) (by norm_num) (by norm_num)
  have hleg : legendreSym 3 2 = -1 := (legendreSym.eq_neg_one_iff 3).mpr (by decide)
  simp only [hleg, pow_one, pow_zero, mul_one, zero_mul, one_mul] at hsymb
  rw [show Units.map (padicCompletionRingEquiv ⟨3, Nat.prime_three⟩ : K →* ℚ_[3]) a =
      Units.mk0 ((3 : ℚ_[3]) ^ 0 * (2 : ℤ)) (by norm_num) from by
      ext; simp [padicCompletionRingEquiv, a, map_ofNat],
    show Units.map (padicCompletionRingEquiv ⟨3, Nat.prime_three⟩ : K →* ℚ_[3]) b =
      Units.mk0 ((3 : ℚ_[3]) ^ 1 * (-1 : ℤ)) (by norm_num) from by
      ext; simp [padicCompletionRingEquiv, b, map_ofNat]]
  exact Units.ext (by simpa [pow_zero, pow_one, mul_one] using hsymb)

/-- `sharpnessRankFourFormRat` (`⟨1, -2, 3, -6⟩`) is anisotropic over `ℚ`, proving that the rank
bound `5 ≤ finrank` in Meyer's theorem is sharp. -/
theorem anisotropic_sharpnessRankFourFormRat : sharpnessRankFourFormRat.Anisotropic := by
  by_contra h
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
  exact ((isLocallyIsotropic_iff _).mp (isLocallyIsotropic_of_not_anisotropic _ h)).1 v
    (anisotropic_sharpnessRankFourFormRat_atFinitePlace v
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))

end QuadraticForm

namespace LinearMap.BilinForm

/-- Integral rank-`5` non-vacuity witness for Meyer's theorem: `lorentzForm ℤ 4` admits a nonzero
primitive isotropic vector. -/
theorem exists_primitive_isotropic_lorentzForm_four :
    ∃ x : ℤ × (Fin 4 → ℤ), x ≠ 0 ∧ lorentzForm ℤ 4 x x = 0 ∧
      ∀ (d : ℤ) (y : ℤ × (Fin 4 → ℤ)), d • y = x → IsUnit d :=
  exists_primitive_isotropic_of_five_le_finrank_of_hasHodgeIndexAt
    (by simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; norm_num)
    ⟨_, hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ 4⟩

/-- Integral rank-`2` signature-`(1, 1)` witness: `lorentzForm ℤ 1` admits primitive vectors of
arbitrarily negative norm `≤ -N` for every `N : ℤ`. -/
theorem exists_primitive_le_lorentzForm_one (N : ℤ) :
    ∃ x : ℤ × (Fin 1 → ℤ), x ≠ 0 ∧ lorentzForm ℤ 1 x x ≤ -N ∧
      ∀ (d : ℤ) (y : ℤ × (Fin 1 → ℤ)), d • y = x → IsUnit d :=
  exists_primitive_le_of_hasHodgeIndexAt (isSymm_lorentzForm ℤ 1)
    (by simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; norm_num)
    ⟨_, hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ 1⟩ N

end LinearMap.BilinForm

end Witnesses
