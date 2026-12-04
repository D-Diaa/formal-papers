module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.GradedSlice
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface

/-!
# Base Change, Weighted Factorization, and Slice Obstruction for Bivariate LFI Derivations

This module provides base change of LFI higher derivations on `MvPolynomial`, 2-vector kernel
descent over arbitrary field extensions (all characteristics), weighted homogeneous factor
extraction over algebraically closed fields, and the graded-slice obstruction forcing `q = 1`.

## Main declarations

* `Algebra.HigherDerivation.mvPolynomialBaseChange`
* `Algebra.HigherDerivation.isLFI_mvPolynomialBaseChange`
* `Algebra.HigherDerivation.exists_eq_algebraMap_of_mem_kerSubalgebra_baseChange`
* `Algebra.HigherDerivation.exists_mem_kerSubalgebra_linearComb_of_baseChange`
* `MvPolynomial.exists_weighted_factor_of_isWeightedHomogeneous`
* `MvPolynomial.weighted_ker_eq_pow_of_mem_ker`
* `MvPolynomial.coprime_weight_q_eq_one_of_mem_ker`
-/

@[expose] public section


namespace Algebra
namespace HigherDerivation

/-! ### 1. Base change of LFI higher derivations on `MvPolynomial` -/

section BaseChange

variable {K L σ : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- Base change of a locally finite higher `K`-derivation on `MvPolynomial σ K` to
`MvPolynomial σ L`. -/
noncomputable def mvPolynomialBaseChange
    (D : HigherDerivation K (MvPolynomial σ K)) (hLF : D.IsLocallyFinite) :
    HigherDerivation L (MvPolynomial σ L) :=
  ofPolyAlgHom (MvPolynomial.aeval fun i ↦
    Polynomial.map (MvPolynomial.map (algebraMap K L)) (D.expPolyHom hLF (MvPolynomial.X i)))

private lemma mvPolynomialBaseChange_exp_map
    (D : HigherDerivation K (MvPolynomial σ K)) (hLF : D.IsLocallyFinite)
    (p : MvPolynomial σ K) :
    MvPolynomial.aeval (R := L) (fun i ↦
      Polynomial.map (MvPolynomial.map (algebraMap K L)) (D.expPolyHom hLF (MvPolynomial.X i)))
      (MvPolynomial.map (algebraMap K L) p) =
    Polynomial.map (MvPolynomial.map (algebraMap K L)) (D.expPolyHom hLF p) := by
  let ι : MvPolynomial σ K →+* MvPolynomial σ L := MvPolynomial.map (algebraMap K L)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C]
    change MvPolynomial.aeval (R := L) _ (MvPolynomial.C (algebraMap K L a)) =
      Polynomial.map ι (D.expPolyHom hLF (algebraMap K (MvPolynomial σ K) a))
    rw [MvPolynomial.aeval_C, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply, Polynomial.map_C]
    simp [ι, MvPolynomial.algebraMap_eq]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.map_X, Polynomial.map_mul, ih, MvPolynomial.aeval_X]

/-- `mvPolynomialBaseChange` commutes with `MvPolynomial.map (algebraMap K L)`. -/
@[simp]
theorem mvPolynomialBaseChange_map
    (D : HigherDerivation K (MvPolynomial σ K)) (hLF : D.IsLocallyFinite)
    (n : ℕ) (p : MvPolynomial σ K) :
    (D.mvPolynomialBaseChange (L := L) hLF) n (MvPolynomial.map (algebraMap K L) p) =
      MvPolynomial.map (algebraMap K L) (D n p) := by
  rw [mvPolynomialBaseChange, ofPolyAlgHom_apply, mvPolynomialBaseChange_exp_map,
    Polynomial.coeff_map, D.coeff_expPolyHom hLF]

/-- Base change preserves `IsLFI` in arbitrary characteristic. -/
theorem isLFI_mvPolynomialBaseChange {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI) :
    (D.mvPolynomialBaseChange (L := L) hD.2.1).IsLFI := by
  let ι : MvPolynomial σ K →+* MvPolynomial σ L := MvPolynomial.map (algebraMap K L)
  let Φ : MvPolynomial σ L →ₐ[L] Polynomial (MvPolynomial σ L) :=
    MvPolynomial.aeval fun i ↦ Polynomial.map ι (D.expPolyHom hD.2.1 (MvPolynomial.X i))
  refine ⟨?_, isLocallyFinite_ofPolyAlgHom Φ, ?_⟩
  · refine isNormalized_ofPolyAlgHom Φ (MvPolynomial.algHom_ext fun i ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, MvPolynomial.aeval_X]
    change Polynomial.eval 0 (Polynomial.map ι (D.expPolyHom hD.2.1 (MvPolynomial.X i))) =
      MvPolynomial.X i
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, D.coeff_expPolyHom hD.2.1,
      hD.1.apply_zero, MvPolynomial.map_X]
  · refine isIterative_ofPolyAlgHom Φ (MvPolynomial.algHom_ext fun i ↦ ?_)
    simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
      AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_))
    change ((Polynomial.map Φ.toRingHom
      (Polynomial.map ι (D.expPolyHom hD.2.1 (MvPolynomial.X i)))).coeff j).coeff k =
      ((polyComulAlgHom (R := L)
        (Polynomial.map ι (D.expPolyHom hD.2.1 (MvPolynomial.X i)))).coeff j).coeff k
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_coeff_polyComulAlgHom,
      Polynomial.coeff_map, D.coeff_expPolyHom hD.2.1, D.coeff_expPolyHom hD.2.1]
    have hstep : Φ (ι (D j (MvPolynomial.X i))) =
        Polynomial.map ι (D.expPolyHom hD.2.1 (D j (MvPolynomial.X i))) :=
      mvPolynomialBaseChange_exp_map D hD.2.1 (D j (MvPolynomial.X i))
    change (Φ (ι (D j (MvPolynomial.X i)))).coeff k = _
    rw [hstep, Polynomial.coeff_map, D.coeff_expPolyHom hD.2.1, hD.2.2 k j, map_nsmul]

end BaseChange

section BaseChangeField

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Base change along a field extension preserves nontriviality of an LFI higher derivation. -/
theorem kerSubalgebra_ne_top_mvPolynomialBaseChange
    {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI)
    (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    (D.mvPolynomialBaseChange (L := L) hD.2.1).kerSubalgebra
      (isLFI_mvPolynomialBaseChange hD).1 ≠ ⊤ := by
  rw [kerSubalgebra_ne_top_iff] at hnt ⊢
  obtain ⟨n, hn, p, hp⟩ := hnt
  refine ⟨n, hn, MvPolynomial.map (algebraMap K L) p, ?_⟩
  rw [mvPolynomialBaseChange_map]
  intro h0
  exact hp (MvPolynomial.map_injective _ (algebraMap K L).injective (h0.trans (map_zero _).symm))

/-- `mvWeightedComp` commutes with scalar extension `MvPolynomial.map (algebraMap K L)`. -/
theorem mvWeightedComp_map (w : σ → ℕ) (d : ℤ) (p : MvPolynomial σ K) :
    mvWeightedComp w d (MvPolynomial.map (algebraMap K L) p) =
      MvPolynomial.map (algebraMap K L) (mvWeightedComp w d p) := by
  by_cases hd : 0 ≤ d
  · rw [mvWeightedComp_of_nonneg w hd, mvWeightedComp_of_nonneg w hd]
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs <;> simp
  · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd), mvWeightedComp_of_neg w (lt_of_not_ge hd)]
    simp

/-- Base change preserves weighted homogeneity with the same slope `M : ℚ`. -/
theorem isHomogeneousOfSlope_mvPolynomialBaseChange (w : σ → ℕ)
    {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (mvWeightedComp w) D M) :
    IsHomogeneousOfSlope (mvWeightedComp w) (D.mvPolynomialBaseChange (L := L) hD.2.1) M := by
  classical
  intro n d q hq
  by_cases hd : 0 ≤ d
  · have hq_sum : q = ∑ m ∈ q.support,
        q.coeff m • MvPolynomial.map (algebraMap K L) (MvPolynomial.monomial m (1 : K)) := by
      ext m
      rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ q.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne
          simp [MvPolynomial.coeff_monomial, hne]
        · intro hnot; exact absurd hm hnot
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun m' hm' ↦ ?_
        have hne : m' ≠ m := fun h ↦ hm (h ▸ hm')
        simp [MvPolynomial.coeff_monomial, hne]
    have hmon_hom : ∀ m ∈ q.support,
        mvWeightedComp w d (MvPolynomial.monomial m (1 : K)) = MvPolynomial.monomial m 1 := by
      intro m hm
      have hwm : Finsupp.weight w m = d.toNat := by
        have hc := congr_arg (fun p : MvPolynomial σ L ↦ p.coeff m) hq
        rw [mvWeightedComp_of_nonneg w hd, MvPolynomial.coeff_weightedHomogeneousComponent] at hc
        by_contra hne
        simp only [hne, ↓reduceIte] at hc
        exact MvPolynomial.mem_support_iff.mp hm hc.symm
      rw [mvWeightedComp_of_nonneg w hd]
      ext m'
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hm' : m' = m
      · subst hm'; simp [hwm]
      · split_ifs <;> simp [MvPolynomial.coeff_monomial, Ne.symm hm']
    rw [hq_sum, map_sum]
    constructor
    · intro k hk
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_smul, mvPolynomialBaseChange_map, map_smul, mvWeightedComp_map,
        (hHom n d _ (hmon_hom m hm)).1 k hk]
    · intro hni
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [map_smul, mvPolynomialBaseChange_map, (hHom n d _ (hmon_hom m hm)).2 hni,
        map_zero, smul_zero]
  · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)] at hq
    have hq0 : q = 0 := hq.symm
    rw [hq0, map_zero]
    exact ⟨fun _ _ ↦ map_zero _, fun _ ↦ rfl⟩

/-- **Scalar Descent for 2-Term Kernel Relations (all characteristics)**:
if `v₁ ∉ ker(D)` and `ι v₁ + C b * ι v₂ ∈ ker(D_L)`, then `b` lies in the image of `K` and
`v₁ + C b₀ * v₂ ∈ ker(D)`. -/
theorem exists_eq_algebraMap_of_mem_kerSubalgebra_baseChange
    {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI)
    {v₁ v₂ : MvPolynomial σ K} {b : L}
    (hv₁ : v₁ ∉ D.kerSubalgebra hD.1)
    (hmem : MvPolynomial.map (algebraMap K L) v₁ +
      MvPolynomial.C b * MvPolynomial.map (algebraMap K L) v₂ ∈
        (D.mvPolynomialBaseChange (L := L) hD.2.1).kerSubalgebra
          (isLFI_mvPolynomialBaseChange hD).1) :
    ∃ b₀ : K, algebraMap K L b₀ = b ∧ v₁ + MvPolynomial.C b₀ * v₂ ∈ D.kerSubalgebra hD.1 := by
  have hex_n : ∃ n ≥ 1, D n v₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv₁ (fun n hn ↦ hall n hn)
  obtain ⟨n, hn, hne⟩ := hex_n
  have hex_m : ∃ m, (D n v₁).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.ext _ _ fun m ↦ by simpa using hall m)
  obtain ⟨m, hm⟩ := hex_m
  let c₁ : K := (D n v₁).coeff m
  let c₂ : K := (D n v₂).coeff m
  have hzero := hmem n hn
  rw [map_add, MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul,
    mvPolynomialBaseChange_map, mvPolynomialBaseChange_map] at hzero
  have hcm := congr_arg (fun p : MvPolynomial σ L ↦ p.coeff m) hzero
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    smul_eq_mul, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcm
  have hc₁L : algebraMap K L c₁ ≠ 0 :=
    fun h0 ↦ hm ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    have : algebraMap K L c₁ = 0 := by simpa [c₁, c₂, h0] using hcm
    exact hc₁L this
  have hc₂L : algebraMap K L c₂ ≠ 0 :=
    fun h0 ↦ hc₂0 ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  refine ⟨-(c₁ / c₂), ?_, ?_⟩
  · apply mul_right_cancel₀ hc₂L
    rw [← map_mul, neg_mul, div_mul_cancel₀ _ hc₂0, map_neg]
    linear_combination -hcm
  · have hb_eq : b = algebraMap K L (-(c₁ / c₂)) := by
      apply mul_right_cancel₀ hc₂L
      rw [← map_mul, neg_mul, div_mul_cancel₀ _ hc₂0, map_neg]
      linear_combination hcm
    intro k hk
    have hk0 := hmem k hk
    rw [hb_eq, ← MvPolynomial.map_C (algebraMap K L), ← map_mul, ← map_add,
      mvPolynomialBaseChange_map] at hk0
    exact MvPolynomial.map_injective _ (algebraMap K L).injective (hk0.trans (map_zero _).symm)

/-- **2-Vector Kernel Base-Change Descent (all characteristics)**:
if a nonzero `L`-linear combination of `ι v₁, ι v₂` lies in `ker(D_L)`, then a nonzero `K`-linear
combination of `v₁, v₂` lies in `ker(D)`. -/
theorem exists_mem_kerSubalgebra_linearComb_of_baseChange
    {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI)
    {v₁ v₂ : MvPolynomial σ K} {a b : L} (hab : a ≠ 0 ∨ b ≠ 0)
    (hmem : MvPolynomial.C a * MvPolynomial.map (algebraMap K L) v₁ +
      MvPolynomial.C b * MvPolynomial.map (algebraMap K L) v₂ ∈
        (D.mvPolynomialBaseChange (L := L) hD.2.1).kerSubalgebra
          (isLFI_mvPolynomialBaseChange hD).1) :
    ∃ a₀ b₀ : K, (a₀ ≠ 0 ∨ b₀ ≠ 0) ∧
      MvPolynomial.C a₀ * v₁ + MvPolynomial.C b₀ * v₂ ∈ D.kerSubalgebra hD.1 := by
  by_cases hv₁ : v₁ ∈ D.kerSubalgebra hD.1
  · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using hv₁⟩
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      simp only [map_zero, zero_mul, map_one, one_mul, zero_add]
      intro n hn
      have h0 := hmem n hn
      simp only [ha, map_zero, zero_mul, zero_add, MvPolynomial.C_eq_algebraMap,
        ← Algebra.smul_def, map_smul, mvPolynomialBaseChange_map] at h0
      have h1 : MvPolynomial.map (algebraMap K L) (D n v₂) = 0 := by
        have := congr_arg (b⁻¹ • ·) h0
        simpa [smul_smul, inv_mul_cancel₀ hb] using this
      exact MvPolynomial.map_injective _ (algebraMap K L).injective (h1.trans (map_zero _).symm)
    · have hscaled : MvPolynomial.map (algebraMap K L) v₁ +
          MvPolynomial.C (a⁻¹ * b) * MvPolynomial.map (algebraMap K L) v₂ ∈
            (D.mvPolynomialBaseChange (L := L) hD.2.1).kerSubalgebra
              (isLFI_mvPolynomialBaseChange hD).1 := by
        have hC : MvPolynomial.C a⁻¹ ∈ (D.mvPolynomialBaseChange (L := L) hD.2.1).kerSubalgebra
            (isLFI_mvPolynomialBaseChange hD).1 :=
          Subalgebra.algebraMap_mem _ a⁻¹
        have hmul := Subalgebra.mul_mem _ hC hmem
        have heq : MvPolynomial.C a⁻¹ *
            (MvPolynomial.C a * MvPolynomial.map (algebraMap K L) v₁ +
              MvPolynomial.C b * MvPolynomial.map (algebraMap K L) v₂) =
            MvPolynomial.map (algebraMap K L) v₁ +
              MvPolynomial.C (a⁻¹ * b) * MvPolynomial.map (algebraMap K L) v₂ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ ha,
            map_one, one_mul]
        rwa [heq] at hmul
      obtain ⟨b₀, _, hb₀_mem⟩ :=
        exists_eq_algebraMap_of_mem_kerSubalgebra_baseChange hD hv₁ hscaled
      exact ⟨1, b₀, Or.inl one_ne_zero, by simpa using hb₀_mem⟩

end BaseChangeField

end HigherDerivation
end Algebra

/-! ### 2. Weighted homogeneous factorization and slice rigidity over algebraically closed fields -/

namespace MvPolynomial

open Algebra Algebra.HigherDerivation

section WeightedFactor

/-- Weight formula for `![q, p]` on `Fin 2 →₀ ℕ`. -/
theorem weight_fin2 (q p : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight ![q, p] m = m 0 * q + m 1 * p := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp [mul_comm]

/-- Decomposition of `m : Fin 2 →₀ ℕ` into its two coordinates. -/
theorem fin2_finsupp_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j <;> simp

/-- Monomial expansion in `MvPolynomial (Fin 2) R`. -/
private lemma monomial_fin2_eq {R : Type*} [CommRing R] (a b : ℕ) (c : R) :
    monomial (Finsupp.single 0 a + Finsupp.single 1 b) c =
      C c * (X 0 : MvPolynomial (Fin 2) R) ^ a * (X 1 : MvPolynomial (Fin 2) R) ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

/-- Divisibility by `X i` from positivity of the `i`-th exponent on the support. -/
theorem X_dvd_of_forall_pos {R : Type*} [CommRing R] (i : Fin 2)
    {g : MvPolynomial (Fin 2) R} (h : ∀ m ∈ g.support, 1 ≤ m i) : X i ∣ g := by
  classical
  refine ⟨∑ m ∈ g.support, monomial (m - Finsupp.single i 1) (g.coeff m), ?_⟩
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ g.support,
      X i * monomial (m - Finsupp.single i 1) (g.coeff m) = monomial m (g.coeff m) := by
    intro m hm
    rw [X, monomial_mul_monomial, one_mul]
    refine congr_arg (fun e ↦ monomial e (g.coeff m)) ?_
    ext j
    by_cases hji : j = i
    · subst hji; simp [Nat.add_sub_of_le (h m hm)]
    · simp [Finsupp.single_eq_of_ne hji]
  rw [Finset.sum_congr rfl hterm]
  exact g.as_sum

/-- Every positive-degree `(q, p)`-weighted homogeneous polynomial over an algebraically closed
field is divisible by `X 0`, `X 1`, or `X 0 ^ p - C μ * X 1 ^ q` (`μ ≠ 0`). -/
theorem exists_weighted_factor_of_isWeightedHomogeneous {L : Type*} [Field L] [IsAlgClosed L]
    {q p d : ℕ} (hq : 0 < q) (hp : 0 < p) (hcop : Nat.Coprime p q)
    {g : MvPolynomial (Fin 2) L}
    (hgh : g.IsWeightedHomogeneous ![q, p] d) (hd : 0 < d) :
    X 0 ∣ g ∨ X 1 ∣ g ∨ ∃ μ : L, μ ≠ 0 ∧ (X 0 ^ p - C μ * X 1 ^ q) ∣ g := by
  classical
  by_cases hX0 : X 0 ∣ g
  · exact Or.inl hX0
  by_cases hX1 : X 1 ∣ g
  · exact Or.inr (Or.inl hX1)
  refine Or.inr (Or.inr ?_)
  have hm0_ex : ∃ m ∈ g.support, m 0 = 0 := by
    by_contra hall
    push Not at hall
    exact hX0 (X_dvd_of_forall_pos 0 fun m hm ↦ Nat.pos_of_ne_zero (hall m hm))
  have hm1_ex : ∃ m ∈ g.support, m 1 = 0 := by
    by_contra hall
    push Not at hall
    exact hX1 (X_dvd_of_forall_pos 1 fun m hm ↦ Nat.pos_of_ne_zero (hall m hm))
  obtain ⟨m₀, hm₀, hm₀0⟩ := hm0_ex
  obtain ⟨m₁, hm₁, hm₁1⟩ := hm1_ex
  have hpdvd : p ∣ d := by
    have hw := hgh (mem_support_iff.mp hm₀)
    rw [weight_fin2, hm₀0, zero_mul, zero_add] at hw
    exact ⟨m₀ 1, by linarith⟩
  have hqdvd : q ∣ d := by
    have hw := hgh (mem_support_iff.mp hm₁)
    rw [weight_fin2, hm₁1, zero_mul, add_zero] at hw
    exact ⟨m₁ 0, by linarith⟩
  have hpqdvd : p * q ∣ d := hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  rcases hpqdvd with ⟨k, hk_eq⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk_eq
    omega
  have hm_form : ∀ m ∈ g.support, ∃ i ≤ k,
      m = Finsupp.single 0 (i * p) + Finsupp.single 1 ((k - i) * q) := by
    intro m hm
    have hw := hgh (mem_support_iff.mp hm)
    rw [weight_fin2, hk_eq] at hw
    have hp_m0 : p ∣ m 0 := by
      have h1 : p ∣ m 0 * q := ⟨k * q - m 1, by
        have hle : m 1 * p ≤ p * q * k := Nat.le_of_add_left_le (le_of_eq hw)
        have hle2 : m 1 ≤ k * q := by nlinarith
        zify [hle2] at hw ⊢; nlinarith⟩
      exact hcop.dvd_of_dvd_mul_right h1
    rcases hp_m0 with ⟨i, hi⟩
    have hi_le : i ≤ k := by
      have h1 : p * i * q ≤ p * q * k := by rw [← hi]; exact Nat.le_of_add_right_le (le_of_eq hw)
      have hpq : 0 < p * q := Nat.mul_pos hp hq
      nlinarith
    have hm1_eq : m 1 = (k - i) * q := by
      have : m 1 * p = (k - i) * q * p := by
        zify [hi_le] at hw hi ⊢; nlinarith
      exact Nat.eq_of_mul_eq_mul_right hp this
    refine ⟨i, hi_le, ?_⟩
    rw [fin2_finsupp_eq m, hi, hm1_eq, mul_comm p i]
  let P : Polynomial L := ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (g.coeff (Finsupp.single 0 (i * p) + Finsupp.single 1 ((k - i) * q))) *
      Polynomial.X ^ i
  have hP_coeff : ∀ i, P.coeff i = if i ≤ k then
      g.coeff (Finsupp.single 0 (i * p) + Finsupp.single 1 ((k - i) * q)) else 0 := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ≤ k
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hne]
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP_coeff 0]
    simp only [Nat.zero_le, ↓reduceIte, zero_mul, Nat.sub_zero]
    have hm₀_eq : m₀ = Finsupp.single 0 0 + Finsupp.single 1 (k * q) := by
      have hw := hgh (mem_support_iff.mp hm₀)
      rw [weight_fin2, hm₀0, zero_mul, zero_add, hk_eq] at hw
      have h1 : m₀ 1 = k * q := Nat.eq_of_mul_eq_mul_right hp (by linarith)
      rw [fin2_finsupp_eq m₀, hm₀0, h1]
    rw [← hm₀_eq]
    exact mem_support_iff.mp hm₀
  have hPk : P.coeff k ≠ 0 := by
    rw [hP_coeff k]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, zero_mul]
    have hm₁_eq : m₁ = Finsupp.single 0 (k * p) + Finsupp.single 1 0 := by
      have hw := hgh (mem_support_iff.mp hm₁)
      rw [weight_fin2, hm₁1, zero_mul, add_zero, hk_eq] at hw
      have h1 : m₁ 0 = k * p := Nat.eq_of_mul_eq_mul_right hq (by linarith)
      rw [fin2_finsupp_eq m₁, hm₁1, h1]
    rw [← hm₁_eq]
    exact mem_support_iff.mp hm₁
  have hP_deg : P.natDegree = k := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hPk)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [hP_coeff i]
    simp [show ¬ i ≤ k by omega]
  have hP_deg_ne : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root P hP_deg_ne
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [Polynomial.IsRoot.def, h0, ← Polynomial.coeff_zero_eq_eval_zero] at hμ_root
    exact hP0 hμ_root
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hμ_root
  have hQ0 : Q ≠ 0 := fun h0 ↦ hPk (by rw [hPQ, h0, mul_zero]; simp)
  have hQ_deg : Q.natDegree = k - 1 := by
    have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hQ0
    rw [← hPQ, hP_deg, Polynomial.natDegree_X_sub_C] at h1
    omega
  have hQ_coeff_k : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let A : MvPolynomial (Fin 2) L := X 0 ^ p
  let B : MvPolynomial (Fin 2) L := X 1 ^ q
  have hg_sum : g = ∑ i ∈ Finset.range (k + 1), C (P.coeff i) * A ^ i * B ^ (k - i) := by
    rw [g.as_sum]
    have hsub : g.support ⊆ (Finset.range (k + 1)).image
        (fun i ↦ Finsupp.single 0 (i * p) + Finsupp.single 1 ((k - i) * q)) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := hm_form m hm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [notMem_support_iff.mp hm])]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      simp only [hP_coeff i, hik, ↓reduceIte, monomial_fin2_eq]
      dsimp only [A, B]
      rw [← pow_mul, ← pow_mul, mul_comm p i, mul_comm q (k - i)]
    · intro i _ j _ heq
      have h0 := DFunLike.congr_fun heq 0
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
      exact Nat.eq_of_mul_eq_mul_right hp h0
  refine ⟨μ, hμ0, ∑ i ∈ Finset.range k, C (Q.coeff i) * A ^ i * B ^ (k - 1 - i), ?_⟩
  rw [hg_sum, sub_mul, Finset.mul_sum, Finset.mul_sum]
  have hS1 : ∑ i ∈ Finset.range k, A * (C (Q.coeff i) * A ^ i * B ^ (k - 1 - i)) =
      ∑ j ∈ Finset.range (k + 1),
        C (if j = 0 then 0 else Q.coeff (j - 1)) * A ^ j * B ^ (k - j) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : k - (i + 1) = k - 1 - i := by omega
    rw [hsub, pow_succ]
    ring
  have hS2 : ∑ i ∈ Finset.range k, C μ * B * (C (Q.coeff i) * A ^ i * B ^ (k - 1 - i)) =
      ∑ j ∈ Finset.range (k + 1), C (μ * Q.coeff j) * A ^ j * B ^ (k - j) := by
    rw [Finset.sum_range_succ, hQ_coeff_k, mul_zero, map_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hpow : B * B ^ (k - 1 - i) = B ^ (k - i) := by
      rw [← pow_succ']
      congr 1; omega
    rw [map_mul]
    calc C μ * B * (C (Q.coeff i) * A ^ i * B ^ (k - 1 - i))
        = C μ * C (Q.coeff i) * A ^ i * (B * B ^ (k - 1 - i)) := by ring
      _ = C μ * C (Q.coeff i) * A ^ i * B ^ (k - i) := by rw [hpow]
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj : P.coeff j = (if j = 0 then 0 else Q.coeff (j - 1)) - μ * Q.coeff j := by
    rw [hPQ, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases j with
    | zero => simp
    | succ j => simp
  rw [hcj, map_sub]
  ring

/-- A factor of a weighted homogeneous product by a nonzero homogeneous element is homogeneous. -/
theorem mvWeightedComp_of_mul_hom_left {K σ : Type*} [Field K] (w : σ → ℕ)
    {dy d : ℤ} {y c' : MvPolynomial σ K} (hy0 : y ≠ 0)
    (hyh : mvWeightedComp w dy y = y) (hmul : mvWeightedComp w d (y * c') = y * c') :
    mvWeightedComp w (d - dy) c' = c' := by
  obtain ⟨s, hs⟩ := mvWeightedComp_sum w c'
  have hzero : ∀ j : ℤ, j ≠ d - dy → mvWeightedComp w j c' = 0 := by
    intro j hj
    have h1 := comp_mul_hom (mvWeightedComp_idem w) (mvWeightedComp_orth w)
      (mvWeightedComp_sum w) (mvWeightedComp_mul w) hyh j c'
    rw [mul_comm c' y] at h1
    have h2 : mvWeightedComp w (j + dy) (y * c') = 0 := by
      rw [← hmul, mvWeightedComp_orth w (j + dy) d (y * c') (by omega)]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hy0
  have hsum_eq : c' = mvWeightedComp w (d - dy) c' := by
    by_cases hmem : d - dy ∈ s
    · conv_lhs => rw [hs]
      refine Finset.sum_eq_single (d - dy) ?_ ?_
      · intro j _ hj; exact hzero j hj
      · intro hnot; exact absurd hmem hnot
    · have hc0 : c' = 0 := by
        rw [hs]
        exact Finset.sum_eq_zero fun j hj ↦ hzero j (fun heq ↦ hmem (heq ▸ hj))
      rw [hc0, map_zero]
  exact hsum_eq.symm

/-- If `y = X 0 ^ p - C μ * X 1 ^ q` (`μ ≠ 0`, `Nat.Coprime p q`) lies in the kernel of a
nontrivial `(q, p)`-homogeneous LFI higher derivation over an algebraically closed field, then
every nonzero homogeneous kernel element is a scalar multiple of a power of `y`. -/
theorem weighted_ker_eq_pow_of_mem_ker {L : Type*} [Field L] [IsAlgClosed L]
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (hcop : Nat.Coprime p q)
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    {μ : L} (hμ0 : μ ≠ 0)
    (hy_ker : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1) :
    let y : MvPolynomial (Fin 2) L := X 0 ^ p - C μ * X 1 ^ q
    ∀ (d : ℤ) (c : MvPolynomial (Fin 2) L), c ≠ 0 → mvWeightedComp ![q, p] d c = c →
      c ∈ D.kerSubalgebra hD.1 → ∃ (c₀ : L) (k : ℕ), c = C c₀ * y ^ k := by
  intro y
  have hX0_not : (X 0 : MvPolynomial (Fin 2) L) ∉ D.kerSubalgebra hD.1 := by
    intro h0
    have hX1q : X 1 ^ q ∈ D.kerSubalgebra hD.1 := by
      have h1 : C μ * X 1 ^ q = X 0 ^ p - y := by dsimp only [y]; ring
      have h2 : C μ * X 1 ^ q ∈ D.kerSubalgebra hD.1 := by
        rw [h1]; exact Subalgebra.sub_mem _ (Subalgebra.pow_mem _ h0 p) hy_ker
      have h3 := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem (D.kerSubalgebra hD.1) μ⁻¹) h2
      have h4 : algebraMap L (MvPolynomial (Fin 2) L) μ⁻¹ * (C μ * X 1 ^ q) = X 1 ^ q := by
        rw [← C_eq_algebraMap, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ0, map_one, one_mul]
      rwa [h4] at h3
    have hX1 : (X 1 : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1 := by
      have hpow : (X 1 : MvPolynomial (Fin 2) L) * X 1 ^ (q - 1) = X 1 ^ q := by
        rw [← pow_succ']; congr 1; omega
      rw [← hpow] at hX1q
      exact ((hD.mul_mem_kerSubalgebra_iff (X_ne_zero 1) (pow_ne_zero _ (X_ne_zero 1))).mp hX1q).1
    apply hD_nt
    rw [_root_.eq_top_iff]
    intro r _
    suffices ∀ p : MvPolynomial (Fin 2) L, p ∈ D.kerSubalgebra hD.1 from this r
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add a b iha ihb => exact Subalgebra.add_mem _ iha ihb
    | mul_X a i iha =>
      fin_cases i
      · exact Subalgebra.mul_mem _ iha h0
      · exact Subalgebra.mul_mem _ iha hX1
  have hX1_not : (X 1 : MvPolynomial (Fin 2) L) ∉ D.kerSubalgebra hD.1 := by
    intro h1
    have hX0p : X 0 ^ p ∈ D.kerSubalgebra hD.1 := by
      have h2 : X 0 ^ p = y + C μ * X 1 ^ q := by dsimp only [y]; ring
      rw [h2]
      exact Subalgebra.add_mem _ hy_ker
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ μ) (Subalgebra.pow_mem _ h1 q))
    have hX0 : (X 0 : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1 := by
      have hpow : (X 0 : MvPolynomial (Fin 2) L) * X 0 ^ (p - 1) = X 0 ^ p := by
        rw [← pow_succ']; congr 1; omega
      rw [← hpow] at hX0p
      exact ((hD.mul_mem_kerSubalgebra_iff (X_ne_zero 0) (pow_ne_zero _ (X_ne_zero 0))).mp hX0p).1
    exact hX0_not hX0
  have hy_hom : mvWeightedComp ![q, p] ((p * q : ℕ) : ℤ) y = y := by
    rw [mvWeightedComp_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
    have h1 : (X 0 ^ p : MvPolynomial (Fin 2) L).IsWeightedHomogeneous ![q, p] (p * q) := by
      have hX0 := isWeightedHomogeneous_X (R := L) ![q, p] (0 : Fin 2)
      simpa using hX0.pow p
    have h2 : (C μ * X 1 ^ q : MvPolynomial (Fin 2) L).IsWeightedHomogeneous ![q, p] (p * q) := by
      have hX1 := isWeightedHomogeneous_X (R := L) ![q, p] (1 : Fin 2)
      have hpow := hX1.pow q
      have hmul := (isWeightedHomogeneous_C ![q, p] μ).mul hpow
      simpa [mul_comm] using hmul
    exact (h1.sub h2).weightedHomogeneousComponent_same
  have hy_ne : y ≠ 0 := by
    intro h0
    have hc := congr_arg (fun r : MvPolynomial (Fin 2) L ↦ r.coeff (Finsupp.single 0 p)) h0
    have hX0p : (X 0 ^ p : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 p) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp
    have hX1q : (C μ * X 1 ^ q : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 p) = 0 := by
      rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 0 p := by
        intro heq
        have := DFunLike.congr_fun heq 0
        simp at this
        omega
      simp [hne]
    simp [y, hX0p, hX1q] at hc
  -- Strong induction on n = d.toNat
  have hind : ∀ (n : ℕ) (c : MvPolynomial (Fin 2) L), c ≠ 0 →
      mvWeightedComp ![q, p] (n : ℤ) c = c → c ∈ D.kerSubalgebra hD.1 →
      ∃ (c₀ : L) (k : ℕ), c = C c₀ * y ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc0 hch hcK
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hc_wh : c.IsWeightedHomogeneous ![q, p] 0 := by
          rw [← hch, Nat.cast_zero, mvWeightedComp_of_nonneg _ le_rfl]
          exact weightedHomogeneousComponent_isWeightedHomogeneous 0 c
        refine ⟨c.coeff 0, 0, ?_⟩
        rw [pow_zero, mul_one]
        ext m
        rw [coeff_C]
        by_cases hm : m = 0
        · subst hm; simp
        · simp only [Ne.symm hm, ↓reduceIte]
          by_contra hcm
          have hw := hc_wh hcm
          rw [weight_fin2] at hw
          have hm0 : m 0 = 0 := by nlinarith
          have hm1 : m 1 = 0 := by nlinarith
          exact hm (by rw [fin2_finsupp_eq m, hm0, hm1]; simp)
      · have hc_wh : c.IsWeightedHomogeneous ![q, p] n := by
          rw [← hch, mvWeightedComp_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
          exact weightedHomogeneousComponent_isWeightedHomogeneous n c
        rcases exists_weighted_factor_of_isWeightedHomogeneous hq hp hcop hc_wh hn_pos with
          ⟨c', rfl⟩ | ⟨c', rfl⟩ | ⟨μ', hμ'0, c', rfl⟩
        · have hc'0 : c' ≠ 0 := right_ne_zero_of_mul hc0
          exact absurd ((hD.mul_mem_kerSubalgebra_iff (X_ne_zero 0) hc'0).mp hcK).1 hX0_not
        · have hc'0 : c' ≠ 0 := right_ne_zero_of_mul hc0
          exact absurd ((hD.mul_mem_kerSubalgebra_iff (X_ne_zero 1) hc'0).mp hcK).1 hX1_not
        · have hc'0 : c' ≠ 0 := right_ne_zero_of_mul hc0
          have hf0 : (X 0 ^ p - C μ' * X 1 ^ q : MvPolynomial (Fin 2) L) ≠ 0 :=
            left_ne_zero_of_mul hc0
          have hmem := (hD.mul_mem_kerSubalgebra_iff hf0 hc'0).mp hcK
          have hμ'_eq : μ' = μ := by
            by_contra hne
            have hdiff : C (μ - μ') * X 1 ^ q ∈ D.kerSubalgebra hD.1 := by
              have h1 : C (μ - μ') * X 1 ^ q = (X 0 ^ p - C μ' * X 1 ^ q) - y := by
                dsimp only [y]; rw [map_sub]; ring
              rw [h1]; exact Subalgebra.sub_mem _ hmem.1 hy_ker
            have hX1q : X 1 ^ q ∈ D.kerSubalgebra hD.1 := by
              have hsc := Subalgebra.mul_mem _
                (Subalgebra.algebraMap_mem (D.kerSubalgebra hD.1) (μ - μ')⁻¹) hdiff
              have h1 : algebraMap L (MvPolynomial (Fin 2) L) (μ - μ')⁻¹ *
                  (C (μ - μ') * X 1 ^ q) = X 1 ^ q := by
                rw [← C_eq_algebraMap, ← mul_assoc, ← map_mul,
                  inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one, one_mul]
              rwa [h1] at hsc
            have hpow : (X 1 : MvPolynomial (Fin 2) L) * X 1 ^ (q - 1) = X 1 ^ q := by
              rw [← pow_succ']; congr 1; omega
            rw [← hpow] at hX1q
            exact hX1_not ((hD.mul_mem_kerSubalgebra_iff (X_ne_zero 1)
              (pow_ne_zero _ (X_ne_zero 1))).mp hX1q).1
          subst hμ'_eq
          have hc'_hom := mvWeightedComp_of_mul_hom_left ![q, p] hy_ne hy_hom hch
          have hnn : 0 ≤ ((n : ℤ) - ((p * q : ℕ) : ℤ)) := by
            by_contra hneg
            rw [mvWeightedComp_of_neg _ (lt_of_not_ge hneg)] at hc'_hom
            exact hc'0 hc'_hom.symm
          have hlt : (((n : ℤ) - ((p * q : ℕ) : ℤ))).toNat < n := by
            have hpq : 0 < p * q := Nat.mul_pos hp hq
            omega
          have hcast : (((((n : ℤ) - ((p * q : ℕ) : ℤ)).toNat : ℕ) : ℤ)) =
              (n : ℤ) - ((p * q : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
          rw [← hcast] at hc'_hom
          obtain ⟨c₀, k, rfl⟩ := ih _ hlt c' hc'0 hc'_hom hmem.2
          exact ⟨c₀, k + 1, by rw [pow_succ]; ring⟩
  intro d c hc0 hch hcK
  have hd : 0 ≤ d := by
    by_contra hneg
    rw [mvWeightedComp_of_neg _ (lt_of_not_ge hneg)] at hch
    exact hc0 hch.symm
  have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  rw [← hd_eq] at hch
  exact hind d.toNat c hc0 hch hcK

private lemma coprime_weight_slice_contradiction
    {L : Type*} [Field L] {R' : Type*} [CommRing R'] [Algebra L R']
    (E : Subalgebra L R') [Field E] {q p : ℕ} (hq2 : 2 ≤ q) (hqp : q < p)
    (yU : R'ˣ) (w_s : ℤ) (s' : R') (φ : MvPolynomial (Fin 2) L →ₐ[L] R')
    {μ : L} (hyU_eq : (yU : R') = φ (X 0 ^ p - C μ * X 1 ^ q))
    (hμE : φ (C μ) ∈ E)
    (hgcd : Int.gcd ((p * q : ℕ) : ℤ) w_s = 1)
    (haeval_inj : Function.Injective (Polynomial.aeval (R := E)
      (((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (p * q))))
    {e₀ e₁ : ℤ} {k₀ k₁ : ℕ} {P₀ P₁ : Polynomial E}
    (he₀_deg : e₀ * ((p * q : ℕ) : ℤ) + (k₀ : ℤ) * w_s = (q : ℤ))
    (he₁_deg : e₁ * ((p * q : ℕ) : ℤ) + (k₁ : ℤ) * w_s = (p : ℤ))
    (hX0_eq : φ (X 0) = ((yU ^ e₀ : R'ˣ) : R') * s' ^ k₀ *
      Polynomial.aeval (R := E) (((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (p * q)) P₀)
    (hX1_eq : φ (X 1) = ((yU ^ e₁ : R'ˣ) : R') * s' ^ k₁ *
      Polynomial.aeval (R := E) (((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (p * q)) P₁) :
    False := by
  have hq : 0 < q := by omega
  have hp : 0 < p := by omega
  let dy : ℤ := ((p * q : ℕ) : ℤ)
  let t : R' := ((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (p * q)
  have hcop_dy : IsCoprime dy w_s := by
    have h := Int.gcd_eq_gcd_ab dy w_s
    rw [hgcd] at h
    push_cast at h
    exact ⟨Int.gcdA dy w_s, Int.gcdB dy w_s, by linarith⟩
  have hq_dvd_k₀ : q ∣ k₀ := by
    have hdvd : dy ∣ ((p : ℤ) * (k₀ : ℤ)) * w_s :=
      ⟨1 - (p : ℤ) * e₀, by
        dsimp only [dy]; push_cast at he₀_deg ⊢; linear_combination (p : ℤ) * he₀_deg⟩
    have hdvd2 : dy ∣ (p : ℤ) * (k₀ : ℤ) :=
      hcop_dy.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd)
    have hnat : p * q ∣ p * k₀ := Int.ofNat_dvd.mp (by simpa [dy] using hdvd2)
    exact (Nat.mul_dvd_mul_iff_left hp).mp hnat
  rcases hq_dvd_k₀ with ⟨m₀, hm₀_eq⟩
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0, mul_zero] at hm₀_eq
    rw [hm₀_eq] at he₀_deg
    have h1 : (e₀ * (p : ℤ)) * (q : ℤ) = 1 * (q : ℤ) := by
      push_cast at he₀_deg; linarith
    have he0p : e₀ * (p : ℤ) = 1 := mul_right_cancel₀ (by positivity : (q : ℤ) ≠ 0) h1
    have hp1 : p ∣ 1 := Int.ofNat_dvd.mp ⟨e₀, by push_cast; linarith⟩
    have := Nat.le_of_dvd one_pos hp1
    omega
  have he₀_rel : (p : ℤ) * e₀ + (m₀ : ℤ) * w_s = 1 := by
    have h1 : ((p : ℤ) * e₀ + (m₀ : ℤ) * w_s) * (q : ℤ) = 1 * (q : ℤ) := by
      rw [hm₀_eq] at he₀_deg; push_cast at he₀_deg; linarith
    exact mul_right_cancel₀ (by positivity : (q : ℤ) ≠ 0) h1
  have hp_dvd_k₁ : p ∣ k₁ := by
    have hdvd : dy ∣ ((q : ℤ) * (k₁ : ℤ)) * w_s :=
      ⟨1 - (q : ℤ) * e₁, by
        dsimp only [dy]; push_cast at he₁_deg ⊢; linear_combination (q : ℤ) * he₁_deg⟩
    have hdvd2 : dy ∣ (q : ℤ) * (k₁ : ℤ) :=
      hcop_dy.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd)
    have hnat : q * p ∣ q * k₁ := by
      have : ((q * p : ℕ) : ℤ) ∣ ((q * k₁ : ℕ) : ℤ) := by
        have hdy' : dy = ((q * p : ℕ) : ℤ) := by dsimp only [dy]; push_cast; ring
        simpa [hdy'] using hdvd2
      exact Int.ofNat_dvd.mp this
    exact (Nat.mul_dvd_mul_iff_left hq).mp hnat
  rcases hp_dvd_k₁ with ⟨m₁, hm₁_eq⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    rw [hm0, mul_zero] at hm₁_eq
    rw [hm₁_eq] at he₁_deg
    have h1 : (e₁ * (q : ℤ)) * (p : ℤ) = 1 * (p : ℤ) := by
      push_cast at he₁_deg; linarith
    have he1q : e₁ * (q : ℤ) = 1 := mul_right_cancel₀ (by positivity : (p : ℤ) ≠ 0) h1
    have hq1 : q ∣ 1 := Int.ofNat_dvd.mp ⟨e₁, by push_cast; linarith⟩
    have := Nat.le_of_dvd one_pos hq1
    omega
  have he₁_rel : (q : ℤ) * e₁ + (m₁ : ℤ) * w_s = 1 := by
    have h1 : ((q : ℤ) * e₁ + (m₁ : ℤ) * w_s) * (p : ℤ) = 1 * (p : ℤ) := by
      rw [hm₁_eq] at he₁_deg; push_cast at he₁_deg; linarith
    exact mul_right_cancel₀ (by positivity : (p : ℤ) ≠ 0) h1
  have hX0_pow : (φ (X 0)) ^ p =
      (yU : R') * Polynomial.aeval (R := E) t (Polynomial.X ^ m₀ * P₀ ^ p) := by
    rw [hX0_eq, mul_pow, mul_pow, ← pow_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X]
    have hpow_s : s' ^ (k₀ * p) = (s' ^ (p * q)) ^ m₀ := by
      rw [← pow_mul, hm₀_eq]; congr 1; ring
    rw [hpow_s]
    have hzpow : ((yU ^ e₀ : R'ˣ) : R') ^ p =
        (yU : R') * (((yU ^ (-w_s) : R'ˣ) : R') ^ m₀) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [show (yU : R'ˣ) * yU ^ (-w_s * (m₀ : ℤ)) =
          yU ^ (1 : ℤ) * yU ^ (-w_s * (m₀ : ℤ)) by simp, ← zpow_add]
      congr 2; linarith
    rw [hzpow]; dsimp only [t]; rw [mul_pow]; ring
  have hX1_pow : (φ (X 1)) ^ q =
      (yU : R') * Polynomial.aeval (R := E) t (Polynomial.X ^ m₁ * P₁ ^ q) := by
    rw [hX1_eq, mul_pow, mul_pow, ← pow_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X]
    have hpow_s : s' ^ (k₁ * q) = (s' ^ (p * q)) ^ m₁ := by
      rw [← pow_mul, hm₁_eq]; congr 1; ring
    rw [hpow_s]
    have hzpow : ((yU ^ e₁ : R'ˣ) : R') ^ q =
        (yU : R') * (((yU ^ (-w_s) : R'ˣ) : R') ^ m₁) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [show (yU : R'ˣ) * yU ^ (-w_s * (m₁ : ℤ)) =
          yU ^ (1 : ℤ) * yU ^ (-w_s * (m₁ : ℤ)) by simp, ← zpow_add]
      congr 2; linarith
    rw [hzpow]; dsimp only [t]; rw [mul_pow]; ring
  let μE : E := ⟨φ (C μ), hμE⟩
  have hy_rel : (yU : R') =
      (yU : R') * Polynomial.aeval (R := E) t
        (Polynomial.X ^ m₀ * P₀ ^ p - Polynomial.C μE * (Polynomial.X ^ m₁ * P₁ ^ q)) := by
    have h1 : φ (X 0 ^ p - C μ * X 1 ^ q) = (φ (X 0)) ^ p - φ (C μ) * (φ (X 1)) ^ q := by
      rw [map_sub, map_mul, map_pow, map_pow]
    conv_lhs => rw [hyU_eq, h1, hX0_pow, hX1_pow]
    conv_rhs => rw [map_sub, map_mul (Polynomial.aeval t) (Polynomial.C μE), Polynomial.aeval_C]
    change _ = (yU : R') * (_ - (μE : R') * _)
    dsimp only [μE]
    ring
  have haeval_eq : Polynomial.aeval (R := E) t (1 : Polynomial E) =
      Polynomial.aeval (R := E) t
        (Polynomial.X ^ m₀ * P₀ ^ p - Polynomial.C μE * (Polynomial.X ^ m₁ * P₁ ^ q)) := by
    rw [map_one]
    have hmul : ((yU⁻¹ : R'ˣ) : R') * (yU : R') = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (1 : R') = ((yU⁻¹ : R'ˣ) : R') * (yU : R') := hmul.symm
      _ = ((yU⁻¹ : R'ˣ) : R') * ((yU : R') * _) := by rw [← hy_rel]
      _ = (((yU⁻¹ : R'ˣ) : R') * (yU : R')) * _ := by rw [mul_assoc]
      _ = _ := by rw [hmul, one_mul]
  have hpoly_eq := haeval_inj haeval_eq
  have heval0 := congr_arg (Polynomial.eval (0 : E)) hpoly_eq
  simp only [Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, zero_pow (by omega : m₀ ≠ 0),
    zero_pow (by omega : m₁ ≠ 0), zero_mul, mul_zero, sub_zero] at heval0
  exact one_ne_zero heval0

/-- **Slice Obstruction (`q = 1`)**: if `0 < q < p`, `Nat.Coprime p q`, and
`X 0 ^ p - C μ * X 1 ^ q` (`μ ≠ 0`) lies in the kernel of a nontrivial `(q, p)`-homogeneous LFI
higher derivation over an algebraically closed field, then `q = 1`. -/
theorem coprime_weight_q_eq_one_of_mem_ker {L : Type*} [Field L] [IsAlgClosed L]
    {q p : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (mvWeightedComp ![q, p]) D M)
    {μ : L} (hμ0 : μ ≠ 0)
    (hy_ker : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1) :
    q = 1 := by
  by_contra hq_ne
  have hq2 : 2 ≤ q := by omega
  have hp : 0 < p := by omega
  let w : Fin 2 → ℕ := ![q, p]
  let y : MvPolynomial (Fin 2) L := X 0 ^ p - C μ * X 1 ^ q
  let dy : ℤ := ((p * q : ℕ) : ℤ)
  have hdy_pos : 0 < dy := by dsimp only [dy]; positivity
  have hy_ne : y ≠ 0 := by
    intro h0
    have hc := congr_arg (fun r : MvPolynomial (Fin 2) L ↦ r.coeff (Finsupp.single 0 p)) h0
    have hX0p : (X 0 ^ p : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 p) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp
    have hX1q : (C μ * X 1 ^ q : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 p) = 0 := by
      rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 0 p := by
        intro heq; have := DFunLike.congr_fun heq 0; simp at this; omega
      simp [hne]
    simp [y, hX0p, hX1q] at hc
  have hX0_hom : mvWeightedComp w (q : ℤ) (X 0 : MvPolynomial (Fin 2) L) = X 0 := by
    rw [mvWeightedComp_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
    exact (isWeightedHomogeneous_X (R := L) w 0).weightedHomogeneousComponent_same
  have hX1_hom : mvWeightedComp w (p : ℤ) (X 1 : MvPolynomial (Fin 2) L) = X 1 := by
    rw [mvWeightedComp_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
    exact (isWeightedHomogeneous_X (R := L) w 1).weightedHomogeneousComponent_same
  have hy_hom : mvWeightedComp w dy y = y := by
    rw [mvWeightedComp_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
    have h1 : (X 0 ^ p : MvPolynomial (Fin 2) L).IsWeightedHomogeneous w (p * q) := by
      simpa [w] using (isWeightedHomogeneous_X (R := L) w 0).pow p
    have h2 : (C μ * X 1 ^ q : MvPolynomial (Fin 2) L).IsWeightedHomogeneous w (p * q) := by
      have h := (isWeightedHomogeneous_C w μ).mul ((isWeightedHomogeneous_X (R := L) w 1).pow q)
      simpa [w, mul_comm] using h
    exact (h1.sub h2).weightedHomogeneousComponent_same
  have hker_hom : ∀ (d : ℤ) (c : MvPolynomial (Fin 2) L), c ≠ 0 → mvWeightedComp w d c = c →
      c ∈ D.kerSubalgebra hD.1 →
      ∃ (b₀ : MvPolynomial (Fin 2) L) (k : ℕ), b₀ ∈ D.kerSubalgebra hD.1 ∧
        mvWeightedComp w 0 b₀ = b₀ ∧ c = b₀ * y ^ k := by
    intro d c hc0 hch hcK
    obtain ⟨c₀, k, rfl⟩ := weighted_ker_eq_pow_of_mem_ker hq hp hcop hD hD_nt hμ0 hy_ker d c
      hc0 hch hcK
    refine ⟨C c₀, k, Subalgebra.algebraMap_mem _ c₀, ?_, rfl⟩
    rw [mvWeightedComp_of_nonneg _ le_rfl]
    exact (isWeightedHomogeneous_C w c₀).weightedHomogeneousComponent_same
  obtain ⟨E, hFieldE, yU, w_s, _, s', _, _, hyU_eq, hE_of_deg0, _, hdvd_deg, hcop_part⟩ :=
    graded_slice_structure (mvWeightedComp w) (mvWeightedComp_idem w) (mvWeightedComp_orth w)
      (mvWeightedComp_sum w) (mvWeightedComp_one w) (mvWeightedComp_mul w) hD hD_nt hHom
      y dy hy_ne hdy_pos hy_hom hy_ker hker_hom
  have hgcd : Int.gcd dy w_s = 1 := by
    have hd_q : ((Int.gcd dy w_s : ℕ) : ℤ) ∣ (q : ℤ) :=
      hdvd_deg (q : ℤ) (X 0) (X_ne_zero 0) hX0_hom
    have hd_p : ((Int.gcd dy w_s : ℕ) : ℤ) ∣ (p : ℤ) :=
      hdvd_deg (p : ℤ) (X 1) (X_ne_zero 1) hX1_hom
    have hq_nat : Int.gcd dy w_s ∣ q := Int.ofNat_dvd.mp hd_q
    have hp_nat : Int.gcd dy w_s ∣ p := Int.ofNat_dvd.mp hd_p
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_nat hq_nat)
  obtain ⟨haeval_inj, hnormal, _⟩ := hcop_part hgcd
  have hdy_toNat : dy.toNat = p * q := Int.toNat_natCast (p * q)
  rw [hdy_toNat] at haeval_inj hnormal
  obtain ⟨e₀, k₀, P₀, _, he₀_deg, hX0_eq⟩ := hnormal (q : ℤ) (X 0) hX0_hom
  obtain ⟨e₁, k₁, P₁, _, he₁_deg, hX1_eq⟩ := hnormal (p : ℤ) (X 1) hX1_hom
  have hμE : algebraMap (MvPolynomial (Fin 2) L) _ (C μ) ∈ E :=
    hE_of_deg0 (C μ) (Subalgebra.algebraMap_mem _ μ) (by
      rw [mvWeightedComp_of_nonneg _ le_rfl]
      exact (isWeightedHomogeneous_C w μ).weightedHomogeneousComponent_same)
  exact @coprime_weight_slice_contradiction _ _ _ _ _ E hFieldE _ _ hq2 hqp yU w_s s'
    (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) _) μ hyU_eq hμE hgcd haeval_inj
    _ _ _ _ _ _ he₀_deg he₁_deg hX0_eq hX1_eq

end WeightedFactor

end MvPolynomial
