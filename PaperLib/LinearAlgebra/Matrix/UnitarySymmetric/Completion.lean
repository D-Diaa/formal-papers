module

public import PaperLib.LinearAlgebra.Matrix.UnitarySymmetric.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complex Unitary Symmetric Vector Alignment and Basis Extension

Basis-extension constructions for mapping unit vectors and pairs of unit vectors with equal inner
product by unitary matrices, constructive proof that any two unit vectors in
`EuclideanSpace ℂ ι` are linked by a complex unitary symmetric matrix (`S ∈ Matrix.unitaryGroup ι ℂ`
with `Sᵀ = S`), specializations to `Fin (N + 1)` and `Unit ⊕ ι` (including prescribed first-column
realizations), the bilinear reciprocity law for unitary symmetric matrices, and a `Fin 3`
sharpness witness separating `U(3)` from unitary symmetric maps on orthonormal pairs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Matrix.exists_unitaryGroup_mulVec_eq`: every pair of unit vectors in
  `EuclideanSpace ℂ ι` is mapped to one another by a unitary matrix.
- `PaperLib.Matrix.exists_unitaryGroup_mulVec_pair_eq`: every pair of orthonormal pairs in
  `EuclideanSpace ℂ ι` is mapped simultaneously by a unitary matrix.
- `PaperLib.Matrix.exists_unitaryGroup_mulVec_eq_of_inner_eq`: every pair of linearly independent
  unit-vector pairs with equal inner product is mapped simultaneously by a unitary matrix.
- `PaperLib.Matrix.exists_isUnitarySymm_mulVec_eq`: every pair of unit vectors in
  `EuclideanSpace ℂ ι` is mapped to one another by a complex unitary symmetric matrix.
- `PaperLib.Matrix.exists_isUnitarySymm_mulVec_fin_succ`,
  `PaperLib.Matrix.exists_isUnitarySymm_mulVec_unit_sum`,
  `PaperLib.Matrix.exists_isUnitarySymm_headEntry_tailCol_eq`,
  `PaperLib.Matrix.exists_isUnitarySymm_colBlock_eq`: `Fin (N + 1)` and `Unit ⊕ ι` vector-alignment
  specializations and prescribed first-column unitary symmetric completions.
- `PaperLib.Matrix.IsUnitarySymm.dotProduct_mulVec_eq`: bilinear reciprocity law
  `x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) = (S *ᵥ x.ofLp) ⬝ᵥ y.ofLp`.
- `PaperLib.Matrix.exists_orthonormal_pair_unitary_not_isUnitarySymm_fin_three`: `Fin 3` sharpness
  witness showing an orthonormal pair mapped by a unitary matrix that cannot be mapped by any
  unitary symmetric matrix.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI `10.1017/cbo9780511840371`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Unitary Vector and Pair Mapping via Orthonormal Basis Extension -/

section UnitaryExtension

section Helpers

private lemma nonempty_of_euclidean_norm_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hu0 : u = 0 := Subsingleton.elim u 0
  rw [hu0, norm_zero] at hu
  exact zero_ne_one hu

private lemma exists_pair_ne_of_orthonormal_pair {ι : Type*} [Fintype ι]
    {u₁ u₂ : EuclideanSpace ℂ ι} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℂ = 0) :
    ∃ i₁ i₂ : ι, i₁ ≠ i₂ := by
  let f : Fin 2 → EuclideanSpace ℂ ι := ![u₁, u₂]
  have hf : Orthonormal ℂ f := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [f, hu₁, hu₂]
    · fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hu₁₂
      · exact inner_eq_zero_symm.mp hu₁₂
      · exact False.elim (hij rfl)
  have hcard : 2 ≤ Fintype.card ι := by
    simpa [finrank_euclideanSpace] using hf.linearIndependent.fintype_card_le_finrank
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_pair_ne ι

private lemma gramSchmidt_pair_norm_sq {ι : Type*} [Fintype ι]
    {u₁ u₂ : EuclideanSpace ℂ ι} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖u₂ - ⟪u₁, u₂⟫_ℂ • u₁‖ ^ 2 = 1 - ‖⟪u₁, u₂⟫_ℂ‖ ^ 2 := by
  let q : ℂ := ⟪u₁, u₂⟫_ℂ
  have hinner : ⟪u₂, q • u₁⟫_ℂ = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : ⟪u₂, u₁⟫_ℂ = star q := by
      rw [Complex.star_def]
      exact (inner_conj_symm (𝕜 := ℂ) u₂ u₁).symm
    rw [inner_smul_right, hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_q : ‖q • u₁‖ = ‖q‖ := by
    rw [norm_smul, hu₁, mul_one]
  have hre : RCLike.re ((‖q‖ ^ 2 : ℝ) : ℂ) = ‖q‖ ^ 2 := by
    rw [RCLike.re_to_complex, Complex.ofReal_re]
  rw [norm_sub_sq (𝕜 := ℂ) u₂ (q • u₁), hu₂, hnorm_q, hinner, hre]
  ring

private lemma gramSchmidt_pair_inner_zero {ι : Type*} [Fintype ι]
    {u₁ u₂ : EuclideanSpace ℂ ι} (hu₁ : ‖u₁‖ = 1) :
    ⟪u₁, u₂ - ⟪u₁, u₂⟫_ℂ • u₁⟫_ℂ = 0 := by
  have hu11 : ⟪u₁, u₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₁]
    simp
  rw [inner_sub_right, inner_smul_right, hu11, mul_one, sub_self]

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_unitaryGroup_mulVec_of_orthonormalBasis
    (bu bv : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∃ Q : Matrix ι ι ℂ, Q ∈ unitaryGroup ι ℂ ∧ ∀ i : ι, Q *ᵥ (bu i).ofLp = (bv i).ofLp := by
  let L : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := bu.equiv bv (Equiv.refl ι)
  obtain ⟨⟨Q, hQ⟩, hQL⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective L
  refine ⟨Q, hQ, fun i ↦ ?_⟩
  have hi : UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩ (bu i) = L (bu i) := by rw [hQL]
  rw [UnitaryGroup.toLinearIsometryEquiv_apply] at hi
  have hL : L (bu i) = bv i := by simp [L]
  rw [hL] at hi
  exact congrArg WithLp.ofLp hi

/-- Every two unit vectors in `EuclideanSpace ℂ ι` are mapped to one another by a unitary matrix
`Q ∈ unitaryGroup ι ℂ`. -/
theorem exists_unitaryGroup_mulVec_eq {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : Matrix ι ι ℂ, Q ∈ unitaryGroup ι ℂ ∧ Q *ᵥ u.ofLp = v.ofLp := by
  obtain ⟨i₀⟩ := nonempty_of_euclidean_norm_eq_one hu
  let s : Set ι := {i₀}
  let fu : ι → EuclideanSpace ℂ ι := fun _ ↦ u
  let fv : ι → EuclideanSpace ℂ ι := fun _ ↦ v
  have hfu : Orthonormal ℂ (s.domRestrict fu) := by
    refine ⟨fun _ ↦ hu, fun a b hab ↦ False.elim ?_⟩
    have ha : (a : ι) = i₀ := Set.mem_singleton_iff.mp a.2
    have hb : (b : ι) = i₀ := Set.mem_singleton_iff.mp b.2
    exact hab (Subtype.ext (ha.trans hb.symm))
  have hfv : Orthonormal ℂ (s.domRestrict fv) := by
    refine ⟨fun _ ↦ hv, fun a b hab ↦ False.elim ?_⟩
    have ha : (a : ι) = i₀ := Set.mem_singleton_iff.mp a.2
    have hb : (b : ι) = i₀ := Set.mem_singleton_iff.mp b.2
    exact hab (Subtype.ext (ha.trans hb.symm))
  obtain ⟨bu, hbu⟩ := hfu.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  obtain ⟨bv, hbv⟩ := hfv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  obtain ⟨Q, hQ, hQmap⟩ := exists_unitaryGroup_mulVec_of_orthonormalBasis bu bv
  refine ⟨Q, hQ, ?_⟩
  have hbu0 : bu i₀ = u := hbu i₀ (Set.mem_singleton i₀)
  have hbv0 : bv i₀ = v := hbv i₀ (Set.mem_singleton i₀)
  simpa [hbu0, hbv0] using hQmap i₀

/-- Every two orthonormal pairs `(u₁, u₂)` and `(v₁, v₂)` in `EuclideanSpace ℂ ι` can be mapped
simultaneously by a unitary matrix `Q ∈ unitaryGroup ι ℂ`. -/
theorem exists_unitaryGroup_mulVec_pair_eq {u₁ u₂ v₁ v₂ : EuclideanSpace ℂ ι}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℂ = 0)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) :
    ∃ Q : Matrix ι ι ℂ, Q ∈ unitaryGroup ι ℂ ∧
      Q *ᵥ u₁.ofLp = v₁.ofLp ∧ Q *ᵥ u₂.ofLp = v₂.ofLp := by
  obtain ⟨i₁, i₂, hi₁₂⟩ := exists_pair_ne_of_orthonormal_pair hu₁ hu₂ hu₁₂
  let s : Set ι := {i₁, i₂}
  let fu : ι → EuclideanSpace ℂ ι := fun i ↦ if i = i₁ then u₁ else u₂
  let fv : ι → EuclideanSpace ℂ ι := fun i ↦ if i = i₁ then v₁ else v₂
  have hfu : Orthonormal ℂ (s.domRestrict fu) := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases a.2 with ha | ha
      · simp [fu, ha, hu₁]
      · have hne : (a : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp ha]; exact hi₁₂.symm
        simp [fu, hne, hu₂]
    · have hab' : (a : ι) ≠ (b : ι) := fun h ↦ hab (Subtype.ext h)
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact False.elim (hab' (by rw [ha, Set.mem_singleton_iff.mp hb]))
      · have hb' : (b : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp hb]; exact hi₁₂.symm
        simpa [fu, ha, hb'] using hu₁₂
      · have ha' : (a : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp ha]; exact hi₁₂.symm
        simpa [fu, ha', Set.mem_singleton_iff.mp hb] using inner_eq_zero_symm.mp hu₁₂
      · exact False.elim (hab' (by rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]))
  have hfv : Orthonormal ℂ (s.domRestrict fv) := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases a.2 with ha | ha
      · simp [fv, ha, hv₁]
      · have hne : (a : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp ha]; exact hi₁₂.symm
        simp [fv, hne, hv₂]
    · have hab' : (a : ι) ≠ (b : ι) := fun h ↦ hab (Subtype.ext h)
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact False.elim (hab' (by rw [ha, Set.mem_singleton_iff.mp hb]))
      · have hb' : (b : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp hb]; exact hi₁₂.symm
        simpa [fv, ha, hb'] using hv₁₂
      · have ha' : (a : ι) ≠ i₁ := by rw [Set.mem_singleton_iff.mp ha]; exact hi₁₂.symm
        simpa [fv, ha', Set.mem_singleton_iff.mp hb] using inner_eq_zero_symm.mp hv₁₂
      · exact False.elim (hab' (by rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]))
  obtain ⟨bu, hbu⟩ := hfu.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  obtain ⟨bv, hbv⟩ := hfv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  obtain ⟨Q, hQ, hQmap⟩ := exists_unitaryGroup_mulVec_of_orthonormalBasis bu bv
  have hbu1 : bu i₁ = u₁ := by
    simpa [fu] using hbu i₁ (Set.mem_insert i₁ {i₂})
  have hbu2 : bu i₂ = u₂ := by
    simpa [fu, hi₁₂.symm] using hbu i₂ (Set.mem_insert_of_mem i₁ (Set.mem_singleton i₂))
  have hbv1 : bv i₁ = v₁ := by
    simpa [fv] using hbv i₁ (Set.mem_insert i₁ {i₂})
  have hbv2 : bv i₂ = v₂ := by
    simpa [fv, hi₁₂.symm] using hbv i₂ (Set.mem_insert_of_mem i₁ (Set.mem_singleton i₂))
  refine ⟨Q, hQ, ?_, ?_⟩
  · simpa [hbu1, hbv1] using hQmap i₁
  · simpa [hbu2, hbv2] using hQmap i₂

/-- Every two pairs of linearly independent unit vectors `(u₁, u₂)` and `(v₁, v₂)` in
`EuclideanSpace ℂ ι` with equal inner product `⟪u₁, u₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ` (`‖⟪u₁, u₂⟫_ℂ‖ < 1`)
can be mapped simultaneously by a unitary matrix `Q ∈ unitaryGroup ι ℂ`. -/
theorem exists_unitaryGroup_mulVec_eq_of_inner_eq {u₁ u₂ v₁ v₂ : EuclideanSpace ℂ ι}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hinner : ⟪u₁, u₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ) (hlt : ‖⟪u₁, u₂⟫_ℂ‖ < 1) :
    ∃ Q : Matrix ι ι ℂ, Q ∈ unitaryGroup ι ℂ ∧
      Q *ᵥ u₁.ofLp = v₁.ofLp ∧ Q *ᵥ u₂.ofLp = v₂.ofLp := by
  let q : ℂ := ⟪u₁, u₂⟫_ℂ
  have hq : q = ⟪v₁, v₂⟫_ℂ := hinner
  have hs_pos : 0 < 1 - ‖q‖ ^ 2 := by
    have hsq : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
    linarith
  let s : ℝ := Real.sqrt (1 - ‖q‖ ^ 2)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs_pos
  have hs_ne : s ≠ 0 := hs0.ne'
  let u₂' : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • (u₂ - q • u₁)
  let v₂' : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • (v₂ - q • v₁)
  have hu₂'_norm : ‖u₂'‖ = 1 := by
    have hsub : ‖u₂ - q • u₁‖ = s := by
      refine (sq_eq_sq₀ (norm_nonneg _) hs0.le).mp ?_
      rw [gramSchmidt_pair_norm_sq hu₁ hu₂, Real.sq_sqrt hs_pos.le]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), hsub,
      inv_mul_cancel₀ hs_ne]
  have hv₂'_norm : ‖v₂'‖ = 1 := by
    have hsub : ‖v₂ - q • v₁‖ = s := by
      refine (sq_eq_sq₀ (norm_nonneg _) hs0.le).mp ?_
      rw [hq, gramSchmidt_pair_norm_sq hv₁ hv₂, ← hq, Real.sq_sqrt hs_pos.le]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), hsub,
      inv_mul_cancel₀ hs_ne]
  have hu₁₂' : ⟪u₁, u₂'⟫_ℂ = 0 := by
    rw [inner_smul_right, gramSchmidt_pair_inner_zero hu₁, mul_zero]
  have hv₁₂' : ⟪v₁, v₂'⟫_ℂ = 0 := by
    rw [inner_smul_right, hq, gramSchmidt_pair_inner_zero hv₁, mul_zero]
  obtain ⟨Q, hQ, hQ1, hQ2'⟩ :=
    exists_unitaryGroup_mulVec_pair_eq hu₁ hu₂'_norm hu₁₂' hv₁ hv₂'_norm hv₁₂'
  refine ⟨Q, hQ, hQ1, ?_⟩
  have hu₂_decomp : u₂ = q • u₁ + (s : ℂ) • u₂' := by
    have hs_cancel : (s : ℂ) • u₂' = u₂ - q • u₁ := by
      dsimp [u₂']
      rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    rw [hs_cancel]
    abel
  have hv₂_decomp : v₂ = q • v₁ + (s : ℂ) • v₂' := by
    have hs_cancel : (s : ℂ) • v₂' = v₂ - q • v₁ := by
      dsimp [v₂']
      rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    rw [hs_cancel]
    abel
  have hu₂_ofLp : u₂.ofLp = q • u₁.ofLp + (s : ℂ) • u₂'.ofLp := congrArg WithLp.ofLp hu₂_decomp
  have hv₂_ofLp : v₂.ofLp = q • v₁.ofLp + (s : ℂ) • v₂'.ofLp := congrArg WithLp.ofLp hv₂_decomp
  rw [hu₂_ofLp, mulVec_add, mulVec_smul, mulVec_smul, hQ1, hQ2', ← hv₂_ofLp]

end UnitaryExtension

/-! ### 2. Unitary Symmetric Vector Alignment and Block Specializations -/

section UnitarySymmCompletion

section ConjHelpers

private def conjVec {ι : Type*} (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (star ∘ x.ofLp)

@[simp]
private lemma conjVec_apply {ι : Type*} (x : EuclideanSpace ℂ ι) (i : ι) :
    conjVec x i = star (x i) :=
  rfl

private lemma ofLp_conjVec {ι : Type*} (x : EuclideanSpace ℂ ι) :
    (conjVec x).ofLp = star ∘ x.ofLp :=
  rfl

private lemma norm_conjVec {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖conjVec x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [conjVec_apply]

private lemma conjVec_single_one {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    conjVec (EuclideanSpace.single i₀ (1 : ℂ)) = EuclideanSpace.single i₀ (1 : ℂ) := by
  ext i
  rw [conjVec_apply]
  by_cases hi : i = i₀
  · simp [hi]
  · simp [hi]

private lemma conjVec_smul {ι : Type*} (c : ℂ) (x : EuclideanSpace ℂ ι) :
    conjVec (c • x) = (star c) • conjVec x := by
  ext i
  simp [conjVec_apply, star_mul']

private lemma exists_unit_sqrt_phase (c : ℂ) (hc : ‖c‖ = 1) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d * d = c := by
  let d : ℂ := Complex.exp (((Complex.arg c / 2 : ℝ) : ℂ) * Complex.I)
  refine ⟨d, Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_add]
  have hsum : (((Complex.arg c / 2 : ℝ) : ℂ) * Complex.I +
      ((Complex.arg c / 2 : ℝ) : ℂ) * Complex.I) = (Complex.arg c : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsum]
  have hpolar := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

private lemma exists_pair_ne_of_inner_conj_lt_one {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hlt : ‖⟪y, conjVec x⟫_ℂ‖ < 1) :
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ := by
  obtain ⟨i₀⟩ := nonempty_of_euclidean_norm_eq_one hy
  by_contra hnone
  push Not at hnone
  have hsub : Subsingleton ι := ⟨hnone⟩
  have hu : Unique ι := uniqueOfSubsingleton i₀
  have hny : ‖y default‖ = 1 := by
    have hy2 := EuclideanSpace.norm_sq_eq y
    rw [hy, one_pow, Fintype.sum_unique] at hy2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hy2.symm
  have hnx : ‖x default‖ = 1 := by
    have hx2 := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fintype.sum_unique] at hx2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hx2.symm
  have hinner : ‖⟪y, conjVec x⟫_ℂ‖ = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply, conjVec_apply,
      norm_mul, norm_star, RCLike.norm_conj, hny, hnx, mul_one]
  linarith

end ConjHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma transpose_mulVec_of_unitaryGroup_mulVec_conj {Q : Matrix ι ι ℂ}
    (hQ : Q ∈ unitaryGroup ι ℂ) {u v : EuclideanSpace ℂ ι}
    (hQu : Q *ᵥ (conjVec u).ofLp = (conjVec v).ofLp) :
    Qᵀ *ᵥ v.ofLp = u.ofLp := by
  have hQhQ : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQh : Qᴴ *ᵥ (conjVec v).ofLp = (conjVec u).ofLp := by
    rw [← hQu, mulVec_mulVec, hQhQ, one_mulVec]
  ext i
  have hi := congrArg star (congrFun hQh i)
  have hmap : star ((Qᴴ *ᵥ (conjVec v).ofLp) i) = (Qᵀ *ᵥ v.ofLp) i := by
    simp [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul']
  rw [hmap] at hi
  simpa [ofLp_conjVec] using hi

/-- Every two unit vectors `x, y : EuclideanSpace ℂ ι` are mapped to one another by a complex
unitary symmetric matrix `S` (`IsUnitarySymm S ∧ S *ᵥ x.ofLp = y.ofLp`). -/
theorem exists_isUnitarySymm_mulVec_eq {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ S : Matrix ι ι ℂ, IsUnitarySymm S ∧ S *ᵥ x.ofLp = y.ofLp := by
  let xConj : EuclideanSpace ℂ ι := conjVec x
  have hxConj_norm : ‖xConj‖ = 1 := by rw [norm_conjVec, hx]
  have hcs : ‖⟪y, xConj⟫_ℂ‖ ≤ 1 := by
    simpa [hy, hxConj_norm] using norm_inner_le_norm y xConj
  rcases eq_or_lt_of_le hcs with heq | hlt
  · have hxConj_ne : xConj ≠ 0 := fun h0 ↦ by simp [h0] at hxConj_norm
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
    have hcs' : ‖⟪xConj, y⟫_ℂ‖ = ‖xConj‖ * ‖y‖ := by
      rw [← inner_conj_symm (𝕜 := ℂ) xConj y, RCLike.norm_conj, heq, hxConj_norm, hy, mul_one]
    obtain ⟨c, _, hyc⟩ := (norm_inner_eq_norm_iff hxConj_ne hy_ne).mp hcs'
    have hc_norm : ‖c‖ = 1 := by
      have hyn : ‖c • xConj‖ = 1 := by rw [← hyc, hy]
      rwa [norm_smul, hxConj_norm, mul_one] at hyn
    obtain ⟨d, hd_norm, hd_sq⟩ := exists_unit_sqrt_phase c hc_norm
    obtain ⟨i₀⟩ := nonempty_of_euclidean_norm_eq_one hx
    let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ (1 : ℂ)
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 i₀
    have hdx_norm : ‖d • xConj‖ = 1 := by rw [norm_smul, hd_norm, hxConj_norm, mul_one]
    obtain ⟨Q, hQ, hQe⟩ := exists_unitaryGroup_mulVec_eq he₀_norm hdx_norm
    have hQconj : Q *ᵥ (conjVec e₀).ofLp = (conjVec ((star d) • x)).ofLp := by
      rw [conjVec_single_one, conjVec_smul, star_star]
      exact hQe
    have hQT : Qᵀ *ᵥ ((star d) • x).ofLp = e₀.ofLp :=
      transpose_mulVec_of_unitaryGroup_mulVec_conj hQ hQconj
    have hd_mul_star : d * star d = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd_norm]
      simp
    have hQTx : Qᵀ *ᵥ x.ofLp = (d • e₀).ofLp := by
      have h1 : (star d) • (Qᵀ *ᵥ x.ofLp) = e₀.ofLp := by
        simpa [mulVec_smul] using hQT
      calc
        Qᵀ *ᵥ x.ofLp = (d * star d) • (Qᵀ *ᵥ x.ofLp) := by rw [hd_mul_star, one_smul]
        _ = d • ((star d) • (Qᵀ *ᵥ x.ofLp)) := mul_smul d (star d) (Qᵀ *ᵥ x.ofLp)
        _ = d • e₀.ofLp := by rw [h1]
    refine ⟨Q * Qᵀ, isUnitarySymm_mul_transpose_self hQ, ?_⟩
    rw [← mulVec_mulVec, hQTx]
    calc
      Q *ᵥ (d • e₀.ofLp) = d • (Q *ᵥ e₀.ofLp) := mulVec_smul Q d e₀.ofLp
      _ = d • (d • xConj).ofLp := by rw [hQe]
      _ = ((d * d) • xConj).ofLp := by simp [mul_smul]
      _ = (c • xConj).ofLp := by rw [hd_sq]
      _ = y.ofLp := by rw [← hyc]
  · obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne_of_inner_conj_lt_one hx hy hlt
    let p : ℂ := star ⟪y, xConj⟫_ℂ
    let r : ℝ := ‖p‖
    have hr_nonneg : 0 ≤ r := norm_nonneg p
    have hr_lt : r < 1 := by simpa [p, r, xConj] using hlt
    let u : ℂ := if p = 0 then 1 else p / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      split_ifs with hp
      · simp
      · have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hp
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nonneg,
          show ‖p‖ = r from rfl, div_self hr_ne]
    have hru : (r : ℂ) * u = p := by
      by_cases hp : p = 0
      · simp [u, r, hp]
      · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
        simp [u, hp, mul_div_cancel₀ _ hr_ne]
    obtain ⟨v, hv_norm, hv_sq⟩ := exists_unit_sqrt_phase u hu_norm
    let a : ℝ := Real.sqrt ((1 + r) / 2)
    let b : ℝ := Real.sqrt ((1 - r) / 2)
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ (1 : ℂ)
    let e₁ : EuclideanSpace ℂ ι := EuclideanSpace.single i₁ (1 : ℂ)
    let w : EuclideanSpace ℂ ι := (v * (a : ℂ)) • e₀ + (v * Complex.I * (b : ℂ)) • e₁
    have hw_apply_0 : w i₀ = v * (a : ℂ) := by
      simp [w, e₀, e₁, hi₀₁]
    have hw_apply_1 : w i₁ = v * Complex.I * (b : ℂ) := by
      simp [w, e₀, e₁, hi₀₁.symm]
    have hw_apply_other (i : ι) (hi0 : i ≠ i₀) (hi1 : i ≠ i₁) : w i = 0 := by
      simp [w, e₀, e₁, hi0, hi1]
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsplit : ∑ i : ι, ‖w i‖ ^ 2 = ‖w i₀‖ ^ 2 + ‖w i₁‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖w i‖ ^ 2) (Finset.mem_univ i₀)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ ‖w i‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
        have hzero : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖w i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hw_apply_other i hi0 hi1]
        rw [hzero, add_zero]
      rw [hsplit, hw_apply_0, hw_apply_1, norm_mul, norm_mul, norm_mul, hv_norm,
        Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha_nonneg, Real.norm_of_nonneg hb_nonneg]
      simp only [one_mul]
      linarith [ha_sq, hb_sq]
    have hw_norm : ‖w‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hw_norm_sq
    have hwConj_norm : ‖conjVec w‖ = 1 := by rw [norm_conjVec, hw_norm]
    have hw_inner : ⟪w, conjVec w⟫_ℂ = ⟪y, xConj⟫_ℂ := by
      have hsum : ∑ i : ι, w i * w i = (v * (a : ℂ)) ^ 2 + (v * Complex.I * (b : ℂ)) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ w i * w i) (Finset.mem_univ i₀)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ w i * w i)
          (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
        have hzero : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, w i * w i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hw_apply_other i hi0 hi1]
        rw [hzero, add_zero, hw_apply_0, hw_apply_1]
        ring
      have hsq_diff : (v * (a : ℂ)) ^ 2 + (v * Complex.I * (b : ℂ)) ^ 2 = p := by
        calc
          (v * (a : ℂ)) ^ 2 + (v * Complex.I * (b : ℂ)) ^ 2
              = (v * v) * (((a ^ 2 : ℝ) : ℂ) - ((b ^ 2 : ℝ) : ℂ)) := by
                push_cast
                ring_nf
                rw [Complex.I_sq]
                ring
          _ = u * (((((1 + r) / 2 : ℝ) - ((1 - r) / 2 : ℝ)) : ℝ) : ℂ) := by
                rw [hv_sq, ha_sq, hb_sq, Complex.ofReal_sub]
          _ = u * (r : ℂ) := by
                congr 2
                ring
          _ = (r : ℂ) * u := mul_comm u (r : ℂ)
          _ = p := hru
      have hinner_w : ⟪w, conjVec w⟫_ℂ = star (∑ i : ι, w i * w i) := by
        rw [PiLp.inner_apply, Complex.star_def, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conjVec_apply, Complex.star_def, map_mul]
      rw [hinner_w, hsum, hsq_diff]
      exact star_star ⟪y, xConj⟫_ℂ
    have hlt_w : ‖⟪w, conjVec w⟫_ℂ‖ < 1 := by
      rw [hw_inner]
      exact hlt
    obtain ⟨Q, hQ, hQw, hQwConj⟩ :=
      exists_unitaryGroup_mulVec_eq_of_inner_eq hw_norm hwConj_norm hy hxConj_norm hw_inner hlt_w
    have hQTx : Qᵀ *ᵥ x.ofLp = w.ofLp :=
      transpose_mulVec_of_unitaryGroup_mulVec_conj hQ hQwConj
    refine ⟨Q * Qᵀ, isUnitarySymm_mul_transpose_self hQ, ?_⟩
    rw [← mulVec_mulVec, hQTx, hQw]

end UnitarySymmCompletion

section BlockSpecializations

/-- Specialization of `PaperLib.Matrix.exists_isUnitarySymm_mulVec_eq` to `Fin (N + 1)`: any two
unit vectors in `EuclideanSpace ℂ (Fin (N + 1))` are mapped to one another by a complex unitary
symmetric matrix. -/
theorem exists_isUnitarySymm_mulVec_fin_succ {N : ℕ}
    {x y : EuclideanSpace ℂ (Fin (N + 1))} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsUnitarySymm S ∧ S *ᵥ x.ofLp = y.ofLp :=
  exists_isUnitarySymm_mulVec_eq hx hy

/-- Specialization of `PaperLib.Matrix.exists_isUnitarySymm_mulVec_eq` to `Unit ⊕ ι`: any two unit
vectors in `EuclideanSpace ℂ (Unit ⊕ ι)` are mapped to one another by a complex unitary symmetric
matrix. -/
theorem exists_isUnitarySymm_mulVec_unit_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : EuclideanSpace ℂ (Unit ⊕ ι)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ, IsUnitarySymm S ∧ S *ᵥ x.ofLp = y.ofLp :=
  exists_isUnitarySymm_mulVec_eq hx hy

/-- Prescribed first-column unitary symmetric completion on `Fin (N + 1)`: any scalar `a : ℂ` and
vector `b : EuclideanSpace ℂ (Fin N)` with `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1` occur as `headEntry S` and
`tailCol S` of a complex unitary symmetric matrix `S`. -/
theorem exists_isUnitarySymm_headEntry_tailCol_eq {N : ℕ} {a : ℂ}
    {b : EuclideanSpace ℂ (Fin N)} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      IsUnitarySymm S ∧ headEntry S = a ∧ tailCol S = b := by
  let e₀ : EuclideanSpace ℂ (Fin (N + 1)) := EuclideanSpace.single 0 (1 : ℂ)
  let y : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 (Fin.cons a b.ofLp)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 0
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simpa [y, EuclideanSpace.norm_sq_eq] using hab
  have hy : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hy_sq
  obtain ⟨S, hS, hSy⟩ := exists_isUnitarySymm_mulVec_fin_succ he₀ hy
  refine ⟨S, hS, ?_, ?_⟩
  · have h0 := congrFun hSy 0
    simpa [e₀, y, headEntry_apply, mulVec, dotProduct, PiLp.ofLp_single] using h0
  · ext i
    have hi := congrFun hSy i.succ
    simpa [e₀, y, tailCol_apply, mulVec, dotProduct, PiLp.ofLp_single] using hi

/-- Prescribed first-column unitary symmetric completion on `Unit ⊕ ι`: any scalar `a : ℂ` and
vector `b : EuclideanSpace ℂ ι` with `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1` occur as the `(Sum.inl (), Sum.inl ())`
entry and `colBlock S` of a complex unitary symmetric matrix `S`. -/
theorem exists_isUnitarySymm_colBlock_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℂ}
    {b : EuclideanSpace ℂ ι} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ,
      IsUnitarySymm S ∧ S (Sum.inl ()) (Sum.inl ()) = a ∧ colBlock S = b.ofLp := by
  let e₀ : EuclideanSpace ℂ (Unit ⊕ ι) := EuclideanSpace.single (Sum.inl ()) (1 : ℂ)
  let y : EuclideanSpace ℂ (Unit ⊕ ι) := WithLp.toLp 2 (Sum.elim (fun _ ↦ a) b.ofLp)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 (Sum.inl ())
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
    simpa [y, EuclideanSpace.norm_sq_eq] using hab
  have hy : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hy_sq
  obtain ⟨S, hS, hSy⟩ := exists_isUnitarySymm_mulVec_unit_sum he₀ hy
  refine ⟨S, hS, ?_, ?_⟩
  · have h0 := congrFun hSy (Sum.inl ())
    simpa [e₀, y, mulVec, dotProduct, PiLp.ofLp_single] using h0
  · ext i
    have hi := congrFun hSy (Sum.inr i)
    simpa [e₀, y, colBlock_apply, mulVec, dotProduct, PiLp.ofLp_single] using hi

end BlockSpecializations

/-! ### 3. Bilinear Reciprocity and `Fin 3` Orthonormal-Pair Sharpness -/

section ReciprocityAndSharpness

/-- Bilinear reciprocity law for a complex unitary symmetric matrix `S`:
`x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) = (S *ᵥ x.ofLp) ⬝ᵥ y.ofLp`. -/
theorem IsUnitarySymm.dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) (x y : EuclideanSpace ℂ ι) :
    x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) = (S *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.transpose_eq]

/-- Sharpness witness on `Fin 3`: the orthonormal pairs `(e₁, e₂)` and `(e₀, e₁)` in
`EuclideanSpace ℂ (Fin 3)` can be mapped simultaneously by a unitary matrix
`U ∈ Matrix.unitaryGroup (Fin 3) ℂ`, whereas no unitary symmetric matrix `S` (`IsUnitarySymm S`)
can satisfy both `S *ᵥ e₁.ofLp = e₀.ofLp` and `S *ᵥ e₂.ofLp = e₁.ofLp`. -/
theorem exists_orthonormal_pair_unitary_not_isUnitarySymm_fin_three :
    (‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧
      ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧
      ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)),
        EuclideanSpace.single 1 1⟫_ℂ = 0 ∧
      ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)),
        EuclideanSpace.single 2 1⟫_ℂ = 0) ∧
      (∃ U : Matrix (Fin 3) (Fin 3) ℂ,
        U ∈ unitaryGroup (Fin 3) ℂ ∧
          U *ᵥ (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)).ofLp =
            (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)).ofLp ∧
          U *ᵥ (EuclideanSpace.single 2 1 : EuclideanSpace ℂ (Fin 3)).ofLp =
            (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)).ofLp) ∧
      ¬ ∃ S : Matrix (Fin 3) (Fin 3) ℂ,
        IsUnitarySymm S ∧
          S *ᵥ (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)).ofLp =
            (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)).ofLp ∧
          S *ᵥ (EuclideanSpace.single 2 1 : EuclideanSpace ℂ (Fin 3)).ofLp =
            (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)).ofLp := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 0
  have he₁ : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 1
  have he₂ : ‖e₂‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 2
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  refine ⟨⟨he₀, he₁, he₂, he₀₁, he₁₂⟩, ?_, ?_⟩
  · exact exists_unitaryGroup_mulVec_pair_eq he₁ he₂ he₁₂ he₀ he₁ he₀₁
  · rintro ⟨S, hS, hS1, hS2⟩
    have hrec : e₂.ofLp ⬝ᵥ (S *ᵥ e₁.ofLp) = (S *ᵥ e₂.ofLp) ⬝ᵥ e₁.ofLp :=
      hS.dotProduct_mulVec_eq e₂ e₁
    rw [hS1, hS2] at hrec
    have hlhs : e₂.ofLp ⬝ᵥ e₀.ofLp = 0 := by
      simp [e₂, e₀, dotProduct]
    have hrhs : e₁.ofLp ⬝ᵥ e₁.ofLp = 1 := by
      simp [e₁, dotProduct]
    rw [hlhs, hrhs] at hrec
    exact zero_ne_one hrec

end ReciprocityAndSharpness

end PaperLib.Matrix
