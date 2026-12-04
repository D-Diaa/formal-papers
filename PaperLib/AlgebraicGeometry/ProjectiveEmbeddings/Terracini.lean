module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.GenericSmoothness

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# General Terracini's Lemma and Secant Defectivity Criteria for Irreducible Varieties

This module removes the polynomial-parametrization hypothesis from
`PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety`, establishing Terracini's lemma,
non-defectivity criteria, and the Chiantini--Ciliberto rational-normal-curve defectivity criterion
for arbitrary nonempty irreducible projective varieties `X ⊆ ℙ K (ι → K)` in characteristic zero.

## Main declarations

- `Projectivization.iSup_zariskiTangentSubspace_le_secantVariety`,
  `Projectivization.iSup_affineTangentSpace_le_secantVariety`,
  `Projectivization.finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety`:
  pointwise affine tangent inclusion and smooth-tuple dimension upper bound for higher secant
  varieties.
- `Projectivization.exists_notMem_vanishingIdeal_terracini`,
  `Projectivization.terracini_affineConeDim_eq_sSup_of_isPrime`,
  `Projectivization.terracini_projDim_eq_sSup_of_isPrime`: general Terracini's lemma on a nonempty
  Zariski-open locus of `k`-tuples and supremum formulas for affine cone and projective dimensions.
- `Projectivization.hasExpectedSecantDim_of_isPrime_of_iSupIndep`,
  `Projectivization.hasExpectedSecantDim_of_isPrime_of_iSup_eq_top`: non-defectivity criteria for
  irreducible projective varieties via independent or ambient-spanning smooth tangent spaces.
- `Projectivization.isSecantDefective_of_isPrime_of_notMem_vanishingIdeal_exists_subspace`,
  `Projectivization.two_le_finrank_affineTangentSpace_inf_range_rnc_of_mem`,
  `Projectivization.isSecantDefective_of_isPrime_rnc`: subspace-intersection and
  Chiantini--Ciliberto rational-normal-curve secant defectivity criteria for irreducible projective
  varieties.
-/

public section

open Function MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

section PrivateHelpers

private lemma eval_aeval_eq_eval {R σ ι : Type*} [CommSemiring R] (p : ι → MvPolynomial σ R)
    (f : MvPolynomial ι R) (x : σ → R) :
    MvPolynomial.eval x (aeval p f) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (p i)) f := by
  simpa [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun (comp_aeval p (aeval x)) f

private lemma pderiv_rename_of_notMem_range {R α β : Type*} [CommSemiring R]
    {f : α → β} {b : β} (hb : b ∉ Set.range f) (g : MvPolynomial α R) :
    pderiv b (rename f g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ k ih =>
    have hne : f k ≠ b := fun h ↦ hb ⟨k, h⟩
    simp [map_mul, rename_X, ih, pderiv_X, hne]

private lemma isIntegral_of_isAlgebraic_adjoin_map {K A L : Type*} [Field K] [CommRing A]
    [Algebra K A] [Field L] [Algebra K L] (s : Set A) (E : IntermediateField K L)
    (g : A →ₐ[K] L) (hg : Injective g) (hs : ∀ a ∈ s, g a ∈ E) {x : A}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsIntegral E (g x) := by
  obtain ⟨Q, hQ0, hQev⟩ := hx
  have hmap : ∀ a : Algebra.adjoin K s, g a.1 ∈ E := fun ⟨a, ha⟩ ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem _ h => exact hs _ h
    | algebraMap c => rw [g.commutes]; exact E.algebraMap_mem c
    | add _ _ _ _ ih₁ ih₂ => simpa [map_add] using E.add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => simpa [map_mul] using E.mul_mem ih₁ ih₂
  let φ : Algebra.adjoin K s →+* E :=
    { toFun := fun a ↦ ⟨g a.1, hmap a⟩, map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
  have hφ_inj : Injective φ := fun _ _ h ↦ Subtype.ext (hg (congrArg Subtype.val h))
  refine isAlgebraic_iff_isIntegral.mp ⟨Q.map φ,
    fun h0 ↦ hQ0 (Polynomial.map_injective φ hφ_inj (by rw [h0, Polynomial.map_zero])), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  change Polynomial.eval₂ (g.toRingHom.comp (algebraMap (Algebra.adjoin K s) A))
    (g.toRingHom x) Q = 0
  rw [← Polynomial.hom_eval₂]; exact (show Polynomial.eval₂ _ x Q = 0 from hQev) ▸ map_zero _

private lemma exists_submatrix_row_li {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ e : Fin M.rank → α, LinearIndependent K (M.submatrix e id).row := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.row)
  let _ : Fintype s := ((Set.finite_range M.row).subset hs_sub).fintype
  have hcard : Fintype.card s = M.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, ← M.rank_eq_finrank_span_row,
      eq_comm] at h
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin M.rank ↦ hs_sub (eqv a).2
  exact ⟨e, (by ext a j; exact congrFun (he a) j : (M.submatrix e id).row = fun a ↦ (eqv a).1) ▸
    hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ (e₁ : Fin M.rank → α) (e₂ : Fin M.rank → β), (M.submatrix e₁ e₂).det ≠ 0 := by
  classical
  obtain ⟨e₁, hli₁⟩ := exists_submatrix_row_li M; let B := M.submatrix e₁ id
  have hB_rk : B.transpose.rank = M.rank := by
    rw [Matrix.rank_transpose, B.rank_eq_finrank_span_row, finrank_span_eq_card hli₁,
      Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li B.transpose
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩; rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

end PrivateHelpers

/-! ### Section 3: General Terracini's lemma, non-defectivity, and Chiantini--Ciliberto criteria -/

section TerraciniAndCriteria

private lemma pderiv_aeval_add_C {K ι : Type*} [CommSemiring K] (c : ι → K)
    (i : ι) (g : MvPolynomial ι K) :
    pderiv i (aeval (fun j : ι ↦ MvPolynomial.X j + MvPolynomial.C (c j)) g) =
      aeval (fun j : ι ↦ MvPolynomial.X j + MvPolynomial.C (c j)) (pderiv i g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X f j ih =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, ih, pderiv_X, pderiv_C, add_zero]
    by_cases hji : j = i <;> simp [hji, add_comm]

private lemma zariskiTangentSubspace_congr_ideal {K ι : Type*} [Field K] [Fintype ι]
    {I J : Ideal (MvPolynomial ι K)} (h : I = J) (p : ι → K) :
    MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p =
      MvPolynomial.zariskiTangentSubspace (fun f : J ↦ f.1) p := by
  subst h; rfl

namespace Projectivization

/-- **Pointwise Affine Tangent Inclusion for Higher Secant Varieties**: over any field `K`, for
vectors `v₀, ..., v_{k-1} ∈ affineCone X` with sum `w = ∑ r, v r`,
`⨆ r, T_{v r} (affineCone X) ≤ T_w (affineCone (secantVariety k X))`. -/
theorem iSup_zariskiTangentSubspace_le_secantVariety {K ι : Type*} [Field K] [Fintype ι]
    (X : Set (ℙ K (ι → K))) {k : ℕ} {v : Fin k → ι → K} (hv : ∀ r, v r ∈ affineCone X) :
    (⨆ r : Fin k, MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.1) (v r)) ≤
      MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K (affineCone (secantVariety k X)) ↦ f.1)
        (∑ r : Fin k, v r) := by
  classical
  refine iSup_le fun r₀ u hu ↦
    MvPolynomial.mem_zariskiTangentSubspace_iff.mpr <| funext fun ⟨g, hg⟩ ↦ ?_
  let c : ι → K := ∑ r ∈ Finset.univ.erase r₀, v r
  let sh : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval fun j ↦ MvPolynomial.X j + MvPolynomial.C (c j)
  have hf_mem : sh g ∈ MvPolynomial.vanishingIdeal K (affineCone X) :=
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx ↦ by
      rw [aeval_eq_eval, eval_aeval_eq_eval]
      have hsum : (fun j : ι ↦ x j + c j) ∈ affineCone (secantVariety k X) := by
        rw [secantVariety_def]
        refine (affineCone_mono (subset_projZariskiClosure (secantLocus k X))) ?_
        rw [affineCone_secantLocus_eq_range_sum]
        refine ⟨fun r ↦ if r = r₀ then x else v r,
          fun r ↦ by dsimp only; split_ifs <;> [exact hx; exact hv r], ?_⟩
        ext j; simp only [c, Finset.sum_apply]
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (if r = r₀ then x else v r) j)
          (Finset.mem_univ r₀)]
        simp only [↓reduceIte]
        congr 1; exact Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
      simpa [aeval_eq_eval, sh] using MvPolynomial.mem_vanishingIdeal_iff.mp hg _ hsum
  have h0 := congrFun (MvPolynomial.mem_zariskiTangentSubspace_iff.mp hu) ⟨sh g, hf_mem⟩
  simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] at h0 ⊢
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h0
  rw [pderiv_aeval_add_C, eval_aeval_eq_eval]
  have hvc : (fun j : ι ↦ MvPolynomial.eval (v r₀) (MvPolynomial.X j + MvPolynomial.C (c j))) =
      ∑ r : Fin k, v r := by
    ext j; simp only [map_add, eval_X, eval_C, c, Finset.sum_apply]
    exact Finset.add_sum_erase Finset.univ (fun r ↦ v r j) (Finset.mem_univ r₀)
  rw [hvc]

/-- **Pointwise Projective-Cone Tangent Inclusion**: for nonzero representatives `v r` of points
in `projZariskiClosure X` whose sum `w = ∑ r, v r` is nonzero,
`⨆ r, affineTangentSpace X [v r] ≤ affineTangentSpace (secantVariety k X) [w]`. -/
theorem iSup_affineTangentSpace_le_secantVariety {K ι : Type*} [Field K] [Fintype ι]
    (X : Set (ℙ K (ι → K))) {k : ℕ} {v : Fin k → ι → K}
    (hv : ∀ r, v r ∈ affineCone (projZariskiClosure X)) (hv0 : ∀ r, v r ≠ 0)
    (hw : ∑ r : Fin k, v r ≠ 0) :
    (⨆ r : Fin k, affineTangentSpace X (mk K (v r) (hv0 r))) ≤
      affineTangentSpace (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) := by
  have h := iSup_zariskiTangentSubspace_le_secantVariety (projZariskiClosure X) hv
  rw [secantVariety_projZariskiClosure] at h
  refine (iSup_le fun r ↦ ?_).trans (h.trans ?_)
  · rw [← affineTangentSpace_projZariskiClosure,
      affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ (hv0 r) rfl]
    exact le_iSup (fun r ↦ MvPolynomial.zariskiTangentSubspace _ (v r)) r
  · rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ hw rfl]

/-- **Smooth-Tuple Upper Bound in Terracini's Lemma**: for any irreducible projective variety
`X ⊆ ℙ K (ι → K)` in characteristic zero and any `k`-tuple of smooth points
`x₀, ..., x_{k-1}` of `projZariskiClosure X`,
`finrank (⨆ r, affineTangentSpace X (x r)) ≤ affineConeDim K (secantVariety k X)`. -/
theorem finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety {K ι : Type*} [Field K]
    [CharZero K] [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) {k : ℕ}
    {x : Fin k → ℙ K (ι → K)} (hsm : ∀ r, IsSmoothPoint (projZariskiClosure X) (x r)) :
    Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) ≤
      affineConeDim K (secantVariety k X) := by
  classical
  let C := affineCone (projZariskiClosure X); let I := MvPolynomial.vanishingIdeal K C
  have hI_eq : I = MvPolynomial.vanishingIdeal K (affineCone X) :=
    vanishingIdeal_affineCone_projZariskiClosure X
  have hirrC : I.IsPrime := hI_eq ▸ hirr
  let d := ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat
  have hd_eq : d = affineConeDim K X := by
    dsimp only [d]; rw [hI_eq, affineConeDim_def]
  let p : Fin k → ι → K := fun r ↦ (x r).rep
  have hp_mem : ∀ r, p r ∈ C := fun r ↦ (mem_affineCone_iff_mk_mem (x r).rep_ne_zero).mpr
    (by rw [mk_rep]; exact ((isSmoothPoint_def _ _).mp (hsm r)).1)
  have hp_sm : ∀ r, Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) (p r)) =
      d := fun r ↦ by
    have h := ((isSmoothPoint_def _ _).mp (hsm r)).2
    rw [affineConeDim_projZariskiClosure, ← hd_eq, affineTangentSpace_projZariskiClosure,
      affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ (x r).rep_ne_zero (mk_rep _)] at h
    rwa [zariskiTangentSubspace_congr_ideal hI_eq (p r)]
  choose Δ w hΔp hw using fun r ↦
    MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq C hirrC (hp_sm r)
  let M_poly : Matrix (Fin k × Fin d) ι (MvPolynomial (Fin k × ι) K) :=
    Matrix.of fun rs i ↦ rename (fun j ↦ (rs.1, j)) (w rs.1 rs.2 i)
  let p₀ : Fin k × ι → K := Function.uncurry p
  let M₀ : Matrix (Fin k × Fin d) ι K := M_poly.map (MvPolynomial.eval p₀)
  have hrow_span : ∀ q : Fin k × ι → K, (∀ r, (fun i ↦ q (r, i)) ∈ C) →
      (∀ r, MvPolynomial.eval (fun i ↦ q (r, i)) (Δ r) ≠ 0) →
      Submodule.span K (Set.range (M_poly.map (MvPolynomial.eval q)).row) =
        ⨆ r : Fin k, MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) (fun i ↦ q (r, i)) := by
    intro q hq hqΔ; apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨r, s⟩, rfl⟩
      refine le_iSup (fun r ↦ MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1)
        (fun i ↦ q (r, i))) r ?_
      rw [(hw r (fun i ↦ q (r, i)) (hq r) (hqΔ r)).2]
      refine Submodule.subset_span ⟨s, ?_⟩
      ext i; simp [M_poly, eval_rename, Function.comp_def]
    · refine iSup_le fun r ↦ ?_; rw [(hw r _ (hq r) (hqΔ r)).2]
      refine Submodule.span_le.mpr ?_; rintro _ ⟨s, rfl⟩
      refine Submodule.subset_span ⟨(r, s), ?_⟩
      ext i; simp [M_poly, eval_rename, Function.comp_def]
  have hM₀_rk : M₀.rank = Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) := by
    rw [Matrix.rank_eq_finrank_span_row, hrow_span p₀ hp_mem hΔp]
    have hsup : (⨆ r : Fin k, MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1)
        (fun i ↦ p₀ (r, i))) = ⨆ r : Fin k, affineTangentSpace X (x r) :=
      iSup_congr fun r ↦ by
        rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ (x r).rep_ne_zero (mk_rep _)]
        exact zariskiTangentSubspace_congr_ideal hI_eq (p r)
    rw [hsup]
  obtain ⟨e₁, e₂, hdet₀⟩ := exists_submatrix_det_ne_zero M₀
  let P_det : MvPolynomial (Fin k × ι) K := (M_poly.submatrix e₁ e₂).det
  let Ck : Set (Fin k × ι → K) := {q | ∀ r, (fun i ↦ q (r, i)) ∈ C}
  have hirrCk : (MvPolynomial.vanishingIdeal K Ck).IsPrime :=
    MvPolynomial.isPrime_vanishingIdeal_piFin hirrC k
  have hP_notMem : P_det ∉ MvPolynomial.vanishingIdeal K Ck := fun hmem ↦ by
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hmem p₀ hp_mem
    have h1 : MvPolynomial.eval p₀ P_det = (M₀.submatrix e₁ e₂).det := by
      have hm := RingHom.map_det (MvPolynomial.eval p₀) (M_poly.submatrix e₁ e₂)
      simpa [P_det, M₀, Matrix.submatrix_map] using hm
    exact hdet₀ (h1.symm.trans (by simpa [aeval_eq_eval] using h0))
  let hΔ_prod : MvPolynomial (Fin k × ι) K := ∏ r : Fin k, rename (fun j ↦ (r, j)) (Δ r)
  have hΔ_notMem : hΔ_prod ∉ MvPolynomial.vanishingIdeal K Ck := fun hmem ↦ by
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hmem p₀ hp_mem
    rw [aeval_eq_eval, map_prod] at h0
    obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp h0
    exact hΔp r (by simpa [eval_rename, Function.comp_def, p₀] using hr0)
  have hirrD := isPrime_vanishingIdeal_affineCone_secantVariety hirr k
  obtain ⟨hD, hhD_notMem, hhD_sm⟩ :=
    MvPolynomial.exists_notMem_vanishingIdeal_finrank_zariskiTangentSubspace_eq
      (affineCone (secantVariety k X)) hirrD
  let α : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K :=
    aeval fun i : ι ↦ ∑ r : Fin k, MvPolynomial.X (r, i)
  have hαD_notMem : α hD ∉ MvPolynomial.vanishingIdeal K Ck := fun hmem ↦ by
    have hCk_eq : MvPolynomial.vanishingIdeal K Ck = MvPolynomial.vanishingIdeal K
        {q : Fin k × ι → K | ∀ r, (fun i ↦ q (r, i)) ∈ affineCone X} := by
      dsimp only [Ck, C]
      rw [affineCone_projZariskiClosure, MvPolynomial.vanishingIdeal_piFin_zariskiClosure]
    rw [hCk_eq] at hmem
    exact hhD_notMem
      ((Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap X k).symm ▸ hmem)
  have hprod_notMem : P_det * hΔ_prod * α hD ∉ MvPolynomial.vanishingIdeal K Ck := fun hmem ↦ by
    rcases hirrCk.mem_or_mem hmem with h1 | h3
    · exact (hirrCk.mem_or_mem h1).elim hP_notMem hΔ_notMem
    · exact hαD_notMem h3
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hprod_notMem; push Not at hprod_notMem
  obtain ⟨q, hq, hq_ne⟩ := hprod_notMem
  rw [aeval_eq_eval, map_mul, map_mul] at hq_ne
  have hqP : MvPolynomial.eval q P_det ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hq_ne)
  have hqΔ : ∀ r, MvPolynomial.eval (fun i ↦ q (r, i)) (Δ r) ≠ 0 := fun r hr ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul hq_ne) <| by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ r)
        (by simpa [eval_rename, Function.comp_def] using hr)
  have hqD : MvPolynomial.eval (∑ r : Fin k, fun i ↦ q (r, i)) hD ≠ 0 := by
    have h1 := right_ne_zero_of_mul hq_ne
    rw [eval_aeval_eq_eval] at h1
    have hsum_eq : (fun i ↦ MvPolynomial.eval q (∑ r : Fin k, MvPolynomial.X (r, i))) =
        ∑ r : Fin k, fun i ↦ q (r, i) := by ext i; simp [Finset.sum_apply]
    rwa [hsum_eq] at h1
  let Mq := M_poly.map (MvPolynomial.eval q)
  have hMq_det : (Mq.submatrix e₁ e₂).det ≠ 0 := by
    have hm := RingHom.map_det (MvPolynomial.eval q) (M_poly.submatrix e₁ e₂)
    have heq : MvPolynomial.eval q P_det = (Mq.submatrix e₁ e₂).det := by
      simpa [P_det, Mq, Matrix.submatrix_map] using hm
    rwa [← heq]
  have hR_le : M₀.rank ≤ Mq.rank := by
    have hli :=
      Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hMq_det)
    let B := Mq.submatrix e₁ e₂; let B₁ := Mq.submatrix e₁ id
    have hsub : M₀.rank = B.rank := by
      rw [B.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
    have h1 : B.rank ≤ B₁.rank := by
      rw [B.rank_eq_finrank_span_cols, B₁.rank_eq_finrank_span_cols]
      exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨e₂ b, hb⟩)
    have h2 : B₁.rank ≤ Mq.rank := by
      rw [B₁.rank_eq_finrank_span_row, Mq.rank_eq_finrank_span_row]
      exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e₁ a, ha⟩)
    exact hsub.le.trans (h1.trans h2)
  have hsum_mem : (∑ r : Fin k, fun i ↦ q (r, i)) ∈ affineCone (secantVariety k X) := by
    rw [← secantVariety_projZariskiClosure, secantVariety_def]
    refine affineCone_mono
      (subset_projZariskiClosure (secantLocus k (projZariskiClosure X))) ?_
    rw [affineCone_secantLocus_eq_range_sum]; exact ⟨fun r i ↦ q (r, i), hq, rfl⟩
  have hinc := iSup_zariskiTangentSubspace_le_secantVariety (projZariskiClosure X) hq
  rw [secantVariety_projZariskiClosure] at hinc
  rw [← hM₀_rk]
  refine hR_le.trans ?_
  rw [Matrix.rank_eq_finrank_span_row, hrow_span q hq hqΔ]
  exact (Submodule.finrank_mono hinc).trans (by rw [hhD_sm _ hsum_mem hqD, affineConeDim_def])

end Projectivization

private lemma finiteDimensional_of_isFractionRing_quotient {K ι L : Type*} [Field K] [Finite ι]
    (I : Ideal (MvPolynomial ι K)) [Field L] [Algebra K L]
    [Algebra (MvPolynomial ι K ⧸ I) L] [IsFractionRing (MvPolynomial ι K ⧸ I) L]
    [IsScalarTower K (MvPolynomial ι K ⧸ I) L] (E : IntermediateField K L)
    (halg : ∀ i : ι, IsIntegral E (algebraMap (MvPolynomial ι K ⧸ I) L
      (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))) :
    FiniteDimensional E L := by
  let A := MvPolynomial ι K ⧸ I
  let TopF : IntermediateField E L := IntermediateField.adjoin E
    (Set.range fun i : ι ↦ algebraMap A L (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))
  have : FiniteDimensional E TopF :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ ↦ hi ▸ halg i
  have htop : TopF = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ u : A, algebraMap A L u ∈ TopF := fun u ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
      induction f using MvPolynomial.induction_on with
      | C c =>
        change algebraMap A L (algebraMap K A c) ∈ TopF
        rw [← IsScalarTower.algebraMap_apply K A L, IsScalarTower.algebraMap_apply K E L]
        exact TopF.algebraMap_mem _
      | add _ _ ih₁ ih₂ => simpa [map_add] using TopF.add_mem ih₁ ih₂
      | mul_X _ i ih =>
        simpa [map_mul] using TopF.mul_mem ih (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
    exact TopF.div_mem (hmemA a) (hmemA b)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

private lemma exists_notMem_vanishingIdeal_terracini_minor_aux {K ι Lk : Type*} [Field K]
    [CharZero K] [Fintype ι] [DecidableEq ι] (X : Set (ℙ K (ι → K)))
    (hirr : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)).IsPrime) (k : ℕ)
    (Ik : Ideal (MvPolynomial (Fin k × ι) K))
    (hIk : Ik = MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X})
    (S : Finset ι) (P : {i : ι // i ∉ S} → MvPolynomial ι K) (h₀ : MvPolynomial ι K)
    (v_poly : S → ι → MvPolynomial ι K)
    (hS_ind : AlgebraicIndependent K (fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
        (MvPolynomial.X s.1)))
    (hS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
        (MvPolynomial.X s.1)))
      (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)))
    (hP_mem : ∀ j, P j ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
    (hP_deriv : ∀ j, pderiv j.1 (P j) ∉ MvPolynomial.vanishingIdeal K
      (Projectivization.affineCone X))
    (hP_other : ∀ j i, i ∉ S → i ≠ j.1 → pderiv i (P j) = 0)
    (hh₀_eq : h₀ = ∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j))
    (hh₀ : h₀ ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
    (hv_S : ∀ s t : S, v_poly s t.1 = if t = s then h₀ else 0)
    (hv_notS : ∀ s (j : {i : ι // i ∉ S}),
      v_poly s j.1 = -pderiv s.1 (P j) * ∏ j' ∈ Finset.univ.erase j, pderiv j'.1 (P j'))
    [Field Lk] [Algebra K Lk] [Algebra (MvPolynomial (Fin k × ι) K ⧸ Ik) Lk]
    [IsFractionRing (MvPolynomial (Fin k × ι) K ⧸ Ik) Lk]
    [IsScalarTower K (MvPolynomial (Fin k × ι) K ⧸ Ik) Lk] :
    ∃ P_terr : MvPolynomial (Fin k × ι) K, P_terr ∉ Ik ∧
      ∀ q : Fin k × ι → K, MvPolynomial.eval q P_terr ≠ 0 →
        Projectivization.affineConeDim K (Projectivization.secantVariety k X) ≤
          Module.finrank K (Submodule.span K (Set.range fun rs : Fin k × S ↦
            fun i ↦ MvPolynomial.eval (fun j ↦ q (rs.1, j)) (v_poly rs.2 i))) := by
  classical
  subst hIk
  let Ik := MvPolynomial.vanishingIdeal K
    {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X}
  let I := MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)
  let ID := MvPolynomial.vanishingIdeal K
    (Projectivization.affineCone (Projectivization.secantVariety k X))
  have : I.IsPrime := hirr
  have : Ik.IsPrime := MvPolynomial.isPrime_vanishingIdeal_piFin hirr k
  have : ID.IsPrime := Projectivization.isPrime_vanishingIdeal_affineCone_secantVariety hirr k
  let Ak := MvPolynomial (Fin k × ι) K ⧸ Ik
  let πk : MvPolynomial (Fin k × ι) K →ₐ[K] Lk :=
    (IsScalarTower.toAlgHom K Ak Lk).comp (Ideal.Quotient.mkₐ K Ik)
  have hker_πk : ∀ f : MvPolynomial (Fin k × ι) K, πk f = 0 ↔ f ∈ Ik := fun f ↦ by
    change algebraMap Ak Lk (Ideal.Quotient.mk Ik f) = 0 ↔ f ∈ Ik
    rw [map_eq_zero_iff _ (IsFractionRing.injective Ak Lk), Ideal.Quotient.eq_zero_iff_mem]
  let ιr (r : Fin k) : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K := rename fun j ↦ (r, j)
  have hιr_mem : ∀ (r : Fin k) (f : MvPolynomial ι K), ιr r f ∈ Ik ↔ f ∈ I := fun r f ↦ by
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    refine ⟨fun hf v hv ↦ ?_, fun hf q hq ↦ by
      rw [aeval_eq_eval, eval_rename]; simpa [aeval_eq_eval, Function.comp_def] using hf _ (hq r)⟩
    let q : Fin k × ι → K := fun p ↦ if p.1 = r then v p.2 else 0
    have h0 := hf q fun r' ↦ by
      by_cases hr : r' = r
      · subst hr; simpa [q] using hv
      · have hq0 : (fun i ↦ q (r', i)) = 0 := by ext i; simp [q, hr]
        rw [hq0]; exact Projectivization.zero_mem_affineCone X
    rw [aeval_eq_eval, eval_rename] at h0
    rw [aeval_eq_eval, ← show q ∘ (fun j ↦ (r, j)) = v by ext j; simp [q]]; exact h0
  let α : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K :=
    aeval fun i : ι ↦ ∑ r : Fin k, MvPolynomial.X (r, i)
  -- Basis 1 on Lk: coordinate transcendence basis y₁ (r, s) = πk (X (r, s))
  let y₁ : Fin k × S → Lk := fun rs ↦ πk (MvPolynomial.X (rs.1, rs.2.1))
  have hy₁_ind : AlgebraicIndependent K y₁ :=
    (MvPolynomial.algebraicIndependent_piFin_quotient hS_ind k).map'
      (f := IsScalarTower.toAlgHom K Ak Lk) (IsFractionRing.injective Ak Lk)
  let E₁ : IntermediateField K Lk := IntermediateField.adjoin K (Set.range y₁)
  have : FiniteDimensional E₁ Lk :=
    finiteDimensional_of_isFractionRing_quotient Ik E₁ fun ⟨r, i⟩ ↦ by
    let A := MvPolynomial ι K ⧸ I
    have hcomap : Ideal.comap (ιr r).toRingHom Ik = I := by
      ext f; exact hιr_mem r f
    let jr : A →ₐ[K] Ak :=
      Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K Ik).comp (ιr r)) fun f hf ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_comap (f := (ιr r).toRingHom)).mp (hcomap.symm ▸ hf)
    have hjr_X : ∀ j : ι, jr (Ideal.Quotient.mkₐ K I (MvPolynomial.X j)) =
        Ideal.Quotient.mkₐ K Ik (MvPolynomial.X (r, j)) := fun j ↦ by
      change ((Ideal.Quotient.mkₐ K Ik).comp (ιr r)) (MvPolynomial.X j) = _; simp [ιr]
    have hjr_inj : Injective jr := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap, Ideal.mem_comap,
        ← Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    have hres := isIntegral_of_isAlgebraic_adjoin_map
      (Set.range fun s : (S : Set ι) ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) E₁
      ((IsScalarTower.toAlgHom K Ak Lk).comp jr) ((IsFractionRing.injective Ak Lk).comp hjr_inj)
      (fun _ ⟨s, hs⟩ ↦ hs ▸ by
        change algebraMap Ak Lk (jr _) ∈ E₁; rw [hjr_X]
        exact IntermediateField.subset_adjoin K _ ⟨(r, s), rfl⟩)
      (hS_alg.isAlgebraic (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))
    simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hjr_X] using hres
  choose der hderK hdery using fun rs : Fin k × S ↦
    Derivation.exists_extension_fractionRing_of_algebraicIndependent y₁ hy₁_ind rs
  have hder_other : ∀ (r₀ r : Fin k) (s₀ : S) (i : ι), r ≠ r₀ →
      der (r₀, s₀) (πk (MvPolynomial.X (r, i))) = 0 := fun r₀ r s₀ i hrr ↦ by
    by_cases hi : i ∈ S
    · have h := hdery (r₀, s₀) (r, ⟨i, hi⟩)
      have hne : (r, (⟨i, hi⟩ : S)) ≠ (r₀, s₀) := fun hc ↦ hrr (congrArg Prod.fst hc)
      simpa [y₁, hne] using h
    · let j : {i : ι // i ∉ S} := ⟨i, hi⟩
      have hch := MvPolynomial.deriv_chainRule πk (der (r₀, s₀)) (hderK (r₀, s₀)) (ιr r (P j))
      rw [(hker_πk _).mpr ((hιr_mem r (P j)).mpr (hP_mem j)), map_zero] at hch
      have hterm : ∑ p : Fin k × ι, πk (pderiv p (ιr r (P j))) *
          der (r₀, s₀) (πk (MvPolynomial.X p)) =
          πk (ιr r (pderiv i (P j))) * der (r₀, s₀) (πk (MvPolynomial.X (r, i))) := by
        rw [Finset.sum_eq_single (r, i)]
        · rw [pderiv_rename (fun _ _ h ↦ (Prod.mk.inj h).2)]
        · intro ⟨r', i'⟩ _ hne
          by_cases hrr' : r' = r
          · subst hrr'; have hii' : i' ≠ i := fun h ↦ hne (Prod.ext rfl h)
            by_cases hi' : i' ∈ S
            · have hne2 : (r', (⟨i', hi'⟩ : S)) ≠ (r₀, s₀) := fun hc ↦ hrr (congrArg Prod.fst hc)
              have h0 := hdery (r₀, s₀) (r', ⟨i', hi'⟩); simp only [y₁, hne2, ↓reduceIte] at h0
              rw [h0, mul_zero]
            · have hpd : pderiv (r', i') (ιr r' (P j)) = ιr r' (pderiv i' (P j)) :=
                pderiv_rename (f := fun m : ι ↦ (r', m)) (fun _ _ h ↦ (Prod.mk.inj h).2) i' (P j)
              rw [hpd, hP_other j i' hi' hii', map_zero, map_zero, zero_mul]
          · have hnot : (r', i') ∉ Set.range (fun j : ι ↦ (r, j)) := by
              rintro ⟨_, h⟩; exact hrr' (Prod.mk.inj h).1.symm
            rw [pderiv_rename_of_notMem_range hnot, map_zero, zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      rw [hterm] at hch
      exact (mul_eq_zero.mp hch.symm).resolve_left
        (mt (hker_πk _).mp (mt (hιr_mem r _).mp (hP_deriv j)))
  have hder_α : ∀ (r₀ : Fin k) (s₀ : S) (i : ι),
      πk (ιr r₀ (v_poly s₀ i)) = πk (ιr r₀ h₀) * der (r₀, s₀) (πk (α (MvPolynomial.X i))) :=
      fun r₀ s₀ i ↦ by
    have hαi : der (r₀, s₀) (πk (α (MvPolynomial.X i))) =
        der (r₀, s₀) (πk (MvPolynomial.X (r₀, i))) := by
      simp only [α, aeval_X, map_sum]
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ hder_other r₀ r s₀ i hr)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hαi]
    by_cases hi : i ∈ S
    · rw [hv_S s₀ ⟨i, hi⟩]
      have h0 := hdery (r₀, s₀) (r₀, ⟨i, hi⟩)
      by_cases his : (⟨i, hi⟩ : S) = s₀
      · subst his; simp only [y₁, ↓reduceIte] at h0 ⊢; rw [h0, mul_one]
      · have hne : (r₀, (⟨i, hi⟩ : S)) ≠ (r₀, s₀) := fun hc ↦ his (Prod.mk.inj hc).2
        simp only [y₁, his, hne, ↓reduceIte, map_zero] at h0 ⊢; rw [h0, mul_zero]
    · let j : {i : ι // i ∉ S} := ⟨i, hi⟩
      have hD_j : πk (ιr r₀ (pderiv s₀.1 (P j))) +
          πk (ιr r₀ (pderiv i (P j))) * der (r₀, s₀) (πk (MvPolynomial.X (r₀, i))) = 0 := by
        have hch := MvPolynomial.deriv_chainRule πk (der (r₀, s₀)) (hderK (r₀, s₀)) (ιr r₀ (P j))
        rw [(hker_πk _).mpr ((hιr_mem r₀ (P j)).mpr (hP_mem j)), map_zero] at hch
        have hne_si : (r₀, s₀.1) ≠ (r₀, i) := fun h ↦ hi ((Prod.mk.inj h).2 ▸ s₀.2)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (r₀, s₀.1)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_si.symm, Finset.mem_univ (r₀, i)⟩),
          ← add_assoc] at hch
        have hs1 : der (r₀, s₀) (πk (MvPolynomial.X (r₀, s₀.1))) = 1 := by
          simpa [y₁] using hdery (r₀, s₀) (r₀, s₀)
        have hrest : ∑ p ∈ (Finset.univ.erase (r₀, s₀.1)).erase (r₀, i),
            πk (pderiv p (ιr r₀ (P j))) * der (r₀, s₀) (πk (MvPolynomial.X p)) = 0 :=
          Finset.sum_eq_zero fun ⟨r', i'⟩ hp ↦ by
            have hp1 : (r', i') ≠ (r₀, i) := (Finset.mem_erase.mp hp).1
            have hp2 : (r', i') ≠ (r₀, s₀.1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            by_cases hrr' : r' = r₀
            · subst hrr'
              by_cases hi' : i' ∈ S
              · have hne2 : (r', (⟨i', hi'⟩ : S)) ≠ (r', s₀) := fun hc ↦
                  hp2 (Prod.ext rfl (congrArg Subtype.val (Prod.mk.inj hc).2))
                have h0 := hdery (r', s₀) (r', ⟨i', hi'⟩); simp only [y₁, hne2, ↓reduceIte] at h0
                rw [h0, mul_zero]
              · have hii' : i' ≠ i := fun h ↦ hp1 (Prod.ext rfl h)
                rw [pderiv_rename (fun _ _ h ↦ (Prod.mk.inj h).2), hP_other j i' hi' hii',
                  map_zero, map_zero, zero_mul]
            · have hnot : (r', i') ∉ Set.range (fun m : ι ↦ (r₀, m)) := by
                rintro ⟨_, h⟩; exact hrr' (Prod.mk.inj h).1.symm
              rw [pderiv_rename_of_notMem_range hnot, map_zero, zero_mul]
        rw [pderiv_rename (fun _ _ h ↦ (Prod.mk.inj h).2),
          pderiv_rename (fun _ _ h ↦ (Prod.mk.inj h).2), hs1, mul_one, hrest, add_zero] at hch
        exact hch.symm
      rw [hv_notS s₀ j]
      apply mul_left_cancel₀ (mt (hker_πk _).mp (mt (hιr_mem r₀ _).mp (hP_deriv j)))
      have hmul : πk (ιr r₀ (pderiv i (P j))) *
          ∏ j' ∈ Finset.univ.erase j, πk (ιr r₀ (pderiv j'.1 (P j'))) = πk (ιr r₀ h₀) := by
        rw [Finset.mul_prod_erase Finset.univ
          (fun j' : {i : ι // i ∉ S} ↦ πk (ιr r₀ (pderiv j'.1 (P j'))))
          (Finset.mem_univ j), ← map_prod, ← map_prod, ← hh₀_eq]
      simp only [map_mul, map_neg, map_prod]
      have h1 : πk (ιr r₀ (pderiv i (P j))) * (-πk (ιr r₀ (pderiv s₀.1 (P j))) *
          ∏ j' ∈ Finset.univ.erase j, πk (ιr r₀ (pderiv j'.1 (P j')))) =
          -πk (ιr r₀ h₀) * πk (ιr r₀ (pderiv s₀.1 (P j))) := by
        rw [neg_mul, mul_neg, mul_left_comm, hmul, neg_mul, mul_comm]
      rw [h1]; linear_combination -πk (ιr r₀ h₀) * hD_j
  -- Basis 2 on Lk: lift transcendence basis S_D of secant variety to a basis of Lk
  obtain ⟨SD, hSD_card, hSD_ind, _⟩ :=
    MvPolynomial.exists_finset_transcendenceBasis_quotient (K := K) (I := ID)
  let B := MvPolynomial ι K ⧸ ID
  let φ : B →ₐ[K] Lk := Ideal.Quotient.liftₐ ID (πk.comp α) fun f hf ↦ by
    rw [AlgHom.comp_apply, hker_πk]
    exact (Ideal.mem_comap (f := α.toRingHom)).mp
      ((Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap X k) ▸ hf)
  have hφ_inj : Injective φ := (injective_iff_map_eq_zero _).mpr fun b hb ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [ID]
    rw [Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap, Ideal.mem_comap,
      ← hker_πk]
    exact hb
  let z : SD → Lk := fun t ↦ πk (α (MvPolynomial.X t.1))
  have hz_ind : AlgebraicIndependent K z :=
    hSD_ind.map' (f := φ) hφ_inj
  have hz_on : AlgebraicIndepOn K id (Set.range z) := by
    let ez : SD ≃ Set.range z := Equiv.ofInjective z hz_ind.injective
    have hfun : (fun x : Set.range z ↦ id x.1) = z ∘ ez.symm := by
      ext ⟨x, hx⟩; exact (congrArg Subtype.val (ez.apply_symm_apply ⟨x, hx⟩)).symm
    change AlgebraicIndependent K (fun x : Set.range z ↦ id x.1)
    exact hfun ▸ hz_ind.comp ez.symm ez.symm.injective
  obtain ⟨T, hT_sup, hT_basis⟩ := exists_isTranscendenceBasis_superset (R := K) hz_on
  let ET : IntermediateField K Lk := IntermediateField.adjoin K T
  have : FiniteDimensional ET Lk := finiteDimensional_of_isFractionRing_quotient Ik ET fun p ↦ by
    have halg := hT_basis.isAlgebraic.isAlgebraic
      (algebraMap Ak Lk (Ideal.Quotient.mkₐ K Ik (MvPolynomial.X p)))
    exact isIntegral_of_isAlgebraic_adjoin_map (Set.range (Subtype.val : T → Lk)) ET
      (AlgHom.id K Lk) injective_id (fun _ ⟨x, hx⟩ ↦ hx ▸ IntermediateField.subset_adjoin K T x.2)
      (by simpa [Subtype.range_coe_subtype] using halg)
  have hET_eq : IntermediateField.adjoin K (Set.range (Subtype.val : T → Lk)) = ET := by
    simp [ET]
  have : FiniteDimensional (IntermediateField.adjoin K (Set.range (Subtype.val : T → Lk))) Lk := by
    rwa [hET_eq]
  choose D2 hD2K hD2T using fun t : SD ↦
    Derivation.exists_extension_fractionRing_of_algebraicIndependent (Subtype.val : T → Lk)
      hT_basis.1 ⟨z t, hT_sup ⟨t, rfl⟩⟩
  have hD2z : ∀ t t' : SD, D2 t (z t') = if t' = t then 1 else 0 := fun t t' ↦ by
    have h := hD2T t ⟨z t', hT_sup ⟨t', rfl⟩⟩
    by_cases htt : t' = t
    · subst htt; simpa using h
    · have hne : (⟨z t', hT_sup ⟨t', rfl⟩⟩ : T) ≠ ⟨z t, hT_sup ⟨t, rfl⟩⟩ := fun hc ↦
        htt (hz_ind.injective (congrArg Subtype.val hc))
      simpa [htt, hne] using h
  -- Compare D2 t and ∑ rs, (D2 t (y₁ rs)) • der rs on E₁, then conclude equality on Lk
  have hD2_eq : ∀ t : SD, D2 t = ∑ rs : Fin k × S, (D2 t (y₁ rs)) • der rs := fun t ↦ by
    let Et : Derivation ℤ Lk Lk := ∑ rs : Fin k × S, (D2 t (y₁ rs)) • der rs
    have hK_eq : ∀ c : K, D2 t (algebraMap K Lk c) = Et (algebraMap K Lk c) := fun c ↦ by
      simp [Et, hD2K t c, hderK]
    let EqF : IntermediateField K Lk :=
      { carrier := {x : Lk | D2 t x = Et x}
        mul_mem' := fun {a b} ha hb ↦ by
          have ha' : D2 t a = Et a := ha
          have hb' : D2 t b = Et b := hb
          change D2 t (a * b) = Et (a * b)
          simp only [Derivation.leibniz, smul_eq_mul, ha', hb']
        one_mem' := by change D2 t 1 = Et 1; simp
        add_mem' := fun {a b} ha hb ↦ by
          have ha' : D2 t a = Et a := ha
          have hb' : D2 t b = Et b := hb
          change D2 t (a + b) = Et (a + b); simp [ha', hb']
        zero_mem' := by change D2 t 0 = Et 0; simp
        inv_mem' := fun {a} ha ↦ by
          change D2 t a⁻¹ = Et a⁻¹
          by_cases ha0 : a = 0
          · subst ha0; simp
          · have h1 : a * D2 t a⁻¹ + a⁻¹ * D2 t a = 0 := by
              have h := congrArg (D2 t) (mul_inv_cancel₀ ha0)
              simpa [Derivation.leibniz, smul_eq_mul] using h
            have h2 : a * Et a⁻¹ + a⁻¹ * Et a = 0 := by
              have h := congrArg Et (mul_inv_cancel₀ ha0)
              simpa [Derivation.leibniz, smul_eq_mul] using h
            have ha' : D2 t a = Et a := ha
            exact mul_left_cancel₀ ha0 (by linear_combination h1 - h2 - a⁻¹ * ha')
        algebraMap_mem' := hK_eq }
    have hE₁_le : E₁ ≤ EqF := IntermediateField.adjoin_le_iff.mpr fun _ ⟨rs, hrs⟩ ↦ hrs ▸ by
      change D2 t (y₁ rs) = (∑ p : Fin k × S, (D2 t (y₁ p)) • der p) (y₁ rs)
      conv_rhs => rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      simp only [Derivation.coeFn_coe, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single rs (fun p _ hne ↦ by rw [hdery p rs]; simp [hne.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim), hdery rs rs]; simp
    exact Derivation.eq_of_eq_on_intermediateField_of_finiteDimensional E₁ fun x ↦ hE₁_le x.2
  -- Deduce full rank of M_poly over Lk and extract nonsingular e × e minor P_terr ∉ Ik
  let M_poly : Matrix (Fin k × S) ι (MvPolynomial (Fin k × ι) K) :=
    Matrix.of fun rs i ↦ ιr rs.1 (v_poly rs.2 i)
  let M_Lk : Matrix (Fin k × S) SD Lk :=
    Matrix.of fun rs t ↦ πk (M_poly rs t.1)
  let U : Matrix SD (Fin k × S) Lk :=
    Matrix.of fun t rs ↦ D2 t (y₁ rs) / πk (ιr rs.1 h₀)
  have hUM : U * M_Lk = 1 := by
    ext t t'; simp only [Matrix.mul_apply, Matrix.one_apply, U, M_Lk, Matrix.of_apply, M_poly]
    have h := congrArg (fun D : Derivation ℤ Lk Lk ↦ D (z t')) (hD2_eq t)
    rw [hD2z t t', ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply] at h
    simp only [Derivation.coeFn_coe, smul_apply, smul_eq_mul] at h
    rw [eq_comm, show (if t = t' then (1 : Lk) else 0) = if t' = t then 1 else 0 by
      simp [eq_comm], h]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    have hh₀_ne : πk (ιr rs.1 h₀) ≠ 0 := mt (hker_πk _).mp (mt (hιr_mem rs.1 _).mp hh₀)
    rw [hder_α rs.1 rs.2 t'.1, ← mul_assoc, div_mul_cancel₀ _ hh₀_ne]
  have hMLk_rk : M_Lk.rank = SD.card := by
    have hle : M_Lk.rank ≤ SD.card := by
      rw [Matrix.rank_eq_finrank_span_cols]
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
    have hge : SD.card ≤ M_Lk.rank := by
      have h1 : (1 : Matrix SD SD Lk).rank = SD.card := by
        rw [Matrix.rank_one, Fintype.card_coe]
      rw [← h1, ← hUM]; exact Matrix.rank_mul_le_right U M_Lk
    exact le_antisymm hle hge
  obtain ⟨e₁, e₂, hdet⟩ := exists_submatrix_det_ne_zero M_Lk
  let e := Projectivization.affineConeDim K (Projectivization.secantVariety k X)
  have he_eq : M_Lk.rank = e := by
    rw [hMLk_rk, hSD_card]; dsimp only [e, ID]; rw [Projectivization.affineConeDim_def]
  let P_terr : MvPolynomial (Fin k × ι) K :=
    (M_poly.submatrix e₁ (fun b ↦ (e₂ b).1)).det
  refine ⟨P_terr, fun hmem ↦ hdet ?_, fun q hq ↦ ?_⟩
  · have h0 := (hker_πk P_terr).mpr hmem
    have h1 : πk P_terr = (M_Lk.submatrix e₁ e₂).det := by
      have hm := RingHom.map_det πk.toRingHom (M_poly.submatrix e₁ fun b ↦ (e₂ b).1)
      have hsubm : πk.toRingHom.mapMatrix (M_poly.submatrix e₁ fun b ↦ (e₂ b).1) =
          M_Lk.submatrix e₁ e₂ := by ext a b; rfl
      exact hm.trans (congrArg Matrix.det hsubm)
    exact h1.symm.trans h0
  · let Mq : Matrix (Fin k × S) ι K := M_poly.map (MvPolynomial.eval q)
    have hMq_det : (Mq.submatrix e₁ (fun b ↦ (e₂ b).1)).det ≠ 0 := by
      have hm := RingHom.map_det (MvPolynomial.eval q) (M_poly.submatrix e₁ (fun b ↦ (e₂ b).1))
      have heq : MvPolynomial.eval q P_terr = (Mq.submatrix e₁ (fun b ↦ (e₂ b).1)).det := by
        simpa [P_terr, Mq, Matrix.submatrix_map] using hm
      rwa [← heq]
    have hli := Matrix.linearIndependent_row_iff.mpr
      (Matrix.nonsingular_iff_det_ne_zero.mpr hMq_det)
    let B := Mq.submatrix e₁ (fun b ↦ (e₂ b).1); let B₁ := Mq.submatrix e₁ id
    have hsub : e = B.rank := by
      rw [B.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin, he_eq]
    have h1 : B.rank ≤ B₁.rank := by
      rw [B.rank_eq_finrank_span_cols, B₁.rank_eq_finrank_span_cols]
      exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨(e₂ b).1, hb⟩)
    have h2 : B₁.rank ≤ Mq.rank := by
      rw [B₁.rank_eq_finrank_span_row, Mq.rank_eq_finrank_span_row]
      exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e₁ a, ha⟩)
    have hspan : Submodule.span K (Set.range Mq.row) =
        Submodule.span K (Set.range fun rs : Fin k × S ↦
          fun i ↦ MvPolynomial.eval (fun j ↦ q (rs.1, j)) (v_poly rs.2 i)) := by
      congr 1; congr 1; funext rs i
      simp [Mq, M_poly, ιr, Matrix.row, eval_rename, Function.comp_def]
    rw [← hspan, ← Matrix.rank_eq_finrank_span_row]
    exact hsub.le.trans (h1.trans h2)

private lemma exists_notMem_vanishingIdeal_terracini_minor {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (X : Set (ℙ K (ι → K)))
    (hirr : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)).IsPrime) (k : ℕ)
    (S : Finset ι) (P : {i : ι // i ∉ S} → MvPolynomial ι K) (h₀ : MvPolynomial ι K)
    (v_poly : S → ι → MvPolynomial ι K)
    (hS_ind : AlgebraicIndependent K (fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
        (MvPolynomial.X s.1)))
    (hS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
        (MvPolynomial.X s.1)))
      (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)))
    (hP_mem : ∀ j, P j ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
    (hP_deriv : ∀ j, pderiv j.1 (P j) ∉ MvPolynomial.vanishingIdeal K
      (Projectivization.affineCone X))
    (hP_other : ∀ j i, i ∉ S → i ≠ j.1 → pderiv i (P j) = 0)
    (hh₀_eq : h₀ = ∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j))
    (hh₀ : h₀ ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X))
    (hv_S : ∀ s t : S, v_poly s t.1 = if t = s then h₀ else 0)
    (hv_notS : ∀ s (j : {i : ι // i ∉ S}),
      v_poly s j.1 = -pderiv s.1 (P j) * ∏ j' ∈ Finset.univ.erase j, pderiv j'.1 (P j')) :
    let Ik := MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X}
    ∃ P_terr : MvPolynomial (Fin k × ι) K, P_terr ∉ Ik ∧
      ∀ q : Fin k × ι → K, MvPolynomial.eval q P_terr ≠ 0 →
        Projectivization.affineConeDim K (Projectivization.secantVariety k X) ≤
          Module.finrank K (Submodule.span K (Set.range fun rs : Fin k × S ↦
            fun i ↦ MvPolynomial.eval (fun j ↦ q (rs.1, j)) (v_poly rs.2 i))) := by
  have : (MvPolynomial.vanishingIdeal K {p : Fin k × ι → K |
      ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X}).IsPrime :=
    MvPolynomial.isPrime_vanishingIdeal_piFin hirr k
  exact exists_notMem_vanishingIdeal_terracini_minor_aux (Lk := FractionRing
    (MvPolynomial (Fin k × ι) K ⧸ MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X}))
    X hirr k _ rfl S P h₀ v_poly hS_ind hS_alg hP_mem hP_deriv hP_other hh₀_eq hh₀ hv_S hv_notS

namespace Projectivization

/-- **General Terracini's Lemma (Generic Open-Set Equality)**: for any nonempty irreducible
projective variety `X ⊆ ℙ K (ι → K)` over a characteristic-zero field `K` and any `k ≥ 1`, there
exists a polynomial `g ∉ I(affineCone(X)^k)` such that for every `k`-tuple of vectors
`v₀, ..., v_{k-1} ∈ affineCone (projZariskiClosure X)` with `g(v) ≠ 0`:
1. each `v r` is nonzero and `[v r]` is a smooth point of `projZariskiClosure X`;
2. `w = ∑ r, v r` is nonzero and `[w]` is a smooth point of `secantVariety k X`;
3. `⨆ r, affineTangentSpace X [v r] = affineTangentSpace (secantVariety k X) [w]`;
4. `⨆ r, projTangentSpace X [v r] = projTangentSpace (secantVariety k X) [w]`. -/
theorem exists_notMem_vanishingIdeal_terracini {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ g : MvPolynomial (Fin k × ι) K,
      g ∉ MvPolynomial.vanishingIdeal K
        {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ affineCone X} ∧
      ∀ v : Fin k → ι → K, (∀ r, v r ∈ affineCone (projZariskiClosure X)) →
        MvPolynomial.eval (Function.uncurry v) g ≠ 0 →
        ∃ (hv0 : ∀ r, v r ≠ 0) (hw : ∑ r : Fin k, v r ≠ 0),
          (∀ r, IsSmoothPoint (projZariskiClosure X) (mk K (v r) (hv0 r))) ∧
          IsSmoothPoint (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) ∧
          (⨆ r : Fin k, affineTangentSpace X (mk K (v r) (hv0 r))) =
            affineTangentSpace (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) ∧
          (⨆ r : Fin k, projTangentSpace X (mk K (v r) (hv0 r))) =
            projTangentSpace (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) := by
  classical
  let C := affineCone (projZariskiClosure X)
  have hI_eq : MvPolynomial.vanishingIdeal K C = MvPolynomial.vanishingIdeal K (affineCone X) :=
    vanishingIdeal_affineCone_projZariskiClosure X
  have hirrC : (MvPolynomial.vanishingIdeal K C).IsPrime := hI_eq ▸ hirr
  obtain ⟨S, P, h₀, v_poly, _, hS_ind, hS_alg, hP_mem, hP_deriv, hP_other, hh₀_eq, hh₀, hv_S,
    hv_notS, hsmC⟩ := MvPolynomial.exists_generic_smooth_data C hirrC
  have hS_ind' : AlgebraicIndependent K (fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (affineCone X)) (MvPolynomial.X s.1)) :=
    hI_eq ▸ hS_ind
  have hS_alg' : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K (affineCone X)) (MvPolynomial.X s.1)))
      (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K (affineCone X)) :=
    hI_eq ▸ hS_alg
  obtain ⟨P_terr, hP_terr_notMem, hP_terr_rk⟩ := exists_notMem_vanishingIdeal_terracini_minor X hirr
    k S P h₀ v_poly hS_ind' hS_alg' (hI_eq ▸ hP_mem) (hI_eq ▸ hP_deriv)
    hP_other hh₀_eq (hI_eq ▸ hh₀) hv_S hv_notS
  have hirrD := isPrime_vanishingIdeal_affineCone_secantVariety hirr k
  obtain ⟨hD, hhD_notMem, hhD_sm⟩ :=
    MvPolynomial.exists_notMem_vanishingIdeal_finrank_zariskiTangentSubspace_eq
      (affineCone (secantVariety k X)) hirrD
  let Ik := MvPolynomial.vanishingIdeal K
    {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ affineCone X}
  have hirrIk : Ik.IsPrime := MvPolynomial.isPrime_vanishingIdeal_piFin hirr k
  let α : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K :=
    aeval fun i : ι ↦ ∑ r : Fin k, MvPolynomial.X (r, i)
  obtain ⟨x₀, hx₀⟩ := hX
  have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x₀.rep i₀ ≠ 0 := Function.ne_iff.mp x₀.rep_ne_zero
  have hx₀_cone : x₀.rep ∈ affineCone X :=
    (mem_affineCone_iff_mk_mem x₀.rep_ne_zero).mpr (by rwa [mk_rep])
  let g₁ : MvPolynomial (Fin k × ι) K := ∏ r : Fin k, rename (fun j ↦ (r, j)) h₀
  let g₂ : MvPolynomial (Fin k × ι) K := ∏ r : Fin k, MvPolynomial.X (r, i₀)
  let g : MvPolynomial (Fin k × ι) K := P_terr * g₁ * α hD * g₂ * α (MvPolynomial.X i₀)
  have hg₁_not : g₁ ∉ Ik := fun hmem ↦ by
    obtain ⟨r, _, hr⟩ := hirrIk.prod_mem_iff.mp hmem
    refine (hI_eq ▸ hh₀ : h₀ ∉ MvPolynomial.vanishingIdeal K (affineCone X))
      (MvPolynomial.mem_vanishingIdeal_iff.mpr fun u hu ↦ ?_)
    let q : Fin k × ι → K := fun p ↦ if p.1 = r then u p.2 else 0
    have hq := MvPolynomial.mem_vanishingIdeal_iff.mp hr q fun r' ↦ by
      by_cases hrr : r' = r
      · subst hrr; simpa [q] using hu
      · have hq0 : (fun i ↦ q (r', i)) = 0 := by ext i; simp [q, hrr]
        rw [hq0]; exact zero_mem_affineCone X
    simpa [aeval_eq_eval, eval_rename, Function.comp_def, q] using hq
  have hgD_not : α hD ∉ Ik := fun hmem ↦
    hhD_notMem ((Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap X k).symm ▸ hmem)
  have hg₂_not : g₂ ∉ Ik := fun hmem ↦ by
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hmem (fun p ↦ x₀.rep p.2) (fun _ ↦ hx₀_cone)
    rw [aeval_eq_eval, map_prod] at h0
    obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp h0; exact hi₀ (by simpa using hr)
  have hgα_not : α (MvPolynomial.X i₀) ∉ Ik := fun hmem ↦ by
    let r₀ : Fin k := ⟨0, hk⟩
    let q : Fin k × ι → K := fun p ↦ if p.1 = r₀ then x₀.rep p.2 else 0
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hmem q fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; simpa [q] using hx₀_cone
      · have hq0 : (fun i ↦ q (r, i)) = 0 := by ext i; simp [q, hr]
        rw [hq0]; exact zero_mem_affineCone X
    rw [aeval_eq_eval, aeval_X, map_sum] at h0
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [q, hr])
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
    exact hi₀ (by simpa [q] using h0)
  have hg_not : g ∉ Ik := fun hmem ↦ by
    rcases hirrIk.mem_or_mem hmem with h1 | h5
    · rcases hirrIk.mem_or_mem h1 with h2 | h4
      · rcases hirrIk.mem_or_mem h2 with h3 | hD_m
        · exact (hirrIk.mem_or_mem h3).elim hP_terr_notMem hg₁_not
        · exact hgD_not hD_m
      · exact hg₂_not h4
    · exact hgα_not h5
  refine ⟨g, hg_not, fun v hv hgv ↦ ?_⟩
  simp only [g, map_mul] at hgv
  have hqP : MvPolynomial.eval (Function.uncurry v) P_terr ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgv)))
  have hqg₁ : ∀ r, MvPolynomial.eval (v r) h₀ ≠ 0 := fun r hr ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgv))) <| by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ r)
        (by simpa [eval_rename, Function.comp_def] using hr)
  have hqD : MvPolynomial.eval (∑ r : Fin k, v r) hD ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgv))
    rw [eval_aeval_eq_eval] at h1
    have hsum_eq : (fun i ↦ MvPolynomial.eval (Function.uncurry v)
        (∑ r : Fin k, MvPolynomial.X (r, i))) = ∑ r : Fin k, v r := by
      ext i; simp [Finset.sum_apply]
    rwa [hsum_eq] at h1
  have hv0 : ∀ r, v r ≠ 0 := fun r hvr ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul hgv) <| by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hvr])
  have hw : ∑ r : Fin k, v r ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hgv <| by
    simp only [α, aeval_X, map_sum, eval_X]
    simpa [Finset.sum_apply] using congrFun h0 i₀
  have hsm_r : ∀ r, IsSmoothPoint (projZariskiClosure X) (mk K (v r) (hv0 r)) := fun r ↦
    (isSmoothPoint_def _ _).mpr ⟨(mem_affineCone_iff_mk_mem (hv0 r)).mp (hv r), by
      rw [affineTangentSpace_projZariskiClosure,
        affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ (hv0 r) rfl,
        affineConeDim_projZariskiClosure, affineConeDim_def]
      have h1 := (hsmC (v r) (hv r) (hqg₁ r)).1
      rwa [hI_eq] at h1⟩
  have hw_mem : ∑ r : Fin k, v r ∈ affineCone (secantVariety k X) := by
    rw [← secantVariety_projZariskiClosure, secantVariety_def]
    refine affineCone_mono (subset_projZariskiClosure (secantLocus k (projZariskiClosure X))) ?_
    rw [affineCone_secantLocus_eq_range_sum]
    exact ⟨v, hv, rfl⟩
  have hsm_w : IsSmoothPoint (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) :=
    (isSmoothPoint_def _ _).mpr ⟨(mem_affineCone_iff_mk_mem hw).mp hw_mem, by
      rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ hw rfl, affineConeDim_def]
      exact hhD_sm _ hw_mem hqD⟩
  have hle := iSup_affineTangentSpace_le_secantVariety X hv hv0 hw
  have hspan_le : Submodule.span K (Set.range fun rs : Fin k × S ↦
      fun i ↦ MvPolynomial.eval (v rs.1) (v_poly rs.2 i)) ≤
      ⨆ r : Fin k, affineTangentSpace X (mk K (v r) (hv0 r)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨r, s⟩, rfl⟩
    refine le_iSup (fun r ↦ affineTangentSpace X (mk K (v r) (hv0 r))) r ?_
    rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ (hv0 r) rfl,
      ← zariskiTangentSubspace_congr_ideal hI_eq (v r)]
    exact (hsmC (v r) (hv r) (hqg₁ r)).2.symm ▸ Submodule.subset_span ⟨s, rfl⟩
  have hdim_ge : affineConeDim K (secantVariety k X) ≤
      Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (mk K (v r) (hv0 r))) :=
    (hP_terr_rk (Function.uncurry v) hqP).trans (Submodule.finrank_mono hspan_le)
  have haff_eq : (⨆ r : Fin k, affineTangentSpace X (mk K (v r) (hv0 r))) =
      affineTangentSpace (secantVariety k X) (mk K (∑ r : Fin k, v r) hw) :=
    Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle)
        (((isSmoothPoint_def _ _).mp hsm_w).2.symm ▸ hdim_ge))
  refine ⟨hv0, hw, hsm_r, hsm_w, haff_eq, ?_⟩
  simp only [projTangentSpace_def]
  rw [← haff_eq]; exact (OrderIso.map_iSup Subspace.submodule.symm _).symm

/-- **General Terracini's Lemma (Affine Cone Dimension Supremum Formula)**: for any irreducible
projective variety `X ⊆ ℙ K (ι → K)` in characteristic zero and every `k : ℕ`,
`affineConeDim K (secantVariety k X)` equals the supremum of
`finrank (⨆ r, affineTangentSpace X (x r))` over all `k`-tuples of smooth points of
`projZariskiClosure X`. -/
theorem terracini_affineConeDim_eq_sSup_of_isPrime {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty) (k : ℕ) :
    affineConeDim K (secantVariety k X) =
      sSup {n : ℕ | ∃ x : Fin k → ℙ K (ι → K),
        (∀ r, IsSmoothPoint (projZariskiClosure X) (x r)) ∧
        Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) = n} := by
  by_cases hk : k = 0
  · subst hk
    have hset : {n : ℕ | ∃ x : Fin 0 → ℙ K (ι → K),
        (∀ r, IsSmoothPoint (projZariskiClosure X) (x r)) ∧
        Module.finrank K ↥(⨆ r : Fin 0, affineTangentSpace X (x r)) = n} = {0} := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; exact ⟨Fin.elim0, fun r ↦ r.elim0, by simp⟩
    rw [hset, csSup_singleton, secantVariety_zero, affineConeDim_empty]
  · obtain ⟨g, hg_not, hg_terr⟩ :=
      exists_notMem_vanishingIdeal_terracini hirr hX (Nat.pos_of_ne_zero hk)
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hg_not; push Not at hg_not
    obtain ⟨p, hp, hgp⟩ := hg_not
    have hp' : ∀ r, (fun i ↦ p (r, i)) ∈ affineCone (projZariskiClosure X) := fun r ↦
      affineCone_mono (subset_projZariskiClosure X) (hp r)
    have hunc : Function.uncurry (fun r i ↦ p (r, i)) = p := by ext ⟨r, i⟩; rfl
    obtain ⟨hv0, hw, hsm_r, hsm_w, haff_eq, _⟩ :=
      hg_terr (fun r i ↦ p (r, i)) hp' (by simpa [aeval_eq_eval, hunc] using hgp)
    have hmem : affineConeDim K (secantVariety k X) ∈ {n : ℕ | ∃ x : Fin k → ℙ K (ι → K),
        (∀ r, IsSmoothPoint (projZariskiClosure X) (x r)) ∧
        Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) = n} :=
      ⟨fun r ↦ mk K (fun i ↦ p (r, i)) (hv0 r), hsm_r,
        by rw [haff_eq, ((isSmoothPoint_def _ _).mp hsm_w).2]⟩
    refine le_antisymm (le_csSup ⟨affineConeDim K (secantVariety k X), fun _ ⟨_, hx, hn⟩ ↦
      hn ▸ finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety hirr hx⟩ hmem)
      (csSup_le ⟨_, hmem⟩ fun _ ⟨_, hx, hn⟩ ↦
        hn ▸ finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety hirr hx)

/-- **General Terracini's Lemma (Projective Dimension Supremum Formula)**: for any nonempty
irreducible projective variety `X ⊆ ℙ K (ι → K)` in characteristic zero and every `k : ℕ`,
`projDim K (secantVariety k X)` equals the supremum of
`finrank (⨆ r, affineTangentSpace X (x r))` over smooth `k`-tuples minus `1`. -/
theorem terracini_projDim_eq_sSup_of_isPrime {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty) (k : ℕ) :
    projDim K (secantVariety k X) =
      sSup {n : ℕ | ∃ x : Fin k → ℙ K (ι → K),
        (∀ r, IsSmoothPoint (projZariskiClosure X) (x r)) ∧
        Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) = n} - 1 := by
  rw [projDim_def, terracini_affineConeDim_eq_sSup_of_isPrime hirr hX k]

private lemma finrank_iSup_eq_sum_of_iSupIndep {K V α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype α] {S : α → Submodule K V}
    (hind : iSupIndep S) :
    Module.finrank K ↥(⨆ a : α, S a) = ∑ a : α, Module.finrank K (S a) := by
  classical
  have hfin : ∀ s : Finset α, Module.finrank K ↥(⨆ a ∈ s, S a) = ∑ a ∈ s, Module.finrank K (S a) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, show (⨆ b ∈ insert a s, S b) = S a ⊔ (⨆ b ∈ s, S b) by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]]
      have hdisj : Disjoint (S a) (⨆ b ∈ s, S b) := by
        refine (hind a).mono_right (iSup₂_le fun b hb ↦ ?_)
        exact le_iSup₂_of_le b (fun hba ↦ ha (hba ▸ hb)) le_rfl
      have hinf : Module.finrank K ↥(S a ⊓ ⨆ b ∈ s, S b) = 0 := by
        rw [disjoint_iff.mp hdisj, finrank_bot]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ b ∈ s, S b)
      omega
  rw [show (⨆ a : α, S a) = ⨆ a ∈ Finset.univ, S a by simp]; exact hfin Finset.univ

/-- **Non-Defectivity via Independent Smooth Tangent Spaces**: if an irreducible projective
variety `X ⊆ ℙ K (ι → K)` in characteristic zero admits `k` smooth points of `projZariskiClosure X`
whose affine tangent spaces are independent (`iSupIndep`), then `X` has expected `k`-secant
dimension. -/
theorem hasExpectedSecantDim_of_isPrime_of_iSupIndep {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty)
    {k : ℕ} {x : Fin k → ℙ K (ι → K)}
    (hsm : ∀ r, IsSmoothPoint (projZariskiClosure X) (x r))
    (hind : iSupIndep fun r : Fin k ↦ affineTangentSpace X (x r)) :
    HasExpectedSecantDim K k X := by
  rw [hasExpectedSecantDim_def]
  refine le_antisymm (projDim_secantVariety_le_expectedSecantDim_of_isPrime hirr hX k) ?_
  have hle := finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety hirr hsm
  have hsum : Module.finrank K ↥(⨆ r : Fin k, affineTangentSpace X (x r)) =
      k * affineConeDim K X := by
    rw [finrank_iSup_eq_sum_of_iSupIndep hind]
    calc ∑ r : Fin k, Module.finrank K ↥(affineTangentSpace X (x r))
        = ∑ _ : Fin k, affineConeDim K X := Finset.sum_congr rfl fun r _ ↦ by
            have h := ((isSmoothPoint_def _ _).mp (hsm r)).2
            rwa [affineTangentSpace_projZariskiClosure, affineConeDim_projZariskiClosure] at h
      _ = k * affineConeDim K X := by simp
  have hadd := projDim_add_one_eq_affineConeDim hX
  rw [hsum] at hle; rw [expectedSecantDim_def, projDim_def (X := secantVariety k X)]
  have h1 : k * affineConeDim K X = k * projDim K X + k := by rw [← hadd]; ring
  exact (min_le_left _ _).trans (by omega)

/-- **Non-Defectivity via Spanning Smooth Tangent Spaces**: if an irreducible projective
variety `X ⊆ ℙ K (ι → K)` in characteristic zero admits `k` smooth points of `projZariskiClosure X`
whose affine tangent spaces span `ι → K`, then `X` has expected `k`-secant dimension. -/
theorem hasExpectedSecantDim_of_isPrime_of_iSup_eq_top {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty)
    {k : ℕ} {x : Fin k → ℙ K (ι → K)}
    (hsm : ∀ r, IsSmoothPoint (projZariskiClosure X) (x r))
    (htop : (⨆ r : Fin k, affineTangentSpace X (x r)) = ⊤) :
    HasExpectedSecantDim K k X := by
  rw [hasExpectedSecantDim_def]
  refine le_antisymm (projDim_secantVariety_le_expectedSecantDim_of_isPrime hirr hX k) ?_
  have hle := finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety hirr hsm
  rw [htop, finrank_top, Module.finrank_pi] at hle
  rw [expectedSecantDim_def, projDim_def (X := secantVariety k X)]
  exact (min_le_right _ _).trans (by omega)

/-- **Subspace-Intersection Secant Defectivity Criterion**: for an irreducible
projective variety `X ⊆ ℙ K (ι → K)` in characteristic zero with `1 ≤ k`, `X.Nonempty`, and
`k * projDim K X + k ≤ Fintype.card ι`, if there exists `h ∉ I(affineCone(X)^k)` such that for
every `v : Fin k → ι → K` with `v r ∈ affineCone (projZariskiClosure X)`, `v r ≠ 0`, and
`eval (uncurry v) h ≠ 0`, there is a subspace `W ≤ (ι → K)` of dimension `≤ 2k - 1` meeting each
`affineTangentSpace X [v r]` in dimension `≥ 2`, then `X` is `k`-secant defective. -/
theorem isSecantDefective_of_isPrime_of_notMem_vanishingIdeal_exists_subspace {K ι : Type*}
    [Field K] [CharZero K] [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (hamb : k * projDim K X + k ≤ Fintype.card ι)
    {h : MvPolynomial (Fin k × ι) K}
    (hh : h ∉ MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ affineCone X})
    (hsub : ∀ (v : Fin k → ι → K) (hv0 : ∀ r, v r ≠ 0),
      (∀ r, v r ∈ affineCone (projZariskiClosure X)) →
      MvPolynomial.eval (Function.uncurry v) h ≠ 0 →
      ∃ W : Submodule K (ι → K), Module.finrank K W ≤ 2 * k - 1 ∧
        ∀ r : Fin k, 2 ≤ Module.finrank K ↥(affineTangentSpace X (mk K (v r) (hv0 r)) ⊓ W)) :
    IsSecantDefective K k X := by
  obtain ⟨g, hg_not, hg_terr⟩ := exists_notMem_vanishingIdeal_terracini hirr hX hk
  have hirrIk := MvPolynomial.isPrime_vanishingIdeal_piFin hirr k
  have hgh : g * h ∉ MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ affineCone X} :=
    fun hmem ↦ (hirrIk.mem_or_mem hmem).elim hg_not hh
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hgh; push Not at hgh
  obtain ⟨p, hp, hghp⟩ := hgh
  rw [aeval_eq_eval, map_mul] at hghp
  let v : Fin k → ι → K := fun r i ↦ p (r, i)
  have hunc : Function.uncurry v = p := by ext ⟨r, i⟩; rfl
  have hv : ∀ r, v r ∈ affineCone (projZariskiClosure X) := fun r ↦
    affineCone_mono (subset_projZariskiClosure X) (hp r)
  obtain ⟨hv0, hw, hsm_r, hsm_w, haff_eq, _⟩ :=
    hg_terr v hv (hunc.symm ▸ left_ne_zero_of_mul hghp)
  obtain ⟨W, hW, hinf⟩ := hsub v hv0 hv (hunc.symm ▸ right_ne_zero_of_mul hghp)
  have hT_le : ∀ r, Module.finrank K ↥(affineTangentSpace X (mk K (v r) (hv0 r))) ≤
      projDim K X + 1 := fun r ↦ by
    have h1 := ((isSmoothPoint_def _ _).mp (hsm_r r)).2
    rw [affineTangentSpace_projZariskiClosure, affineConeDim_projZariskiClosure,
      ← projDim_add_one_eq_affineConeDim hX] at h1
    exact h1.le
  have hsup := finrank_iSup_le_of_finrank_inf_ge_two hk
    (fun r ↦ affineTangentSpace X (mk K (v r) (hv0 r))) W hT_le hW hinf
  rw [haff_eq, ((isSmoothPoint_def _ _).mp hsm_w).2] at hsup
  rw [isSecantDefective_def, expectedSecantDim_def, projDim_def (X := secantVariety k X)]
  have hd : 1 ≤ projDim K X := by
    have := hinf ⟨0, hk⟩; have := hT_le ⟨0, hk⟩
    have : Module.finrank K ↥(affineTangentSpace X (mk K (v ⟨0, hk⟩) (hv0 ⟨0, hk⟩)) ⊓ W) ≤
        Module.finrank K ↥(affineTangentSpace X (mk K (v ⟨0, hk⟩) (hv0 ⟨0, hk⟩))) :=
      Submodule.finrank_mono inf_le_left
    omega
  have hkd : 1 ≤ k * projDim K X := Nat.mul_pos hk hd
  omega

/-- Over an infinite field `K`, if an injective linear map `L : (Fin (m + 1) → K) →ₗ[K] (ι → K)`
(`1 ≤ m`) embeds the entire projective rational normal curve `rationalNormalCurve K m` into
`projZariskiClosure X`, then at EVERY point `p ∈ ℙ K (Fin 2 → K)`, the affine tangent space to `X`
at `map L hL (rationalNormalCurve K m p)` meets `range L` in dimension `≥ 2`. -/
theorem two_le_finrank_affineTangentSpace_inf_range_rnc_of_mem {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] {X : Set (ℙ K (ι → K))} {m : ℕ} (hm : 1 ≤ m)
    {L : (Fin (m + 1) → K) →ₗ[K] (ι → K)} (hL : Injective L)
    (hsub : Projectivization.map L hL '' Set.range (rationalNormalCurve K m) ⊆
      projZariskiClosure X)
    (p : ℙ K (Fin 2 → K)) :
    2 ≤ Module.finrank K ↥(affineTangentSpace X
        (Projectivization.map L hL (rationalNormalCurve K m p))
      ⊓ LinearMap.range L) := by
  have hsub_cone : ∀ (a : Fin 2 → K), a ≠ 0 →
      L (rationalNormalMonomials m a) ∈ affineCone (projZariskiClosure X) := fun a ha ↦ by
    have hne : L (rationalNormalMonomials m a) ≠ 0 := fun h ↦
      rationalNormalMonomials_ne_zero m ha (hL (h.trans (map_zero L).symm))
    refine (mem_affineCone_iff_mk_mem hne).mpr
      (hsub ⟨rationalNormalCurve K m (mk K a ha), ⟨_, rfl⟩, ?_⟩)
    rw [rationalNormalCurve_mk]; rfl
  induction p using Projectivization.ind with | h a ha =>
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h1 ↦ ha (funext fun i ↦ by fin_cases i <;> assumption)
    let rev : (Fin (m + 1) → K) ≃ₗ[K] (Fin (m + 1) → K) := LinearEquiv.funCongrLeft K K Fin.revPerm
    let L' : (Fin (m + 1) → K) →ₗ[K] (ι → K) := L.comp rev.toLinearMap
    have hL' : Injective L' := hL.comp rev.injective
    have hrev_mon : ∀ s : K, rev (rationalNormalMonomials m ![1, s]) =
        rationalNormalMonomials m ![s, 1] := fun s ↦ by
      ext j
      change rationalNormalMonomials m ![1, s] (Fin.rev j) = rationalNormalMonomials m ![s, 1] j
      simp only [rationalNormalMonomials_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
        one_mul, mul_one, Fin.val_rev]
      congr 1; omega
    have hsub' : ∀ s : K, L' (rationalNormalMonomials m ![1, s]) ∈
        affineCone (projZariskiClosure X) := fun s ↦ by
      change L (rev (rationalNormalMonomials m ![1, s])) ∈ _
      rw [hrev_mon s]
      exact hsub_cone (![s, 1] : Fin 2 → K)
        (fun h ↦ (one_ne_zero (α := K)) (by simpa using congrFun h 1))
    have hres := two_le_finrank_affineTangentSpace_inf_range_rnc hm hL' hsub' 0
    have hpt : Projectivization.map L hL (rationalNormalCurve K m (mk K a ha)) =
        mk K (L' (rationalNormalMonomials m ![1, 0]))
          (fun h ↦ by have h0 := hL' (h.trans (map_zero L').symm); simpa using congrFun h0 0) := by
      have ha_eq : mk K a ha = mk K (![0, 1] : Fin 2 → K)
          (fun h ↦ (one_ne_zero (α := K)) (by simpa using congrFun h 1)) := by
        rw [mk_eq_mk_iff']; refine ⟨a 1, by ext i; fin_cases i <;> simp [ha0]⟩
      rw [ha_eq, rationalNormalCurve_mk]; change mk K (L (rationalNormalMonomials m ![0, 1])) _ = _
      congr 1; exact (congrArg L (hrev_mon 0)).symm
    have hrng : LinearMap.range L' = LinearMap.range L := by
      ext y; exact ⟨fun ⟨u, hu⟩ ↦ ⟨rev u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨rev.symm u, by simp [L', hu]⟩⟩
    rwa [hpt, ← hrng]
  · have hsub1 : ∀ s : K, L (rationalNormalMonomials m ![1, s]) ∈
        affineCone (projZariskiClosure X) :=
      fun s ↦ hsub_cone ![1, s] (fun h ↦ (one_ne_zero (α := K)) (by simpa using congrFun h 0))
    have hres := two_le_finrank_affineTangentSpace_inf_range_rnc hm hL hsub1 (a 1 / a 0)
    have hpt : Projectivization.map L hL (rationalNormalCurve K m (mk K a ha)) =
        mk K (L (rationalNormalMonomials m ![1, a 1 / a 0]))
          (fun h ↦ by have h0 := hL (h.trans (map_zero L).symm); simpa using congrFun h0 0) := by
      have ha_eq : mk K a ha = mk K ![1, a 1 / a 0]
          (fun h ↦ (one_ne_zero (α := K)) (by simpa using congrFun h 0)) := by
        rw [mk_eq_mk_iff']; refine ⟨a 0, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha0]⟩
      rw [ha_eq, rationalNormalCurve_mk]; rfl
    rwa [hpt]

/-- **Chiantini--Ciliberto Rational-Normal-Curve Secant Defectivity Criterion**: if an
irreducible projective variety `X ⊆ ℙ K (ι → K)` in characteristic zero with `1 ≤ k`, `X.Nonempty`,
and `k * projDim K X + k ≤ Fintype.card ι` admits `h ∉ I(affineCone(X)^k)` such that every
`k`-tuple `v` with `h(v) ≠ 0` lies on a degree-`m` (`1 ≤ m ≤ 2k - 2`) rational normal curve
`map L hL '' range (rationalNormalCurve K m) ⊆ projZariskiClosure X`, then `X` is `k`-secant
defective. -/
theorem isSecantDefective_of_isPrime_rnc {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (hX : X.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (hamb : k * projDim K X + k ≤ Fintype.card ι)
    {h : MvPolynomial (Fin k × ι) K}
    (hh : h ∉ MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ affineCone X})
    (hrnc : ∀ (v : Fin k → ι → K) (hv0 : ∀ r, v r ≠ 0),
      (∀ r, v r ∈ affineCone (projZariskiClosure X)) →
      MvPolynomial.eval (Function.uncurry v) h ≠ 0 →
      ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 2 * k - 2) (L : (Fin (m + 1) → K) →ₗ[K] (ι → K))
        (hL : Injective L),
        Projectivization.map L hL '' Set.range (rationalNormalCurve K m) ⊆ projZariskiClosure X ∧
        ∀ r : Fin k, mk K (v r) (hv0 r) ∈
          Projectivization.map L hL '' Set.range (rationalNormalCurve K m)) :
    IsSecantDefective K k X :=
  isSecantDefective_of_isPrime_of_notMem_vanishingIdeal_exists_subspace hirr hX hk hamb hh <|
    fun v hv0 hv hvh ↦ by
      obtain ⟨m, hm1, hm2, L, hL, hsub, hmem⟩ := hrnc v hv0 hv hvh
      refine ⟨LinearMap.range L, ?_, fun r ↦ ?_⟩
      · have hdim : Module.finrank K (LinearMap.range L) = m + 1 := by
          rw [LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Fintype.card_fin]
        omega
      · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hmem r
        rw [← hp]
        exact two_le_finrank_affineTangentSpace_inf_range_rnc_of_mem hm1 hL hsub p

end Projectivization

end TerraciniAndCriteria

/-! ### Section 4: Concrete witness over `ℚ` -/

section Witnesses

/-- Concrete witness over `ℚ`: the affine chart of the rational normal conic
`{[1 : t : t^2] | t ∈ ℚ} ⊆ ℙ ℚ (Fin 3 → ℚ)` has a prime affine-cone vanishing ideal (via
`isPrime_vanishingIdeal_affineCone_of_param`) and satisfies the general expected `2`-secant
dimension bound and parametrization-free non-defectivity criterion
`hasExpectedSecantDim_of_isPrime_of_iSup_eq_top`. -/
theorem Projectivization.witness_general_terracini_conic_rat :
    let X : Set (ℙ ℚ (Fin 3 → ℚ)) :=
      {x | ∃ t : ℚ, x = mk ℚ ![1, t, t ^ 2]
        (fun h ↦ (one_ne_zero (α := ℚ)) (by simpa using congrFun h 0))}
    (MvPolynomial.vanishingIdeal ℚ (affineCone X)).IsPrime ∧
      projDim ℚ (secantVariety 2 X) ≤ expectedSecantDim 2 (projDim ℚ X) 2 ∧
      HasExpectedSecantDim ℚ 2 X := by
  intro X
  let ψ : Fin 3 → MvPolynomial Unit ℚ :=
    ![1, MvPolynomial.X (), MvPolynomial.X () ^ 2]
  have hparam : affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure ℚ
      (Set.range fun tu : ℚ × (Unit → ℚ) ↦ fun i ↦ tu.1 * MvPolynomial.eval tu.2 (ψ i)) := by
    rw [affineCone_projZariskiClosure]; congr 1
    ext v; rw [mem_affineCone_iff]; constructor
    · rintro (rfl | ⟨hv, t, ht⟩)
      · exact ⟨(0, fun _ ↦ 0), by ext i; simp⟩
      · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp ht
        refine ⟨(c, fun _ ↦ t), ?_⟩
        ext i; fin_cases i <;> simp [ψ, ← hc]
    · rintro ⟨⟨c, u⟩, rfl⟩
      by_cases hc : c = 0
      · left; ext i; simp [hc]
      · right
        have hne : (fun i : Fin 3 ↦ c * MvPolynomial.eval u (ψ i)) ≠ 0 := fun h ↦
          hc (by simpa [ψ] using congrFun h 0)
        refine ⟨hne, u (), (mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨c, ?_⟩⟩
        ext i; fin_cases i <;> simp [ψ]
  have hirr : (MvPolynomial.vanishingIdeal ℚ (affineCone X)).IsPrime :=
    isPrime_vanishingIdeal_affineCone_of_param hparam
  have hX : X.Nonempty := ⟨_, 0, rfl⟩
  have hle : projDim ℚ (secantVariety 2 X) ≤ expectedSecantDim 2 (projDim ℚ X) 2 := by
    simpa using projDim_secantVariety_le_expectedSecantDim_of_isPrime hirr hX 2
  have hexp : HasExpectedSecantDim ℚ 2 X := by
    let p₀ : Fin 3 → ℚ := ![1, 0, 0]
    let p₁ : Fin 3 → ℚ := ![1, 1, 1]
    have hp₀ : p₀ ≠ 0 := fun h ↦ (one_ne_zero (α := ℚ)) (by simpa [p₀] using congrFun h 0)
    have hp₁ : p₁ ≠ 0 := fun h ↦ (one_ne_zero (α := ℚ)) (by simpa [p₁] using congrFun h 0)
    let x : Fin 2 → ℙ ℚ (Fin 3 → ℚ) := ![mk ℚ p₀ hp₀, mk ℚ p₁ hp₁]
    have hψ₀ : (fun i : Fin 3 ↦ eval (0 : Unit → ℚ) (ψ i)) = p₀ := by
      ext i; fin_cases i <;> simp [ψ, p₀]
    have hψ₁ : (fun i : Fin 3 ↦ eval (fun _ ↦ (1 : ℚ)) (ψ i)) = p₁ := by
      ext i; fin_cases i <;> simp [ψ, p₁]
    have hle₀ : paramAffineTangentSubspace ψ 0 ≤ affineTangentSpace X (x 0) := by
      have h := paramAffineTangentSubspace_le_affineTangentSpace hparam (u := 0) (by rwa [hψ₀])
      have hmk : mk ℚ (fun i ↦ eval (0 : Unit → ℚ) (ψ i)) (by rwa [hψ₀]) = x 0 := by
        dsimp only [x]; simp only [Matrix.cons_val_zero]; congr 1
      exact hmk ▸ h
    have hle₁ : paramAffineTangentSubspace ψ (fun _ ↦ 1) ≤ affineTangentSpace X (x 1) := by
      have h := paramAffineTangentSubspace_le_affineTangentSpace hparam
        (u := fun _ ↦ 1) (by rwa [hψ₁])
      have hmk : mk ℚ (fun i ↦ eval (fun _ ↦ (1 : ℚ)) (ψ i)) (by rwa [hψ₁]) = x 1 := by
        dsimp only [x]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1
      exact hmk ▸ h
    have hv0 : p₀ ∈ affineTangentSpace X (x 0) :=
      hle₀ (by rw [← hψ₀]; exact eval_mem_paramAffineTangentSubspace ψ 0)
    have hv1 : (![0, 1, 0] : Fin 3 → ℚ) ∈ affineTangentSpace X (x 0) :=
      hle₀ (range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0
        ⟨fun _ ↦ 1, by ext i; fin_cases i <;> simp [ψ, mulVec, dotProduct, pderiv_X]⟩)
    have hv2 : p₁ ∈ affineTangentSpace X (x 1) :=
      hle₁ (by rw [← hψ₁]; exact eval_mem_paramAffineTangentSubspace ψ (fun _ ↦ 1))
    have hQ : MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 ∈
        MvPolynomial.vanishingIdeal ℚ (affineCone X) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]; intro v hv
      rcases mem_affineCone_iff.mp hv with rfl | ⟨_, t, ht⟩
      · simp
      · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp ht
        have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
        simp only [aeval_eq_eval, map_sub, map_mul, map_pow, eval_X, ← h0, ← h1, ← h2]
        ring
    have hdim_le : ∀ r : Fin 2, Module.finrank ℚ ↥(affineTangentSpace X (x r)) ≤ 2 := fun r ↦ by
      have hne_top : affineTangentSpace X (x r) ≠ ⊤ := fun htop ↦ by
        have hu : ∀ u : Fin 3 → ℚ, u ∈ affineTangentSpace X (x r) := fun u ↦ htop ▸ trivial
        fin_cases r
        · have htan := affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hp₀ (x := x 0) rfl
          have hmem := MvPolynomial.mem_zariskiTangentSubspace_iff.mp (htan ▸ hu ![0, 0, 1])
          have h0 := congrFun hmem ⟨_, hQ⟩
          simp [p₀, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fin.sum_univ_three,
            pderiv_X] at h0
        · have htan := affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hp₁ (x := x 1) rfl
          have hmem := MvPolynomial.mem_zariskiTangentSubspace_iff.mp (htan ▸ hu ![1, 0, 0])
          have h0 := congrFun hmem ⟨_, hQ⟩
          simp [p₁, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fin.sum_univ_three,
            pderiv_X] at h0
      have hlt : Module.finrank ℚ ↥(affineTangentSpace X (x r)) <
          Module.finrank ℚ (Fin 3 → ℚ) := Submodule.finrank_lt hne_top
      rw [Module.finrank_pi, Fintype.card_fin] at hlt; omega
    have hdim_ge : 2 ≤ affineConeDim ℚ X := by
      have hli : LinearIndependent ℚ ![p₀, (![0, 1, 0] : Fin 3 → ℚ)] :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          fin_cases i
          · simpa [Fin.sum_univ_two, p₀] using congrFun hg 0
          · simpa [Fin.sum_univ_two, p₀] using congrFun hg 1
      have h2 : 2 ≤ Module.finrank ℚ ↥(paramAffineTangentSubspace ψ 0) := by
        rw [show (2 : ℕ) = Module.finrank ℚ ↥(Submodule.span ℚ
            (Set.range ![p₀, (![0, 1, 0] : Fin 3 → ℚ)])) by
          rw [finrank_span_eq_card hli, Fintype.card_fin]]
        exact Submodule.finrank_mono (Submodule.span_le.mpr <| by
          rintro _ ⟨a, rfl⟩; fin_cases a
          · rw [← hψ₀]; exact eval_mem_paramAffineTangentSubspace ψ 0
          · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0
              ⟨fun _ ↦ 1, by ext i; fin_cases i <;> simp [ψ, mulVec, dotProduct, pderiv_X]⟩)
      have hter := terracini_affineConeDim_eq_sSup hparam 1
      rw [secantVariety_one, affineConeDim_projZariskiClosure] at hter
      have hmem : Module.finrank ℚ ↥(paramAffineTangentSubspace ψ 0) ∈
          {r : ℕ | ∃ u : Fin 1 → Unit → ℚ,
            Module.finrank ℚ ↥(⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j)) = r} :=
        ⟨fun _ ↦ 0, by rw [iSup_const]⟩
      have hbdd : BddAbove {r : ℕ | ∃ u : Fin 1 → Unit → ℚ,
          Module.finrank ℚ ↥(⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j)) = r} :=
        ⟨3, fun _ ⟨_, hr⟩ ↦ hr ▸ (Submodule.finrank_le _).trans (by simp)⟩
      exact h2.trans (hter ▸ le_csSup hbdd hmem)
    have hsm : ∀ r : Fin 2, IsSmoothPoint (projZariskiClosure X) (x r) := fun r ↦ by
      have hx_mem : x r ∈ projZariskiClosure X := subset_projZariskiClosure X <| by
        fin_cases r
        · exact ⟨0, by simp [x, p₀]⟩
        · exact ⟨1, by simp [x, p₁]⟩
      refine (isSmoothPoint_def _ _).mpr ⟨hx_mem, ?_⟩
      rw [affineTangentSpace_projZariskiClosure, affineConeDim_projZariskiClosure]
      exact le_antisymm ((hdim_le r).trans hdim_ge)
        (affineConeDim_le_finrank_affineTangentSpace_of_isPrime hirr hx_mem)
    refine hasExpectedSecantDim_of_isPrime_of_iSup_eq_top hirr hX hsm (eq_top_iff.mpr fun v _ ↦ ?_)
    rw [show v = (v 0 - v 2) • ![1, 0, 0] + (v 1 - v 2) • ![0, 1, 0] + v 2 • ![1, 1, 1] by
      ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : Fin 2) hv0))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : Fin 2) hv1)))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1 : Fin 2) hv2))
  exact ⟨hirr, hle, hexp⟩

end Witnesses

