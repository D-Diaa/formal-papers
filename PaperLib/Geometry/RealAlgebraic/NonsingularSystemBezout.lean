/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Affine Bézout Cardinality Bound for Nonsingular Real Polynomial Systems

This module proves an explicit affine Bézout upper bound on the number of common zeros of `m` real
polynomials `G : Fin m → MvPolynomial (Fin m) ℝ` of total degrees `δ : Fin m → ℕ` whose `m × m`
Jacobian determinant `det (∂ G_i / ∂ x_l)` is nonzero at every common zero:

`{x | ∀ i, eval x (G i) = 0}.Finite` and `Nat.card (TauCeti.affineZeroLocus G) ≤ ∏ i, δ i`.

## Main declarations

- `MvPolynomial.card_commonZeros_le_prod_of_jacobianDet_ne_zero`: finiteness and Bézout product
  bound on common zeros of `m` polynomials in `m` variables with nonvanishing Jacobian determinant.
-/

@[expose] public section

open Set MvPolynomial

namespace MvPolynomial
/-! ### 3. Affine Bézout Bound for Non-Uniform Degree Vectors -/

section AffineBezoutGeneral

/-- Over a field `K`, if an `M × M` matrix `A` has nonzero determinant, then for every `s ≤ M`,
its first `s` rows admit an invertible `s × s` minor. -/
private lemma exists_submatrix_det_ne_zero_of_det_ne_zero {K : Type*} [Field K] {M s : ℕ}
    (hs : s ≤ M) (A : Matrix (Fin M) (Fin M) K) (hdet : A.det ≠ 0) :
    ∃ col : Fin s ↪ Fin M,
      (Matrix.of fun (i j : Fin s) ↦ A ⟨j.1, by omega⟩ (col i)).det ≠ 0 := by
  classical
  have hrow_li : LinearIndependent K (fun r : Fin M ↦ A r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let emb : Fin s ↪ Fin M := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Matrix (Fin s) (Fin M) K := Matrix.of fun j c ↦ A (emb j) c
  have hB_row_li : LinearIndependent K (fun j : Fin s ↦ B j) := hrow_li.comp emb emb.injective
  have hB_surj : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hrank : B.rank = s := by
      have hli_rank := B.rank_eq_finrank_span_row
      have hrow_eq : B.row = fun j : Fin s ↦ B j := rfl
      rw [hli_rank, hrow_eq, finrank_span_eq_card hB_row_li, Fintype.card_fin]
    have hfin : Module.finrank K (LinearMap.range B.mulVecLin) =
        Module.finrank K (Fin s → K) := by
      rw [Module.finrank_fin_fun]
      exact hrank
    exact Submodule.eq_top_of_finrank_eq hfin
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := hB_surj y
    rw [← hv]
    have hmul : B.mulVecLin v = ∑ c : Fin M, v c • B.col c := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range (fun c : Fin M ↦ B.col c))
  have hI_top : Submodule.span K I = ⊤ := hI_span.trans hspan_cols
  let b : Module.Basis I K (Fin s → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have _ : Finite I := Module.Finite.finite_basis b
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  have hpick : ∀ i : Fin s, ∃ c : Fin M, B.col c = (eI i).1 := fun i ↦ hI_sub (eI i).2
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    apply eI.injective
    apply Subtype.ext
    rw [← hf i₁, ← hf i₂, hEq]
  let col : Fin s ↪ Fin M := ⟨f, hf_inj⟩
  refine ⟨col, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli_cols : LinearIndependent K
      (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row := by
    have hfun : (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row =
        (fun i : Fin s ↦ (eI i).1) := by
      funext i j
      exact congrFun (hf i) j
    rw [hfun]
    exact hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

/-- If `G : Fin M → MvPolynomial (Fin M) ℝ` has Jacobian determinant `u`, then for every
`s : Fin (M + 1)` the quotient of `Localization.Away u` by the first `s` equations has Krull
dimension at most `M - s`. -/
private lemma ringKrullDim_localizationAway_quotient_le_of_jacobianDet {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) ℝ) :
    let u : MvPolynomial (Fin M) ℝ := (Matrix.of fun (i j : Fin M) ↦ pderiv j (G i)).det
    ∀ s : Fin (M + 1),
      ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin s.1 ↦
        algebraMap (MvPolynomial (Fin M) ℝ) (Localization.Away u) (G ⟨i.1, by omega⟩))) ≤
        ((M - s.1 : ℕ) : WithBot ℕ∞) := by
  classical
  intro u s
  let R := MvPolynomial (Fin M) ℝ
  let L := Localization.Away u
  let gs : Fin s.1 → R := fun i ↦ G ⟨i.1, by omega⟩
  let I : Ideal R := Ideal.span (Set.range gs)
  let S := R ⧸ I
  let IL : Ideal L := I.map (algebraMap R L)
  have hIL_eq : Ideal.span (Set.range fun i : Fin s.1 ↦ algebraMap R L (gs i)) = IL := by
    change Ideal.span (Set.range (algebraMap R L ∘ gs)) = (Ideal.span (Set.range gs)).map _
    rw [Ideal.map_span, Set.range_comp]
  rw [hIL_eq]
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  let uS : S := Ideal.Quotient.mk I u
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have _ : IsLocalization.Away uS (L ⧸ IL) := IsLocalization.Away.quotient u I
  let P₀ : Ideal S := P.under S
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap _
  have huS_notMem : uS ∉ P₀ := by
    intro hmem
    have hunit : IsUnit (algebraMap S (L ⧸ IL) uS) :=
      IsLocalization.Away.algebraMap_isUnit uS
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem hunit)
  let q : Ideal R := P₀.comap (Ideal.Quotient.mk I)
  have _ : q.IsPrime := Ideal.IsPrime.comap _
  have hu_notMem : u ∉ q := huS_notMem
  let κ := FractionRing (R ⧸ q)
  let φ : R →+* κ := (algebraMap (R ⧸ q) κ).comp (Ideal.Quotient.mk q)
  have hφ_ker : ∀ r : R, φ r = 0 ↔ r ∈ q := fun r ↦ by
    simp only [φ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin M) (Fin M) κ := Matrix.of fun i j ↦ φ (pderiv j (G i))
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = φ u := by
      change (Matrix.of fun i j ↦ φ (pderiv j (G i))).det =
        φ (Matrix.of fun i j ↦ pderiv j (G i)).det
      rw [RingHom.map_det]
      rfl
    rw [hmap]
    exact mt (hφ_ker u).mp hu_notMem
  obtain ⟨col, hcol_det⟩ :=
    exists_submatrix_det_ne_zero_of_det_ne_zero (Nat.lt_succ_iff.mp s.2) A hA_det
  have hminor_notMem : AlgebraicGeometry.Parahoric.jacobianMinor gs col ∉ q := by
    have hmap : φ (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
        (Matrix.of fun (i j : Fin s.1) ↦ A ⟨j.1, by omega⟩ (col i)).det := by
      rw [AlgebraicGeometry.Parahoric.jacobianMinor_def, RingHom.map_det]
      rfl
    intro hmem
    exact hcol_det (hmap.symm.trans ((hφ_ker _).mpr hmem))
  let pres := Algebra.PreSubmersivePresentation.naive (R := ℝ) (v := gs) col col.injective
  have hjac_eq : pres.jacobian =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col) := by
    rw [pres.jacobian_eq_jacobiMatrix_det]
    have hmat : pres.jacobiMatrix = Matrix.of fun i j ↦ pderiv (col i) (gs j) :=
      Matrix.ext fun i j ↦
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (R := ℝ) (v := gs) col col.injective _ _ i j
    rw [hmat, ← AlgebraicGeometry.Parahoric.jacobianMinor_def]
    change algebraMap pres.Ring S (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
    rw [pres.algebraMap_eq]
    have haeval : aeval pres.val = Ideal.Quotient.mkₐ ℝ I := by
      ext j
      simp only [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun haeval (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
  have hjac_notMem : pres.jacobian ∉ P₀ := by
    rw [hjac_eq]
    exact hminor_notMem
  have hdim_pres : pres.dimension = M - s.1 := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension (M - s.1) ℝ
      (Localization.Away pres.jacobian) := by
    rw [← hdim_pres]
    exact pres.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away pres.jacobian)
  have hdisj : Disjoint (Submonoid.powers pres.jacobian : Set S) (P₀ : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let P₁ : Ideal (Localization.Away pres.jacobian) :=
    P₀.map (algebraMap S (Localization.Away pres.jacobian))
  have hP₁_prime : P₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP₀_prime hdisj
  have _ : Nontrivial (Localization.Away pres.jacobian) := ⟨⟨0, 1, fun h01 ↦
    hP₁_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₁ (h01 ▸ P₁.zero_mem) isUnit_one)⟩⟩
  have hht1 : P.height = P₀.height := (IsLocalization.height_under (Submonoid.powers uS) P).symm
  have hht2 : P₁.height = P₀.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers pres.jacobian) P₀ hdisj
  have hht3 : (P₁.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away pres.jacobian) :=
    Ideal.height_le_ringKrullDim_of_ne_top hP₁_prime.ne_top
  have hdim_smooth :
      ringKrullDim (Localization.Away pres.jacobian) = ((M - s.1 : ℕ) : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension ℝ (M - s.1)
  have hht_le : (P.height : WithBot ℕ∞) ≤ ((M - s.1 : ℕ) : WithBot ℕ∞) := by
    rw [hht1, ← hht2]
    exact hht3.trans_eq hdim_smooth
  exact_mod_cast hht_le

/-- **Affine Bézout bound for zero-dimensional regular systems**: if
`G : Fin M → MvPolynomial (Fin M) ℝ` satisfies `(G k).totalDegree ≤ δ k` and has nonvanishing
Jacobian determinant at every common zero `x ∈ TauCeti.affineZeroLocus G`, then
`TauCeti.affineZeroLocus G` is finite of cardinality at most `∏ k, δ k`. -/
theorem card_commonZeros_le_prod_of_jacobianDet_ne_zero {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) ℝ) (δ : Fin M → ℕ)
    (hdeg : ∀ k, (G k).totalDegree ≤ δ k)
    (hdet : ∀ x ∈ TauCeti.affineZeroLocus G,
      eval x (Matrix.of fun k l ↦ pderiv l (G k)).det ≠ 0) :
    Finite (TauCeti.affineZeroLocus G) ∧
      Nat.card (TauCeti.affineZeroLocus G) ≤ ∏ k : Fin M, δ k := by
  classical
  let u : MvPolynomial (Fin M) ℝ := (Matrix.of fun k l ↦ pderiv l (G k)).det
  let R := MvPolynomial (Fin M) ℝ
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin M ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet G
  have hbezout : Nat.card (minimalPrimes A) ≤ ∏ k : Fin M, δ k :=
    AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (M := M) (t := M) le_rfl u G δ hdeg
      hdim_all
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    have hlast := hdim_all (Fin.last M)
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero] at hlast
    exact hlast
  let evL : TauCeti.affineZeroLocus G → (L →+* ℝ) := fun x ↦
    IsLocalization.Away.lift u (g := eval x.1) (isUnit_iff_ne_zero.mpr (hdet x.1 x.2))
  let evA : TauCeti.affineZeroLocus G → (A →+* ℝ) := fun x ↦
    Ideal.Quotient.lift IL (evL x) fun y hy ↦ by
      have hker : IL ≤ RingHom.ker (evL x) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change evL x (algebraMap R L (G k)) = 0
        rw [IsLocalization.Away.lift_eq]
        exact (TauCeti.mem_affineZeroLocus.mp x.2) k
      exact hker hy
  let φ : TauCeti.affineZeroLocus G → minimalPrimes A := fun x ↦
    ⟨RingHom.ker (evA x), by
      have hsurj : Function.Surjective (evA x) := fun r ↦
        ⟨Ideal.Quotient.mk IL (algebraMap R L (C r)), by
          change evL x (algebraMap R L (C r)) = r
          rw [IsLocalization.Away.lift_eq, eval_C]⟩
      have hmax : (RingHom.ker (evA x)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (evA x) hsurj
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle ↦ ?_⟩
      have hht0 : (RingHom.ker (evA x)).height = 0 := by
        have hle0 : ((RingHom.ker (evA x)).height : WithBot ℕ∞) ≤ 0 :=
          (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top).trans hdimA
        have hle0' : (RingHom.ker (evA x)).height ≤ 0 := by exact_mod_cast hle0
        exact le_antisymm hle0' bot_le
      by_contra hnotle
      have hlt : Q < RingHom.ker (evA x) := lt_of_le_of_ne hle fun hEq ↦ hnotle hEq.ge
      have _ : Q.IsPrime := hQ.1
      have _ : (RingHom.ker (evA x)).IsPrime := hmax.isPrime
      have h1 : Q.height < (RingHom.ker (evA x)).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      rw [hht0] at h1
      exact not_lt_bot h1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    have hker_eq : RingHom.ker (evA x₁) = RingHom.ker (evA x₂) := congrArg Subtype.val hEq
    apply Subtype.ext
    funext r
    let p : R := X r - C (x₁.1 r)
    have hmem1 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₁) := by
      change evL x₁ (algebraMap R L p) = 0
      rw [IsLocalization.Away.lift_eq]
      simp [p]
    have hmem2 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₂) :=
      hker_eq ▸ hmem1
    change evL x₂ (algebraMap R L p) = 0 at hmem2
    rw [IsLocalization.Away.lift_eq] at hmem2
    simp only [p, map_sub, eval_X, eval_C, sub_eq_zero] at hmem2
    exact hmem2.symm
  have _ : Finite (minimalPrimes A) := by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing IL
    exact minimalPrimes.finite_of_isNoetherianRing A
  exact ⟨Finite.of_injective φ hφ_inj, (Nat.card_le_card_of_injective φ hφ_inj).trans hbezout⟩

end AffineBezoutGeneral

end MvPolynomial
