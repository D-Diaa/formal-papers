/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteLocalFormula
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Upper Semicontinuity and Reduction Surjectivity on Double Function Fields

This file proves elementary upper semicontinuity of Riemann–Roch dimension under Deuring
specialization on a double function field `DoubleField Ω M F` over an algebraically closed field
`Ω`: for every divisor `D : Divisor M (DoubleField Ω M F)` and every place `P : Place Ω M`,
`D.dim ≤ (specDiv hM hF P D).dim`, and when equality holds the reduction map `reduceAtP hM P`
surjects onto `riemannRochSpace (specDiv hM hF P D)`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
-/

public section

open TauCeti AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section LinearAlgebraHelpers

/-- From `n` linearly independent vectors in `I → K` (`I` finite), extract `n` coordinates
yielding a nonsingular `n × n` submatrix. -/
private theorem exists_submatrix_det_ne_zero {K : Type*} [Field K] {I : Type*} [Finite I] {n : ℕ}
    {v : Fin n → I → K} (hv : LinearIndependent K v) :
    ∃ idx : Fin n → I, (Matrix.of fun i j ↦ v i (idx j)).det ≠ 0 := by
  classical
  let _ := Fintype.ofFinite I
  let cols : I → (Fin n → K) := fun ι i ↦ v i ι
  have hspan : Submodule.span K (Set.range cols) = ⊤ := by
    by_contra hne
    let W := Submodule.span K (Set.range cols)
    have hnt : Nontrivial ((Fin n → K) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : (Fin n → K) ⧸ W)
    let bQ := Module.Basis.ofVectorSpace K ((Fin n → K) ⧸ W)
    have hex_i : ∃ i, bQ.repr q₀ i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq₀ (bQ.repr.injective (by rw [map_zero]; ext i; exact hall i))
    obtain ⟨i₀, hi₀⟩ := hex_i
    let φ : (Fin n → K) →ₗ[K] K := (bQ.coord i₀).comp W.mkQ
    have hφ_ker : ∀ x ∈ W, φ x = 0 := fun x hx ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx,
        map_zero]
    have hφ_ne : φ ≠ 0 := by
      intro h0
      obtain ⟨x₀, hx₀⟩ := Submodule.mkQ_surjective W q₀
      have h1 : φ x₀ = 0 := by rw [h0]; rfl
      change bQ.repr (W.mkQ x₀) i₀ = 0 at h1
      rw [hx₀] at h1
      exact hi₀ h1
    let c : Fin n → K := fun i ↦ φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hφ_ne; apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, show φ (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply, smul_zero]
    have hlin : ∑ i : Fin n, c i • v i = 0 := by
      ext ι
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcol : cols ι = ∑ i : Fin n, v i ι • Pi.single i (1 : K) := by
        ext j; simp [cols, Finset.sum_apply, Pi.single_apply]
      have h0 : φ (cols ι) = 0 := hφ_ker _ (Submodule.subset_span ⟨ι, rfl⟩)
      rw [hcol, map_sum] at h0
      simpa [c, smul_eq_mul, mul_comm] using h0
    have hall := Fintype.linearIndependent_iff.mp hv c hlin
    exact hc_ne (funext hall)
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent K (Set.range cols)
  have hS_top : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : S → Fin n → K)) := by
    rw [Subtype.range_coe, hS_span, hspan]
  let b : Module.Basis S K (Fin n → K) := Module.Basis.mk hS_li hS_top
  have hS_fin : Fintype S := Set.Finite.fintype (Set.finite_range cols |>.subset hS_sub)
  have hcard : Fintype.card S = n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e' : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let idx : Fin n → I := fun j ↦ (hS_sub (e' j).2).choose
  have hidx : ∀ j : Fin n, cols (idx j) = (e' j).1 := fun j ↦ (hS_sub (e' j).2).choose_spec
  refine ⟨idx, ?_⟩
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ v i (idx j)
  have hcol_li : LinearIndependent K (fun j ↦ fun i ↦ A i j) := by
    have h1 : (fun j ↦ fun i ↦ A i j) = (fun s : S ↦ s.1) ∘ e' := by
      ext j i; exact congrFun (hidx j) i
    rw [h1]
    exact hS_li.comp e' e'.injective
  let L : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' A
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have h0 : ∑ j : Fin n, w j • (fun i ↦ A i j) = 0 := by
      ext i
      have := congrFun hw i
      simpa [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        using this
    exact funext (Fintype.linearIndependent_iff.mp hcol_li w h0)
  let eL : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  have hdet_mul : LinearMap.det L * LinearMap.det eL.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : L.comp eL.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro w; exact eL.apply_symm_apply w
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_toLin'] at hdet_mul
  exact left_ne_zero_of_mul_eq_one hdet_mul

/-- Elementary row operations subtracting `∑ j ∈ s, a j • row j.succ` from `row 0` preserve the
determinant of a `(k + 1) × (k + 1)` matrix. -/
private theorem det_sub_rows_eq {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (a : Fin k → K) (s : Finset (Fin k)) :
    (Matrix.updateRow A 0 (A 0 - ∑ j ∈ s, a j • A j.succ)).det = A.det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    rw [Finset.sum_insert hj₀, sub_add_eq_sub_sub, sub_right_comm]
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.updateRow A 0 (A 0 - ∑ j ∈ s, a j • A j.succ)
    have hupd : Matrix.updateRow A 0 (A 0 - ∑ j ∈ s, a j • A j.succ - a j₀ • A j₀.succ) =
        Matrix.updateRow B 0 (B 0 + (-a j₀) • B j₀.succ) := by
      ext i m
      by_cases hi : i = 0
      · subst hi
        simp [B, sub_eq_add_neg, neg_smul]
      · simp [B, Matrix.updateRow_ne hi]
    exact (congrArg Matrix.det hupd).trans
      ((Matrix.det_updateRow_add_smul_self B (Fin.succ_ne_zero j₀).symm (-a j₀)).trans ih)

private theorem linearIndependent_fin_cons_of {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {k : ℕ} {u : V} {w : Fin k → V} (hw : LinearIndependent K w)
    (hu : u ∉ Submodule.span K (Set.range w)) :
    LinearIndependent K (Fin.cons (α := fun _ ↦ V) u w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hc0 : c 0 = 0 := by
    by_contra hne
    apply hu
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j ↦ -((c 0)⁻¹ * c j.succ), ?_⟩
    have h1 : c 0 • u = -∑ j : Fin k, c j.succ • w j := eq_neg_of_add_eq_zero_left hc
    have h2 : u = (c 0)⁻¹ • (-∑ j : Fin k, c j.succ • w j) := by
      rw [← h1, inv_smul_smul₀ hne]
    rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, smul_smul]
  rw [hc0, zero_smul, zero_add] at hc
  have hrest := Fintype.linearIndependent_iff.mp hw (fun j ↦ c j.succ) hc
  intro i
  cases i using Fin.cases with
  | zero => exact hc0
  | succ j => exact hrest j

end LinearAlgebraHelpers

section UpperSemicontinuity

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

/-- If `a = ∑ i, c i ⊗ b i` in an `Ω`-basis `b` of `F` and `c i₀ ≠ 0`, then
`(constPlace F hM P).ord (swapDF a) ≤ P.ord (c i₀)`. -/
private theorem ord_tensor_le_of_coeff_ne_zero (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M)
    {ι : Type*} (b : Module.Basis ι Ω F) (c : ι →₀ M) {i₀ : ι} (hi₀ : i₀ ∈ c.support) :
    (constPlace F hM P).ord (swapDF Ω M F (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (c.sum fun i m ↦ m ⊗ₜ[Ω] b i))) ≤ P.ord (c i₀) := by
  classical
  have hsupp_ne : c.support.Nonempty := ⟨i₀, hi₀⟩
  let n : ℤ := c.support.inf' hsupp_ne fun i ↦ P.ord (c i)
  have hn_le : ∀ i ∈ c.support, n ≤ P.ord (c i) := fun i hi ↦ Finset.inf'_le _ hi
  obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne fun i ↦ P.ord (c i)
  obtain ⟨π, hπ⟩ := Place.exists_isUniformizer P
  have hπ1 : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπ
  have hπ0 : π ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hπ1; omega
  let c' : ι → M := fun i ↦ π ^ (-n) * c i
  have hc'_int : ∀ i ∈ c.support, c' i ∈ P.integers := fun i hi ↦ by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (zpow_ne_zero _ hπ0)
      (Finsupp.mem_support_iff.mp hi), P.ord_zpow π (-n), hπ1, mul_one]
    have := hn_le i hi; omega
  let a : M ⊗[Ω] F := c.sum fun i m ↦ m ⊗ₜ[Ω] b i
  let z : DoubleField Ω M F := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a
  let a' : M ⊗[Ω] F := ∑ i ∈ c.support, c' i ⊗ₜ[Ω] b i
  let z' : DoubleField Ω M F := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
  have hz'_eq : z' = includeLeftDF Ω M F (π ^ (-n)) * z := by
    change algebraMap (M ⊗[Ω] F) _ a' = includeLeftDF Ω M F (π ^ (-n)) * algebraMap (M ⊗[Ω] F) _ a
    rw [show a = ∑ i ∈ c.support, c i ⊗ₜ[Ω] b i from rfl, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algebraMap_tmul_eq, algebraMap_tmul_eq, show c' i = π ^ (-n) * c i from rfl,
      map_mul, mul_assoc]; rfl
  have hz'_int : swapDF Ω M F z' ∈ (constPlace F hM P).integers := by
    change swapDF Ω M F (algebraMap (M ⊗[Ω] F) _ a') ∈ _
    rw [map_sum, map_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [algebraMap_tmul_eq, map_mul,
      show algebraMap M (DoubleField Ω M F) (c' i) = includeLeftDF Ω M F (c' i) from rfl,
      swapDF_includeLeft, swapDF_includeRight]
    refine mul_mem ?_ ((constPlace F hM P).algebraMap_mem_integers _)
    rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
    exact P.mem_integers_iff.mp (hc'_int i hi)
  have hred_z' : reduceAtP hM P z' =
      ∑ i ∈ c.support.attach, evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1 := by
    change reduceAtP hM P (algebraMap (M ⊗[Ω] F) _ a') = _
    rw [map_sum, reduceAtP_sum hM P, ← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : swapDF Ω M F (includeLeftDF Ω M F (c' i.1)) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp (hc'_int i.1 i.2)
    have hR : swapDF Ω M F (includeRightDF Ω M F (b i.1)) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeRight]; exact (constPlace F hM P).algebraMap_mem_integers _
    rw [algebraMap_tmul_eq, show algebraMap M (DoubleField Ω M F) (c' i.1) =
        includeLeftDF Ω M F (c' i.1) from rfl,
      reduceAtP_mul hM P hL hR, reduceAtP_includeLeft hM P ⟨c' i.1, hc'_int i.1 i.2⟩,
      reduceAtP_includeRight, Algebra.smul_def]
  have hred_ne : reduceAtP hM P z' ≠ 0 := by
    intro h0; rw [hred_z'] at h0
    have hcoeff0 := congrArg (fun x ↦ b.repr x i₁) h0
    rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply] at hcoeff0
    have hsum_i1 : ∑ i ∈ c.support.attach,
        b.repr (evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1) i₁ =
        evalAtPlace hM P ⟨c' i₁, hc'_int i₁ hi₁_mem⟩ := by
      rw [Finset.sum_eq_single ⟨i₁, hi₁_mem⟩]
      · simp [b.repr_self]
      · intro i _ hne; simp [b.repr_self, show i.1 ≠ i₁ from fun h ↦ hne (Subtype.ext h)]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    rw [hsum_i1] at hcoeff0
    have hlt := (evalAtPlace_eq_zero_iff hM P ⟨c' i₁, hc'_int i₁ hi₁_mem⟩).mp hcoeff0
    have hc'0 : c' i₁ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ0) (Finsupp.mem_support_iff.mp hi₁_mem)
    have hpos := (P.valuation_lt_one_iff_ord_pos hc'0).mp hlt
    rw [show c' i₁ = π ^ (-n) * c i₁ from rfl,
      P.ord_mul (zpow_ne_zero _ hπ0) (Finsupp.mem_support_iff.mp hi₁_mem),
      P.ord_zpow π (-n), hπ1, mul_one] at hpos
    omega
  have hz'0 : z' ≠ 0 := fun h0 ↦ hred_ne (by rw [h0, reduceAtP_zero])
  have hz0 : z ≠ 0 := fun h0 ↦ hz'0 (by rw [hz'_eq, h0, mul_zero])
  have hz'_ord0 : (constPlace F hM P).ord (swapDF Ω M F z') = 0 :=
    (reduceAtP_ne_zero_iff hM P hz'_int hz'0).mp hred_ne
  rw [hz'_eq, map_mul, swapDF_includeLeft,
    (constPlace F hM P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0))
      ((map_ne_zero _).mpr hz0),
    constPlace_ord_includeRight, P.ord_zpow π (-n), hπ1, mul_one] at hz'_ord0
  have hle : n ≤ P.ord (c i₀) := hn_le i₀ hi₀
  change (constPlace F hM P).ord (swapDF Ω M F z) ≤ P.ord (c i₀)
  omega

/-- Uniform upper bound on `(constPlace F hM P).ord (swapDF (u - ∑ a_j w_j))` when `u` and `w`
are `M`-linearly independent in `DoubleField Ω M F`. -/
private theorem exists_ord_le_of_linearIndependent_doubleField (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) {k : ℕ}
    (u : DoubleField Ω M F) (w : Fin k → DoubleField Ω M F)
    (hli : LinearIndependent M (Fin.cons u w)) :
    ∃ B : ℤ, ∀ a : Fin k → M,
      (constPlace F hM P).ord (swapDF Ω M F (u - ∑ j : Fin k, includeLeftDF Ω M F (a j) * w j)) ≤
        B := by
  classical
  let f : Fin (k + 1) → DoubleField Ω M F := Fin.cons u w
  have hfrac : ∀ i : Fin (k + 1), ∃ r s : M ⊗[Ω] F, s ≠ 0 ∧
      f i = algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) r /
        algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) s := fun i ↦ by
    obtain ⟨r, s, hs, heq⟩ := IsFractionRing.div_surjective (A := M ⊗[Ω] F) (f i)
    exact ⟨r, s, mem_nonZeroDivisors_iff_ne_zero.mp hs, heq.symm⟩
  choose r₀ s₀ hs₀ hfeq using hfrac
  let s : M ⊗[Ω] F := ∏ i : Fin (k + 1), s₀ i
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs₀ i
  have hs_img_ne : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) s ≠ 0 := fun h0 ↦
    hs_ne (IsFractionRing.injective (M ⊗[Ω] F) (DoubleField Ω M F) (h0.trans (map_zero _).symm))
  let r : Fin (k + 1) → M ⊗[Ω] F := fun i ↦ r₀ i * ∏ j ∈ Finset.univ.erase i, s₀ j
  have hsr : ∀ i : Fin (k + 1),
      algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) s * f i =
        algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (r i) := fun i ↦ by
    have hsi_ne : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (s₀ i) ≠ 0 := fun h0 ↦
      hs₀ i (IsFractionRing.injective (M ⊗[Ω] F) (DoubleField Ω M F) (h0.trans (map_zero _).symm))
    rw [hfeq i, show s = s₀ i * ∏ j ∈ Finset.univ.erase i, s₀ j from
      (Finset.mul_prod_erase Finset.univ s₀ (Finset.mem_univ i)).symm,
      map_mul, mul_comm (algebraMap (M ⊗[Ω] F) _ (s₀ i)), mul_assoc,
      mul_div_cancel₀ _ hsi_ne, map_mul, mul_comm]
  let b := Module.Basis.ofVectorSpace Ω F
  have hci : ∀ i : Fin (k + 1), ∃ c : Module.Basis.ofVectorSpaceIndex Ω F →₀ M,
      r i = c.sum fun ι m ↦ m ⊗ₜ[Ω] b ι := fun i ↦ exists_finsupp_tmul_basis (M := M) b (r i)
  choose c hc using hci
  let I : Finset (Module.Basis.ofVectorSpaceIndex Ω F) := Finset.univ.biUnion fun i ↦ (c i).support
  let v : Fin (k + 1) → I → M := fun i ι ↦ c i ι.1
  have hv_li : LinearIndependent M v := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    have hr0 : ∑ i : Fin (k + 1), algebraMap M (DoubleField Ω M F) (lam i) *
        algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (r i) = 0 := by
      have hten : ∑ i : Fin (k + 1), (lam i ⊗ₜ[Ω] (1 : F)) * r i = 0 := by
        have h1 : ∀ i : Fin (k + 1), (lam i ⊗ₜ[Ω] (1 : F)) * r i =
            ∑ ι ∈ I, (lam i * c i ι) ⊗ₜ[Ω] b ι := fun i ↦ by
          rw [hc i, Finsupp.sum, Finset.mul_sum]
          have hsub : (c i).support ⊆ I :=
            Finset.subset_biUnion_of_mem (fun j ↦ (c j).support) (Finset.mem_univ i)
          rw [← Finset.sum_subset hsub fun ι _ hnot ↦ by
            simp [Finsupp.notMem_support_iff.mp hnot]]
          refine Finset.sum_congr rfl fun ι _ ↦ by simp
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun ι hι ↦ ?_
        have hsum_tmul : ∑ i : Fin (k + 1), (lam i * c i ι) ⊗ₜ[Ω] b ι =
            (∑ i : Fin (k + 1), lam i * c i ι) ⊗ₜ[Ω] b ι := by
          clear h1 hlam
          induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
          | empty => simp
          | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih,
              TensorProduct.add_tmul]
        rw [hsum_tmul]
        have h0 := congrFun hlam ⟨ι, hι⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h0
        rw [h0, TensorProduct.zero_tmul]
      have hmap := congrArg (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)) hten
      rw [map_zero, map_sum] at hmap
      simpa [map_mul, algebraMap_tmul_eq, map_one, mul_one] using hmap
    have hf0 : ∑ i : Fin (k + 1), lam i • f i = 0 := by
      apply mul_left_cancel₀ hs_img_ne
      rw [mul_zero, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hr0
      rw [Algebra.smul_def, mul_left_comm, hsr i]
    exact Fintype.linearIndependent_iff.mp hli lam hf0
  obtain ⟨idx, hdet_ne⟩ := exists_submatrix_det_ne_zero hv_li
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) M := Matrix.of fun i j ↦ c i (idx j).1
  have hA_det : A.det ≠ 0 := hdet_ne
  let minors : Fin (k + 1) → M := fun m ↦ (A.submatrix Fin.succ m.succAbove).det
  let B₀ : ℤ := Finset.univ.sup' Finset.univ_nonempty fun m : Fin (k + 1) ↦
    P.ord A.det - P.ord (minors m)
  refine ⟨B₀ - (constPlace F hM P).ord (swapDF Ω M F
    (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) s)), fun a ↦ ?_⟩
  let diff : DoubleField Ω M F := u - ∑ j : Fin k, includeLeftDF Ω M F (a j) * w j
  let cDiff : Module.Basis.ofVectorSpaceIndex Ω F →₀ M :=
    c 0 - ∑ j : Fin k, a j • c j.succ
  let rDiff : M ⊗[Ω] F := cDiff.sum fun ι m ↦ m ⊗ₜ[Ω] b ι
  have hs_diff : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) s * diff =
      algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) rDiff := by
    have hrDiff_eq : rDiff = r 0 - ∑ j : Fin k, (a j ⊗ₜ[Ω] (1 : F)) * r j.succ := by
      have hsum_c : ∀ t : Finset (Fin k),
          (∑ j ∈ t, a j • c j.succ).sum (fun ι m ↦ m ⊗ₜ[Ω] b ι) =
            ∑ j ∈ t, (a j ⊗ₜ[Ω] (1 : F)) * r j.succ := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert j₀ t hj₀ ih =>
          rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀,
            Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _), ih]
          congr 1
          rw [hc j₀.succ, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
          have hsub : (a j₀ • c j₀.succ).support ⊆ (c j₀.succ).support := Finsupp.support_smul
          rw [Finset.sum_subset hsub fun ι _ hnot ↦ by
            have h0 : a j₀ * c j₀.succ ι = 0 := Finsupp.notMem_support_iff.mp hnot
            change (a j₀ * c j₀.succ ι) ⊗ₜ[Ω] b ι = 0
            rw [h0, TensorProduct.zero_tmul]]
          refine Finset.sum_congr rfl fun ι _ ↦ by simp
      have hneg_sum : (∑ j : Fin k, a j • c j.succ).sum (fun ι m ↦ (-m) ⊗ₜ[Ω] b ι) =
          -((∑ j : Fin k, a j • c j.succ).sum (fun ι m ↦ m ⊗ₜ[Ω] b ι)) := by
        rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.neg_tmul _ _
      rw [show rDiff = (c 0 + (-∑ j : Fin k, a j • c j.succ)).sum (fun ι m ↦ m ⊗ₜ[Ω] b ι) from
        by simp [rDiff, cDiff, sub_eq_add_neg],
        Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _),
        Finsupp.sum_neg_index (by simp), hneg_sum, ← hc 0, hsum_c Finset.univ, sub_eq_add_neg]
    rw [hrDiff_eq, map_sub, map_sum, ← hsr 0]
    simp only [diff, mul_sub, Finset.mul_sum, f, Fin.cons_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, algebraMap_tmul_eq, map_one, mul_one, ← hsr j.succ]
    simp only [f, Fin.cons_succ, includeLeftDF_apply]
    ring
  let A' : Matrix (Fin (k + 1)) (Fin (k + 1)) M :=
    Matrix.updateRow A 0 (A 0 - ∑ j : Fin k, a j • A j.succ)
  have hA'_det : A'.det = A.det := det_sub_rows_eq A a Finset.univ
  have hA'_row0 : ∀ m : Fin (k + 1), A' 0 m = cDiff (idx m).1 := fun m ↦ by
    simp [A', A, cDiff, Finset.sum_apply]
  have hdet_exp : A.det = ∑ m : Fin (k + 1), (-1 : M) ^ (m : ℕ) * cDiff (idx m).1 * minors m := by
    rw [← hA'_det, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsubm : A'.submatrix Fin.succ m.succAbove = A.submatrix Fin.succ m.succAbove := by
      ext i j; simp [A']
    rw [hA'_row0 m, hsubm]
  have hval_pos : 0 < P.valuation A.det := zero_lt_iff.mpr ((P.valuation.ne_zero_iff).mpr hA_det)
  have hval_le : ∃ m : Fin (k + 1),
      P.valuation A.det ≤ P.valuation ((-1 : M) ^ (m : ℕ) * cDiff (idx m).1 * minors m) := by
    by_contra hall; push Not at hall
    have hsum_lt : P.valuation (∑ m : Fin (k + 1),
        (-1 : M) ^ (m : ℕ) * cDiff (idx m).1 * minors m) < P.valuation A.det := by
      have h1 : ∀ t : Finset (Fin (k + 1)),
          P.valuation (∑ m ∈ t, (-1 : M) ^ (m : ℕ) * cDiff (idx m).1 * minors m) <
            P.valuation A.det := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using hval_pos
        | insert m t hm ih =>
          rw [Finset.sum_insert hm]
          exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (hall m) ih)
      exact h1 Finset.univ
    rw [← hdet_exp] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨m, hm_le⟩ := hval_le
  rw [map_mul, map_mul, map_pow, P.valuation.map_neg, map_one, one_pow, one_mul] at hm_le
  have hcDiff_ne : cDiff (idx m).1 ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_mul] at hm_le; exact not_lt_of_ge hm_le hval_pos
  have hmin_ne : minors m ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, mul_zero] at hm_le; exact not_lt_of_ge hm_le hval_pos
  have hord_m : P.ord (cDiff (idx m).1) ≤ P.ord A.det - P.ord (minors m) := by
    rw [P.valuation_eq_exp_neg_ord hA_det, P.valuation_eq_exp_neg_ord hcDiff_ne,
      P.valuation_eq_exp_neg_ord hmin_ne, ← WithZero.exp_add, WithZero.exp_le_exp] at hm_le
    omega
  have hord_rDiff : (constPlace F hM P).ord (swapDF Ω M F
      (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) rDiff)) ≤ B₀ := by
    refine (ord_tensor_le_of_coeff_ne_zero hM P b cDiff
      (Finsupp.mem_support_iff.mpr hcDiff_ne)).trans (hord_m.trans ?_)
    exact Finset.le_sup' (fun m' : Fin (k + 1) ↦ P.ord A.det - P.ord (minors m'))
      (Finset.mem_univ m)
  have hdiff_ne : diff ≠ 0 := by
    intro h0
    let coeff : Fin (k + 1) → M := Fin.cons (α := fun _ ↦ M) (1 : M) (fun j ↦ -a j)
    have hlin : ∑ i : Fin (k + 1), coeff i • f i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [coeff, f, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
      convert h0 using 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def]; rfl
    have h1 := Fintype.linearIndependent_iff.mp hli coeff hlin 0
    simp [coeff] at h1
  have hmul_ord := congrArg (fun x ↦ (constPlace F hM P).ord (swapDF Ω M F x)) hs_diff
  rw [map_mul, (constPlace F hM P).ord_mul ((map_ne_zero _).mpr hs_img_ne)
    ((map_ne_zero _).mpr hdiff_ne)] at hmul_ord
  change (constPlace F hM P).ord (swapDF Ω M F diff) ≤ _
  omega

/-- Reduction at `P` maps `riemannRochSpace D` into `riemannRochSpace (specDiv hM hF P D)`. -/
theorem reduceAtP_mem_riemannRochSpace_specDiv (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (P : Place Ω M) (D : Divisor M (DoubleField Ω M F)) {z : DoubleField Ω M F}
    (hz : z ∈ riemannRochSpace D) (hz0 : z ≠ 0)
    (hord : (constPlace F hM P).ord (swapDF Ω M F z) = 0) :
    reduceAtP hM P z ∈ riemannRochSpace (specDiv hM hF P D) := by
  have hz_int : swapDF Ω M F z ∈ (constPlace F hM P).integers :=
    (constPlace F hM P).mem_integers_iff_ord_nonneg.mpr hord.ge
  have hred0 : reduceAtP hM P z ≠ 0 := (reduceAtP_ne_zero_iff hM P hz_int hz0).mpr hord
  have hD : 0 ≤ Divisor.principal (isFunctionField_doubleField (K := M) hF) (Units.mk0 z hz0) + D :=
    fun v ↦ by
      change 0 ≤ (Divisor.principal (isFunctionField_doubleField (K := M) hF)
        (Units.mk0 z hz0) + D).coeff v
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
      have h1 := mem_riemannRochSpace_iff.mp hz v
      rw [v.valuation_eq_exp_neg_ord hz0, WithZero.exp_le_exp] at h1
      omega
  have hspec := specDiv_nonneg hM hF P hD
  rw [map_add, specDiv_principal hM hF P z hz0 hz_int hred0] at hspec
  rw [mem_riemannRochSpace_iff]
  intro Q
  have hQ := hspec Q
  change 0 ≤ (Divisor.principal hF (Units.mk0 (reduceAtP hM P z) hred0) + specDiv hM hF P D).coeff Q
    at hQ
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0] at hQ
  rw [Q.valuation_eq_exp_neg_ord hred0, WithZero.exp_le_exp]
  omega

/-- Inductive construction of `k` elements of `riemannRochSpace D` whose reductions at `P` are
`Ω`-linearly independent in `riemannRochSpace (specDiv hM hF P D)`. -/
private theorem exists_linearIndependent_reduceAtP (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (P : Place Ω M) (D : Divisor M (DoubleField Ω M F)) :
    ∀ k ≤ D.dim, ∃ w : Fin k → DoubleField Ω M F,
      (∀ j, w j ∈ riemannRochSpace D) ∧
      (∀ j, w j ≠ 0) ∧
      (∀ j, (constPlace F hM P).ord (swapDF Ω M F (w j)) = 0) ∧
      LinearIndependent Ω (fun j ↦ reduceAtP hM P (w j)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw_mem, hw_ne, hw_ord, hw_li⟩ := ih (Nat.le_of_succ_le hk)
    have hE := isFunctionField_doubleField (K := M) hF
    have _ : FiniteDimensional M (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
    obtain ⟨π, hπ⟩ := Place.exists_isUniformizer P
    have hπ1 : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπ
    have hπ0 : π ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hπ1; omega
    have hw_M_li : LinearIndependent M w := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      suffices a = 0 from fun j ↦ congrFun this j
      by_contra hne
      have hex : ∃ j, a j ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
      let supp := Finset.univ.filter fun j : Fin k ↦ a j ≠ 0
      have hsupp : supp.Nonempty := by
        obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let m : ℤ := supp.inf' hsupp fun j ↦ P.ord (a j)
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp fun j ↦ P.ord (a j)
      let a' : Fin k → M := fun j ↦ π ^ (-m) * a j
      have ha'_int : ∀ j, a' j ∈ P.integers := fun j ↦ by
        by_cases hj : a j = 0
        · simp [a', hj]
        · have hj_s : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hle : m ≤ P.ord (a j) := Finset.inf'_le _ hj_s
          rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (zpow_ne_zero _ hπ0) hj,
            P.ord_zpow π (-m), hπ1, mul_one]
          omega
      have hsum0 : ∑ j : Fin k, includeLeftDF Ω M F (a' j) * w j = 0 := by
        have h1 : ∑ j : Fin k, includeLeftDF Ω M F (a' j) * w j =
            includeLeftDF Ω M F (π ^ (-m)) * ∑ j : Fin k, a j • w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, show a' j = π ^ (-m) * a j from rfl, map_mul, mul_assoc]; rfl
        rw [h1, ha, mul_zero]
      have hred0 : ∑ j : Fin k, evalAtPlace hM P ⟨a' j, ha'_int j⟩ • reduceAtP hM P (w j) = 0 := by
        have h1 := congrArg (reduceAtP hM P) hsum0
        rw [reduceAtP_zero, reduceAtP_sum hM P] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hL : swapDF Ω M F (includeLeftDF Ω M F (a' j)) ∈ (constPlace F hM P).integers := by
          rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
          exact P.mem_integers_iff.mp (ha'_int j)
        have hR : swapDF Ω M F (w j) ∈ (constPlace F hM P).integers :=
          (constPlace F hM P).mem_integers_iff_ord_nonneg.mpr (hw_ord j).ge
        rw [reduceAtP_mul hM P hL hR, reduceAtP_includeLeft hM P ⟨a' j, ha'_int j⟩,
          Algebra.smul_def]
      have hev0 := Fintype.linearIndependent_iff.mp hw_li _ hred0 j₀
      have hlt := (evalAtPlace_eq_zero_iff hM P ⟨a' j₀, ha'_int j₀⟩).mp hev0
      have haj₀ : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have ha'0 : a' j₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ0) haj₀
      have hpos := (P.valuation_lt_one_iff_ord_pos ha'0).mp hlt
      rw [show a' j₀ = π ^ (-m) * a j₀ from rfl,
        P.ord_mul (zpow_ne_zero _ hπ0) haj₀,
        P.ord_zpow π (-m), hπ1, mul_one] at hpos
      omega
    have hnot_top : Submodule.span M (Set.range (fun j : Fin k ↦ (⟨w j, hw_mem j⟩ :
        riemannRochSpace D))) ≠ ⊤ := by
      intro htop
      let lin : (Fin k → M) →ₗ[M] riemannRochSpace D :=
        { toFun := fun c ↦ ∑ j : Fin k, c j • ⟨w j, hw_mem j⟩
          map_add' := fun c₁ c₂ ↦ Subtype.ext (by
            simp [Pi.add_apply, add_smul, Finset.sum_add_distrib])
          map_smul' := fun r c ↦ Subtype.ext (by
            simp [Pi.smul_apply, Finset.smul_sum, mul_smul]) }
      have hsurj : Function.Surjective lin := fun x ↦ by
        have hx : x ∈ Submodule.span M (Set.range (fun j : Fin k ↦ (⟨w j, hw_mem j⟩ :
            riemannRochSpace D))) := htop.symm ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        exact hx
      have hle : Module.finrank M (riemannRochSpace D) ≤ k := by
        simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [Divisor.dim_def] at hk; omega
    obtain ⟨⟨u, hu_mem⟩, hu_not⟩ : ∃ x : riemannRochSpace D,
        x ∉ Submodule.span M (Set.range (fun j : Fin k ↦ (⟨w j, hw_mem j⟩ :
          riemannRochSpace D))) := by
      by_contra hall; push Not at hall
      exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
    have hu_not_span : u ∉ Submodule.span M (Set.range w) := by
      intro hmem
      apply hu_not
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩
    have hcons_li : LinearIndependent M (Fin.cons u w) :=
      linearIndependent_fin_cons_of hw_M_li hu_not_span
    obtain ⟨B, hB⟩ := exists_ord_le_of_linearIndependent_doubleField hM P u w hcons_li
    let S : Set ℤ := {m | ∃ a : Fin k → M,
      (constPlace F hM P).ord (swapDF Ω M F (u - ∑ j : Fin k, includeLeftDF Ω M F (a j) * w j)) =
        m}
    have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
    have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨a, rfl⟩; exact hB a⟩
    obtain ⟨m_max, hm_mem, hm_max⟩ := Int.exists_greatest_of_bdd hS_bdd hS_ne
    obtain ⟨a_opt, ha_opt⟩ := hm_mem
    let diff := u - ∑ j : Fin k, includeLeftDF Ω M F (a_opt j) * w j
    have hdiff_ne : diff ≠ 0 := fun h0 ↦ hu_not_span <| by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨a_opt, ?_⟩
      have h1 : u = ∑ j : Fin k, includeLeftDF Ω M F (a_opt j) * w j := sub_eq_zero.mp h0
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def]; rfl
    let v : DoubleField Ω M F := includeLeftDF Ω M F (π ^ (-m_max)) * diff
    have hv_ne : v ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0)) hdiff_ne
    have hv_mem : v ∈ riemannRochSpace D := by
      have hdiff_mem : diff ∈ riemannRochSpace D :=
        sub_mem hu_mem (sum_mem fun j _ ↦ by
          rw [includeLeftDF_apply, ← Algebra.smul_def]
          exact Submodule.smul_mem _ (a_opt j) (hw_mem j))
      change includeLeftDF Ω M F (π ^ (-m_max)) * diff ∈ riemannRochSpace D
      rw [includeLeftDF_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ (π ^ (-m_max)) hdiff_mem
    have hv_ord : (constPlace F hM P).ord (swapDF Ω M F v) = 0 := by
      rw [show v = includeLeftDF Ω M F (π ^ (-m_max)) * diff from rfl, map_mul, swapDF_includeLeft,
        (constPlace F hM P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0))
          ((map_ne_zero _).mpr hdiff_ne),
        constPlace_ord_includeRight, P.ord_zpow π (-m_max), hπ1, mul_one, ha_opt]
      omega
    have hv_not_red : reduceAtP hM P v ∉
        Submodule.span Ω (Set.range (fun j ↦ reduceAtP hM P (w j))) :=
      by
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        let a' : Fin k → M := fun j ↦ a_opt j + π ^ m_max * algebraMap Ω M (c j)
        let v' : DoubleField Ω M F :=
          v - ∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j
        have hsum_int : swapDF Ω M F (∑ j : Fin k,
            includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j) ∈ (constPlace F hM P).integers := by
          rw [map_sum]; refine sum_mem fun j _ ↦ ?_
          rw [map_mul, swapDF_includeLeft]
          exact mul_mem (by
            rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
            exact P.mem_integers_iff.mp (P.algebraMap_mem_integers (c j)))
            ((constPlace F hM P).mem_integers_iff_ord_nonneg.mpr (hw_ord j).ge)
        have hv'_int : swapDF Ω M F v' ∈ (constPlace F hM P).integers := by
          change swapDF Ω M F (v - _) ∈ _
          rw [map_sub]
          exact sub_mem ((constPlace F hM P).mem_integers_iff_ord_nonneg.mpr hv_ord.ge) hsum_int
        have hred_v' : reduceAtP hM P v' = 0 := by
          have _hneg_int : swapDF Ω M F (-(∑ j : Fin k,
              includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j)) ∈ (constPlace F hM P).integers :=
            by rw [map_neg]; exact neg_mem hsum_int
          have h1 := reduceAtP_add hM P v
            (-(∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j))
          have hneg : reduceAtP hM P (-(∑ j : Fin k,
              includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j)) =
              -(reduceAtP hM P (∑ j : Fin k,
                includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j)) := by
            have := reduceAtP_add hM P
              (∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j)
              (-(∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j))
            rw [add_neg_cancel, reduceAtP_zero] at this
            exact eq_neg_of_add_eq_zero_right this.symm
          rw [show v' = v + -(∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j) from
              sub_eq_add_neg _ _,
            h1, hneg, reduceAtP_sum hM P]
          have hterm : ∑ j : Fin k,
              reduceAtP hM P (includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j) =
              ∑ j : Fin k, c j • reduceAtP hM P (w j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hL : swapDF Ω M F (includeLeftDF Ω M F (algebraMap Ω M (c j))) ∈
                (constPlace F hM P).integers := by
              rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
              exact P.mem_integers_iff.mp (P.algebraMap_mem_integers (c j))
            have hR : swapDF Ω M F (w j) ∈ (constPlace F hM P).integers :=
              (constPlace F hM P).mem_integers_iff_ord_nonneg.mpr (hw_ord j).ge
            rw [reduceAtP_mul hM P hL hR,
              reduceAtP_includeLeft hM P ⟨algebraMap Ω M (c j), P.algebraMap_mem_integers (c j)⟩,
              show (⟨algebraMap Ω M (c j), P.algebraMap_mem_integers (c j)⟩ : P.integers) =
                algebraMap Ω P.integers (c j) from rfl,
              evalAtPlace_algebraMap, Algebra.smul_def]
          rw [hterm, hc, add_neg_cancel]
        have hv'_ne : v' ≠ 0 := by
          intro h0
          apply hu_not_span
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨a', ?_⟩
          have h1 : v = ∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j :=
            sub_eq_zero.mp h0
          have h2 : diff = includeLeftDF Ω M F (π ^ m_max) * v := by
            simp only [v, ← mul_assoc, ← map_mul, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero,
              map_one, one_mul]
          rw [h1, Finset.mul_sum] at h2
          have h3 : u = ∑ j : Fin k, includeLeftDF Ω M F (a' j) * w j := by
            have := eq_add_of_sub_eq h2
            rw [this, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [a', map_add, map_mul, add_mul, mul_assoc]; ring
          rw [h3]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def]; rfl
        have hv'_ord_pos : 1 ≤ (constPlace F hM P).ord (swapDF Ω M F v') := by
          have hge := (constPlace F hM P).mem_integers_iff_ord_nonneg.mp hv'_int
          have hne0 : (constPlace F hM P).ord (swapDF Ω M F v') ≠ 0 := fun h0 ↦
            (reduceAtP_ne_zero_iff hM P hv'_int hv'_ne).mpr h0 hred_v'
          omega
        have hdiff' : u - ∑ j : Fin k, includeLeftDF Ω M F (a' j) * w j =
            includeLeftDF Ω M F (π ^ m_max) * v' := by
          have h2 : includeLeftDF Ω M F (π ^ m_max) * v = diff := by
            simp only [v, ← mul_assoc, ← map_mul, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero,
              map_one, one_mul]
          rw [show v' = v - ∑ j : Fin k, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j from rfl,
            mul_sub, h2, show diff = u - ∑ j : Fin k, includeLeftDF Ω M F (a_opt j) * w j from rfl,
            sub_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [a', map_add, map_mul, add_mul, mul_assoc]
        have hord_a' : (constPlace F hM P).ord
            (swapDF Ω M F (u - ∑ j : Fin k, includeLeftDF Ω M F (a' j) * w j)) ≥ m_max + 1 := by
          rw [hdiff', map_mul, swapDF_includeLeft,
            (constPlace F hM P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0))
              ((map_ne_zero _).mpr hv'_ne),
            constPlace_ord_includeRight, P.ord_zpow π m_max, hπ1, mul_one]
          omega
        have hle := hm_max _ ⟨a', rfl⟩
        omega
    refine ⟨Fin.cons v w, Fin.cases hv_mem hw_mem, Fin.cases hv_ne hw_ne, Fin.cases hv_ord hw_ord,
      ?_⟩
    have hfun : (fun j : Fin (k + 1) ↦ reduceAtP hM P (Fin.cons (α := fun _ ↦ DoubleField Ω M F)
        v w j)) = Fin.cons (reduceAtP hM P v) (fun j ↦ reduceAtP hM P (w j)) := by
      ext j; cases j using Fin.cases <;> rfl
    rw [hfun]
    exact linearIndependent_fin_cons_of hw_li hv_not_red

/-- **Upper semicontinuity of Riemann–Roch dimension under specialization**:
`D.dim ≤ (specDiv hM hF P D).dim` for every divisor `D` and every place `P`. -/
theorem dim_le_dim_specDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (P : Place Ω M) (D : Divisor M (DoubleField Ω M F)) :
    D.dim ≤ (specDiv hM hF P D).dim := by
  obtain ⟨w, hw_mem, hw_ne, hw_ord, hw_li⟩ :=
    exists_linearIndependent_reduceAtP hM hF P D D.dim le_rfl
  have _ : FiniteDimensional Ω (riemannRochSpace (specDiv hM hF P D)) :=
    finiteDimensional_riemannRochSpace hF (specDiv hM hF P D)
  let wSub : Fin D.dim → riemannRochSpace (specDiv hM hF P D) := fun j ↦
    ⟨reduceAtP hM P (w j), reduceAtP_mem_riemannRochSpace_specDiv hM hF P D (hw_mem j)
      (hw_ne j) (hw_ord j)⟩
  have hwSub_li : LinearIndependent Ω wSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, ZeroMemClass.coe_zero, wSub] at h1
    exact Fintype.linearIndependent_iff.mp hw_li c h1
  rw [Divisor.dim_def (specDiv hM hF P D)]
  simpa using hwSub_li.fintype_card_le_finrank

/-- **Reduction surjectivity at equal dimension**: when `D.dim = (specDiv hM hF P D).dim`, every
nonzero function `r ∈ riemannRochSpace (specDiv hM hF P D)` lifts to a function
`z ∈ riemannRochSpace D` with `(constPlace F hM P).ord (swapDF z) = 0` and `reduceAtP P z = r`. -/
theorem exists_reduceAtP_eq_of_dim_eq (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (P : Place Ω M) (D : Divisor M (DoubleField Ω M F))
    (hdim : D.dim = (specDiv hM hF P D).dim)
    {r : F} (hr : r ∈ riemannRochSpace (specDiv hM hF P D)) (hr0 : r ≠ 0) :
    ∃ z ∈ riemannRochSpace D,
      z ≠ 0 ∧ swapDF Ω M F z ∈ (constPlace F hM P).integers ∧
      (constPlace F hM P).ord (swapDF Ω M F z) = 0 ∧ reduceAtP hM P z = r := by
  obtain ⟨w, hw_mem, hw_ne, hw_ord, hw_li⟩ :=
    exists_linearIndependent_reduceAtP hM hF P D D.dim le_rfl
  have _ : FiniteDimensional Ω (riemannRochSpace (specDiv hM hF P D)) :=
    finiteDimensional_riemannRochSpace hF (specDiv hM hF P D)
  let wSub : Fin D.dim → riemannRochSpace (specDiv hM hF P D) := fun j ↦
    ⟨reduceAtP hM P (w j), reduceAtP_mem_riemannRochSpace_specDiv hM hF P D (hw_mem j)
      (hw_ne j) (hw_ord j)⟩
  have hwSub_li : LinearIndependent Ω wSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, ZeroMemClass.coe_zero, wSub] at h1
    exact Fintype.linearIndependent_iff.mp hw_li c h1
  have hdim_pos : 0 < D.dim := by
    rw [hdim, Divisor.dim_def]
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨r, hr⟩, 0, fun h ↦ hr0 (congrArg Subtype.val h)⟩⟩
  have _ : Nonempty (Fin D.dim) := ⟨⟨0, hdim_pos⟩⟩
  have hspan_top : Submodule.span Ω (Set.range wSub) = ⊤ :=
    hwSub_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim, Divisor.dim_def])
  have hr_mem : (⟨r, hr⟩ : riemannRochSpace (specDiv hM hF P D)) ∈
      Submodule.span Ω (Set.range wSub) := by rw [hspan_top]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hr_mem
  obtain ⟨c, hc⟩ := hr_mem
  let z : DoubleField Ω M F := ∑ j : Fin D.dim, includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j
  have hz_mem : z ∈ riemannRochSpace D :=
    sum_mem fun j _ ↦ by
      rw [includeLeftDF_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ (algebraMap Ω M (c j)) (hw_mem j)
  have hz_int : swapDF Ω M F z ∈ (constPlace F hM P).integers := by
    rw [map_sum]; refine sum_mem fun j _ ↦ ?_
    rw [map_mul, swapDF_includeLeft]
    exact mul_mem (by
      rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp (P.algebraMap_mem_integers (c j)))
      ((constPlace F hM P).mem_integers_iff_ord_nonneg.mpr (hw_ord j).ge)
  have hred_eq : reduceAtP hM P z = r := by
    rw [reduceAtP_sum hM P]
    have h1 : ∑ j : Fin D.dim, reduceAtP hM P (includeLeftDF Ω M F (algebraMap Ω M (c j)) * w j) =
        ∑ j : Fin D.dim, c j • reduceAtP hM P (w j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hL : swapDF Ω M F (includeLeftDF Ω M F (algebraMap Ω M (c j))) ∈
          (constPlace F hM P).integers := by
        rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
        exact P.mem_integers_iff.mp (P.algebraMap_mem_integers (c j))
      have hR : swapDF Ω M F (w j) ∈ (constPlace F hM P).integers :=
        (constPlace F hM P).mem_integers_iff_ord_nonneg.mpr (hw_ord j).ge
      rw [reduceAtP_mul hM P hL hR,
        reduceAtP_includeLeft hM P ⟨algebraMap Ω M (c j), P.algebraMap_mem_integers (c j)⟩,
        show (⟨algebraMap Ω M (c j), P.algebraMap_mem_integers (c j)⟩ : P.integers) =
          algebraMap Ω P.integers (c j) from rfl,
        evalAtPlace_algebraMap, Algebra.smul_def]
    rw [h1]
    have h2 := congrArg Subtype.val hc
    simpa [Submodule.coe_sum, wSub] using h2
  have hz_ne : z ≠ 0 := fun h0 ↦ hr0 (by rw [← hred_eq, h0, reduceAtP_zero])
  have hz_ord : (constPlace F hM P).ord (swapDF Ω M F z) = 0 :=
    (reduceAtP_ne_zero_iff hM P hz_int hz_ne).mp (hred_eq.symm ▸ hr0)
  exact ⟨z, hz_mem, hz_ne, hz_int, hz_ord, hred_eq⟩

end UpperSemicontinuity

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
