module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceNonFlatness
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.QuadricLineClassification
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.AsymptoticLineRuling

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Ruled-Surface Converse, Quadric Classification, and Two-Line Dichotomy

This module exports the Cayley–Salmon–Monge ruled-surface converse, the quadric line
classification, and the `≥ 3`-degree two-line locus dichotomy over `ℝ³` under standard Lean
axioms:
1. `SurfaceNonFlatness`, `QuadricLineClassification`, and `AsymptoticLineRuling` (publicly
   re-exported).
2. `forall_gradient_eq_zero_of_not_irreducible_complex`: every real zero of an `ℝ`-irreducible,
   `ℂ`-reducible polynomial is singular.
3. `twoLines_locus_dichotomy_of_three_le_deg` and `ncard_linesInZeroLocus_twoLines_locus_le`: for
   irreducible `P` with `3 ≤ P.totalDegree`, there exists `R` with `¬ (P ∣ R)` and
   `R.totalDegree ≤ 10 * P.totalDegree` vanishing at every smooth point lying on `≥ 2` lines of
   `linesInZeroLocus P`, bounding lines inside `{y | eval y R = 0}` by `10 * P.totalDegree ^ 2` and
   off-locus intersections by `10 * P.totalDegree`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset
open scoped Topology
open MvPolynomial (C X eval eval₂ aeval totalDegree homogeneousComponent algHom_ext eval_map
  coeff_map aeval_eq_eval pderiv totalDegree_mul_of_isDomain isUnit_iff_totalDegree_eq_zero
  totalDegree_eq_zero_iff_eq_C isHomogeneous_C linearSubst eval_linearSubst linearSubst_X
  linearSubst_mul_apply finSuccEquiv totalDegree_finsetSum totalDegree_mul totalDegree_C
  totalDegree_finsetProd totalDegree_pow le_totalDegree aeval_monomial isHomogeneous_C_mul_X
  linearSubst_eq_aeval linearSubst_one funext_set finSuccEquiv_X_zero finSuccEquiv_X_succ
  shearToPolynomial shearToPolynomial_X coeff_shearToPolynomial_totalDegree
  shearToPolynomial_X_succAbove coeff_aeval_C_mul_X homogeneousComponent_totalDegree_ne_zero
  support_map_of_injective notMem_support_iff hom_eval₂ pderiv_C totalDegree_pderiv_le)
open Polynomial.Bivariate (equivMvPolynomial equivMvPolynomial_symm_C
  equivMvPolynomial_symm_X_0 equivMvPolynomial_symm_X_1)
open UniqueFactorizationMonoid (factors factors_prod irreducible_of_factor)
open AffineSubspace (vsub_left_mem_direction_iff_mem vadd_mem_of_mem_direction vsub_mem_direction)

/-! ### 1. Slicing Bézout Helpers and Conjugation Factorization -/

private noncomputable abbrev toℂ : ℝ →+* ℂ := algebraMap ℝ ℂ

private noncomputable def realEmbed (y : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (y i : ℂ)

private lemma eval_realEmbed_map_ofReal (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval (realEmbed y) (P.map toℂ) = (eval y P : ℂ) :=
  (eval_map _ _ _).trans (hom_eval₂ P (RingHom.id ℝ) _ y).symm

private lemma totalDegree_map_ofReal (P : MvPolynomial (Fin 3) ℝ) :
    (P.map toℂ).totalDegree = P.totalDegree :=
  sup_congr (support_map_of_injective P toℂ.injective) fun _ _ ↦ rfl

private lemma direction_eq_span {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd : Module.finrank ℝ ℓ.direction = 1) {v : Fin 3 → ℝ} (hv0 : v ≠ 0) (hv : v ∈ ℓ.direction) :
    ℝ ∙ v = ℓ.direction :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    ((finrank_span_singleton hv0).trans hd.symm)

private lemma exists_point_dir_of_finrank_one {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd : Module.finrank ℝ ℓ.direction = 1) : ∃ x v : Fin 3 → ℝ, x ∈ ℓ ∧ v ∈ ℓ.direction ∧
      v ≠ 0 ∧ ∀ y : Fin 3 → ℝ, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ x i + t * v i := by
  obtain ⟨x, hx⟩ : (ℓ : Set (Fin 3 → ℝ)).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hd; omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hd ▸ zero_lt_one)
  have hdir := direction_eq_span hd (Subtype.coe_ne_coe.mpr hv0) v.2
  refine ⟨x, v.1, hx, v.2, Subtype.coe_ne_coe.mpr hv0, fun y ↦ ?_⟩
  have hmem : x -ᵥ y ∈ ℓ.direction ↔ x -ᵥ y ∈ ℝ ∙ v.1 := by rw [hdir]
  rw [← vsub_left_mem_direction_iff_mem hx, hmem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩⟩ <;>
    (have hi := congrFun ht i; simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at hi ⊢; linarith)

private lemma exists_real_eval_ne_zero {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q ≠ 0) :
    ∃ x : Fin 3 → ℝ, eval (realEmbed x) Q ≠ 0 := by
  by_contra! hall; refine hQ (funext_set (fun _ ↦ Set.range toℂ)
    (fun _ ↦ Set.infinite_range_of_injective toℂ.injective) fun z hz ↦ ?_)
  choose x hx using fun i : Fin 3 ↦ hz i (Set.mem_univ i)
  rw [show z = realEmbed x from funext fun i ↦ (hx i).symm, hall x, map_zero]

private lemma isRelPrime_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {f g : A}
    (hfg : _root_.IsRelPrime f g) : _root_.IsRelPrime (e f) (e g) := fun d hdf hdg ↦
  e.apply_symm_apply d ▸ (hfg (e.symm_apply_apply f ▸ map_dvd e.symm.toAlgHom hdf)
    (e.symm_apply_apply g ▸ map_dvd e.symm.toAlgHom hdg)).map e.toAlgHom

private noncomputable def linearSubstAlgEquiv {R σ : Type*} [CommSemiring R] [Fintype σ]
    [DecidableEq σ] (M N : Matrix σ σ R) (hMN : M * N = 1) (hNM : N * M = 1) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R := AlgEquiv.ofAlgHom (linearSubst M) (linearSubst N)
  (algHom_ext fun _ ↦ by rw [AlgHom.comp_apply, ← linearSubst_mul_apply, hNM]; simp)
  (algHom_ext fun _ ↦ by rw [AlgHom.comp_apply, ← linearSubst_mul_apply, hMN]; simp)

private lemma totalDegree_aeval_le_of_deg_le_one {R σ τ : Type*} [CommRing R]
    (v : σ → MvPolynomial τ R) (hv : ∀ i, (v i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval v P).totalDegree ≤ P.totalDegree := by
  classical
  rw [P.as_sum, map_sum]; refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (s i) (hv i))).trans (by simpa [Finsupp.sum] using le_totalDegree hs))

private lemma totalDegree_linearSubst_eq {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {M N : Matrix σ σ R} (hMN : M * N = 1) (P : MvPolynomial σ R) :
    (linearSubst M P).totalDegree = P.totalDegree := by
  have hle (A : Matrix σ σ R) (Q : MvPolynomial σ R) : (linearSubst A Q).totalDegree ≤
      Q.totalDegree := linearSubst_eq_aeval (σ := σ) (R := R) A ▸
    totalDegree_aeval_le_of_deg_le_one _ (fun i ↦ (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun j _ ↦ (isHomogeneous_C_mul_X (A i j) j).totalDegree_le)) Q
  exact le_antisymm (hle M P)
    (by simpa [← linearSubst_mul_apply, hMN, linearSubst_one] using hle N (linearSubst M P))

private lemma matrix_map_mul_eq_one {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (h : M * N = 1) :
    M.map toℂ * N.map toℂ = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg toℂ (congrFun (congrFun h i) j)

private lemma crossProduct_ne_zero_of_not_smul {u w : Fin 3 → ℝ} (hu : u ≠ 0)
    (h : ∀ c : ℝ, w ≠ c • u) : crossProduct w u ≠ 0 := fun h0 ↦ by
  obtain ⟨k, huk⟩ := Function.ne_iff.mp hu; apply h (w k / u k); ext j
  have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; have hc2 := congrFun h0 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at hc0 hc1 hc2
  rw [Pi.smul_apply, smul_eq_mul]; fin_cases k <;> fin_cases j <;> dsimp at huk ⊢ <;>
    exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff huk).mpr (by linarith)) |>.symm

private noncomputable def linForm (n : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, C (n i : ℂ) * X i

private lemma linForm_ne_zero {n : Fin 3 → ℝ} (hn : n ≠ 0) : linForm n ≠ 0 := fun h0 ↦ by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn; have hev := congrArg (eval (Pi.single k (1 : ℂ))) h0
  exact hk (by fin_cases k <;> simpa [linForm, Fin.sum_univ_three] using hev)

private lemma choose_slicing_matrix {F_d : MvPolynomial (Fin 3) ℂ} (hFd_ne : F_d ≠ 0)
    {S : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hS_ne : S.Nonempty)
    (hS : ∀ ℓ ∈ S, Module.finrank ℝ ℓ.direction = 1) :
    ∃ (b₀ : Fin 3 → ℝ) (M Minv : Matrix (Fin 3) (Fin 3) ℝ), M * Minv = 1 ∧ Minv * M = 1 ∧
      M.mulVec ![1, 0, 0] = b₀ ∧ eval (realEmbed b₀) F_d ≠ 0 ∧ ∀ ℓ ∈ S, ∃ p v : Fin 3 → ℝ,
        (∀ y : Fin 3 → ℝ, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ p i + t * v i) ∧
          (Minv.mulVec v) 2 ≠ 0 := by
  classical
  choose pt dir _ _ hdir_ne hline using fun ℓ : S ↦ exists_point_dir_of_finrank_one (hS ℓ.1 ℓ.2)
  have hev (n x : Fin 3 → ℝ) : eval (realEmbed x) (linForm n) =
      ((n 0 * x 0 + n 1 * x 1 + n 2 * x 2 : ℝ) : ℂ) := by
    simp [linForm, realEmbed, Fin.sum_univ_three]
  have hexL (ℓ : S) :
      ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ c : ℝ, eval (realEmbed (c • dir ℓ)) (linForm n) = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hdir_ne ℓ)
    let n : Fin 3 → ℝ :=
      fun i ↦ if i = k + 1 then dir ℓ k else if i = k then -dir ℓ (k + 1) else 0
    exact ⟨n, fun h0 ↦ hk (by simpa [n] using congrFun h0 (k + 1)),
      fun c ↦ by rw [hev, Complex.ofReal_eq_zero]; fin_cases k <;> simp [n] <;> ring⟩
  choose nL hnL using hexL
  obtain ⟨b₀, hb₀⟩ := exists_real_eval_ne_zero
    (mul_ne_zero hFd_ne (prod_ne_zero_iff.mpr fun (ℓ : S) _ ↦ linForm_ne_zero (hnL ℓ).1))
  simp only [map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hb₀
  obtain ⟨b₁, hb₁⟩ := exists_real_eval_ne_zero (prod_ne_zero_iff.mpr fun (ℓ : S) _ ↦
    linForm_ne_zero (crossProduct_ne_zero_of_not_smul (w := b₀) (hdir_ne ℓ) fun c hc ↦
      hb₀.2 ℓ (mem_univ _) (hc ▸ (hnL ℓ).2 c))); simp only [map_prod, prod_ne_zero_iff] at hb₁
  have hdet_ne (ℓ : S) : (Matrix.of fun i j ↦ ![b₀, b₁, dir ℓ] j i).det ≠ 0 := fun h0 ↦ by
    apply hb₁ ℓ (mem_univ _); rw [hev, Complex.ofReal_eq_zero, Matrix.det_fin_three] at *
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cross_apply] at h0 ⊢; linarith
  obtain ⟨ℓ₀, hℓ₀⟩ := hS_ne
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![b₀, b₁, dir ⟨ℓ₀, hℓ₀⟩] j i
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (hdet_ne ⟨ℓ₀, hℓ₀⟩)
  refine ⟨b₀, M, M⁻¹, Matrix.mul_nonsing_inv M hMu, Matrix.nonsing_inv_mul M hMu,
    funext (fun _ ↦ by simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]), hb₀.1,
    fun ℓ hℓ ↦ ⟨pt ⟨ℓ, hℓ⟩, dir ⟨ℓ, hℓ⟩, hline ⟨ℓ, hℓ⟩, fun hw2 ↦ hdet_ne ⟨ℓ, hℓ⟩ ?_⟩⟩
  set w := M⁻¹.mulVec (dir ⟨ℓ, hℓ⟩)
  have hdl (i : Fin 3) : dir ⟨ℓ, hℓ⟩ i = w 0 * b₀ i + w 1 * b₁ i := by
    have hw : M.mulVec w = dir ⟨ℓ, hℓ⟩ := (Matrix.mulVec_mulVec (dir ⟨ℓ, hℓ⟩) M M⁻¹).trans
      (by rw [Matrix.mul_nonsing_inv M hMu, Matrix.one_mulVec])
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw2, mul_comm] using
      (congrFun hw i).symm
  rw [Matrix.det_fin_three]; simp [hdl]; ring

private lemma finSuccEquiv_coeff_lead_of_linearSubst {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hFd : F.totalDegree = d) {b₀ : Fin 3 → ℝ} {M Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hMN : M * Minv = 1) (hb₀_col : M.mulVec ![1, 0, 0] = b₀) :
    ((finSuccEquiv ℂ 2) (linearSubst (M.map toℂ) F)).coeff d =
      C (eval (realEmbed b₀) (homogeneousComponent d F)) := by
  classical
  let M_ℂ := M.map toℂ; let F' := linearSubst M_ℂ F; let e := finSuccEquiv ℂ 2
  have he_eq : e F' = shearToPolynomial 0 0 F' := AlgHom.congr_fun (show (e : _ →ₐ[ℂ] _) =
      shearToPolynomial 0 0 from algHom_ext fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [e, finSuccEquiv_X_zero, shearToPolynomial_X]
    · dsimp [e]; rw [finSuccEquiv_X_succ, ← congrFun Fin.succAbove_zero j,
        shearToPolynomial_X_succAbove]; simp) F'
  have hF'_deg : F'.totalDegree = d :=
    (totalDegree_linearSubst_eq (matrix_map_mul_eq_one M Minv hMN) F).trans hFd
  have hcomp : (aeval fun i ↦ Polynomial.C (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 0 i) *
      Polynomial.X).comp (linearSubst M_ℂ) =
      aeval fun i ↦ Polynomial.C (realEmbed b₀ i) * Polynomial.X := algHom_ext fun i ↦ by
    have hcol : M i 0 = b₀ i := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hb₀_col i
    simp [M_ℂ, linearSubst_X, Fin.sum_univ_three, hcol, realEmbed, Polynomial.algebraMap_eq]
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff d) (AlgHom.congr_fun hcomp F)
  rw [AlgHom.comp_apply, coeff_aeval_C_mul_X, coeff_aeval_C_mul_X] at hc
  rw [show (e F').coeff d = (shearToPolynomial 0 0 F').coeff F'.totalDegree by
    rw [he_eq, hF'_deg], coeff_shearToPolynomial_totalDegree, hF'_deg]; exact congrArg C hc

private noncomputable def evalSliceAlg (c : ℝ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X, Polynomial.C (c : ℂ)]

private noncomputable def sliceProjAlg (c : ℝ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![X 1, X 0, C (c : ℂ)]

private lemma sliceProjAlg_eq_biv (c : ℝ) (P : MvPolynomial (Fin 3) ℂ) : sliceProjAlg c P =
    equivMvPolynomial ℂ ((finSuccEquiv ℂ 2 P).map (evalSliceAlg c).toRingHom) := by
  let rhs := (equivMvPolynomial ℂ).toAlgHom.comp
    ((Polynomial.mapAlgHom (evalSliceAlg c)).comp (finSuccEquiv ℂ 2).toAlgHom)
  change sliceProjAlg c P = rhs P
  refine AlgHom.congr_fun (algHom_ext fun i ↦ (equivMvPolynomial ℂ).symm.injective ?_) P
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [sliceProjAlg, rhs, finSuccEquiv_X_zero, evalSliceAlg, equivMvPolynomial_symm_X_1]
  · simp only [sliceProjAlg, rhs, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply, Polynomial.coe_mapAlgHom, MvPolynomial.aeval_X,
      finSuccEquiv_X_succ]
    fin_cases j <;> simp [evalSliceAlg, equivMvPolynomial_symm_X_0, equivMvPolynomial_symm_C]

private lemma exists_slice_relPrime {d : ℕ} {F' G' : MvPolynomial (Fin 3) ℂ} {c₀ : ℂ}
    (hc₀ : c₀ ≠ 0) (hrel : _root_.IsRelPrime F' G')
    (hlead : ((finSuccEquiv ℂ 2) F').coeff d = C c₀) : ∃ B : Set ℝ, B.Finite ∧
      ∀ c : ℝ, c ∉ B → _root_.IsRelPrime (sliceProjAlg c F') (sliceProjAlg c G') := by
  classical
  let e := finSuccEquiv ℂ 2; let A := MvPolynomial (Fin 2) ℂ; let K := FractionRing A
  let _ : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨A₀, B₀, hAB₀⟩ := ((isRelPrime_algEquiv e hrel).map_fraction_map (K := K)).isCoprime
  obtain ⟨dA, hdA, hA_lift⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) A₀
  obtain ⟨dB, hdB, hB_lift⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) B₀
  set nA := IsLocalization.integerNormalization (nonZeroDivisors A) A₀
  set nB := IsLocalization.integerNormalization (nonZeroDivisors A) B₀
  set R : A := (dA : A) * (dB : A)
  have hbez : Polynomial.C (dB : A) * nA * (e F') + Polynomial.C (dA : A) * nB * (e G') =
      Polynomial.C R := Polynomial.map_injective _ (IsFractionRing.injective A K) <| by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA_lift, hB_lift,
      Algebra.smul_def, Polynomial.algebraMap_apply, R, map_mul]
    linear_combination Polynomial.C (algebraMap A K dA) * Polynomial.C (algebraMap A K dB) * hAB₀
  have hRp0 : (equivMvPolynomial ℂ).symm R ≠ 0 := fun h0 ↦ mul_ne_zero
    (nonZeroDivisors.ne_zero hdA) (nonZeroDivisors.ne_zero hdB)
    ((equivMvPolynomial ℂ).symm.injective <| by rw [h0, map_zero])
  refine ⟨(fun c : ℝ ↦ Polynomial.C (c : ℂ)) ⁻¹' ((equivMvPolynomial ℂ).symm R).roots.toFinset,
    (finite_toSet _).preimage fun _ _ _ _ h ↦ Complex.ofReal_injective (Polynomial.C_injective h),
    fun c hc ↦ ?_⟩
  have hRc : evalSliceAlg c R ≠ 0 := fun h0 ↦ hc <| by
    have hev : (evalSliceAlg c).toRingHom = (Polynomial.evalRingHom (Polynomial.C (c : ℂ))).comp
        (equivMvPolynomial ℂ).symm.toRingHom := MvPolynomial.ringHom_ext
      (fun _ ↦ by simp [evalSliceAlg, equivMvPolynomial_symm_C]) (fun i ↦ by fin_cases i <;>
        simp [evalSliceAlg, equivMvPolynomial_symm_X_0, equivMvPolynomial_symm_X_1])
    rw [show evalSliceAlg c R = (evalSliceAlg c).toRingHom R from rfl, hev] at h0
    simpa [Polynomial.mem_roots hRp0] using h0
  have hbc := congrArg (Polynomial.map (evalSliceAlg c).toRingHom) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hbc
  rw [sliceProjAlg_eq_biv, sliceProjAlg_eq_biv]
  refine isRelPrime_algEquiv (equivMvPolynomial ℂ) fun {D} hDF hDG ↦ ?_
  have hD : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <|
    Nat.le_zero.mp <| by
      simpa [Polynomial.natDegree_C] using Polynomial.natDegree_le_of_dvd
        (hbc ▸ dvd_add (dvd_mul_of_dvd_right hDF _) (dvd_mul_of_dvd_right hDG _))
        (Polynomial.C_ne_zero.mpr hRc)
  rw [hD, Polynomial.C_dvd_iff_dvd_coeff] at hDF
  exact hD ▸ (isUnit_of_dvd_unit (by simpa [Polynomial.coeff_map, hlead, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq] using hDF d : D.coeff 0 ∣ Polynomial.C c₀)
    ((isUnit_iff_ne_zero.mpr hc₀).map Polynomial.C)).map _

private def commonLines (F G : MvPolynomial (Fin 3) ℂ) : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
  {ℓ | Module.finrank ℝ ℓ.direction = 1 ∧
    ∀ y ∈ ℓ, eval (realEmbed y) F = 0 ∧ eval (realEmbed y) G = 0}

private lemma finite_and_ncard_lines_subset_le {F G : MvPolynomial (Fin 3) ℂ}
    (hF : Irreducible F) (hFG : ¬ F ∣ G) :
    (commonLines F G).Finite ∧ (commonLines F G).ncard ≤ F.totalDegree * G.totalDegree := by
  classical
  suffices hbound : ∀ S : Finset (AffineSubspace ℝ (Fin 3 → ℝ)),
      (S : Set (AffineSubspace ℝ (Fin 3 → ℝ))) ⊆ commonLines F G →
      S.card ≤ F.totalDegree * G.totalDegree by
    have hfin : (commonLines F G).Finite := by_contra fun h ↦ by
      obtain ⟨S, hSZ, _⟩ := Set.Infinite.exists_subset_card_eq h
        (F.totalDegree * G.totalDegree + 1)
      exact absurd (hbound S hSZ) (by omega)
    exact ⟨hfin, by rw [← hfin.coe_toFinset, Set.ncard_coe_finset]; exact hbound _ (by simp)⟩
  intro S hS; by_cases hSe : S = ∅; · simp [hSe]
  obtain ⟨b₀, M, Minv, hMN, hNM, hb₀_col, hb₀_ne, hS_lines⟩ := choose_slicing_matrix
    (homogeneousComponent_totalDegree_ne_zero F hF.ne_zero)
    (nonempty_iff_ne_empty.mpr hSe) fun ℓ hℓ ↦ (hS hℓ).1
  let M_ℂ := M.map toℂ; have hMN_ℂ := matrix_map_mul_eq_one M Minv hMN
  let F' := linearSubst M_ℂ F; let G' := linearSubst M_ℂ G
  obtain ⟨badR, hbadR_fin, hslice_rel⟩ := exists_slice_relPrime hb₀_ne
    (isRelPrime_algEquiv (linearSubstAlgEquiv M_ℂ (Minv.map toℂ) hMN_ℂ
      (matrix_map_mul_eq_one Minv M hNM)) (hF.dvd_or_isRelPrime.resolve_left hFG))
    (finSuccEquiv_coeff_lead_of_linearSubst rfl hMN hb₀_col)
  choose pt dir hline hdir2 using fun ℓ : S ↦ hS_lines ℓ.1 ℓ.2
  let ptOf (ℓ : S) (c : ℝ) : Fin 3 → ℝ :=
    pt ℓ + ((c - (Minv.mulVec (pt ℓ)) 2) / (Minv.mulVec (dir ℓ)) 2) • dir ℓ
  have hptOf (ℓ : S) (c : ℝ) : ptOf ℓ c ∈ ℓ.1 ∧ (Minv.mulVec (ptOf ℓ c)) 2 = c :=
    ⟨(hline ℓ _).mpr ⟨_, rfl⟩, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hdir2 ℓ)]; ring⟩
  let slice2 (ℓ : S) (c : ℝ) : Fin 2 → ℝ :=
    ![(Minv.mulVec (ptOf ℓ c)) 1, (Minv.mulVec (ptOf ℓ c)) 0]
  have hbadPair (ℓ₁ ℓ₂ : S) (hne : ℓ₁ ≠ ℓ₂) : {c : ℝ | slice2 ℓ₁ c = slice2 ℓ₂ c}.Finite :=
    Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ by_contra fun hc_ne ↦ by
      have heq_pt (c : ℝ) (hc : slice2 ℓ₁ c = slice2 ℓ₂ c) : ptOf ℓ₁ c = ptOf ℓ₂ c := by
        rw [← Matrix.one_mulVec (ptOf ℓ₁ c), ← Matrix.one_mulVec (ptOf ℓ₂ c), ← hMN,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine congrArg M.mulVec (funext fun i ↦ ?_)
        fin_cases i <;> [simpa [slice2] using congrFun hc 1; simpa [slice2] using congrFun hc 0;
          exact (hptOf ℓ₁ c).2.trans (hptOf ℓ₂ c).2.symm]
      have hva : ptOf ℓ₁ c₂ -ᵥ ptOf ℓ₁ c₁ ≠ 0 := fun h0 ↦ hc_ne <| by
        rw [← (hptOf ℓ₁ c₁).2, ← (hptOf ℓ₁ c₂).2, vsub_eq_zero_iff_eq.mp h0]
      exact hne (Subtype.ext (AffineSubspace.ext fun y ↦ by
        rw [← vsub_left_mem_direction_iff_mem (hptOf ℓ₁ c₁).1,
          ← vsub_left_mem_direction_iff_mem (heq_pt c₁ hc₁ ▸ (hptOf ℓ₂ c₁).1),
          ← direction_eq_span (hS ℓ₁.2).1 hva
            (vsub_mem_direction (hptOf ℓ₁ c₂).1 (hptOf ℓ₁ c₁).1),
          ← direction_eq_span (hS ℓ₂.2).1 hva (vsub_mem_direction
            (heq_pt c₂ hc₂ ▸ (hptOf ℓ₂ c₂).1) (heq_pt c₁ hc₁ ▸ (hptOf ℓ₂ c₁).1))]))
  obtain ⟨c, _, hc_not⟩ := Set.infinite_univ.exists_notMem_finset (hbadR_fin.union
    (Set.finite_iUnion fun ℓ₁ : S ↦ Set.finite_iUnion fun ℓ₂ : S ↦
      Set.finite_iUnion fun hne ↦ hbadPair ℓ₁ ℓ₂ hne)).toFinset
  rw [Set.Finite.mem_toFinset] at hc_not; have hfgc_rel := hslice_rel c fun h ↦ hc_not (Or.inl h)
  have hzero_slice (ℓ : S) : aeval (fun i : Fin 2 ↦ (slice2 ℓ c i : ℂ)) (sliceProjAlg c F') = 0
      ∧ aeval (fun i : Fin 2 ↦ (slice2 ℓ c i : ℂ)) (sliceProjAlg c G') = 0 := by
    have haev (P : MvPolynomial (Fin 3) ℂ) : aeval (fun i : Fin 2 ↦ (slice2 ℓ c i : ℂ))
        (sliceProjAlg c P) = eval (realEmbed (Minv.mulVec (ptOf ℓ c))) P :=
      (AlgHom.congr_fun (algHom_ext fun i ↦ by
        fin_cases i <;> simp [sliceProjAlg, slice2, realEmbed, (hptOf ℓ c).2] :
          (aeval (fun i : Fin 2 ↦ (slice2 ℓ c i : ℂ))).comp (sliceProjAlg c) =
            aeval (realEmbed (Minv.mulVec (ptOf ℓ c)))) P).trans (congrFun (aeval_eq_eval _) P)
    have hvec : M_ℂ.mulVec (realEmbed (Minv.mulVec (ptOf ℓ c))) = realEmbed (ptOf ℓ c) := by
      ext i; simpa [M_ℂ, Matrix.mulVec, dotProduct, realEmbed, ← map_mul, ← map_sum] using
        congrArg toℂ (congrFun (by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec] :
          M.mulVec (Minv.mulVec (ptOf ℓ c)) = ptOf ℓ c) i)
    exact ⟨by rw [haev, eval_linearSubst, hvec, ((hS ℓ.2).2 _ (hptOf ℓ c).1).1],
      by rw [haev, eval_linearSubst, hvec, ((hS ℓ.2).2 _ (hptOf ℓ c).1).2]⟩
  refine (Nat.card_eq_fintype_card.trans (Fintype.card_coe S)).symm.trans_le <|
    ((@Nat.card_le_card_of_injective _ _
      (MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hfgc_rel).to_subtype
      (fun ℓ : S ↦ ⟨fun i ↦ (slice2 ℓ c i : ℂ), hzero_slice ℓ⟩) fun ℓ₁ ℓ₂ h ↦ by_contra
        fun hne ↦ hc_not (Or.inr (Set.mem_iUnion.mpr ⟨ℓ₁, Set.mem_iUnion.mpr ⟨ℓ₂,
          Set.mem_iUnion.mpr ⟨hne, funext fun i ↦ Complex.ofReal_injective
            (congrFun (congrArg Subtype.val h) i)⟩⟩⟩))).trans
      (MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hfgc_rel)).trans ?_
  rw [← totalDegree_linearSubst_eq hMN_ℂ F, ← totalDegree_linearSubst_eq hMN_ℂ G]
  exact Nat.mul_le_mul (totalDegree_aeval_le_of_deg_le_one _ (fun i ↦ by fin_cases i <;> simp) _)
    (totalDegree_aeval_le_of_deg_le_one _ (fun i ↦ by fin_cases i <;> simp) _)

private noncomputable def conjPoly (H : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  H.map (starRingEnd ℂ)

private lemma conjPoly_conjPoly (H : MvPolynomial (Fin 3) ℂ) : conjPoly (conjPoly H) = H := by
  ext s; simp [conjPoly, coeff_map]

private lemma irreducible_conjPoly {H : MvPolynomial (Fin 3) ℂ} (hH : Irreducible H) :
    Irreducible (conjPoly H) := hH.map (MvPolynomial.mapEquiv (Fin 3) { starRingEnd ℂ with
  invFun := starRingEnd ℂ, left_inv := star_involutive, right_inv := star_involutive })

private noncomputable def rePoly (H : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ H.support, MvPolynomial.monomial s (H.coeff s).re

private lemma coeff_rePoly (H : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (rePoly H).coeff s = (H.coeff s).re := by
  classical
  simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ H.support <;> [simp [hs]; simp [hs, notMem_support_iff.mp hs]]

private lemma map_ofReal_rePoly_of_conjPoly_eq {H : MvPolynomial (Fin 3) ℂ}
    (hH : conjPoly H = H) : (rePoly H).map toℂ = H := by
  ext s; rw [coeff_map, coeff_rePoly, Complex.coe_algebraMap]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp <| by
    simpa [conjPoly, coeff_map] using congrArg (fun p : MvPolynomial _ ℂ ↦ p.coeff s) hH).symm

private lemma dvd_of_map_ofReal_dvd {Q P : MvPolynomial (Fin 3) ℝ}
    (h : Q.map toℂ ∣ P.map toℂ) : Q ∣ P := by
  obtain ⟨R, hR⟩ := h; refine ⟨rePoly R, ?_⟩; ext s
  have hre := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ (p.coeff s).re) hR
  rw [coeff_map, Complex.coe_algebraMap, Complex.ofReal_re, MvPolynomial.coeff_mul,
    Complex.re_sum] at hre
  exact hre.trans <| (MvPolynomial.coeff_mul Q (rePoly R) s).symm ▸ sum_congr rfl fun _ _ ↦ by
    rw [coeff_map, Complex.coe_algebraMap, Complex.re_ofReal_mul, coeff_rePoly]

private lemma not_associated_conjPoly_of_reducible {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hnot : ¬ Irreducible (P.map toℂ)) {H : MvPolynomial (Fin 3) ℂ}
    (hH : Irreducible H) (hHP : H ∣ P.map toℂ) : ¬ Associated H (conjPoly H) := by
  rintro ⟨u, hu⟩
  obtain ⟨z, hz_eq⟩ : ∃ z : ℂ, (u : MvPolynomial (Fin 3) ℂ) = C z := ⟨_,
    totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)⟩
  have hconj : conjPoly H = C z * H := by rw [← hu, hz_eq, mul_comm]
  have hsz : star z * z = 1 := MvPolynomial.C_injective (Fin 3) ℂ <|
    mul_right_cancel₀ hH.ne_zero <| by
      rw [MvPolynomial.C_mul, mul_assoc, ← hconj,
        show C (star z) * conjPoly H = conjPoly (C z * H) by simp [conjPoly],
        ← hconj, conjPoly_conjPoly, map_one, one_mul]
  let w : ℂ := if z = -1 then Complex.I else 1 + z; have hw : w ≠ 0 ∧ star w * z = w := by
    by_cases hz : z = -1
    · simp [w, hz, Complex.I_ne_zero]
    · exact ⟨fun h1 ↦ hz (eq_neg_of_add_eq_zero_right (by simpa [w, hz] using h1)), by
        simp only [w, hz, ↓reduceIte, star_add, star_one]; rw [add_mul, one_mul, hsz, add_comm]⟩
  let H' := C w * H
  have hQ_map : (rePoly H').map toℂ = H' := map_ofReal_rePoly_of_conjPoly_eq <| by
    simp only [H', conjPoly, map_mul, MvPolynomial.map_C, starRingEnd_apply]
    rw [show H.map (starRingEnd ℂ) = conjPoly H from rfl, hconj, ← mul_assoc, ← map_mul, hw.2]
  obtain ⟨U, hU⟩ := dvd_of_map_ofReal_dvd (Q := rePoly H') (P := P) <| by
    obtain ⟨R, hR⟩ := hHP; exact ⟨C w⁻¹ * R, by
      rw [hQ_map, hR]; dsimp [H']; rw [← mul_assoc, mul_right_comm _ H, ← map_mul,
        mul_inv_cancel₀ hw.1, map_one, one_mul]⟩
  rcases hP.isUnit_or_isUnit hU with hQu | hUu
  · exact hH.not_isUnit (isUnit_of_dvd_unit ⟨C w, mul_comm _ _⟩
      (by rw [show C w * H = H' from rfl, ← hQ_map]; exact hQu.map _))
  · have hm := congrArg (MvPolynomial.map toℂ) hU; rw [map_mul, hQ_map] at hm
    exact hnot (Associated.irreducible ⟨(((isUnit_iff_ne_zero.mpr hw.1).map C).mul
      (hUu.map (MvPolynomial.map toℂ))).unit, by rw [hm]; dsimp [H']; ring⟩ hH)

private lemma exists_conj_factorization_of_not_irreducible_complex {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree) (hnot : ¬ Irreducible (P.map toℂ)) :
    ∃ (H : MvPolynomial (Fin 3) ℂ) (U : MvPolynomial (Fin 3) ℝ),
      Irreducible H ∧ ¬ H ∣ conjPoly H ∧ H ∣ P.map toℂ ∧ IsUnit U ∧
      P.map toℂ = H * conjPoly H * U.map toℂ := by
  let P_ℂ := P.map toℂ
  have hPℂ_ne : P_ℂ ≠ 0 :=
    fun h0 ↦ hP.ne_zero (MvPolynomial.map_injective _ toℂ.injective (by simpa [P_ℂ] using h0))
  obtain ⟨H, hH_irr, hHP⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ absurd
    (totalDegree_map_ofReal P ▸ (isUnit_iff_totalDegree_eq_zero hPℂ_ne).mp hu) (by omega)) hPℂ_ne
  have hnot_assoc := not_associated_conjPoly_of_reducible hP hnot hH_irr hHP
  have hH_not_dvd : ¬ H ∣ conjPoly H := fun ⟨V, hV⟩ ↦
    ((irreducible_conjPoly hH_irr).isUnit_or_isUnit hV).elim hH_irr.not_isUnit
      fun hVu ↦ hnot_assoc ⟨hVu.unit, hV.symm⟩
  have hprod_dvd_P : H * conjPoly H ∣ P_ℂ :=
    (hH_irr.dvd_or_isRelPrime.resolve_left hH_not_dvd).mul_dvd hHP <|
      (show P_ℂ = conjPoly P_ℂ by ext s; simp [P_ℂ, conjPoly, coeff_map]) ▸
        map_dvd (MvPolynomial.map (starRingEnd ℂ)) hHP
  have hQ₀_map : (rePoly (H * conjPoly H)).map toℂ = H * conjPoly H :=
    map_ofReal_rePoly_of_conjPoly_eq <| by
      rw [show conjPoly (H * conjPoly H) = conjPoly H * conjPoly (conjPoly H) from map_mul _ H _,
        conjPoly_conjPoly, mul_comm]
  obtain ⟨U, hU⟩ := dvd_of_map_ofReal_dvd (hQ₀_map ▸ hprod_dvd_P)
  have hU_unit : IsUnit U := (hP.isUnit_or_isUnit hU).resolve_left fun hu ↦ hH_irr.not_isUnit
    (isUnit_of_dvd_unit ⟨conjPoly H, rfl⟩ (hQ₀_map ▸ hu.map (MvPolynomial.map toℂ)))
  exact ⟨H, U, hH_irr, hH_not_dvd, hHP, hU_unit, by rw [hU, map_mul, hQ₀_map]⟩

private lemma ncard_linesInZeroLocus_inter_le {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible (P.map toℂ)) (hndvd : ¬ (P.map toℂ ∣ Q.map toℂ)) :
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}}.Finite ∧
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}}.ncard ≤
      P.totalDegree * Q.totalDegree := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_lines_subset_le hP hndvd
  have hsub : {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}} ⊆
      commonLines (P.map toℂ) (Q.map toℂ) := fun ℓ ⟨hℓ, hℓQ⟩ ↦ by
    have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
    exact ⟨hℓm.1, fun y hy ↦
      ⟨by rw [eval_realEmbed_map_ofReal, show eval y P = 0 from hℓm.2 hy, Complex.ofReal_zero],
       by rw [eval_realEmbed_map_ofReal, show eval y Q = 0 from hℓQ hy, Complex.ofReal_zero]⟩⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <| by
    simpa only [totalDegree_map_ofReal] using hcard⟩

/-! ### 2. Complex Reducibility Implies Real Singularity -/

/-- If `P : MvPolynomial (Fin 3) ℝ` is irreducible over `ℝ` (`1 ≤ P.totalDegree`), and
`P.map (algebraMap ℝ ℂ)` is not irreducible over `ℂ`, then every real point `x` with `eval x P = 0`
is singular (`∀ i : Fin 3, eval x (pderiv i P) = 0`). -/
theorem forall_gradient_eq_zero_of_not_irreducible_complex {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree)
    (hnot : ¬ Irreducible (P.map (algebraMap ℝ ℂ))) {x : Fin 3 → ℝ}
    (hx : MvPolynomial.eval x P = 0) :
    ∀ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i P) = 0 := by
  obtain ⟨H, U, _, _, _, hU_unit, hP_fact⟩ :=
    exists_conj_factorization_of_not_irreducible_complex hP hdeg hnot
  have hev_c : eval (realEmbed x) (conjPoly H) = star (eval (realEmbed x) H) := by
    rw [conjPoly, eval_map]
    exact ((hom_eval₂ H (RingHom.id ℂ) (starRingEnd ℂ) (realEmbed x)).trans
      (congrArg (fun g ↦ eval₂ (starRingEnd ℂ) g H)
        (funext fun _ ↦ by simp [realEmbed]))).symm
  have hP0 := congrArg (eval (realEmbed x)) hP_fact
  rw [eval_realEmbed_map_ofReal, hx, Complex.ofReal_zero, map_mul, map_mul] at hP0
  have hz := (mul_eq_zero.mp hP0.symm).resolve_right
    ((hU_unit.map (MvPolynomial.map toℂ)).map (eval (realEmbed x))).ne_zero
  rw [hev_c] at hz
  have hH0 : eval (realEmbed x) H = 0 := by simpa using hz
  have hHc0 : eval (realEmbed x) (conjPoly H) = 0 := by rw [hev_c, hH0, star_zero]
  intro i
  apply Complex.ofReal_eq_zero.mp
  rw [← eval_realEmbed_map_ofReal, ← MvPolynomial.pderiv_map]
  have hp := congrArg (fun Q ↦ eval (realEmbed x) (pderiv i Q)) hP_fact
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hp
  simp only [map_add, map_mul, hH0, hHc0, zero_mul, mul_zero, add_zero] at hp
  exact hp

/-! ### 3. Two-Line Locus Dichotomy for `3 ≤ deg P` -/

private lemma eval_twoLineDiscriminant_expanded (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    let g₀ := eval x (pderiv 0 P)
    let g₁ := eval x (pderiv 1 P)
    let g₂ := eval x (pderiv 2 P)
    let h₀₀ := eval x (pderiv 0 (pderiv 0 P))
    let h₀₁ := eval x (pderiv 0 (pderiv 1 P))
    let h₀₂ := eval x (pderiv 0 (pderiv 2 P))
    let h₁₁ := eval x (pderiv 1 (pderiv 1 P))
    let h₁₂ := eval x (pderiv 1 (pderiv 2 P))
    let h₂₂ := eval x (pderiv 2 (pderiv 2 P))
    eval x (twoLineDiscriminant P) =
      (2 * (g₂ ^ 2 * h₀₁ - g₂ * g₁ * h₀₂ - g₂ * g₀ * h₁₂ + g₀ * g₁ * h₂₂)) ^ 2 -
        4 * (g₂ ^ 2 * h₀₀ - 2 * g₂ * g₀ * h₀₂ + g₀ ^ 2 * h₂₂) *
          (g₂ ^ 2 * h₁₁ - 2 * g₂ * g₁ * h₁₂ + g₁ ^ 2 * h₂₂) := by
  have hc10 : pderiv (1 : Fin 3) (pderiv 0 P) = pderiv 0 (pderiv 1 P) :=
    MvPolynomial.pderiv_comm _ _ _
  have hc20 : pderiv (2 : Fin 3) (pderiv 0 P) = pderiv 0 (pderiv 2 P) :=
    MvPolynomial.pderiv_comm _ _ _
  have hc21 : pderiv (2 : Fin 3) (pderiv 1 P) = pderiv 1 (pderiv 2 P) :=
    MvPolynomial.pderiv_comm _ _ _
  rw [eval_twoLineDiscriminant, tangentQuadForm_def, tanVecOne_def, tanVecTwo_def]
  simp [Fin.sum_univ_three, hc10, hc20, hc21]
  ring

private lemma eval_twoLineDiscriminant_rename (P : MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i₀ : Fin 3) :
    eval x (pderiv i₀ P) ^ 2 * eval x (twoLineDiscriminant P) =
      eval x (pderiv 2 P) ^ 2 *
        eval (x ∘ Equiv.swap i₀ 2)
          (twoLineDiscriminant (MvPolynomial.rename (Equiv.swap i₀ 2) P)) := by
  let σ := Equiv.swap i₀ 2
  have hcomp : (x ∘ σ) ∘ σ = x := by ext j; simp [σ]
  have hp1 (j : Fin 3) :
      eval (x ∘ σ) (pderiv j (MvPolynomial.rename σ P)) = eval x (pderiv (σ j) P) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ j) P
    rw [Equiv.swap_apply_self] at h1; rw [h1, MvPolynomial.eval_rename, hcomp]
  have hp2 (j k : Fin 3) :
      eval (x ∘ σ) (pderiv j (pderiv k (MvPolynomial.rename σ P))) =
        eval x (pderiv (σ j) (pderiv (σ k) P)) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ k) P
    have h2 := MvPolynomial.pderiv_rename σ.injective (σ j) (MvPolynomial.pderiv (σ k) P)
    rw [Equiv.swap_apply_self] at h1 h2; rw [h1, h2, MvPolynomial.eval_rename, hcomp]
  have hc10 : pderiv (1 : Fin 3) (pderiv 0 P) = pderiv 0 (pderiv 1 P) :=
    MvPolynomial.pderiv_comm _ _ _
  have hc20 : pderiv (2 : Fin 3) (pderiv 0 P) = pderiv 0 (pderiv 2 P) :=
    MvPolynomial.pderiv_comm _ _ _
  have hc21 : pderiv (2 : Fin 3) (pderiv 1 P) = pderiv 1 (pderiv 2 P) :=
    MvPolynomial.pderiv_comm _ _ _
  rw [eval_twoLineDiscriminant_expanded P x,
    eval_twoLineDiscriminant_expanded (MvPolynomial.rename σ P) (x ∘ σ)]
  simp only [hp1, hp2]
  clear hcomp hp1 hp2
  dsimp only [σ]
  rcases (show i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 by fin_cases i₀ <;> simp) with rfl | rfl | rfl
  · have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rw [h0, h1, h2, hc10, hc20, hc21]; ring
  · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [h0, h1, h2, hc21]; ring
  · have h0 : Equiv.swap (2 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (2 : Fin 3) 2 1 = 1 := by decide
    have h2 : Equiv.swap (2 : Fin 3) 2 2 = 2 := by decide
    rw [h0, h1, h2]

private lemma eval_quadDivCubicRem_eq_zero_of_pderiv_two_eq_zero {P : MvPolynomial (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hp2 : eval x (pderiv 2 P) = 0) :
    eval x (quadDivCubicRem P 0) = 0 ∧ eval x (quadDivCubicRem P 1) = 0 := by
  have hq :
      eval x (tangentQuadForm P 0) =
        eval x (pderiv 0 P) ^ 2 * eval x (pderiv 2 (pderiv 2 P)) ∧
      eval x (tangentQuadForm P 1) =
        2 * eval x (pderiv 0 P) * eval x (pderiv 1 P) * eval x (pderiv 2 (pderiv 2 P)) ∧
      eval x (tangentQuadForm P 2) =
        eval x (pderiv 1 P) ^ 2 * eval x (pderiv 2 (pderiv 2 P)) := by
    rw [tangentQuadForm_def, tanVecOne_def, tanVecTwo_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_neg, hp2, zero_mul, mul_zero, add_zero, zero_add]
    exact ⟨by ring, by ring, by ring⟩
  have hc :
      eval x (tangentCubicForm P 0) =
        -eval x (pderiv 0 P) ^ 3 * eval x (pderiv 2 (pderiv 2 (pderiv 2 P))) ∧
      eval x (tangentCubicForm P 1) =
        -3 * eval x (pderiv 0 P) ^ 2 * eval x (pderiv 1 P) *
          eval x (pderiv 2 (pderiv 2 (pderiv 2 P))) ∧
      eval x (tangentCubicForm P 2) =
        -3 * eval x (pderiv 0 P) * eval x (pderiv 1 P) ^ 2 *
          eval x (pderiv 2 (pderiv 2 (pderiv 2 P))) ∧
      eval x (tangentCubicForm P 3) =
        -eval x (pderiv 1 P) ^ 3 * eval x (pderiv 2 (pderiv 2 (pderiv 2 P))) := by
    rw [tangentCubicForm_def, tanVecOne_def, tanVecTwo_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_neg, hp2, zero_mul, mul_zero, add_zero, zero_add]
    exact ⟨by ring, by ring, by ring, by ring⟩
  constructor <;> [rw [quadDivCubicRem_zero]; rw [quadDivCubicRem_one]] <;>
    (simp only [map_add, map_sub, map_mul, map_pow, hq.1, hq.2.1, hq.2.2,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring)

private lemma exists_poly_factor_of_two_distinct_homog_roots
    {q₀ q₁ q₂ c₀ c₁ c₂ c₃ a₁ b₁ a₂ b₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hq1 : q₀ * a₁ ^ 2 + q₁ * a₁ * b₁ + q₂ * b₁ ^ 2 = 0)
    (hq2 : q₀ * a₂ ^ 2 + q₁ * a₂ * b₂ + q₂ * b₂ ^ 2 = 0)
    (hc1 : c₀ * a₁ ^ 3 + c₁ * a₁ ^ 2 * b₁ + c₂ * a₁ * b₁ ^ 2 + c₃ * b₁ ^ 3 = 0)
    (hc2 : c₀ * a₂ ^ 3 + c₁ * a₂ ^ 2 * b₂ + c₂ * a₂ * b₂ ^ 2 + c₃ * b₂ ^ 3 = 0) :
    (q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0) ∨
      (0 < q₁ ^ 2 - 4 * q₀ * q₂ ∧
        ∃ r₀ r₁ : ℝ, c₀ = q₀ * r₀ ∧ c₁ = q₀ * r₁ + q₁ * r₀ ∧
          c₂ = q₁ * r₁ + q₂ * r₀ ∧ c₃ = q₂ * r₁) := by
  by_cases hq_zero : q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0
  · exact Or.inl hq_zero
  right
  have hΔ : 0 < q₁ ^ 2 - 4 * q₀ * q₂ := by
    by_contra! hle
    by_cases hq20 : q₂ = 0
    · rw [hq20, mul_zero, sub_zero] at hle
      have hq10 : q₁ = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg q₁))
      have ha10 : q₀ * a₁ ^ 2 = 0 := by linear_combination hq1 - hq10 * (a₁ * b₁) - hq20 * b₁ ^ 2
      have ha20 : q₀ * a₂ ^ 2 = 0 := by linear_combination hq2 - hq10 * (a₂ * b₂) - hq20 * b₂ ^ 2
      rcases mul_eq_zero.mp ha10 with hq00 | ha1
      · exact hq_zero ⟨hq00, hq10, hq20⟩
      · rcases mul_eq_zero.mp ha20 with hq00 | ha2
        · exact hq_zero ⟨hq00, hq10, hq20⟩
        · exact hdet (by rw [sq_eq_zero_iff.mp ha1, sq_eq_zero_iff.mp ha2]; ring)
    · have hid1 : (2 * q₂ * b₁ + q₁ * a₁) ^ 2 = (q₁ ^ 2 - 4 * q₀ * q₂) * a₁ ^ 2 := by
        linear_combination 4 * q₂ * hq1
      have hid2 : (2 * q₂ * b₂ + q₁ * a₂) ^ 2 = (q₁ ^ 2 - 4 * q₀ * q₂) * a₂ ^ 2 := by
        linear_combination 4 * q₂ * hq2
      rcases lt_or_eq_of_le hle with hlt | heq
      · have ha1 : a₁ = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (2 * q₂ * b₁ + q₁ * a₁), sq_nonneg a₁])
        have ha2 : a₂ = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (2 * q₂ * b₂ + q₁ * a₂), sq_nonneg a₂])
        exact hdet (by rw [ha1, ha2]; ring)
      · have hlin1 : 2 * q₂ * b₁ + q₁ * a₁ = 0 :=
          sq_eq_zero_iff.mp (by rw [hid1, heq, zero_mul])
        have hlin2 : 2 * q₂ * b₂ + q₁ * a₂ = 0 :=
          sq_eq_zero_iff.mp (by rw [hid2, heq, zero_mul])
        exact (mul_ne_zero (mul_ne_zero two_ne_zero hq20) hdet) (by
          linear_combination a₁ * hlin2 - a₂ * hlin1 : 2 * q₂ * (a₁ * b₂ - a₂ * b₁) = 0)
  refine ⟨hΔ, ?_⟩
  by_cases hq20 : q₂ ≠ 0
  · have ha1 : a₁ ≠ 0 := fun h ↦ hdet (by
      have hb1 : b₁ = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by simpa [h] using hq1 : q₂ * b₁ ^ 2 = 0)).resolve_left hq20)
      rw [h, hb1]; ring)
    have ha2 : a₂ ≠ 0 := fun h ↦ hdet (by
      have hb2 : b₂ = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by simpa [h] using hq2 : q₂ * b₂ ^ 2 = 0)).resolve_left hq20)
      rw [h, hb2]; ring)
    let l₁ := b₁ / a₁; let l₂ := b₂ / a₂
    have hl_ne : l₁ ≠ l₂ := fun h ↦ hdet (by
      have : b₁ / a₁ = b₂ / a₂ := h; field_simp [ha1, ha2] at this; linarith)
    have hql1 : q₀ + q₁ * l₁ + q₂ * l₁ ^ 2 = 0 := by
      dsimp [l₁]; field_simp [ha1]; linear_combination hq1
    have hql2 : q₀ + q₁ * l₂ + q₂ * l₂ ^ 2 = 0 := by
      dsimp [l₂]; field_simp [ha2]; linear_combination hq2
    have hcl1 : c₀ + c₁ * l₁ + c₂ * l₁ ^ 2 + c₃ * l₁ ^ 3 = 0 := by
      dsimp [l₁]; field_simp [ha1]; linear_combination hc1
    have hcl2 : c₀ + c₁ * l₂ + c₂ * l₂ ^ 2 + c₃ * l₂ ^ 3 = 0 := by
      dsimp [l₂]; field_simp [ha2]; linear_combination hc2
    let r₁ := c₃ / q₂; let r₀ := (c₂ - q₁ * r₁) / q₂
    have hc3 : c₃ = q₂ * r₁ := (mul_div_cancel₀ c₃ hq20).symm
    have hc2' : c₂ = q₁ * r₁ + q₂ * r₀ := by dsimp [r₀]; rw [mul_div_cancel₀ _ hq20]; ring
    let α := c₀ - q₀ * r₀; let β := c₁ - (q₀ * r₁ + q₁ * r₀)
    have hk1 : α + β * l₁ = 0 := by
      dsimp [α, β]; linear_combination hcl1 - (r₀ + r₁ * l₁) * hql1 - l₁ ^ 2 * hc2' - l₁ ^ 3 * hc3
    have hk2 : α + β * l₂ = 0 := by
      dsimp [α, β]; linear_combination hcl2 - (r₀ + r₁ * l₂) * hql2 - l₂ ^ 2 * hc2' - l₂ ^ 3 * hc3
    have hβ : β = 0 :=
      (mul_eq_zero.mp (by linear_combination hk1 - hk2 : β * (l₁ - l₂) = 0)).resolve_right
      (sub_ne_zero.mpr hl_ne)
    have hα : α = 0 := by linear_combination hk1 - l₁ * hβ
    exact ⟨r₀, r₁, by linear_combination hα, by linear_combination hβ, hc2', hc3⟩
  · push Not at hq20
    by_cases hq00 : q₀ ≠ 0
    · have hb1 : b₁ ≠ 0 := fun h ↦ hdet (by
        have ha1 : a₁ = 0 := sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (by simpa [h] using hq1 : q₀ * a₁ ^ 2 = 0)).resolve_left hq00)
        rw [h, ha1]; ring)
      have hb2 : b₂ ≠ 0 := fun h ↦ hdet (by
        have ha2 : a₂ = 0 := sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (by simpa [h] using hq2 : q₀ * a₂ ^ 2 = 0)).resolve_left hq00)
        rw [h, ha2]; ring)
      let t₁ := a₁ / b₁; let t₂ := a₂ / b₂
      have ht_ne : t₁ ≠ t₂ := fun h ↦ hdet (by
        have : a₁ / b₁ = a₂ / b₂ := h; field_simp [hb1, hb2] at this; linarith)
      have hqt1 : q₂ + q₁ * t₁ + q₀ * t₁ ^ 2 = 0 := by
        dsimp [t₁]; field_simp [hb1]; linear_combination hq1
      have hqt2 : q₂ + q₁ * t₂ + q₀ * t₂ ^ 2 = 0 := by
        dsimp [t₂]; field_simp [hb2]; linear_combination hq2
      have hct1 : c₃ + c₂ * t₁ + c₁ * t₁ ^ 2 + c₀ * t₁ ^ 3 = 0 := by
        dsimp [t₁]; field_simp [hb1]; linear_combination hc1
      have hct2 : c₃ + c₂ * t₂ + c₁ * t₂ ^ 2 + c₀ * t₂ ^ 3 = 0 := by
        dsimp [t₂]; field_simp [hb2]; linear_combination hc2
      let r₀ := c₀ / q₀; let r₁ := (c₁ - q₁ * r₀) / q₀
      have hc0 : c₀ = q₀ * r₀ := (mul_div_cancel₀ c₀ hq00).symm
      have hc1' : c₁ = q₀ * r₁ + q₁ * r₀ := by dsimp [r₁]; rw [mul_div_cancel₀ _ hq00]; ring
      let α := c₃ - q₂ * r₁; let β := c₂ - (q₁ * r₁ + q₂ * r₀)
      have hk1 : α + β * t₁ = 0 := by
        dsimp [α, β]; linear_combination hct1 - (r₁ + r₀ * t₁) * hqt1 - t₁ ^ 2 * hc1' - t₁ ^ 3 * hc0
      have hk2 : α + β * t₂ = 0 := by
        dsimp [α, β]; linear_combination hct2 - (r₁ + r₀ * t₂) * hqt2 - t₂ ^ 2 * hc1' - t₂ ^ 3 * hc0
      have hβ : β = 0 :=
        (mul_eq_zero.mp (by linear_combination hk1 - hk2 : β * (t₁ - t₂) = 0)).resolve_right
        (sub_ne_zero.mpr ht_ne)
      have hα : α = 0 := by linear_combination hk1 - t₁ * hβ
      exact ⟨r₀, r₁, hc0, hc1', by linear_combination hβ, by linear_combination hα⟩
    · push Not at hq00
      have hq10 : q₁ ≠ 0 := fun h ↦ hq_zero ⟨hq00, h, hq20⟩
      have hab1 : a₁ * b₁ = 0 :=
        (mul_eq_zero.mp (by simpa [hq00, hq20, mul_assoc] using hq1)).resolve_left hq10
      have hab2 : a₂ * b₂ = 0 :=
        (mul_eq_zero.mp (by simpa [hq00, hq20, mul_assoc] using hq2)).resolve_left hq10
      have hc0_3 : c₀ = 0 ∧ c₃ = 0 := by
        rcases mul_eq_zero.mp hab1 with ha1 | hb1
        · have hb1_ne : b₁ ≠ 0 := fun h ↦ hdet (by rw [ha1, h]; ring)
          have ha2_ne : a₂ ≠ 0 := fun h ↦ hdet (by rw [ha1, h]; ring)
          have hb2 : b₂ = 0 := (mul_eq_zero.mp hab2).resolve_left ha2_ne
          have hc3 : c₃ = 0 :=
            (mul_eq_zero.mp (by simpa [ha1] using hc1)).resolve_right (pow_ne_zero 3 hb1_ne)
          have hc0 : c₀ = 0 :=
            (mul_eq_zero.mp (by simpa [hb2] using hc2)).resolve_right (pow_ne_zero 3 ha2_ne)
          exact ⟨hc0, hc3⟩
        · have ha1_ne : a₁ ≠ 0 := fun h ↦ hdet (by rw [h, hb1]; ring)
          have hb2_ne : b₂ ≠ 0 := fun h ↦ hdet (by rw [hb1, h]; ring)
          have ha2 : a₂ = 0 := (mul_eq_zero.mp hab2).resolve_right hb2_ne
          have hc0 : c₀ = 0 :=
            (mul_eq_zero.mp (by simpa [hb1] using hc1)).resolve_right (pow_ne_zero 3 ha1_ne)
          have hc3 : c₃ = 0 :=
            (mul_eq_zero.mp (by simpa [ha2] using hc2)).resolve_right (pow_ne_zero 3 hb2_ne)
          exact ⟨hc0, hc3⟩
      refine ⟨c₁ / q₁, c₂ / q₁, by simp [hq00, hc0_3.1], by simp [hq00, mul_div_cancel₀ _ hq10],
        by simp [hq20, mul_div_cancel₀ _ hq10], by simp [hq20, hc0_3.2]⟩

private lemma two_lines_smooth_quad_dichotomy {P : MvPolynomial (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hp2 : eval x (pderiv 2 P) ≠ 0) {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ₁ : ℓ₁ ∈ linesInZeroLocus P) (hℓ₂ : ℓ₂ ∈ linesInZeroLocus P)
    (hne : ℓ₁ ≠ ℓ₂) (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) :
    ((∀ k : Fin 3, eval x (tangentQuadForm P k) = 0) ∨
      0 < eval x (twoLineDiscriminant P)) ∧
      eval x (quadDivCubicRem P 0) = 0 ∧ eval x (quadDivCubicRem P 1) = 0 := by
  have hℓ₁m := (mem_linesInZeroLocus_iff P ℓ₁).mp hℓ₁
  have hℓ₂m := (mem_linesInZeroLocus_iff P ℓ₂).mp hℓ₂
  obtain ⟨_, v₁, _, hv₁_dir, hv₁_ne, _⟩ := exists_point_dir_of_finrank_one hℓ₁m.1
  obtain ⟨_, v₂, _, hv₂_dir, hv₂_ne, _⟩ := exists_point_dir_of_finrank_one hℓ₂m.1
  have hline_P (v : Fin 3 → ℝ) (hv : v ∈ ℓ₁.direction ∨ v ∈ ℓ₂.direction) :
      ∀ t : ℝ, eval (fun i ↦ x i + t * v i) P = 0 := fun t ↦ by
    rcases hv with hv | hv
    · refine hℓ₁m.2 ?_
      have hm := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) hx₁
      rwa [show t • v +ᵥ x = fun i ↦ x i + t * v i by ext i; simp [add_comm]] at hm
    · refine hℓ₂m.2 ?_
      have hm := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) hx₂
      rwa [show t • v +ᵥ x = fun i ↦ x i + t * v i by ext i; simp [add_comm]] at hm
  have h1_P := hline_P v₁ (Or.inl hv₁_dir)
  have h2_P := hline_P v₂ (Or.inr hv₂_dir)
  have h1_der := dirDeriv_eq_zero_of_line_subset h1_P
  have h2_der := dirDeriv_eq_zero_of_line_subset h2_P
  have h1_cub : eval x (dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₁ P))) = 0 := by
    have h6 := six_mul_lineEvalPoly_coeff_three x v₁ P
    rw [lineEvalPoly_eq_zero_of_line_subset h1_P, Polynomial.coeff_zero, mul_zero] at h6
    exact h6.symm
  have h2_cub : eval x (dirDeriv v₂ (dirDeriv v₂ (dirDeriv v₂ P))) = 0 := by
    have h6 := six_mul_lineEvalPoly_coeff_three x v₂ P
    rw [lineEvalPoly_eq_zero_of_line_subset h2_P, Polynomial.coeff_zero, mul_zero] at h6
    exact h6.symm
  let g₀ := eval x (pderiv 0 P); let g₁ := eval x (pderiv 1 P); let g₂ := eval x (pderiv 2 P)
  have hg₂ : g₂ ≠ 0 := hp2
  have htan_rep (v : Fin 3 → ℝ) (hsum : eval x (dirDeriv v P) = 0) :
      v = (v 0 / g₂) • (fun i ↦ eval x (tanVecOne P i)) +
        (v 1 / g₂) • (fun i ↦ eval x (tanVecTwo P i)) := by
    rw [dirDeriv_def, map_sum] at hsum
    simp only [map_mul, MvPolynomial.eval_C, Fin.sum_univ_three] at hsum
    ext i; rw [tanVecOne_def, tanVecTwo_def]; fin_cases i <;> dsimp
    · change v 0 = v 0 / g₂ * eval x (pderiv 2 P) + v 1 / g₂ * eval x 0
      rw [map_zero, mul_zero, add_zero, div_mul_cancel₀ _ hg₂]
    · change v 1 = v 0 / g₂ * eval x 0 + v 1 / g₂ * eval x (pderiv 2 P)
      rw [map_zero, mul_zero, zero_add, div_mul_cancel₀ _ hg₂]
    · change v 2 = v 0 / g₂ * eval x (-pderiv 0 P) + v 1 / g₂ * eval x (-pderiv 1 P)
      rw [map_neg, map_neg]
      have h2 : v 2 = -(v 0 * eval x (pderiv 0 P) + v 1 * eval x (pderiv 1 P)) / g₂ :=
        eq_div_of_mul_eq hg₂ (by linarith)
      rw [h2]; ring
  have hrep₁ := htan_rep v₁ h1_der.2.1; have hrep₂ := htan_rep v₂ h2_der.2.1
  have hdet : (v₁ 0 / g₂) * (v₂ 1 / g₂) - (v₂ 0 / g₂) * (v₁ 1 / g₂) ≠ 0 := by
    intro h0
    have hdet' : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 :=
      (div_eq_zero_iff.mp (by linear_combination h0 :
        (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) / g₂ ^ 2 = 0)).resolve_right (pow_ne_zero 2 hg₂)
    have hdot₁ : v₁ 0 * g₀ + v₁ 1 * g₁ + v₁ 2 * g₂ = 0 := by
      simpa [dirDeriv_def, Fin.sum_univ_three] using h1_der.2.1
    have hdot₂ : v₂ 0 * g₀ + v₂ 1 * g₁ + v₂ 2 * g₂ = 0 := by
      simpa [dirDeriv_def, Fin.sum_univ_three] using h2_der.2.1
    have hv₁_01 : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
      by_contra! hboth; refine hv₁_ne (funext fun i ↦ ?_)
      fin_cases i <;> [exact hboth.1; exact hboth.2; exact (mul_eq_zero.mp
        (by linear_combination hdot₁ - hboth.1 * g₀ - hboth.2 * g₁ : v₁ 2 * g₂ = 0)).resolve_right
          hg₂]
    have hex_c : ∃ c : ℝ, v₂ = c • v₁ := by
      have hscale (c : ℝ) (hc0 : c * v₁ 0 = v₂ 0) (hc1 : c * v₁ 1 = v₂ 1) : v₂ = c • v₁ := by
        have h2 : g₂ * (v₂ 2 - c * v₁ 2) = 0 := by
          linear_combination hdot₂ - c * hdot₁ + g₀ * hc0 + g₁ * hc1
        refine funext fun j ↦ ?_
        fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul, hc0, hc1,
          sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg₂)]
      rcases hv₁_01 with hv10 | hv11
      · refine ⟨v₂ 0 / v₁ 0, hscale _ (div_mul_cancel₀ _ hv10) ?_⟩
        field_simp [hv10]; linarith
      · refine ⟨v₂ 1 / v₁ 1, hscale _ ?_ (div_mul_cancel₀ _ hv11)⟩
        field_simp [hv11]; linarith
    obtain ⟨c, rfl⟩ := hex_c
    have hc0 : c ≠ 0 := fun hc ↦ hv₂_ne (by simp [hc])
    have hdir_eq : ℓ₁.direction = ℓ₂.direction := by
      rw [← direction_eq_span hℓ₁m.1 hv₁_ne hv₁_dir, ← direction_eq_span hℓ₂m.1 hv₂_ne hv₂_dir]
      exact Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 c hc0, rfl⟩
    exact hne (AffineSubspace.ext fun y ↦ by
      rw [← vsub_left_mem_direction_iff_mem hx₁, ← vsub_left_mem_direction_iff_mem hx₂, hdir_eq])
  have hq1 : eval x (tangentQuadForm P 0) * (v₁ 0 / g₂) ^ 2 +
      eval x (tangentQuadForm P 1) * (v₁ 0 / g₂) * (v₁ 1 / g₂) +
      eval x (tangentQuadForm P 2) * (v₁ 1 / g₂) ^ 2 = 0 := by
    rw [eval_tangentQuadForm, ← hrep₁]; exact h1_der.2.2.1
  have hq2 : eval x (tangentQuadForm P 0) * (v₂ 0 / g₂) ^ 2 +
      eval x (tangentQuadForm P 1) * (v₂ 0 / g₂) * (v₂ 1 / g₂) +
      eval x (tangentQuadForm P 2) * (v₂ 1 / g₂) ^ 2 = 0 := by
    rw [eval_tangentQuadForm, ← hrep₂]; exact h2_der.2.2.1
  have hc1 : eval x (tangentCubicForm P 0) * (v₁ 0 / g₂) ^ 3 +
      eval x (tangentCubicForm P 1) * (v₁ 0 / g₂) ^ 2 * (v₁ 1 / g₂) +
      eval x (tangentCubicForm P 2) * (v₁ 0 / g₂) * (v₁ 1 / g₂) ^ 2 +
      eval x (tangentCubicForm P 3) * (v₁ 1 / g₂) ^ 3 = 0 := by
    rw [eval_tangentCubicForm, ← hrep₁]; exact h1_cub
  have hc2 : eval x (tangentCubicForm P 0) * (v₂ 0 / g₂) ^ 3 +
      eval x (tangentCubicForm P 1) * (v₂ 0 / g₂) ^ 2 * (v₂ 1 / g₂) +
      eval x (tangentCubicForm P 2) * (v₂ 0 / g₂) * (v₂ 1 / g₂) ^ 2 +
      eval x (tangentCubicForm P 3) * (v₂ 1 / g₂) ^ 3 = 0 := by
    rw [eval_tangentCubicForm, ← hrep₂]; exact h2_cub
  rcases exists_poly_factor_of_two_distinct_homog_roots hdet hq1 hq2 hc1 hc2 with
    ⟨hq0, hq1', hq2'⟩ | ⟨hΔ, r₀, r₁, hc0, hc1', hc2', hc3⟩
  · refine ⟨Or.inl fun k ↦ by fin_cases k <;> assumption, ?_⟩
    rw [quadDivCubicRem_zero, quadDivCubicRem_one]
    simp only [map_add, map_sub, map_mul, map_pow, hq0, hq1', hq2']; exact ⟨by ring, by ring⟩
  · refine ⟨Or.inr (by rw [eval_twoLineDiscriminant]; exact hΔ), ?_⟩
    rw [quadDivCubicRem_zero, quadDivCubicRem_one]
    simp only [map_add, map_sub, map_mul, map_pow, hc0, hc1', hc2', hc3]; exact ⟨by ring, by ring⟩

private lemma eval_const_third_of_pderiv_two_eq_zero {P : MvPolynomial (Fin 3) ℝ}
    (hp2 : pderiv 2 P = 0) (a b c₁ c₂ : ℝ) :
    eval ![a, b, c₁] P = eval ![a, b, c₂] P := by
  let e : MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
    (MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)).trans (finSuccEquiv ℝ 2)
  have he0 : e (X 0) = Polynomial.C (X 1) := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 0)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 2 0 = Fin.succ 1 by decide, finSuccEquiv_X_succ]
  have he1 : e (X 1) = Polynomial.C (X 0) := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 1)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 2 1 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
  have he2 : e (X 2) = Polynomial.X := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 2)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide, finSuccEquiv_X_zero]
  have hder (Q : MvPolynomial (Fin 3) ℝ) : (e Q).derivative = e (pderiv 2 Q) := by
    induction Q using MvPolynomial.induction_on with
    | C r => rw [pderiv_C, map_zero, show e (C r) = Polynomial.C (C r) from by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl, Polynomial.derivative_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        rw [map_mul, MvPolynomial.pderiv_mul, map_add, Polynomial.derivative_mul, hp]
        fin_cases i
        · simp [he0, MvPolynomial.pderiv_X]
        · simp [he1, MvPolynomial.pderiv_X]
        · simp [he2, MvPolynomial.pderiv_X]
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin 2) ℝ, e P = Polynomial.C Q :=
    ⟨(e P).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.mp (by rw [hder, hp2, map_zero]))⟩
  have heval (c : ℝ) : eval ![a, b, c] P = eval ![b, a] Q := by
    let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ := (Polynomial.aeval c).comp
      ((Polynomial.mapAlgHom (MvPolynomial.aeval ![b, a])).comp e.toAlgHom)
    have hψ : ψ P = eval ![a, b, c] P := by
      rw [← MvPolynomial.aeval_eq_eval]
      exact AlgHom.congr_fun (algHom_ext fun i ↦ by fin_cases i <;> simp [ψ, he0, he1, he2]) P
    rw [← hψ]; dsimp [ψ]; rw [hQ]; simp
  rw [heval c₁, heval c₂]

private lemma not_two_lines_mem_of_pderiv_two_eq_zero {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 2 ≤ P.totalDegree) (hp2 : pderiv 2 P = 0)
    {x : Fin 3 → ℝ} {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ₁ : ℓ₁ ∈ linesInZeroLocus P) (hℓ₂ : ℓ₂ ∈ linesInZeroLocus P)
    (hne : ℓ₁ ≠ ℓ₂) (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) : False := by
  have hℓ₁m := (mem_linesInZeroLocus_iff P ℓ₁).mp hℓ₁
  have hℓ₂m := (mem_linesInZeroLocus_iff P ℓ₂).mp hℓ₂
  obtain ⟨_, v₁, _, hv₁_dir, hv₁_ne, _⟩ := exists_point_dir_of_finrank_one hℓ₁m.1
  obtain ⟨_, v₂, _, hv₂_dir, hv₂_ne, _⟩ := exists_point_dir_of_finrank_one hℓ₂m.1
  have hex_nonvert : ∃ (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ),
      ℓ ∈ linesInZeroLocus P ∧ x ∈ ℓ ∧ v ∈ ℓ.direction ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0) := by
    by_cases h1 : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0
    · exact ⟨ℓ₁, v₁, hℓ₁, hx₁, hv₁_dir, h1⟩
    · by_cases h2 : v₂ 0 ≠ 0 ∨ v₂ 1 ≠ 0
      · exact ⟨ℓ₂, v₂, hℓ₂, hx₂, hv₂_dir, h2⟩
      · push Not at h1 h2; exfalso
        have hv12 : v₁ 2 ≠ 0 := fun h ↦ hv₁_ne (funext fun i ↦ by
          fin_cases i <;> [exact h1.1; exact h1.2; exact h])
        have hv22 : v₂ 2 ≠ 0 := fun h ↦ hv₂_ne (funext fun i ↦ by
          fin_cases i <;> [exact h2.1; exact h2.2; exact h])
        have hvec1 : v₁ = v₁ 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
          ext i; fin_cases i <;> simp [h1.1, h1.2]
        have hvec2 : v₂ = v₂ 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
          ext i; fin_cases i <;> simp [h2.1, h2.2]
        have hdir_eq : ℓ₁.direction = ℓ₂.direction := by
          rw [← direction_eq_span hℓ₁m.1 hv₁_ne hv₁_dir, ← direction_eq_span hℓ₂m.1 hv₂_ne hv₂_dir,
            hvec1, hvec2, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv12) _,
            Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv22) _]
        exact hne (AffineSubspace.ext fun y ↦ by
          rw [← vsub_left_mem_direction_iff_mem hx₁, ← vsub_left_mem_direction_iff_mem hx₂,
            hdir_eq])
  obtain ⟨ℓ, v, hℓ, hxℓ, hv_dir, hv01⟩ := hex_nonvert
  have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
  have hline : ∀ t : ℝ, eval (fun i ↦ x i + t * v i) P = 0 := fun t ↦ hℓm.2 <| by
    have hm := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv_dir) hxℓ
    rwa [show t • v +ᵥ x = fun i ↦ x i + t * v i by ext i; simp [add_comm]] at hm
  suffices hgen : ∀ {Q : MvPolynomial (Fin 3) ℝ} {y w : Fin 3 → ℝ},
      Irreducible Q → 2 ≤ Q.totalDegree → pderiv 2 Q = 0 → w 0 ≠ 0 →
      (∀ t : ℝ, eval (fun i ↦ y i + t * w i) Q = 0) → False by
    rcases hv01 with hv0 | hv1
    · exact hgen hP hdeg hp2 hv0 hline
    · let τ := Equiv.swap (0 : Fin 3) 1
      have hQ_deg : 2 ≤ (MvPolynomial.rename τ P).totalDegree := by
        have h1 := MvPolynomial.totalDegree_rename_le τ (MvPolynomial.rename τ P)
        rw [MvPolynomial.rename_rename, show ⇑τ ∘ ⇑τ = id from
          funext fun i ↦ by fin_cases i <;> decide, MvPolynomial.rename_id, AlgHom.id_apply] at h1
        omega
      have hQp2 : pderiv 2 (MvPolynomial.rename τ P) = 0 := by
        have h1 := MvPolynomial.pderiv_rename τ.injective 2 P
        rw [show τ 2 = 2 by decide, hp2, map_zero] at h1; exact h1
      refine hgen (y := x ∘ τ) (w := v ∘ τ) (hP.map (MvPolynomial.renameEquiv ℝ τ)) hQ_deg hQp2
        (by simpa [τ] using hv1) fun t ↦ ?_
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename,
        show (fun i ↦ (x ∘ ⇑τ) i + t * (v ∘ ⇑τ) i) ∘ ⇑τ = fun i ↦ x i + t * v i from
          funext fun i ↦ by fin_cases i <;> simp [τ]]
      exact hline t
  intro Q y w hQ_irr hQ_deg hQp2 hw0 hQ_line
  let e₁ : MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
    (MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)).trans (finSuccEquiv ℝ 2)
  have he0 : e₁ (X 0) = Polynomial.C (X 0) := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)) (X 0)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 1 0 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
  have he1 : e₁ (X 1) = Polynomial.X := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)) (X 1)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide, finSuccEquiv_X_zero]
  have he2 : e₁ (X 2) = Polynomial.C (X 1) := by
    change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)) (X 2)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      show Equiv.swap (0 : Fin 3) 1 2 = Fin.succ 1 by decide, finSuccEquiv_X_succ]
  let H : MvPolynomial (Fin 2) ℝ := C (w 1 / w 0) * X 0 + C (y 1 - (w 1 / w 0) * y 0)
  have hroot : (e₁ Q).IsRoot H := by
    rw [Polynomial.IsRoot.def]
    refine MvPolynomial.funext_set (fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) fun u _ ↦ ?_
    let t := (u 0 - y 0) / w 0
    have hu0 : u 0 = y 0 + t * w 0 := by dsimp [t]; rw [div_mul_cancel₀ _ hw0]; ring
    have hHu : eval u H = y 1 + t * w 1 := by
      simp only [H, t, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
    have hev_Q : eval u ((e₁ Q).eval H) = eval ![u 0, eval u H, u 1] Q := by
      rw [← MvPolynomial.aeval_eq_eval]
      change (MvPolynomial.aeval u).toRingHom ((e₁ Q).eval H) = eval ![u 0, eval u H, u 1] Q
      rw [← Polynomial.eval₂_hom]
      let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ := (Polynomial.aeval (eval u H)).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval u)).comp e₁.toAlgHom)
      have hψ : ψ Q = eval ![u 0, eval u H, u 1] Q := by
        rw [← MvPolynomial.aeval_eq_eval]
        exact AlgHom.congr_fun (algHom_ext fun i ↦ by fin_cases i <;> simp [ψ, he0, he1, he2]) Q
      simpa [ψ, Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe] using hψ
    rw [hev_Q, hu0, hHu, eval_const_third_of_pderiv_two_eq_zero hQp2 _ _ (u 1) (y 2 + t * w 2),
      show ![y 0 + t * w 0, y 1 + t * w 1, y 2 + t * w 2] = fun i ↦ y i + t * w i from
        funext fun i ↦ by fin_cases i <;> rfl]
    exact hQ_line t
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let A : MvPolynomial (Fin 3) ℝ := X 1 - C (w 1 / w 0) * X 0 - C (y 1 - (w 1 / w 0) * y 0)
  have hAe : e₁ A = Polynomial.X - Polynomial.C H := by
    have heC (c : ℝ) : e₁ (C c) = Polynomial.C (C c) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
    simp only [A, H, map_sub, map_mul, he0, he1, heC, Polynomial.C_add]; ring
  have hAQ : A ∣ Q := ⟨e₁.symm R, e₁.injective (by rw [map_mul, hAe, e₁.apply_symm_apply, hR])⟩
  have hA_deg : A.totalDegree = 1 := by
    have hle : A.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X 1).le
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, MvPolynomial.totalDegree_X]))))
      ((totalDegree_C _).le.trans zero_le_one))
    have hge : 1 ≤ A.totalDegree := by
      by_contra hlt
      have hC := totalDegree_eq_zero_iff_eq_C.mp (by omega : A.totalDegree = 0)
      have hv0 : eval ![0, 0, 0] A = eval ![0, 1, 0] A := by
        rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C]
      simp [A] at hv0; linarith
    omega
  have hAne : A ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hA_deg; omega
  obtain ⟨U, hU⟩ := hAQ
  have hUu := (hQ_irr.isUnit_or_isUnit hU).resolve_left fun hu ↦ by
    have := (isUnit_iff_totalDegree_eq_zero hAne).mp hu; omega
  have hQ_deg_eq := congrArg MvPolynomial.totalDegree hU
  rw [totalDegree_mul_of_isDomain hAne hUu.ne_zero,
    (isUnit_iff_totalDegree_eq_zero hUu.ne_zero).mp hUu, hA_deg, add_zero] at hQ_deg_eq
  omega

private lemma isFlatPoint_of_rename_tangentQuadForm_eq_zero {P : MvPolynomial (Fin 3) ℝ}
    {x : Fin 3 → ℝ} {i₀ : Fin 3} (hgrad : eval x (pderiv i₀ P) ≠ 0)
    (hq : ∀ k : Fin 3,
      eval (x ∘ Equiv.swap i₀ 2)
        (tangentQuadForm (MvPolynomial.rename (Equiv.swap i₀ 2) P) k) = 0) :
    ∀ k : Fin 3, eval x (tangentQuadForm P k) = 0 := by
  let σ := Equiv.swap i₀ 2; let P' := MvPolynomial.rename σ P; let x' : Fin 3 → ℝ := x ∘ σ
  have hcomp : x' ∘ σ = x := by ext k; simp [x', σ]
  have hp2' : eval x' (pderiv 2 P') ≠ 0 := by
    have h1 := MvPolynomial.pderiv_rename σ.injective i₀ P
    rw [Equiv.swap_apply_left] at h1; rw [h1, MvPolynomial.eval_rename]
    simpa [x', σ, Function.comp_def] using hgrad
  have hdd_eq (v : Fin 3 → ℝ) :
      eval x' (dirDeriv (v ∘ σ) (dirDeriv (v ∘ σ) P')) = eval x (dirDeriv v (dirDeriv v P)) := by
    have hs (Q : MvPolynomial (Fin 3) ℝ) (w : Fin 3 → ℝ) : dirDeriv w (dirDeriv w Q) =
        ∑ i : Fin 3, ∑ j : Fin 3, C (w i * w j) * pderiv i (pderiv j Q) := by
      simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, pderiv_C, zero_mul, zero_add]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.C_mul, mul_assoc, MvPolynomial.pderiv_comm, mul_left_comm]
    rw [hs, hs]; simp only [map_sum, map_mul, MvPolynomial.eval_C]
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := MvPolynomial.pderiv_rename σ.injective j P
    have h2 := MvPolynomial.pderiv_rename σ.injective i (pderiv j P)
    rw [← h1] at h2; rw [h2, MvPolynomial.eval_rename, hcomp]
    rw [show (v ∘ σ) (σ i) * (v ∘ σ) (σ j) = v i * v j by simp [σ]]
  have hflat : IsFlatPoint P x := by
    rw [isFlatPoint_iff]; intro v hv; let v' : Fin 3 → ℝ := v ∘ σ; let g₂' := eval x' (pderiv 2 P')
    have hdot' : ∑ j : Fin 3, v' j * eval x' (pderiv j P') = 0 := by
      rw [← Equiv.sum_comp σ] at hv; convert hv using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := MvPolynomial.pderiv_rename σ.injective (σ j) P
      rw [Equiv.swap_apply_self] at h1; rw [h1, MvPolynomial.eval_rename, hcomp]; simp [v', σ]
    have hv'_rep : v' = (v' 0 / g₂') • (fun i ↦ eval x' (tanVecOne P' i)) +
        (v' 1 / g₂') • (fun i ↦ eval x' (tanVecTwo P' i)) := by
      simp only [Fin.sum_univ_three] at hdot'
      ext j; rw [tanVecOne_def, tanVecTwo_def]; fin_cases j <;> dsimp
      · change v' 0 = v' 0 / g₂' * eval x' (pderiv 2 P') + v' 1 / g₂' * eval x' 0
        rw [map_zero, mul_zero, add_zero, div_mul_cancel₀ _ hp2']
      · change v' 1 = v' 0 / g₂' * eval x' 0 + v' 1 / g₂' * eval x' (pderiv 2 P')
        rw [map_zero, mul_zero, zero_add, div_mul_cancel₀ _ hp2']
      · change v' 2 = v' 0 / g₂' * eval x' (-pderiv 0 P') + v' 1 / g₂' * eval x' (-pderiv 1 P')
        rw [map_neg, map_neg]
        have h2 : v' 2 = -(v' 0 * eval x' (pderiv 0 P') + v' 1 * eval x' (pderiv 1 P')) / g₂' :=
          eq_div_of_mul_eq hp2' (by dsimp [g₂']; linarith)
        rw [h2]; ring
    rw [← hdd_eq v]; change eval x' (dirDeriv v' (dirDeriv v' P')) = 0
    rw [hv'_rep, ← eval_tangentQuadForm, hq 0, hq 1, hq 2]; ring
  rw [isFlatPoint_iff] at hflat
  have htan (t₁ t₂ : ℝ) : eval x (dirDeriv
      (t₁ • (fun i ↦ eval x (tanVecOne P i)) + t₂ • (fun i ↦ eval x (tanVecTwo P i)))
      (dirDeriv (t₁ • (fun i ↦ eval x (tanVecOne P i)) + t₂ • (fun i ↦ eval x (tanVecTwo P i)))
        P)) = 0 := hflat _ (by
    rw [tanVecOne_def, tanVecTwo_def]; simp [Fin.sum_univ_three]; ring)
  have hq0 : eval x (tangentQuadForm P 0) = 0 := by
    have h0 := htan 1 0; rw [← eval_tangentQuadForm] at h0
    simpa only [one_pow, zero_pow two_ne_zero, mul_one, mul_zero, add_zero] using h0
  have hq2 : eval x (tangentQuadForm P 2) = 0 := by
    have h2 := htan 0 1; rw [← eval_tangentQuadForm] at h2
    simpa only [one_pow, zero_pow two_ne_zero, mul_one, mul_zero, zero_add] using h2
  have hq1 : eval x (tangentQuadForm P 1) = 0 := by
    have h1 := htan 1 1; rw [← eval_tangentQuadForm] at h1; linarith
  intro k; fin_cases k <;> assumption

private lemma tangentQuadForm_eq_zero_of_pderiv_two_eq_zero_of_nonpos_disc
    {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree)
    (hp2_ne : pderiv 2 P ≠ 0)
    (hpos : ∀ y : Fin 3 → ℝ, eval y P = 0 → (∃ i : Fin 3, eval y (pderiv i P) ≠ 0) →
      eval y (twoLineDiscriminant P) ≤ 0)
    {x : Fin 3 → ℝ} (hxP : eval x P = 0) {i₀ : Fin 3} (hi₀ : eval x (pderiv i₀ P) ≠ 0)
    {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)} (hℓ₁ : ℓ₁ ∈ linesInZeroLocus P)
    (hℓ₂ : ℓ₂ ∈ linesInZeroLocus P) (hne : ℓ₁ ≠ ℓ₂) (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) :
    ∀ k : Fin 3, eval x (tangentQuadForm P k) = 0 := by
  classical
  let σ := Equiv.swap i₀ 2; let P' := MvPolynomial.rename σ P; let x' := x ∘ σ
  have hp2' : eval x' (pderiv 2 P') ≠ 0 := by
    have h1 := MvPolynomial.pderiv_rename σ.injective i₀ P
    rw [Equiv.swap_apply_left] at h1; rw [h1, MvPolynomial.eval_rename]
    simpa [x', σ, Function.comp_def] using hi₀
  let eL := LinearEquiv.funCongrLeft ℝ ℝ σ; let fσ := eL.toAffineMap
  have hmap_line (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (hℓ : ℓ ∈ linesInZeroLocus P) :
      ℓ.map fσ ∈ linesInZeroLocus P' := by
    have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
    rw [mem_linesInZeroLocus_iff]
    refine ⟨(by rw [AffineSubspace.map_direction]
                exact (LinearEquiv.finrank_map_eq _ _).trans hℓm.1), fun y' hy' ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hy'
    change eval (fσ y) P' = 0
    dsimp [P']; rw [MvPolynomial.eval_rename, show fσ y ∘ σ = y from
      funext fun j ↦ by simp [fσ, eL, σ]]
    exact hℓm.2 hy
  have hne' : ℓ₁.map fσ ≠ ℓ₂.map fσ := fun h ↦ hne (AffineSubspace.ext fun y ↦ by
    have h1 : fσ y ∈ ℓ₁.map fσ ↔ fσ y ∈ ℓ₂.map fσ := by rw [h]
    simpa [fσ, AffineSubspace.mem_map, eL.injective.eq_iff] using h1)
  rcases (two_lines_smooth_quad_dichotomy hp2' (hmap_line ℓ₁ hℓ₁) (hmap_line ℓ₂ hℓ₂) hne'
      ⟨x, hx₁, rfl⟩ ⟨x, hx₂, rfl⟩).1 with hq' | hdisc'
  · exact isFlatPoint_of_rename_tangentQuadForm_eq_zero hi₀ hq'
  · exfalso
    have hnot_vanish : ¬ (∀ᶠ y in 𝓝 x, eval y P = 0 → eval y (pderiv 2 P) = 0) := fun hev ↦ by
      obtain ⟨Q, hQ⟩ := dvd_of_eventually_zero_on_zeroLocus hP hxP ⟨i₀, hi₀⟩ hev
      have hd := congrArg MvPolynomial.totalDegree hQ
      rw [totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul (hQ ▸ hp2_ne))] at hd
      have hlt : (pderiv 2 P).totalDegree < P.totalDegree :=
        lt_of_le_of_lt (totalDegree_pderiv_le 2 P) (by omega)
      omega
    have hcont_disc : Continuous (fun y : Fin 3 → ℝ ↦ eval (y ∘ σ) (twoLineDiscriminant P')) :=
      (mvPoly_contDiff_eval (twoLineDiscriminant P') 0).continuous.comp
        (continuous_pi fun j ↦ continuous_apply (σ j))
    have hev_disc : ∀ᶠ y in 𝓝 x, 0 < eval (y ∘ σ) (twoLineDiscriminant P') :=
      hcont_disc.continuousAt.eventually (isOpen_Ioi.mem_nhds hdisc')
    have hev_grad : ∀ᶠ y in 𝓝 x, eval y (pderiv i₀ P) ≠ 0 :=
      (mvPoly_contDiff_eval (pderiv i₀ P) 0).continuous.continuousAt.eventually_ne hi₀
    obtain ⟨y, hyP, hy_disc, hy_grad, hy_p2⟩ : ∃ y : Fin 3 → ℝ, eval y P = 0 ∧
        0 < eval (y ∘ σ) (twoLineDiscriminant P') ∧
        eval y (pderiv i₀ P) ≠ 0 ∧ eval y (pderiv 2 P) ≠ 0 := by
      by_contra! hall; apply hnot_vanish
      filter_upwards [hev_disc, hev_grad] with y hy1 hy2 hyP
      exact hall y hyP hy1 hy2
    have hrel := eval_twoLineDiscriminant_rename P y i₀
    have hrhs : 0 < eval y (pderiv 2 P) ^ 2 * eval (y ∘ σ) (twoLineDiscriminant P') :=
      mul_pos (sq_pos_of_ne_zero hy_p2) hy_disc
    have hlhs : 0 < eval y (pderiv i₀ P) ^ 2 * eval y (twoLineDiscriminant P) := by
      rw [hrel]; exact hrhs
    exact absurd (pos_of_mul_pos_right hlhs (sq_nonneg _)) (not_lt.mpr (hpos y hyP ⟨i₀, hy_grad⟩))

/-- **Two-line locus dichotomy for degree `≥ 3` surfaces**: for every irreducible polynomial
`P : MvPolynomial (Fin 3) ℝ` with `3 ≤ P.totalDegree`, there exists `R : MvPolynomial (Fin 3) ℝ`
not divisible by `P` with `R.totalDegree ≤ 10 * P.totalDegree` such that every smooth zero `x` of
`P` lying on at least `2` distinct lines in `linesInZeroLocus P` satisfies `eval x R = 0`. -/
theorem twoLines_locus_dichotomy_of_three_le_deg {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree) :
    ∃ R : MvPolynomial (Fin 3) ℝ, ¬ (P ∣ R) ∧ R.totalDegree ≤ 10 * P.totalDegree ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x P = 0 →
        (∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0) →
        (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
          ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
        MvPolynomial.eval x R = 0 := by
  classical
  by_cases hpos : ∃ x₀ : Fin 3 → ℝ, eval x₀ P = 0 ∧
      (∃ i : Fin 3, eval x₀ (pderiv i P) ≠ 0) ∧ 0 < eval x₀ (twoLineDiscriminant P)
  · obtain ⟨x₀, hx₀, _, hdisc₀⟩ := hpos
    have hnot : ¬ (P ∣ quadDivCubicRem P 0 ∧ P ∣ quadDivCubicRem P 1) :=
      not_all_quadDivCubicRem_dvd_of_two_le_deg_and_pos_disc hP hdeg hx₀ hdisc₀
    obtain ⟨k, hk_ndvd⟩ : ∃ k : Fin 2, ¬ (P ∣ quadDivCubicRem P k) := by
      by_contra! h; exact hnot ⟨h 0, h 1⟩
    refine ⟨quadDivCubicRem P k, hk_ndvd, totalDegree_quadDivCubicRem_le P k,
      fun x hxP _ ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, hx₁, hx₂⟩ ↦ ?_⟩
    by_cases hp2 : eval x (pderiv 2 P) = 0
    · have hrem := eval_quadDivCubicRem_eq_zero_of_pderiv_two_eq_zero hp2
      fin_cases k <;> [exact hrem.1; exact hrem.2]
    · have hdich := two_lines_smooth_quad_dichotomy hp2 hℓ₁ hℓ₂ hne hx₁ hx₂
      fin_cases k <;> [exact hdich.2.1; exact hdich.2.2]
  · push Not at hpos
    by_cases hcond : (∃ x₀ : Fin 3 → ℝ, eval x₀ P = 0 ∧
        (∃ i : Fin 3, eval x₀ (pderiv i P) ≠ 0)) ∧ pderiv 2 P ≠ 0
    · obtain ⟨⟨x₀, hx₀, hgrad₀⟩, hp2_ne⟩ := hcond
      obtain ⟨k, hk_ndvd⟩ :=
        not_all_tangentQuadForm_dvd_of_two_le_deg hP (by omega) hp2_ne hx₀ hgrad₀
      refine ⟨tangentQuadForm P k, hk_ndvd,
        (totalDegree_tangentQuadForm_le P k).trans (by omega),
        fun x hxP ⟨i₀, hi₀⟩ ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, hx₁, hx₂⟩ ↦ ?_⟩
      by_cases hp2 : eval x (pderiv 2 P) ≠ 0
      · rcases (two_lines_smooth_quad_dichotomy hp2 hℓ₁ hℓ₂ hne hx₁ hx₂).1 with hq | hdisc
        · exact hq k
        · exact absurd hdisc (not_lt.mpr (hpos x hxP ⟨i₀, hi₀⟩))
      · exact tangentQuadForm_eq_zero_of_pderiv_two_eq_zero_of_nonpos_disc
          hP hdeg hp2_ne hpos hxP hi₀ hℓ₁ hℓ₂ hne hx₁ hx₂ k
    · refine ⟨1, fun hu ↦ hP.not_isUnit (isUnit_of_dvd_one hu), by simp, ?_⟩
      intro x hxP ⟨i₀, hi₀⟩ ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, hx₁, hx₂⟩
      by_cases hp2_ne : pderiv 2 P = 0
      · exact False.elim (not_two_lines_mem_of_pderiv_two_eq_zero hP (by omega) hp2_ne hℓ₁ hℓ₂ hne
          hx₁ hx₂)
      · exact False.elim (hcond ⟨⟨x, hxP, ⟨i₀, hi₀⟩⟩, hp2_ne⟩)

private lemma ncard_linesInZeroLocus_le_of_not_irreducible_complex {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree) (hnot : ¬ Irreducible (P.map toℂ)) :
    (linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ P.totalDegree ^ 2 := by
  obtain ⟨H, _, hH_irr, hH_not_dvd, hHP, hU_unit, hP_fact⟩ :=
    exists_conj_factorization_of_not_irreducible_complex hP hdeg hnot
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_lines_subset_le hH_irr hH_not_dvd
  have hsub : linesInZeroLocus P ⊆ commonLines H (conjPoly H) := fun ℓ hℓ ↦ by
    have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
    refine ⟨hℓm.1, fun y hy ↦ ?_⟩
    have hP0 := congrArg (eval (realEmbed y)) hP_fact
    rw [eval_realEmbed_map_ofReal, hℓm.2 hy, Complex.ofReal_zero, map_mul, map_mul] at hP0
    have hz := (mul_eq_zero.mp hP0.symm).resolve_right
      ((hU_unit.map (MvPolynomial.map toℂ)).map (eval (realEmbed y))).ne_zero
    have hev_c : eval (realEmbed y) (conjPoly H) = star (eval (realEmbed y) H) := by
      rw [conjPoly, eval_map]
      exact ((hom_eval₂ H (RingHom.id ℂ) (starRingEnd ℂ) (realEmbed y)).trans
        (congrArg (fun g ↦ eval₂ (starRingEnd ℂ) g H)
          (funext fun _ ↦ by simp [realEmbed]))).symm
    rw [hev_c] at hz
    have h0 : eval (realEmbed y) H = 0 := by simpa using hz
    exact ⟨h0, by rw [hev_c, h0, star_zero]⟩
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans ?_)⟩
  have hdeg_conj : (conjPoly H).totalDegree = H.totalDegree :=
    sup_congr (support_map_of_injective H (starRingEnd ℂ).injective) fun _ _ ↦ rfl
  have hH_deg : H.totalDegree ≤ P.totalDegree := by
    obtain ⟨W, hW⟩ := hHP
    have hPℂ_ne : P.map toℂ ≠ 0 :=
      fun h0 ↦ hP.ne_zero (MvPolynomial.map_injective _ toℂ.injective (by simpa using h0))
    have ht := totalDegree_mul_of_isDomain hH_irr.ne_zero (right_ne_zero_of_mul (hW ▸ hPℂ_ne))
    rw [← hW, totalDegree_map_ofReal] at ht; omega
  rw [hdeg_conj]; nlinarith

/-- **Line-incidence bound for the two-line locus dichotomy (`3 ≤ deg P`)**: for irreducible
`P : MvPolynomial (Fin 3) ℝ` with `3 ≤ P.totalDegree`, there exists `R` not divisible by `P` with
`R.totalDegree ≤ 10 * P.totalDegree` vanishing on all smooth points lying on `≥ 2` lines of
`linesInZeroLocus P`, such that at most `10 * P.totalDegree ^ 2` lines lie inside
`{y | eval y R = 0}`, and every line of `linesInZeroLocus P` outside `{y | eval y R = 0}` meets it
in at most `10 * P.totalDegree` points. -/
theorem ncard_linesInZeroLocus_twoLines_locus_le {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree) :
    ∃ R : MvPolynomial (Fin 3) ℝ, ¬ (P ∣ R) ∧ R.totalDegree ≤ 10 * P.totalDegree ∧
      (∀ x : Fin 3 → ℝ, MvPolynomial.eval x P = 0 →
        (∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0) →
        (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
          ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
        MvPolynomial.eval x R = 0) ∧
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}}.Finite ∧
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}}.ncard ≤
        10 * P.totalDegree ^ 2 ∧
      ∀ ℓ ∈ linesInZeroLocus P, ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}) →
        ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | MvPolynomial.eval y R = 0}).Finite ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | MvPolynomial.eval y R = 0}).ncard ≤ 10 * P.totalDegree := by
  obtain ⟨R, hndvd, hRdeg, hR_two⟩ := twoLines_locus_dichotomy_of_three_le_deg hP hdeg
  have hsub_bound :
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}}.Finite ∧
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}}.ncard ≤
        10 * P.totalDegree ^ 2 := by
    by_cases hPc : Irreducible (P.map toℂ)
    · have hndvd_c : ¬ (P.map toℂ ∣ R.map toℂ) := fun h ↦ hndvd (dvd_of_map_ofReal_dvd h)
      obtain ⟨hfin, hcard⟩ := ncard_linesInZeroLocus_inter_le hPc hndvd_c
      exact ⟨hfin, hcard.trans (by
        calc P.totalDegree * R.totalDegree ≤ P.totalDegree * (10 * P.totalDegree) :=
              Nat.mul_le_mul_left _ hRdeg
          _ = 10 * P.totalDegree ^ 2 := by ring)⟩
    · obtain ⟨hfin, hcard⟩ := ncard_linesInZeroLocus_le_of_not_irreducible_complex hP (by omega) hPc
      let T := {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y R = 0}}
      have hTsub : T ⊆ linesInZeroLocus P := fun _ h ↦ h.1
      exact ⟨hfin.subset hTsub, (Set.ncard_le_ncard hTsub hfin).trans (hcard.trans (by nlinarith))⟩
  refine ⟨R, hndvd, hRdeg, hR_two, hsub_bound.1, hsub_bound.2, fun ℓ hℓ hnot_sub ↦ ?_⟩
  have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
  obtain ⟨x, v, _, _, _, hline⟩ := exists_point_dir_of_finrank_one hℓm.1
  let p := lineEvalPoly x v R
  have hp_ne : p ≠ 0 := fun hp0 ↦ hnot_sub fun y hy ↦ by
    obtain ⟨t, rfl⟩ := (hline y).mp hy
    change eval (fun i ↦ x i + t * v i) R = 0
    rw [← eval_lineEvalPoly, show lineEvalPoly x v R = 0 from hp0, Polynomial.eval_zero]
  have hp_deg : p.natDegree ≤ R.totalDegree := by
    classical
    let f : Fin 3 → Polynomial ℝ := fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
    have hp_eq : p = MvPolynomial.eval₂Hom Polynomial.C f R := by dsimp [p]; rw [lineEvalPoly_def]
    have hsum : p = ∑ s ∈ R.support, Polynomial.C (R.coeff s) * s.prod fun i k ↦ f i ^ k := by
      rw [hp_eq]; conv_lhs => rw [R.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦
        MvPolynomial.eval₂Hom_monomial Polynomial.C f s (R.coeff s)
    rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ?_
    change (∏ i ∈ s.support, f i ^ s i).natDegree ≤ R.totalDegree
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm (i : Fin 3) : (f i ^ s i).natDegree ≤ s i :=
      (Polynomial.natDegree_pow_le).trans <| by
      have hd1 : (f i).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      nlinarith
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (le_totalDegree hs)
  let param : ℝ → Fin 3 → ℝ := fun t i ↦ x i + t * v i
  have hsub_img : ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | eval y R = 0}) ⊆
      param '' (p.roots.toFinset : Set ℝ) := by
    intro y ⟨hyℓ, hyR⟩; obtain ⟨t, rfl⟩ := (hline y).mp hyℓ; refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      eval_lineEvalPoly]
    exact hyR
  have himg_fin : (param '' (p.roots.toFinset : Set ℝ)).Finite :=
    (p.roots.toFinset.finite_toSet).image param
  exact ⟨himg_fin.subset hsub_img, (Set.ncard_le_ncard hsub_img himg_fin).trans
    ((Set.ncard_image_le (p.roots.toFinset.finite_toSet)).trans <| by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans (hp_deg.trans
        hRdeg)))⟩

/-! ### 4. Singly-Ruled Cubic Surface Witness -/

example :
    ∃ P : MvPolynomial (Fin 3) ℝ, Irreducible P ∧ P.totalDegree = 3 ∧
      (linesInZeroLocus P).Infinite ∧
      ∃ R : MvPolynomial (Fin 3) ℝ, ¬ (P ∣ R) ∧ R.totalDegree ≤ 10 * P.totalDegree ∧
        ∀ x : Fin 3 → ℝ, MvPolynomial.eval x P = 0 →
          (∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0) →
          (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
            ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
          MvPolynomial.eval x R = 0 := by
  classical
  let P : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 * X 2 - X 1 ^ 2
  have hP_irr : Irreducible P := by
    let e : MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
      (MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)).trans (finSuccEquiv ℝ 2)
    have he0 : e (X 0) = Polynomial.C (X 1) := by
      change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 0)) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show Equiv.swap (0 : Fin 3) 2 0 = Fin.succ 1 by decide, finSuccEquiv_X_succ]
    have he1 : e (X 1) = Polynomial.C (X 0) := by
      change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 1)) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show Equiv.swap (0 : Fin 3) 2 1 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
    have he2 : e (X 2) = Polynomial.X := by
      change (finSuccEquiv ℝ 2) ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)) (X 2)) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide, finSuccEquiv_X_zero]
    have heP : e P = Polynomial.C (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) * Polynomial.X -
        Polynomial.C (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
      simp only [P, map_sub, map_mul, map_pow, he0, he1, he2]
    have hrel01 : _root_.IsRelPrime (X 1 : MvPolynomial (Fin 2) ℝ) (X 0) :=
      (MvPolynomial.prime_X (σ := Fin 2) (R := ℝ) (i :=
        1)).irreducible.dvd_or_isRelPrime.resolve_left
        fun ⟨r, hr⟩ ↦ by simpa using congrArg (MvPolynomial.eval ![1, 0]) hr
    have hprim : (e P).IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro d hd
      rw [Polynomial.C_dvd_iff_dvd_coeff] at hd
      have hd1 : d ∣ (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
        have h1 := hd 1
        rw [heP, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C] at h1
        simpa using h1
      have hd0 : d ∣ (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
        have h0 := hd 0
        rw [heP, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, Polynomial.coeff_C] at h0
        exact dvd_neg.mp (by simpa using h0)
      exact (hrel01.pow_left).pow_right hd1 hd0
    let A := MvPolynomial (Fin 2) ℝ; let K := FractionRing A
    let QK := (e P).map (algebraMap A K)
    have hQK_eq : QK = Polynomial.C (algebraMap A K (X 1 ^ 2)) * Polynomial.X -
        Polynomial.C (algebraMap A K (X 0 ^ 2)) := by
      dsimp [QK]; rw [heP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_C]
    have hcoeff1 : QK.coeff 1 = algebraMap A K (X 1 ^ 2) := by
      rw [hQK_eq, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; simp
    have hcoeff1_ne : QK.coeff 1 ≠ 0 := by
      rw [hcoeff1]
      have hne_K := (IsFractionRing.injective A K).ne (pow_ne_zero 2 (MvPolynomial.X_ne_zero 1))
      rwa [map_zero] at hne_K
    have hQK_ne : QK ≠ 0 := fun h0 ↦ hcoeff1_ne (by rw [h0, Polynomial.coeff_zero])
    have hnat1 : QK.natDegree = 1 := le_antisymm (by
      rw [hQK_eq]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
      (Polynomial.le_natDegree_of_ne_zero hcoeff1_ne)
    have hirr_K : Irreducible QK :=
      Polynomial.irreducible_of_degree_eq_one (by simp [Polynomial.degree_eq_natDegree hQK_ne,
        hnat1])
    exact (MulEquiv.irreducible_iff e).mp
      ((hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mpr hirr_K)
  have hP_deg : P.totalDegree = 3 := by
    have hle : P.totalDegree ≤ 3 := (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by
        have h0 : (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
          (totalDegree_pow _ _).trans (by simp)
        have h2 : (X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp
        omega))
      ((totalDegree_pow _ _).trans (by simp)))
    have hge : 3 ≤ P.totalDegree := by
      let s : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
      have hcs : P.coeff s = 1 := by
        have hs_eq : (X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial s 1 := by
          conv_lhs => rw [← pow_one (X 2 : MvPolynomial (Fin 3) ℝ)]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
        have h1 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) =
            MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
        have hne : Finsupp.single (1 : Fin 3) 2 ≠ s := fun h ↦ by
          simpa [s] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        simp [P, hs_eq, h1, MvPolynomial.coeff_monomial, hne]
      have hle_s := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcs]; norm_num))
      have hsum_s : s.sum (fun _ n ↦ n) = 3 := by
        simp [s, Finsupp.sum_add_index', Finsupp.sum_single_index]
      omega
    omega
  have hinf : (linesInZeroLocus P).Infinite := by
    let L (a : ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
      AffineSubspace.mk' ![0, 0, a ^ 2] (ℝ ∙ ![1, a, 0])
    have hL_mem (a : ℝ) : L a ∈ linesInZeroLocus P := by
      rw [mem_linesInZeroLocus_iff]
      refine ⟨(by rw [AffineSubspace.direction_mk']
                  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0), fun y hy ↦ ?_⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hy
      obtain ⟨t, ht⟩ := hy
      have hy0 : y 0 = t := by simpa [vsub_eq_sub] using (congrFun ht 0).symm
      have hy1 : y 1 = t * a := by simpa [vsub_eq_sub] using (congrFun ht 1).symm
      have hy2 : y 2 = a ^ 2 := by
        have := (congrFun ht 2).symm
        simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val, mul_zero] at this; linarith
      change eval y P = 0
      simp only [P, map_sub, map_mul, map_pow, MvPolynomial.eval_X, hy0, hy1, hy2]; ring
    have hL_inj : Function.Injective L := fun a b hab ↦ by
      have ha_in : ![1, a, a ^ 2] ∈ L a := by
        rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
        exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [vsub_eq_sub]⟩
      rw [hab] at ha_in; dsimp [L] at ha_in
      rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at ha_in
      obtain ⟨t, ht⟩ := ha_in
      have ht0 : t = 1 := by simpa [vsub_eq_sub] using congrFun ht 0
      have ht1 := congrFun ht 1
      simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero, ht0, one_mul] at ht1
      exact ht1.symm
    exact (Set.infinite_range_of_injective hL_inj).mono (Set.range_subset_iff.mpr hL_mem)
  obtain ⟨R, hndvd, hRdeg, hR_two⟩ := twoLines_locus_dichotomy_of_three_le_deg hP_irr (by omega)
  exact ⟨P, hP_irr, hP_deg, hinf, R, hndvd, hRdeg, hR_two⟩

end PaperLib.PlanarIncidence.PolynomialPartitionCore

