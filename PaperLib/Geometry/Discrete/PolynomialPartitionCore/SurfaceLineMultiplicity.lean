module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.FlecnodePolynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
# Surface Line Multiplicity, Non-Ruled Bézout Bounds, and Cone Dichotomy

Affine-line zero-locus bounds and cone-vertex dichotomies for irreducible real algebraic surfaces
in `ℝ³` over `FlecnodePolynomial` and plane Bézout intersection bounds.
-/

public section
namespace PaperLib.PlanarIncidence.PolynomialPartitionCore
open Finset
open MvPolynomial (C X eval eval₂ aeval totalDegree homogeneousComponent algHom_ext eval_map
  coeff_map sum_homogeneousComponent aeval_eq_eval pderiv totalDegree_mul_of_isDomain
  isUnit_iff_totalDegree_eq_zero totalDegree_eq_zero_iff_eq_C homogeneousComponent_isHomogeneous
  isHomogeneous_C linearSubst eval_linearSubst linearSubst_X linearSubst_mul_apply finSuccEquiv
  totalDegree_finsetSum totalDegree_mul totalDegree_C totalDegree_finsetProd totalDegree_pow
  le_totalDegree aeval_monomial isHomogeneous_C_mul_X linearSubst_eq_aeval linearSubst_one
  funext_set finSuccEquiv_X_zero finSuccEquiv_X_succ shearToPolynomial shearToPolynomial_X
  coeff_shearToPolynomial_totalDegree shearToPolynomial_X_succAbove coeff_aeval_C_mul_X
  homogeneousComponent_totalDegree_ne_zero support_map_of_injective notMem_support_iff hom_eval₂
  pderiv_C totalDegree_pderiv_le totalDegree_X diagonalForm isAbsolutelyIrreducible_diagonalForm
  isHomogeneous_diagonalForm eval_diagonalForm totalDegree_diagonalForm)
open Polynomial.Bivariate (equivMvPolynomial equivMvPolynomial_symm_C
  equivMvPolynomial_symm_X_0 equivMvPolynomial_symm_X_1)
open UniqueFactorizationMonoid (factors factors_prod irreducible_of_factor)
open AffineSubspace (vsub_left_mem_direction_iff_mem vadd_mem_of_mem_direction vsub_mem_direction)

/-! ### 1. Lines in Zero Locus and Affine Line Helpers -/

/-- The set of affine lines in `Fin 3 → ℝ` contained in the real zero locus of `P`. -/
def linesInZeroLocus (P : MvPolynomial (Fin 3) ℝ) : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
  {ℓ | Module.finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}}

/-- Definitional expansion of `linesInZeroLocus`. -/
theorem linesInZeroLocus_def (P : MvPolynomial (Fin 3) ℝ) : linesInZeroLocus P =
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ ℓ.direction = 1 ∧
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}} := by unfold linesInZeroLocus; rfl

/-- Membership characterization for `linesInZeroLocus`. -/
@[simp, grind =]
theorem mem_linesInZeroLocus_iff (P : MvPolynomial (Fin 3) ℝ) (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
    ℓ ∈ linesInZeroLocus P ↔ Module.finrank ℝ ℓ.direction = 1 ∧
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} := by unfold linesInZeroLocus; exact Iff.rfl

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

/-! ### 2. Bézout Line Bound for Coprime Polynomials in `ℂ[X₀, X₁, X₂]` -/

private noncomputable abbrev toℂ : ℝ →+* ℂ := algebraMap ℝ ℂ

private noncomputable def realEmbed (y : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (y i : ℂ)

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

private def cross3 (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

private lemma cross3_ne_zero_of_not_smul {u w : Fin 3 → ℝ} (hu : u ≠ 0)
    (h : ∀ c : ℝ, w ≠ c • u) : cross3 w u ≠ 0 := fun h0 ↦ by
  obtain ⟨k, huk⟩ := Function.ne_iff.mp hu; apply h (w k / u k); ext j
  have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; have hc2 := congrFun h0 2
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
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
    linForm_ne_zero (cross3_ne_zero_of_not_smul (w := b₀) (hdir_ne ℓ) fun c hc ↦
      hb₀.2 ℓ (mem_univ _) (hc ▸ (hnL ℓ).2 c))); simp only [map_prod, prod_ne_zero_iff] at hb₁
  have hdet_ne (ℓ : S) : (Matrix.of fun i j ↦ ![b₀, b₁, dir ℓ] j i).det ≠ 0 := fun h0 ↦ by
    apply hb₁ ℓ (mem_univ _); rw [hev, Complex.ofReal_eq_zero, Matrix.det_fin_three] at *
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cross3] at h0 ⊢; linarith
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

/-! ### 3. Conjugation Factorization and Surface Line Bounds -/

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

private lemma eval_realEmbed_map_ofReal (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval (realEmbed y) (P.map toℂ) = (eval y P : ℂ) :=
  (eval_map _ _ _).trans (hom_eval₂ P (RingHom.id ℝ) _ y).symm

private lemma totalDegree_map_ofReal (P : MvPolynomial (Fin 3) ℝ) :
    (P.map toℂ).totalDegree = P.totalDegree :=
  sup_congr (support_map_of_injective P toℂ.injective) fun _ _ ↦ rfl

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

private lemma ncard_linesInZeroLocus_le_of_not_irreducible_complex
    {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree)
    (hnot : ¬ Irreducible (P.map toℂ)) :
    (linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ P.totalDegree ^ 2 := by
  let P_ℂ := P.map toℂ; have hPℂ_ne : P_ℂ ≠ 0 :=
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
  have hP_fact : P.map toℂ = H * conjPoly H * U.map toℂ := by rw [hU, map_mul, hQ₀_map]
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_lines_subset_le hH_irr hH_not_dvd
  have hsub : linesInZeroLocus P ⊆ commonLines H (conjPoly H) := fun ℓ hℓ ↦ ⟨hℓ.1, fun y hy ↦ by
    have hP0 := congrArg (eval (realEmbed y)) hP_fact
    rw [eval_realEmbed_map_ofReal, hℓ.2 hy, Complex.ofReal_zero, map_mul, map_mul] at hP0
    have hz := (mul_eq_zero.mp hP0.symm).resolve_right
      ((hU_unit.map (MvPolynomial.map toℂ)).map (eval (realEmbed y))).ne_zero
    have hev_c : eval (realEmbed y) (conjPoly H) = star (eval (realEmbed y) H) := by
      rw [conjPoly, eval_map]; exact ((hom_eval₂ H (RingHom.id ℂ) (starRingEnd ℂ)
        (realEmbed y)).trans (congrArg (fun g ↦ eval₂ (starRingEnd ℂ) g H)
          (funext fun _ ↦ by simp [realEmbed]))).symm
    rw [hev_c] at hz; have h0 : eval (realEmbed y) H = 0 := by simpa using hz
    exact ⟨h0, by rw [hev_c, h0, star_zero]⟩⟩
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <| hcard.trans ?_⟩
  rw [show (conjPoly H).totalDegree = H.totalDegree from
    sup_congr (support_map_of_injective H (starRingEnd ℂ).injective) fun _ _ ↦ rfl, ← sq]
  obtain ⟨R, hR⟩ := hHP
  have ht := totalDegree_mul_of_isDomain hH_irr.ne_zero (right_ne_zero_of_mul (hR ▸ hPℂ_ne))
  rw [← hR, totalDegree_map_ofReal] at ht; exact Nat.pow_le_pow_left (by omega) 2

private lemma ncard_linesInZeroLocus_inter_le {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible (P.map toℂ)) (hndvd : ¬ (P.map toℂ ∣ Q.map toℂ)) :
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}}.Finite ∧
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}}.ncard ≤
      P.totalDegree * Q.totalDegree := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_lines_subset_le hP hndvd
  have hsub : {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q = 0}} ⊆
      commonLines (P.map toℂ) (Q.map toℂ) := fun ℓ ⟨hℓ, hℓQ⟩ ↦ ⟨hℓ.1, fun y hy ↦
    ⟨by rw [eval_realEmbed_map_ofReal, show eval y P = 0 from hℓ.2 hy, Complex.ofReal_zero],
     by rw [eval_realEmbed_map_ofReal, show eval y Q = 0 from hℓQ hy, Complex.ofReal_zero]⟩⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <| by
    simpa only [totalDegree_map_ofReal] using hcard⟩

/-- **Non-ruled algebraic surface line bound**: if `P : MvPolynomial (Fin 3) ℝ` is irreducible
with `1 ≤ P.totalDegree` and `P.map (algebraMap ℝ ℂ)` does not divide
`(flecnodePoly P).map (algebraMap ℝ ℂ)`, then `linesInZeroLocus P` is finite of cardinality at
most `17 * P.totalDegree ^ 2`. -/
theorem ncard_linesInZeroLocus_le_of_not_dvd {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hdeg : 1 ≤ P.totalDegree)
    (hdvd : ¬ ((P.map (algebraMap ℝ ℂ)) ∣ (flecnodePoly P).map (algebraMap ℝ ℂ))) :
    (linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ 17 * P.totalDegree ^ 2 := by
  by_cases hPc : Irreducible (P.map toℂ)
  · obtain ⟨hfin, hcard⟩ := ncard_linesInZeroLocus_inter_le hPc hdvd
    have heq : {ℓ ∈ linesInZeroLocus P |
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (flecnodePoly P) = 0}} = linesInZeroLocus P :=
      Set.Subset.antisymm (fun _ h ↦ h.1) fun ℓ hℓ ↦ ⟨hℓ, fun y hy ↦ by
        obtain ⟨_, v, _, hv_mem, hv_ne, _⟩ := exists_point_dir_of_finrank_one hℓ.1
        refine eval_flecnodePoly_eq_zero_of_line_subset hv_ne fun t ↦ hℓ.2 ?_
        rw [show (fun i ↦ y i + t * v i) = t • v +ᵥ y from funext fun _ ↦ add_comm _ _]
        exact vadd_mem_of_mem_direction (ℓ.direction.smul_mem t hv_mem) hy⟩
    exact ⟨heq ▸ hfin, (heq ▸ hcard).trans <|
      (Nat.mul_le_mul_left _ (totalDegree_flecnodePoly_le P)).trans (by ring_nf; rfl)⟩
  · exact (ncard_linesInZeroLocus_le_of_not_irreducible_complex hP hdeg hPc).imp_right
      (·.trans (by nlinarith))

private lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin 3) ℝ} {i : Fin 3}
    (hi : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree :=
  lt_of_le_of_lt (totalDegree_pderiv_le i P) <| Nat.sub_lt (by_contra fun h0 ↦ hi (by
    rw [totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree = 0), pderiv_C])) zero_lt_one

/-- **Singular-locus line bound**: for irreducible `P : MvPolynomial (Fin 3) ℝ` with
`1 ≤ P.totalDegree` and `pderiv i P ≠ 0`, at most `P.totalDegree ^ 2` lines in
`linesInZeroLocus P` lie inside `{y | eval y (pderiv i P) = 0}`. -/
theorem ncard_linesInZeroLocus_singular_le {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hdeg : 1 ≤ P.totalDegree) {i : Fin 3} (hi : pderiv i P ≠ 0) :
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (pderiv i P) = 0}}.Finite ∧
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (pderiv i P) = 0}}.ncard ≤
      P.totalDegree ^ 2 := by
  by_cases hPc : Irreducible (P.map toℂ)
  · have hndvd : ¬ (P.map toℂ ∣ (pderiv i P).map toℂ) := fun hd ↦ by
      obtain ⟨R, hR⟩ := dvd_of_map_ofReal_dvd hd
      have := hR.symm ▸ totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul (hR ▸ hi))
      have := totalDegree_pderiv_lt hi; omega
    exact (ncard_linesInZeroLocus_inter_le hPc hndvd).imp_right fun h ↦ h.trans <|
      (Nat.mul_le_mul_left _ (totalDegree_pderiv_lt hi).le).trans (sq P.totalDegree).symm.le
  · obtain ⟨hfin, hcard⟩ := ncard_linesInZeroLocus_le_of_not_irreducible_complex hP hdeg hPc
    exact ⟨hfin.subset (Set.sep_subset _ _),
      (Set.ncard_le_ncard (Set.sep_subset _ _) hfin).trans hcard⟩

/-- **Flat-point locus line bound**: if `P.map (algebraMap ℝ ℂ)` is irreducible and does not
divide `(tangentQuadForm P k).map (algebraMap ℝ ℂ)` for some `k : Fin 3`, then at most
`3 * P.totalDegree ^ 2` lines in `linesInZeroLocus P` lie inside `{y | IsFlatPoint P y}`. -/
theorem ncard_linesInZeroLocus_flat_le {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible (P.map (algebraMap ℝ ℂ))) {k : Fin 3}
    (hk : ¬ ((P.map (algebraMap ℝ ℂ)) ∣ (tangentQuadForm P k).map (algebraMap ℝ ℂ))) :
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | IsFlatPoint P y}}.Finite ∧
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | IsFlatPoint P y}}.ncard ≤
      3 * P.totalDegree ^ 2 := by
  have hev_flat (x : Fin 3 → ℝ) (hx : IsFlatPoint P x) : eval x (tangentQuadForm P k) = 0 := by
    have hform (w₁ w₂ : ℝ) : eval x (tangentQuadForm P 0) * w₁ ^ 2 +
        eval x (tangentQuadForm P 1) * w₁ * w₂ + eval x (tangentQuadForm P 2) * w₂ ^ 2 = 0 := by
      rw [eval_tangentQuadForm]; refine (isFlatPoint_iff P x).mp hx _ ?_; rw [Fin.sum_univ_three]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tanVecOne_def, tanVecTwo_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_zero]; ring
    have h0 : eval x (tangentQuadForm P 0) = 0 := by simpa using hform 1 0
    have h2 : eval x (tangentQuadForm P 2) = 0 := by simpa using hform 0 1
    fin_cases k <;>
      [exact h0; (have hz := hform 1 1; rw [h0, h2] at hz; simpa using hz); exact h2]
  obtain ⟨hfin, hcard⟩ := ncard_linesInZeroLocus_inter_le hP hk
  have hsub : {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | IsFlatPoint P y}} ⊆
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (tangentQuadForm P k) = 0}} :=
    fun _ ⟨hℓ, hℓf⟩ ↦ ⟨hℓ, fun _ hy ↦ hev_flat _ (hℓf hy)⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <| hcard.trans <|
    (Nat.mul_le_mul_left _ (totalDegree_tangentQuadForm_le P k)).trans (by ring_nf; rfl)⟩

/-! ### 4. Cone Vertex Dichotomy and Uniqueness -/

/-- A point `p : Fin 3 → ℝ` is a cone vertex for `P` if for every root `q` of `P`, the entire
affine line through `p` and `q` is contained in the zero locus of `P`. -/
def IsConeWithVertex (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∀ q : Fin 3 → ℝ, eval q P = 0 → ∀ t : ℝ, eval (fun i ↦ p i + t * (q i - p i)) P = 0

/-- Definitional expansion of `IsConeWithVertex`. -/
theorem isConeWithVertex_def (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) : IsConeWithVertex P p =
    (∀ q : Fin 3 → ℝ, eval q P = 0 → ∀ t : ℝ, eval (fun i ↦ p i + t * (q i - p i)) P = 0) := by
  unfold IsConeWithVertex; rfl

/-- Characterization of `IsConeWithVertex`. -/
theorem isConeWithVertex_iff (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) : IsConeWithVertex P p ↔
    ∀ q : Fin 3 → ℝ, eval q P = 0 → ∀ t : ℝ, eval (fun i ↦ p i + t * (q i - p i)) P = 0 := by
  unfold IsConeWithVertex; exact Iff.rfl

/-- The set of affine lines in `linesInZeroLocus P` passing through `p : Fin 3 → ℝ`. -/
def linesInZeroLocusThrough (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    Set (AffineSubspace ℝ (Fin 3 → ℝ)) := {ℓ ∈ linesInZeroLocus P | p ∈ ℓ}

/-- Definitional expansion of `linesInZeroLocusThrough`. -/
theorem linesInZeroLocusThrough_def (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    linesInZeroLocusThrough P p = {ℓ ∈ linesInZeroLocus P | p ∈ ℓ} := by
  unfold linesInZeroLocusThrough; rfl

/-- Membership characterization for `linesInZeroLocusThrough`. -/
@[simp, grind =]
theorem mem_linesInZeroLocusThrough_iff (P : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
    ℓ ∈ linesInZeroLocusThrough P p ↔ ℓ ∈ linesInZeroLocus P ∧ p ∈ ℓ := by
  unfold linesInZeroLocusThrough; exact Iff.rfl

private noncomputable def shiftAlgEquiv (p : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ C (p i) + X i) (aeval fun i ↦ X i - C (p i))
    (algHom_ext fun _ ↦ by simp) (algHom_ext fun _ ↦ by simp)

private lemma eval_shiftAlgEquiv (p x : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    eval x (shiftAlgEquiv p P) = eval (fun i ↦ p i + x i) P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [shiftAlgEquiv] | add _ _ ha hb => simp [ha, hb]
  | mul_X _ _ ha => rw [map_mul, map_mul, ha]; simp [shiftAlgEquiv]

private lemma totalDegree_shiftAlgEquiv (p : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (shiftAlgEquiv p P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_aeval_le_of_deg_le_one _ (fun _ ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))) P) ?_
  conv_lhs => rw [← (shiftAlgEquiv p).symm_apply_apply P]
  exact totalDegree_aeval_le_of_deg_le_one _ (fun _ ↦
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (shiftAlgEquiv p P)

private lemma sum_totalDegree_factors_le {P_m : MvPolynomial (Fin 3) ℝ} (hPm : P_m ≠ 0) :
    ∑ H ∈ (factors P_m).toFinset, H.totalDegree ≤ P_m.totalDegree := by
  classical
  have hprod_deg : ∀ l : Multiset (MvPolynomial (Fin 3) ℝ), (∀ H ∈ l, H ≠ 0) →
      l.prod ≠ 0 ∧ l.prod.totalDegree = (l.map totalDegree).sum := fun l ↦
    Multiset.induction_on l (fun _ ↦ by simp) fun a s ih hl ↦
      have ha := hl a (Multiset.mem_cons_self a s)
      let ⟨h1, h2⟩ := ih fun H hH ↦ hl H (Multiset.mem_cons_of_mem hH)
      ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero ha h1, by rw [Multiset.prod_cons,
        Multiset.map_cons, Multiset.sum_cons, totalDegree_mul_of_isDomain ha h1, h2]⟩
  set fs := factors P_m; obtain ⟨u, hu⟩ := factors_prod hPm
  obtain ⟨hpn, hpe⟩ := hprod_deg fs fun H hH ↦ (irreducible_of_factor H hH).ne_zero
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le fs)
  change (fs.dedup.map totalDegree).sum ≤ P_m.totalDegree
  rw [← hu, totalDegree_mul_of_isDomain hpn u.ne_zero,
    (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit, add_zero, hpe]
  conv_rhs => rw [hr, Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- **Cone-vertex / line-multiplicity dichotomy**: for any irreducible `P : MvPolynomial (Fin 3) ℝ`
and any `p : Fin 3 → ℝ`, either `linesInZeroLocusThrough P p` is finite of cardinality at most
`3 * P.totalDegree ^ 2`, or `IsConeWithVertex P p`. -/
theorem card_linesInZeroLocusThrough_le_or_isConeWithVertex {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) {p : Fin 3 → ℝ} :
    ((linesInZeroLocusThrough P p).Finite ∧
      (linesInZeroLocusThrough P p).ncard ≤ 3 * P.totalDegree ^ 2) ∨ IsConeWithVertex P p := by
  classical
  let P_s := shiftAlgEquiv p P; set d := P.totalDegree
  have hPs_irr : Irreducible P_s := hP.map (shiftAlgEquiv p)
  have hPs_deg : P_s.totalDegree = d := totalDegree_shiftAlgEquiv p P
  let S_k := (range (d + 1)).filter fun k ↦ homogeneousComponent k P_s ≠ 0
  have hSk_ne : S_k.Nonempty := by_contra fun h ↦ hPs_irr.ne_zero <| by
    rw [← sum_homogeneousComponent P_s, hPs_deg]
    exact sum_eq_zero fun k hk ↦ by_contra fun hk0 ↦ h ⟨k, mem_filter.mpr ⟨hk, hk0⟩⟩
  set m := S_k.min' hSk_ne; have hm_mem := min'_mem S_k hSk_ne
  let fs := factors (homogeneousComponent m P_s)
  have hm_ne : homogeneousComponent m P_s ≠ 0 := (mem_filter.mp hm_mem).2
  have hH_hom (H : MvPolynomial (Fin 3) ℝ) (hH : H ∈ fs) : H.IsHomogeneous H.totalDegree :=
    have ⟨V, hV⟩ := factors_prod hm_ne
    have ⟨W, hW⟩ := dvd_trans (Multiset.dvd_prod hH) ⟨V, hV.symm⟩
    (hW ▸ homogeneousComponent_isHomogeneous m P_s).of_mul_left (right_ne_zero_of_mul (hW ▸ hm_ne))
  by_cases hcone : ∃ H ∈ fs, ∀ k ∈ range (d + 1), H ∣ homogeneousComponent k P_s
  · right; obtain ⟨H, hHm, hHd⟩ := hcone
    obtain ⟨U, hU⟩ : H ∣ P_s := by rw [← sum_homogeneousComponent P_s, hPs_deg]; exact dvd_sum hHd
    have hUu :=
      (hPs_irr.isUnit_or_isUnit hU).resolve_left (irreducible_of_factor H hHm).not_isUnit
    have hUh : U.IsHomogeneous 0 := totalDegree_eq_zero_iff_eq_C.mp
      ((isUnit_iff_totalDegree_eq_zero hUu.ne_zero).mp hUu) ▸ isHomogeneous_C _ _
    intro q hq t; have hsm := ((hH_hom H hHm).mul hUh).eval_smul t (fun j ↦ q j - p j)
    rw [← hU, eval_shiftAlgEquiv, eval_shiftAlgEquiv] at hsm; simpa [hq] using hsm
  · left; push Not at hcone
    let kOf (H) := if h : H ∈ fs then Classical.choose (hcone H h) else 0
    have hkOf (H) (hH : H ∈ fs) :
        kOf H ∈ range (d + 1) ∧ ¬ H ∣ homogeneousComponent (kOf H) P_s := by
      simpa only [kOf, hH, ↓reduceDIte] using Classical.choose_spec (hcone H hH)
    choose _ dir _ hdir_mem hdir_ne _ using fun ℓ : linesInZeroLocusThrough P p ↦
      exists_point_dir_of_finrank_one ℓ.2.1.1
    let dirOf (ℓ : linesInZeroLocusThrough P p) := Projectivization.mk ℝ (dir ℓ) (hdir_ne ℓ)
    have hdir_eval (ℓ : linesInZeroLocusThrough P p) (k : ℕ) :
        eval (dir ℓ) (homogeneousComponent k P_s) = 0 := by
      have hq : aeval (fun i ↦ Polynomial.C (dir ℓ i) * Polynomial.X) P_s = 0 := by
        simpa [lineEvalPoly_def, MvPolynomial.aeval_def, Polynomial.algebraMap_eq] using
          lineEvalPoly_eq_zero_of_line_subset (x := 0) (v := dir ℓ) (P := P_s) fun t ↦ by
            rw [eval_shiftAlgEquiv]; refine ℓ.2.1.2 ?_
            rw [show (fun i ↦ p i + ((0 : Fin 3 → ℝ) i + t * dir ℓ i)) = t • dir ℓ +ᵥ p from
              funext fun i ↦ by simp [vadd_eq_add, add_comm]]
            exact vadd_mem_of_mem_direction (ℓ.1.direction.smul_mem t (hdir_mem ℓ)) ℓ.2.2
      simpa [coeff_aeval_C_mul_X] using congrArg (fun q : Polynomial ℝ ↦ q.coeff k) hq
    have hdirOf_inj : Function.Injective dirOf := fun ℓ₁ ℓ₂ heq ↦ Subtype.ext <| by
      rw [Projectivization.mk_eq_mk_iff'] at heq; obtain ⟨c, hc⟩ := heq
      have hv : dir ℓ₂ ∈ ℓ₁.1.direction := (show dir ℓ₂ = c⁻¹ • dir ℓ₁ by
        rw [← hc, smul_smul, inv_mul_cancel₀ fun h0 ↦ hdir_ne ℓ₁ (by rw [← hc, h0, zero_smul]),
          one_smul]) ▸ ℓ₁.1.direction.smul_mem _ (hdir_mem ℓ₁)
      exact AffineSubspace.ext fun _ ↦ by
        rw [← vsub_left_mem_direction_iff_mem ℓ₁.2.2, ← vsub_left_mem_direction_iff_mem ℓ₂.2.2,
          ← direction_eq_span ℓ₁.2.1.1 (hdir_ne ℓ₂) hv,
          ← direction_eq_span ℓ₂.2.1.1 (hdir_ne ℓ₂) (hdir_mem ℓ₂)]
    let piece (H : MvPolynomial (Fin 3) ℝ) :=
      H.projectiveZeroSet ℝ ∩ (homogeneousComponent (kOf H) P_s).projectiveZeroSet ℝ
    let Z := ⋃ H ∈ fs.toFinset, piece H
    have hpiece (H : MvPolynomial (Fin 3) ℝ) (hH : H ∈ fs.toFinset) :
        (piece H).Finite ∧ (piece H).ncard ≤ H.totalDegree * d :=
      have hHm := Multiset.mem_toFinset.mp hH
      ⟨MvPolynomial.IsHomogeneous.finite_inter_projectiveZeroSet ℝ (hH_hom H hHm)
          (homogeneousComponent_isHomogeneous (kOf H) P_s)
          ((irreducible_of_factor H hHm).dvd_or_isRelPrime.resolve_left (hkOf H hHm).2),
        ((Nat.card_coe_set_eq (piece H)).symm.trans_le
          ((MvPolynomial.IsHomogeneous.dvd_or_natCard_inter_projectiveZeroSet_le ℝ
            (irreducible_of_factor H hHm) (hH_hom H hHm)
            (homogeneousComponent_isHomogeneous (kOf H) P_s)).resolve_left (hkOf H hHm).2)).trans
          (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp (hkOf H hHm).1)))⟩
    have hZ_card : Z.ncard ≤ d * d := (set_ncard_biUnion_le _ _).trans <|
      (sum_le_sum fun H hH ↦ (hpiece H hH).2).trans <| by
        rw [← sum_mul]; exact Nat.mul_le_mul_right _ <| (sum_totalDegree_factors_le hm_ne).trans
          ((homogeneousComponent_isHomogeneous m P_s).totalDegree_le.trans
            (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm_mem).1)))
    have hmem_Z (ℓ : linesInZeroLocusThrough P p) : dirOf ℓ ∈ Z := by
      obtain ⟨u, hu⟩ := factors_prod hm_ne
      obtain ⟨H, hHm, hHv⟩ := Multiset.mem_map.mp <| Multiset.prod_eq_zero_iff.mp <| by
        rw [← map_multiset_prod (eval (dir ℓ))]
        exact (mul_eq_zero.mp (by
          simpa [map_mul, hdir_eval ℓ m] using congrArg (eval (dir ℓ)) hu)).resolve_right
            (u.isUnit.map (eval (dir ℓ))).ne_zero
      exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hHm)
        ⟨(hH_hom H hHm).mem_projectiveZeroSet_mk_iff (hdir_ne ℓ) |>.mpr (by simpa using hHv),
         (homogeneousComponent_isHomogeneous (kOf H) P_s).mem_projectiveZeroSet_mk_iff
           (hdir_ne ℓ) |>.mpr (by simpa using hdir_eval ℓ (kOf H))⟩
    have hZfin : Z.Finite := fs.toFinset.finite_toSet.biUnion fun H hH ↦ (hpiece H hH).1
    have hinj : Function.Injective (fun ℓ : linesInZeroLocusThrough P p ↦
        (⟨dirOf ℓ, hmem_Z ℓ⟩ : Z)) := fun _ _ h ↦ hdirOf_inj (congrArg Subtype.val h)
    have _ := hZfin.to_subtype; have _ := Finite.of_injective _ hinj
    refine ⟨Set.toFinite _, (Nat.card_coe_set_eq _).symm ▸ (Nat.card_le_card_of_injective _
      hinj).trans ((Nat.card_coe_set_eq Z).symm ▸ hZ_card.trans (by nlinarith))⟩

/-- **Cone vertex uniqueness**: for any irreducible `P : MvPolynomial (Fin 3) ℝ` with
`2 ≤ P.totalDegree` whose real zero locus is not contained in a single affine line, `P` has at
most one cone vertex in its zero locus. -/
theorem subsingleton_coneVertices_of_two_le_deg {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hdeg : 2 ≤ P.totalDegree) (hnotline : ¬ ∃ ℓ : AffineSubspace ℝ (Fin 3 → ℝ),
      Module.finrank ℝ ℓ.direction = 1 ∧ {y | eval y P = 0} ⊆ (ℓ : Set (Fin 3 → ℝ))) :
    {p : Fin 3 → ℝ | eval p P = 0 ∧ IsConeWithVertex P p}.Subsingleton := by
  rintro p₁ ⟨_, hp₁_cone⟩ p₂ ⟨_, hp₂_cone⟩; by_contra hne
  let v := p₂ - p₁; have hv_ne : v ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
  obtain ⟨q, hq_zero, hq_nmem⟩ := Set.not_subset.mp fun hsub ↦ hnotline ⟨.mk' p₁ (ℝ ∙ v), by
    rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hv_ne, hsub⟩
  have hw_not_smul (c : ℝ) : q - p₁ ≠ c • v := fun hwc ↦ hq_nmem <| by
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    exact ⟨c, hwc.symm⟩
  have htrans (r : Fin 3 → ℝ) (hr : eval r P = 0) (a : ℝ) :
      eval (fun i ↦ r i + a * v i) P = 0 := by
    simpa [eval_lineEvalPoly] using congrArg (Polynomial.eval a) <|
      Polynomial.eq_zero_of_infinite_isRoot (lineEvalPoly r v P) <|
        (Set.infinite_univ.sdiff (Set.finite_singleton 1)).mono fun t ht ↦ by
          have hu : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2)
          have h2 := hp₂_cone _ (hp₁_cone r hr (1 - t)⁻¹) (1 - t)
          rw [show (fun i ↦ p₂ i + (1 - t) * (p₁ i + (1 - t)⁻¹ * (r i - p₁ i) - p₂ i)) =
            fun i ↦ r i + t * v i from funext fun i ↦ by simp [v]; field_simp [hu]; ring] at h2
          simpa [Polynomial.IsRoot.def, eval_lineEvalPoly] using h2
  let u := cross3 (q - p₁) v; have hu_ne : u ≠ 0 := cross3_ne_zero_of_not_smul hv_ne hw_not_smul
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![q - p₁, v, u] j i
  have hM_det : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h0 ↦ hu_ne <| funext fun i ↦ by
    rw [show M.det = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 by
      rw [Matrix.det_fin_three]; simp [M, u, cross3]; ring] at h0
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hMN := Matrix.mul_nonsing_inv M hM_det; let Φ := (shiftAlgEquiv p₁).trans
    (linearSubstAlgEquiv M M⁻¹ hMN (Matrix.nonsing_inv_mul M hM_det))
  have hres : TauCeti.restrictCoordZero 2 (Φ P) = 0 := MvPolynomial.funext fun y ↦ by
    rw [TauCeti.eval_restrictCoordZero]
    change eval (Fin.insertNth 2 0 y) (linearSubst M (shiftAlgEquiv p₁ P)) = 0
    rw [show Fin.insertNth (α := fun _ ↦ ℝ) 2 0 y = ![y 0, y 1, 0] by ext i; fin_cases i <;> rfl,
      eval_linearSubst, eval_shiftAlgEquiv, show (fun i ↦ p₁ i + M.mulVec ![y 0, y 1, 0] i) =
      fun i ↦ p₁ i + y 0 * (q i - p₁ i) + y 1 * v i from funext fun i ↦ by
        simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
    exact htrans _ (hp₁_cone q hq_zero (y 0)) (y 1)
  obtain ⟨U, hU⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 2 (Φ P)).mp hres
  have hUu := ((hP.map Φ).isUnit_or_isUnit hU).resolve_left fun hu ↦ by
    simpa using (isUnit_iff_totalDegree_eq_zero (MvPolynomial.X_ne_zero 2)).mp hu
  have h1 := congrArg totalDegree hU
  rw [totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 2) hUu.ne_zero,
    (isUnit_iff_totalDegree_eq_zero hUu.ne_zero).mp hUu, totalDegree_X, add_zero] at h1
  have h2 := (totalDegree_linearSubst_eq hMN (shiftAlgEquiv p₁ P)).trans
    (totalDegree_shiftAlgEquiv p₁ P); change (Φ P).totalDegree = P.totalDegree at h2; omega

example :
    ∃ P : MvPolynomial (Fin 3) ℝ, Irreducible P ∧ P.totalDegree = 2 ∧
      eval 0 P = 0 ∧ IsConeWithVertex P 0 ∧
      (¬ ∃ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 ∧
        {y | eval y P = 0} ⊆ (ℓ : Set (Fin 3 → ℝ))) ∧
      (∀ p : Fin 3 → ℝ, p ≠ 0 → eval p P = 0 → ¬ IsConeWithVertex P p) := by
  let P : MvPolynomial (Fin 3) ℝ := diagonalForm ![1, 1, (-1 : ℝ)] 2
  have hPi : Irreducible P := (isAbsolutelyIrreducible_diagonalForm (k := ℝ) (n := 2) (d := 2)
    (by omega) (by omega) (by norm_num) fun i ↦ by fin_cases i <;> norm_num).irreducible
  have hc0 : IsConeWithVertex P 0 := fun q hq t ↦ by
    rw [show (fun i : Fin 3 ↦ (0 : Fin 3 → ℝ) i + t * (q i - (0 : Fin 3 → ℝ) i)) = t • q from
      funext fun _ ↦ by simp, (isHomogeneous_diagonalForm _ 2).eval_smul, hq, mul_zero]
  have hPe (x : Fin 3 → ℝ) : eval x P = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
    rw [eval_diagonalForm, Fin.sum_univ_three]; norm_num; ring
  have hnl : ¬ ∃ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 ∧
      {y | eval y P = 0} ⊆ (ℓ : Set (Fin 3 → ℝ)) := fun ⟨ℓ, hℓd, hsub⟩ ↦ by
    have hz (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 = 0) : x ∈ ℓ :=
      hsub (by simp [hPe, hx])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <| by
      rw [direction_eq_span hℓd (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
        (vsub_mem_direction (hz ![-1, 0, 1] (by norm_num)) (hz ![1, 0, 1] (by norm_num)))]
      exact vsub_mem_direction (hz ![0, 1, 1] (by norm_num)) (hz ![1, 0, 1] (by norm_num))
    have hc1 := congrFun hc 1; norm_num at hc1
  exact ⟨P, hPi, totalDegree_diagonalForm ⟨0, one_ne_zero⟩ 2, by rw [hPe]; norm_num, hc0, hnl,
    fun p hpn hpz hpc ↦ hpn <| subsingleton_coneVertices_of_two_le_deg hPi
      (totalDegree_diagonalForm ⟨0, one_ne_zero⟩ 2).ge hnl ⟨hpz, hpc⟩
      ⟨by rw [hPe]; norm_num, hc0⟩⟩

end PaperLib.PlanarIncidence.PolynomialPartitionCore
