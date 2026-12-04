module

public import PaperLib.NumberTheory.DiophantineApproximation.HeightLogForm
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Analytic.Order
import PaperLib.Analysis.Calculus.IteratedDifferentiable
import PaperLib.NumberTheory.DiophantineApproximation.LaurentAnalyticBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.RingTheory.Polynomial.Resultant.Basic
/-!
# Laurent's Interpolation Determinant for Two Logarithms

Unconditional formalization of Laurent's interpolation determinant method for linear forms in two
logarithms over number fields under standard Lean axioms only.

## References

* M. Laurent, M. Mignotte, and Yu. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory **55** (1995), 285–321,
  doi:10.1006/jnth.1995.1141.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008), 325–348, doi:10.4064/aa133-4-3.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften **326**, Springer, 2000, doi:10.1007/978-3-662-11569-5.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975,
  doi:10.1017/cbo9780511565977.
-/
public section
namespace PaperLib.NumberField.BakerThueMahler
open scoped BigOperators Polynomial Matrix
section BezoutAndZeroEstimate
private abbrev eS {a b : ℕ} := (@finProdFinEquiv a b).symm
open Polynomial Polynomial.Bivariate Finset
private abbrev P2 (K : Type*) [CommRing K] := Polynomial K[X]
variable {K : Type*} [Field K]
private abbrev TwoLogCase (α₁ α₂ : K) : Prop :=
  (∀ m n : ℤ, α₁ ^ m * α₂ ^ n = 1 → m = 0 ∧ n = 0) ∨ ((∀ m : ℤ, m ≠ 0 → α₁ ^ m ≠ 1) ∧ α₂ ^ 2 = 1)
private lemma card_le_natDegree_of_eval_eq_zero {p : K[X]} {S : Finset K} (hp : p ≠ 0)
    (hS : ∀ x ∈ S, p.eval x = 0) : S.card ≤ p.natDegree :=
  (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr fun x hx ↦
    (mem_roots hp).mpr (hS x hx))).trans (card_roots' p)
private lemma pow_dvd_det_of_finrank_ker_map {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (y₀ : K) :
    (X - C y₀) ^ Module.finrank K (LinearMap.ker (M.map (evalRingHom y₀)).mulVecLin) ∣ M.det := by
  set Me := M.map (evalRingHom y₀); set W := LinearMap.ker Me.mulVecLin; set d := Module.finrank K W
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W; let bW := Module.finBasis K W
  let bP := (bW.prod (Module.finBasis K W')).map (Submodule.prodEquivOfIsCompl W W' hW')
  let e : Fin d ⊕ Fin (Module.finrank K W') ≃ Fin n := finSumFinEquiv.trans (finCongr (by
    simpa [d, Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hW'))
  let U : Matrix (Fin d ⊕ Fin (Module.finrank K W')) _ K := Matrix.of fun i j ↦ bP j (e i)
  have hU : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (bP.linearIndependent.map'
    (LinearEquiv.funCongrLeft K K e).toLinearMap (LinearEquiv.ker _)))).ne_zero
  let P := M.reindex e.symm e.symm * U.map C
  have hcol (j : Fin d) (i) : (X - C y₀) ∣ P i (Sum.inl j) := by
    rw [dvd_iff_isRoot, IsRoot]
    change (evalRingHom y₀) (∑ k, M (e i) (e k) * C (bP (Sum.inl j) (e k))) = 0
    rw [map_sum, show ∑ k, (evalRingHom y₀) (M (e i) (e k) * C (bP (Sum.inl j) (e k))) =
        Me.mulVec (bP (Sum.inl j)) (e i) by
      simp only [map_mul, coe_evalRingHom, eval_C, Me, Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Equiv.sum_comp e fun r ↦ (M (e i) r).eval y₀ * bP (Sum.inl j) r,
      show bP (Sum.inl j) = (bW j : Fin n → K) by
        simp only [bP, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl,
          Submodule.prodEquivOfIsCompl]; exact add_zero _]
    exact congrFun (bW j).2 (e i)
  obtain ⟨q, hq⟩ : (X - C y₀) ^ d ∣ M.det * C U.det := by
    rw [show M.det * C U.det = P.det by
      rw [Matrix.det_mul, Matrix.det_reindex_self]; congr 1; simpa using RingHom.map_det C U,
      Matrix.det_apply]
    refine dvd_sum fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul, Fintype.prod_sum_type]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by
      simpa using prod_dvd_prod_of_dvd (s := Finset.univ) _ _ fun j _ ↦ hcol j (σ (Sum.inl j))) _) _
  exact ⟨q * C U.det⁻¹, by rw [show M.det = (M.det * C U.det) * C U.det⁻¹ by
    rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hU, C_1, mul_one], hq]; ring⟩
private lemma isCoprime_map_ratFunc {A B : P2 K} (hA : A ≠ 0) (hAB : IsRelPrime A B) :
    IsCoprime (A.map (algebraMap K[X] (RatFunc K))) (B.map (algebraMap K[X] (RatFunc K))) := by
  classical
  set φ := algebraMap K[X] (RatFunc K); set Af := A.map φ; set Bf := B.map φ
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  set G := EuclideanDomain.gcd Af Bf; obtain ⟨u, hu⟩ : IsUnit G := by
    by_contra hnu; set nG := IsLocalization.integerNormalization (nonZeroDivisors K[X]) G
    obtain ⟨b, hbM, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) G
    have hb : φ b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hbM (hφ (by simpa using h0))
    have hdG : nG.primPart.map φ ∣ G := ⟨C ((φ b)⁻¹ * φ nG.content), by
      have h1 := congrArg (Polynomial.map φ) (eq_C_content_mul_primPart nG).symm
      rw [Polynomial.map_mul, map_C] at h1
      have hcg : C (φ nG.content) * nG.primPart.map φ = C (φ b) * G := by
        simpa [nG, φ, Algebra.smul_def, Polynomial.algebraMap_eq] using h1.trans hmap
      have hm := congrArg (C (φ b)⁻¹ * ·) hcg
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul] at hm; rw [← hm]; ring⟩
    exact hnu (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (fun h0 ↦
      (Polynomial.map_ne_zero_iff hφ).mpr hA (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left Af
      Bf))) (hAB ((isPrimitive_primPart nG).dvd_of_fraction_map_dvd_fraction_map (hdG.trans
      (EuclideanDomain.gcd_dvd_left Af Bf))) ((isPrimitive_primPart
      nG).dvd_of_fraction_map_dvd_fraction_map (hdG.trans (EuclideanDomain.gcd_dvd_right Af Bf)))))
  exact ⟨EuclideanDomain.gcdA Af Bf * ↑u⁻¹, EuclideanDomain.gcdB Af Bf * ↑u⁻¹, by
    rw [show EuclideanDomain.gcdA Af Bf * ↑u⁻¹ * Af + EuclideanDomain.gcdB Af Bf * ↑u⁻¹ * Bf =
      (Af * EuclideanDomain.gcdA Af Bf + Bf * EuclideanDomain.gcdB Af Bf) * ↑u⁻¹ by ring,
      ← hu.trans (EuclideanDomain.gcd_eq_gcd_ab Af Bf), Units.mul_inv]⟩
private lemma card_common_roots_le_finrank_ker_sylvester {f g : K[X]} {m n : ℕ} (hm : f.natDegree ≤
    m) (hn : g.natDegree ≤ n) (hfg : f ≠ 0 ∨ g ≠ 0) {S : Finset K} (hS : ∀ x ∈ S, f.eval x = 0 ∧
    g.eval x = 0) : S.card ≤ Module.finrank K (LinearMap.ker (sylvester f g m n).mulVecLin) := by
  let bDom := ((degreeLT.basis K m).prod (degreeLT.basis K n)).reindex finSumFinEquiv
  let bCod := degreeLT.basis K (m + n); set d := S.card; let h : K[X] := ∏ x ∈ S, (X - C x)
  have hh0 : h ≠ 0 := (monic_prod_of_monic S _ fun x _ ↦ monic_X_sub_C x).ne_zero
  have hhd : h.natDegree = d := by
    rw [natDegree_prod_of_monic S _ fun x _ ↦ monic_X_sub_C x]; simp [d]
  have hdiv {p : K[X]} (hSp : ∀ x ∈ S, p.eval x = 0) : h ∣ p := prod_dvd_of_coprime
    (fun _ _ _ _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy)
    fun x hx ↦ dvd_iff_isRoot.mpr (hSp x hx)
  obtain ⟨f₁, hf₁⟩ := hdiv fun x hx ↦ (hS x hx).1; obtain ⟨g₁, hg₁⟩ := hdiv fun x hx ↦ (hS x hx).2
  have hmlt (w : degreeLT K d) (p q : K[X]) (k : ℕ) (hpq : p = h * q) (hk : p.natDegree ≤ k) :
      w.1 * q ∈ degreeLT K k := by
    rw [mem_degreeLT]; by_cases h0 : w.1 = 0 ∨ q = 0
    · rcases h0 with h | h <;> simp [h]
    · push Not at h0; have hdq := congrArg natDegree hpq; rw [natDegree_mul hh0 h0.2, hhd] at hdq
      have hw : w.1.natDegree < d := by
        have := mem_degreeLT.mp w.2; rw [degree_eq_natDegree h0.1] at this; exact_mod_cast this
      rw [degree_eq_natDegree (mul_ne_zero h0.1 h0.2), natDegree_mul h0.1 h0.2]
      exact_mod_cast (by omega : _ < k)
  let ψ : degreeLT K d →ₗ[K] degreeLT K m × degreeLT K n :=
    { toFun := fun w ↦ (⟨w.1 * f₁, hmlt w f f₁ m hf₁ hm⟩, ⟨-(w.1 * g₁), by
        rw [mem_degreeLT, degree_neg]; exact mem_degreeLT.mp (hmlt w g g₁ n hg₁ hn)⟩)
      map_add' := fun _ _ ↦ by apply Prod.ext <;> ext1 <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by apply Prod.ext <;> ext1 <;> simp [Algebra.smul_def, mul_assoc] }
  let emb : degreeLT K d →ₗ[K] LinearMap.ker (sylvester f g m n).mulVecLin :=
    LinearMap.codRestrict _ (bDom.equivFun.toLinearMap.comp ψ) fun w ↦ by
      have hw : Matrix.toLin bDom bCod (sylvester f g m n) (ψ w) = 0 := by
        rw [← toMatrix_sylvesterMap' f g hm hn, Matrix.toLin_toMatrix]
        ext1; change f * -(w.1 * g₁) + g * (w.1 * f₁) = 0; rw [hf₁, hg₁]; ring
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i; rw [Matrix.toLin_apply] at hw
      have := congrArg (fun x ↦ bCod.repr x i) hw
      rw [map_zero, map_sum] at this; simpa [Finset.sum_apply, Finsupp.single_apply] using this
  simpa [Module.finrank_eq_card_basis (degreeLT.basis K d)] using
    LinearMap.finrank_le_finrank_of_injective (f := emb) fun _ _ heq ↦ by
      have hψ := bDom.equivFun.injective (congrArg Subtype.val heq); rcases hfg with hf0 | hg0
      · exact Subtype.ext (mul_right_cancel₀ (b := f₁) (fun h0 ↦ hf0 (by simp [hf₁, h0]))
          (by simpa [ψ] using congrArg (fun x ↦ x.1.1) hψ))
      · exact Subtype.ext (mul_right_cancel₀ (b := g₁) (fun h0 ↦ hg0 (by simp [hg₁, h0]))
          (neg_inj.mp (by simpa [ψ] using congrArg (fun x ↦ x.2.1) hψ)))
private lemma coeff_swap_coeff (P : P2 K) (i j : ℕ) :
    ((swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  refine Polynomial.induction_on' P (fun _ _ hp hq ↦ by simp [hp, hq]) fun n f ↦ ?_
  rw [swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
  by_cases hjn : j = n <;> simp [hjn]
private lemma swap_natDegree_le_iff (P : P2 K) (k : ℕ) :
    (swap P).natDegree ≤ k ↔ ∀ j, (P.coeff j).natDegree ≤ k :=
  ⟨fun h j ↦ natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [← coeff_swap_coeff, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hi)]; simp,
   fun h ↦ natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      ext j; rw [coeff_swap_coeff, coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hi)⟩
/-- Bidegree Bézout: coprime `A, B : K[X][Y]` of bidegree `≤ (k, l)` have `≤ 2 * k * l` zeros. -/
theorem card_common_zeros_le_two_mul_bideg {A B : Polynomial (Polynomial K)} {k l : ℕ} (hA : A ≠ 0)
    (_hB : B ≠ 0) (hAB : IsRelPrime A B) (hAx : ∀ j, (A.coeff j).natDegree ≤ k) (hBx : ∀ j, (B.coeff
    j).natDegree ≤ k) (hAy : A.natDegree ≤ l) (hBy : B.natDegree ≤ l) (S : Finset (K × K)) (hS : ∀ p
    ∈ S, A.evalEval p.1 p.2 = 0 ∧ B.evalEval p.1 p.2 = 0) : S.card ≤ 2 * k * l := by
  classical
  set A' := swap A; set B' := swap B; set m := A'.natDegree; set n := B'.natDegree
  set R : K[X] := A'.resultant B' m n
  have hAB' : IsRelPrime A' B' := fun D ⟨q1, hq1⟩ ⟨q2, hq2⟩ ↦ by
    have h1 : A = swap D * swap q1 := by simpa [A', swap_swap_apply] using congrArg swap hq1
    have h2 : B = swap D * swap q2 := by simpa [B', swap_swap_apply] using congrArg swap hq2
    simpa [swap_swap_apply] using (hAB ⟨swap q1, h1⟩ ⟨swap q2, h2⟩).map (swap (R := K)).toRingHom
  have hR0 : R ≠ 0 := fun h0 ↦ by
    set φ := algebraMap K[X] (RatFunc K); have hφ := IsFractionRing.injective K[X] (RatFunc K)
    have hne : (A'.map φ).resultant (B'.map φ) m n ≠ 0 := by
      change (A'.map φ).resultant (B'.map φ) A'.natDegree B'.natDegree ≠ 0
      rw [← natDegree_map_eq_of_injective hφ A', ← natDegree_map_eq_of_injective hφ B']
      exact resultant_ne_zero _ _ (isCoprime_map_ratFunc
        (fun h ↦ hA ((swap (R := K)).injective (h.trans (map_zero _).symm))) hAB')
    exact hne (by rw [resultant_map_map]; change φ R = 0; rw [h0, map_zero])
  have hRd : R.natDegree ≤ 2 * k * l := by
    have hm_le : m ≤ k := (swap_natDegree_le_iff A k).mpr hAx
    have hn_le : n ≤ k := (swap_natDegree_le_iff B k).mpr hBx
    have hsw {P : P2 K} (hP : P.natDegree ≤ l) (i : ℕ) : ((swap P).coeff i).natDegree ≤ l :=
      natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [coeff_swap_coeff, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hj)]; simp
    have hent (i j : Fin (m + n)) : (sylvester A' B' m n i j).natDegree ≤ l := by
      by_cases hj : (j : ℕ) < m
      · rw [sylvester_apply_of_lt A' B' i j hj]; split_ifs <;> [exact hsw hBy _; simp]
      · rw [sylvester_apply_of_le A' B' i j (not_lt.mp hj)]; split_ifs <;> [exact hsw hAy _; simp]
    refine le_trans ?_ (Nat.mul_le_mul_right l (show m + n ≤ 2 * k by omega))
    rw [show R = (sylvester A' B' m n).det from rfl, Matrix.det_apply]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Units.smul_def, zsmul_eq_mul]
    refine natDegree_mul_le.trans ?_
    rw [show ((Equiv.Perm.sign σ : ℤ) : K[X]).natDegree = 0 by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [*], zero_add]
    exact (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ ↦ hent (σ i) i).trans (by simp))
  have hfib (y₀ : K) (_ : y₀ ∈ S.image Prod.snd) :
      (S.filter fun p ↦ p.2 = y₀).card ≤ R.rootMultiplicity y₀ := by
    set fy := A'.map (evalRingHom y₀); set gy := B'.map (evalRingHom y₀)
    have hfg : fy ≠ 0 ∨ gy ≠ 0 := by
      by_contra hb; push Not at hb
      have hd (P : P2 K) (hP : P.map (evalRingHom y₀) = 0) : C (X - C y₀) ∣ P := by
        choose q hq using fun i ↦ (dvd_iff_isRoot (p := P.coeff i)).mpr (by
          simpa [coeff_map] using congrArg (fun p : K[X] ↦ p.coeff i) hP)
        refine ⟨∑ i ∈ P.support, monomial i (q i), ?_⟩
        ext i j; rw [coeff_C_mul, show (∑ r ∈ P.support, monomial r (q r)).coeff i =
          ∑ r ∈ P.support, (monomial r (q r)).coeff i from map_sum (lcoeff K[X] i) _ _]
        simp_rw [coeff_monomial, Finsupp.single_apply]; rw [sum_ite_eq']
        split_ifs with hi <;> [rw [hq i]; rw [mul_zero, notMem_support_iff.mp hi]]
      simpa using natDegree_eq_zero_of_isUnit (isUnit_C.mp (hAB' (hd A' hb.1) (hd B' hb.2)))
    set Sy := (S.filter fun p ↦ p.2 = y₀).image Prod.fst
    have hSc : Sy.card = (S.filter fun p ↦ p.2 = y₀).card := card_image_of_injOn fun p hp q hq h ↦
      Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    have hSr (x : K) (hx : x ∈ Sy) : fy.eval x = 0 ∧ gy.eval x = 0 := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
      have hev (P : P2 K) (h0 : P.evalEval p.1 p.2 = 0) : ((swap P).map (evalRingHom y₀)).eval p.1
          = 0 := by
        have h1 := aevalAeval_swap p.2 p.1 P
        rw [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h1
        rw [← hp2, map_evalRingHom_eval]; simpa [h1] using h0
      exact ⟨hev A (hS p hpS).1, hev B (hS p hpS).2⟩
    have hdvd := pow_dvd_det_of_finrank_ker_map (sylvester A' B' m n) y₀
    rw [show (sylvester A' B' m n).map (evalRingHom y₀) = sylvester fy gy m n by
      simpa [fy, gy] using (sylvester_map_map (f := A') (g := B') (m := m) (n := n)
        (evalRingHom y₀)).symm] at hdvd
    exact (hSc ▸ card_common_roots_le_finrank_ker_sylvester natDegree_map_le
      natDegree_map_le hfg hSr).trans ((le_rootMultiplicity_iff hR0).mpr hdvd)
  exact ((card_eq_sum_card_fiberwise fun _ hp ↦ mem_image_of_mem _ hp).le.trans
    (sum_le_sum hfib)).trans ((sum_rootMultiplicity_le_natDegree R _).trans hRd)
private noncomputable def trXY (τ μ : K) : P2 K →+* P2 K :=
  eval₂RingHom (C.comp (eval₂RingHom C (X + C τ))) (C (C μ) * X)
private lemma coeff_trXY (τ μ : K) (P : P2 K) (j : ℕ) :
    (trXY τ μ P).coeff j = C (μ ^ j) * (P.coeff j).comp (X + C τ) := by
  refine Polynomial.induction_on' P (fun _ _ hp hq ↦ by simp [add_comp, mul_add, hp, hq])
    fun n f ↦ ?_
  rw [trXY, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply]
  change (C (f.comp (X + C τ)) * (C (C μ) * X) ^ n).coeff j = _
  rw [mul_pow, ← C_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
  by_cases hjn : j = n <;> simp [hjn, mul_comm]
private lemma evalEval_trXY (τ μ x y : K) (P : P2 K) :
    (trXY τ μ P).evalEval x y = P.evalEval (x + τ) (μ * y) := by
  refine Polynomial.induction_on' P (fun _ _ hp hq ↦ by simp [hp, hq]) fun n f ↦ ?_
  rw [trXY, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply]
  change (C (f.comp (X + C τ)) * (C (C μ) * X) ^ n).evalEval x y = _
  rw [evalEval_mul, evalEval_C, eval_comp, eval_add, eval_X, eval_C, evalEval_pow, evalEval_mul,
    evalEval_CC, evalEval_X, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow,
    evalEval_X]
private lemma trXY_comp (τ₁ μ₁ τ₂ μ₂ : K) (P : P2 K) :
    trXY τ₁ μ₁ (trXY τ₂ μ₂ P) = trXY (τ₁ + τ₂) (μ₁ * μ₂) P := by
  ext j i; simp only [coeff_trXY, mul_comp, C_comp, comp_assoc, add_comp, X_comp]
  rw [mul_pow, C_mul, mul_assoc, add_assoc, ← C_add, add_comm τ₁ τ₂]
private lemma irreducible_trXY (τ : K) {μ : K} (hμ : μ ≠ 0) {Q : P2 K} (hQ : Irreducible Q) :
    Irreducible (trXY τ μ Q) := by
  have h01 (P : P2 K) : trXY (0 : K) 1 P = P := by ext j i; simp [coeff_trXY]
  exact (MulEquiv.irreducible_iff
    ({ toFun := trXY τ μ, invFun := trXY (-τ) μ⁻¹, map_mul' := map_mul (trXY τ μ),
       left_inv := fun P ↦ by simp [trXY_comp, inv_mul_cancel₀ hμ, h01],
       right_inv := fun P ↦ by simp [trXY_comp, mul_inv_cancel₀ hμ, h01] } :
      P2 K ≃* P2 K)).mpr hQ
private lemma isRelPrime_trXY_of_ne [CharZero K] {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hCase : TwoLogCase α₁ α₂) {Q : P2 K} (hQ_irr : Irreducible Q)
    (hQx : 1 ≤ (swap Q).natDegree) (hQy : 1 ≤ Q.natDegree) (hQ0 : Q.coeff 0 ≠ 0) {r s r' s' : ℕ}
    (hne : (r, s) ≠ (r', s')) : IsRelPrime (trXY ((r * b₂ + s * b₁ : ℕ) : K) (α₁ ^ r * α₂ ^ s) Q)
    (trXY ((r' * b₂ + s' * b₁ : ℕ) : K) (α₁ ^ r' * α₂ ^ s') Q) := by
  set x₁ : K := ((r * b₂ + s * b₁ : ℕ) : K); set y₁ : K := α₁ ^ r * α₂ ^ s
  set x₂ : K := ((r' * b₂ + s' * b₁ : ℕ) : K); set y₂ : K := α₁ ^ r' * α₂ ^ s'
  have hy₁ : y₁ ≠ 0 := mul_ne_zero (pow_ne_zero r hα₁) (pow_ne_zero s hα₂)
  have hy₂ : y₂ ≠ 0 := mul_ne_zero (pow_ne_zero r' hα₁) (pow_ne_zero s' hα₂)
  refine ((irreducible_trXY x₁ hy₁ hQ_irr).isRelPrime_iff_not_dvd).mpr fun hdvd ↦ ?_
  obtain ⟨u, hu⟩ := (irreducible_trXY x₁ hy₁ hQ_irr).associated_of_dvd
    (irreducible_trXY x₂ hy₂ hQ_irr) hdvd
  set τ : K := x₂ - x₁; set μ : K := y₂ / y₁; set u' := trXY (-x₁) y₁⁻¹ u
  have hinv := congrArg (trXY (-x₁) y₁⁻¹) hu
  rw [map_mul, trXY_comp, trXY_comp, neg_add_cancel, inv_mul_cancel₀ hy₁,
    show trXY (0 : K) 1 Q = Q by ext j i; simp [coeff_trXY],
    show -x₁ + x₂ = τ by ring, show y₁⁻¹ * y₂ = μ by rw [mul_comm, ← div_eq_mul_inv]] at hinv
  have hu'_u := u.isUnit.map (trXY (-x₁) y₁⁻¹)
  have hu'_eq : u' = C (u'.coeff 0) := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu'_u)
  set c : K := (u'.coeff 0).coeff 0; have hu0_eq : u'.coeff 0 = C c :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (isUnit_C.mp (hu'_eq ▸ hu'_u)))
  have hcf (j : ℕ) : C (μ ^ j) * (Q.coeff j).comp (X + C τ) = C c * Q.coeff j := by
    have h := congrArg (fun P : P2 K ↦ P.coeff j) hinv; change (Q * u').coeff j = _ at h
    rw [hu'_eq, hu0_eq, mul_comm, coeff_C_mul, coeff_trXY] at h; exact h.symm
  have hld (p : K[X]) : (p.comp (X + C τ)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]
  have hc1 : c = 1 := (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hQ0) (by
    have hl := congrArg leadingCoeff (by simpa using hcf 0)
    rw [hld, leadingCoeff_mul, leadingCoeff_C] at hl; rw [← hl, one_mul])).symm
  set l := Q.natDegree; have hμz : μ = α₁ ^ ((r' : ℤ) - r) * α₂ ^ ((s' : ℤ) - s) := by
    simp only [μ, y₁, y₂, zpow_sub₀ hα₁, zpow_sub₀ hα₂, zpow_natCast]
    field_simp [pow_ne_zero r hα₁, pow_ne_zero s hα₂]
  have hμlz : α₁ ^ ((l : ℤ) * ((r' : ℤ) - r)) * α₂ ^ ((l : ℤ) * ((s' : ℤ) - s)) = 1 := by
    have hμl : μ ^ l = 1 := mul_right_cancel₀ (leadingCoeff_ne_zero.mpr (show Q.coeff l ≠ 0 from
      leadingCoeff_ne_zero.mpr hQ_irr.ne_zero)) (by
        have hl := congrArg leadingCoeff (by simpa [hc1] using hcf l)
        rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C, hld] at hl; rw [hl, one_mul])
    rwa [← zpow_natCast, hμz, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm ((r' : ℤ) - r),
      mul_comm ((s' : ℤ) - s)] at hμl
  rcases hCase with hInd | ⟨hNR, hα2sq⟩
  · obtain ⟨hr, hs⟩ := hInd _ _ hμlz
    have := (mul_eq_zero.mp hr).resolve_left (by omega : (l : ℤ) ≠ 0)
    have := (mul_eq_zero.mp hs).resolve_left (by omega : (l : ℤ) ≠ 0)
    exact hne (Prod.ext (by omega) (by omega))
  · have hα2s (k : ℤ) : (α₂ ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hα2sq, one_zpow]
    have hreq : r' = r := by
      by_contra h; refine hNR ((2 * l : ℤ) * ((r' : ℤ) - r))
        (mul_ne_zero (mul_ne_zero two_ne_zero (by omega)) (by omega)) ?_
      have h2 := congrArg (· ^ 2) hμlz; rw [one_pow, mul_pow, hα2s, mul_one, ← zpow_natCast,
        ← zpow_mul] at h2
      simpa [show ((l : ℤ) * ((r' : ℤ) - r)) * 2 = (2 * l : ℤ) * ((r' : ℤ) - r) by ring] using h2
    have hτ0 : τ ≠ 0 := by
      rw [show τ = (((s' : ℤ) - s : ℤ) : K) * (b₁ : K) by
        simp only [τ, x₁, x₂, hreq, Nat.cast_add, Nat.cast_mul, Int.cast_sub, Int.cast_natCast]
        ring]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr
        fun hs ↦ hne (Prod.ext hreq.symm hs.symm)))) (Nat.cast_ne_zero.mpr (by omega))
    have hμs : μ ^ 2 = 1 := by rw [hμz, hreq, sub_self, zpow_zero, one_mul, hα2s]
    have hdz (j : ℕ) : (Q.coeff j).natDegree = 0 := by
      have hj : C (μ ^ j) * (Q.coeff j).comp (X + C τ) = Q.coeff j := by simpa [hc1] using hcf j
      have hj2 : (Q.coeff j).comp (X + C ((2 : K) * τ)) = Q.coeff j := by
        have hs := congrArg (fun p : K[X] ↦ C (μ ^ j) * p.comp (X + C τ)) hj
        simp only [mul_comp, C_comp, comp_assoc, add_comp, X_comp] at hs
        rwa [add_assoc, ← C_add, show τ + τ = (2 : K) * τ by ring, ← mul_assoc, ← C_mul,
          ← mul_pow, ← pow_two, hμs, one_pow, C_1, one_mul, hj] at hs
      by_contra hd; set q := Q.coeff j - C ((Q.coeff j).eval 0)
      have hq0 : q ≠ 0 := fun h0 ↦ hd (by rw [sub_eq_zero.mp h0, natDegree_C])
      have hqr : ∀ n : ℕ, q.eval ((n : K) * (2 * τ)) = 0 := Nat.rec (by simp [q]) fun n ih ↦ by
        have hev := congrArg (eval ((n : K) * (2 * τ))) hj2
        simp only [q, eval_sub, eval_C, eval_comp, eval_add, eval_X, Nat.cast_succ] at ih hev ⊢
        rwa [show ((n : K) + 1) * (2 * τ) = (n : K) * (2 * τ) + 2 * τ by ring, hev]
      classical
      have hle := card_le_natDegree_of_eval_eq_zero
        (S := (range (q.natDegree + 1)).image (fun n : ℕ ↦ (n : K) * (2 * τ))) hq0 fun x hx ↦ by
          obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact hqr n
      rw [card_image_of_injective _ fun _ _ h ↦ Nat.cast_injective
        (mul_right_cancel₀ (mul_ne_zero two_ne_zero hτ0) h), card_range] at hle; omega
    have := (swap_natDegree_le_iff Q 0).mpr fun j ↦ (hdz j).le; omega
private noncomputable abbrev gev (Q : P2 K) (α₁ α₂ : K) (b₁ b₂ r s : ℕ) : K :=
  Q.evalEval ((r * b₂ + s * b₁ : ℕ) : K) (α₁ ^ r * α₂ ^ s)
private noncomputable def gzc (α₁ α₂ : K) (b₁ b₂ R₁ R₂ S₁ S₂ : ℕ) (Q : P2 K) : ℕ :=
  let _ : DecidableEq K := Classical.decEq K
  ∑ v ∈ range R₁ ×ˢ range S₁, ∑ u ∈ range R₂ ×ˢ range S₂,
    if gev Q α₁ α₂ b₁ b₂ (v.1 + u.1) (v.2 + u.2) = 0 then 1 else 0
private lemma card_linear_fiber_le {R S b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hcop : Nat.Coprime b₁ b₂) (u : ℕ
    × ℕ) (x₀ : ℕ) : ((range R ×ˢ range S).filter fun v ↦ (v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ =
    x₀).card * b₁ ≤ R + b₁ := by
  set C := (range R ×ˢ range S).filter fun v ↦ (v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ = x₀
  by_cases hC : C = ∅; · simp [hC]
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image C Prod.fst (nonempty_iff_ne_empty.mpr hC)
  have hle : C.card ≤ (R - 1) / b₁ + 1 := by
    simpa using Fintype.card_le_of_injective (f := fun v : C ↦ (⟨(v.1.1 - v₀.1) / b₁, mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by
        have := mem_range.mp (mem_product.mp (mem_filter.mp v.2).1).1; omega)))⟩ :
      range ((R - 1) / b₁ + 1))) fun v₁ v₂ h12 ↦ by
        have hdvd (v) (hv : v ∈ C) : b₁ ∣ (v.1 - v₀.1) := by
          have hle := hmin v hv; have h1 : v.1 * b₂ + v.2 * b₁ = v₀.1 * b₂ + v₀.2 * b₁ := by
            have := (mem_filter.mp hv).2.trans (mem_filter.mp hv₀).2.symm; nlinarith
          exact hcop.dvd_of_dvd_mul_right ⟨v₀.2 - v.2, by
            zify [hle, (by nlinarith : v.2 ≤ v₀.2)]; zify at h1; linarith⟩
        have hdiff : v₁.1.1 - v₀.1 = v₂.1.1 - v₀.1 := by
          have hdiv : (v₁.1.1 - v₀.1) / b₁ = (v₂.1.1 - v₀.1) / b₁ := congrArg Subtype.val h12
          rw [← Nat.mul_div_cancel' (hdvd v₁.1 v₁.2), ← Nat.mul_div_cancel' (hdvd v₂.1 v₂.2), hdiv]
        have hr : v₁.1.1 = v₂.1.1 := by have := hmin v₁.1 v₁.2; have := hmin v₂.1 v₂.2; omega
        have := (mem_filter.mp v₁.2).2.trans (mem_filter.mp v₂.2).2.symm
        exact Subtype.ext (Prod.ext hr (by nlinarith))
  have := Nat.div_mul_le_self (R - 1) b₁; have h2 := Nat.mul_le_mul_right b₁ hle
  rw [add_mul, one_mul] at h2; omega
private lemma zero_count_type2 {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (b₁ b₂ : ℕ)
    (hNR : ∀ m : ℤ, m ≠ 0 → α₁ ^ m ≠ 1) {L₀ : ℕ} (R₁ R₂ S₁ S₂ : ℕ) (hL₀ : 1 ≤ L₀) (hR₂_L : 4 * L₀ <
    R₂) {Q : P2 K} (hQ_ne : Q ≠ 0) (hQx0 : (swap Q).natDegree = 0) : (gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q
    : ℝ) ≤ (Q.natDegree : ℝ) * (((R₁ * S₁ : ℕ) : ℝ) * ((R₂ * S₂ : ℕ) : ℝ) / (4 * (L₀ : ℝ))) := by
  classical
  let q : K[X] := Q.map (evalRingHom 0); have hQ_eq : Q = q.map C := by
    ext j i; have hQj := eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero ((swap_natDegree_le_iff Q 0).mp hQx0.le j))
    rw [coeff_map, coeff_C]; split_ifs with hi
    · subst hi; simp only [q, coeff_map, coe_evalRingHom]; conv_rhs => rw [hQj]; simp
    · rw [hQj, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  have hrow (v : ℕ × ℕ) (s₂ : ℕ) : (∑ r₂ ∈ range R₂, if gev Q α₁ α₂ b₁ b₂ (v.1 + r₂) (v.2 + s₂) = 0
      then (1 : ℕ) else 0) ≤ Q.natDegree := by
    rw [← card_filter]
    set s := (range R₂).filter fun r₂ ↦ gev Q α₁ α₂ b₁ b₂ (v.1 + r₂) (v.2 + s₂) = 0
    have hT : (s.image fun r₂ ↦ α₁ ^ (v.1 + r₂) * α₂ ^ (v.2 + s₂)).card = s.card :=
      card_image_of_injOn fun r _ r' _ hrr' ↦ by
        have h2 := mul_right_cancel₀ (pow_ne_zero v.1 hα₁)
          (show α₁ ^ r * α₁ ^ v.1 = α₁ ^ r' * α₁ ^ v.1 by
            simpa [pow_add, mul_comm] using mul_right_cancel₀ (pow_ne_zero _ hα₂) hrr')
        by_contra hne; exact hNR ((r : ℤ) - r') (by omega)
          (by rwa [zpow_sub₀ hα₁, zpow_natCast, zpow_natCast,
            div_eq_one_iff_eq (pow_ne_zero _ hα₁)])
    rw [← hT, ← show q.natDegree = Q.natDegree by
      rw [hQ_eq, natDegree_map_eq_of_injective C_injective]]
    exact card_le_natDegree_of_eval_eq_zero (fun h0 ↦ hQ_ne (by rw [hQ_eq, h0,
      Polynomial.map_zero])) fun y hy ↦ by
        obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hy
        have hev := (mem_filter.mp hr₂).2; rwa [gev, hQ_eq, evalEval_map_C] at hev
  have hnat : gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q ≤ Q.natDegree * (R₁ * S₁ * S₂) :=
    (sum_congr rfl fun v _ ↦ sum_product_right _ _ _).trans_le <|
      (sum_le_sum fun v _ ↦ sum_le_sum fun s₂ _ ↦ hrow v s₂).trans_eq (by simp; ring)
  refine le_trans (by exact_mod_cast hnat : _ ≤ (Q.natDegree : ℝ) * (((R₁ * S₁ : ℕ) : ℝ) * S₂)) ?_
  gcongr; rw [le_div_iff₀ (by positivity)]; push_cast
  have hR : 4 * (L₀ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR₂_L.le
  nlinarith [show (0 : ℝ) ≤ (R₁ : ℝ) * (S₁ : ℝ) * (S₂ : ℝ) by positivity]
private lemma zero_count_type3 [CharZero K] (α₁ α₂ : K) {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hcop : Nat.Coprime b₁ b₂) {K₀ R₁ S₁ : ℕ} (R₂ S₂ : ℕ) (hK₀ : 1 ≤ K₀) (hRS₁_K : 8 * K₀ < R₁ * S₁)
    (hmax : 8 * K₀ < max (S₁ * b₁) (R₁ * b₂)) {Q : P2 K} (hQ_ne : Q ≠ 0) (hQy0 : Q.natDegree = 0) :
    (gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q : ℝ) ≤ ((swap Q).natDegree : ℝ) * (((R₁ * S₁ : ℕ) : ℝ) * ((R₂ *
    S₂ : ℕ) : ℝ) / (4 * (K₀ : ℝ))) := by
  classical
  set A₁ := range R₁ ×ˢ range S₁; set A₂ := range R₂ ×ˢ range S₂
  set q : K[X] := Q.coeff 0; have hQ_eq : Q = C q := eq_C_of_natDegree_eq_zero hQy0
  have hq_ne : q ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_eq, h0, C_0])
  have hlin (u : ℕ × ℕ) (x₀ : K) : ((A₁.filter fun v ↦ (((v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ : ℕ) :
      K) = x₀).card : ℝ) ≤ ((R₁ * S₁ : ℕ) : ℝ) / (4 * (K₀ : ℝ)) := by
    set C := A₁.filter fun v ↦ (((v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ : ℕ) : K) = x₀
    by_cases hC : C = ∅; · simp only [hC, card_empty, Nat.cast_zero]; positivity
    obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.mpr hC
    set n₀ := (v₀.1 + u.1) * b₂ + (v₀.2 + u.2) * b₁
    have hCeq : C = A₁.filter fun v ↦ (v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ = n₀ := by
      ext v; simp only [C, mem_filter]; exact and_congr_right fun _ ↦
        ⟨fun h ↦ Nat.cast_injective (h.trans (mem_filter.mp hv₀).2.symm),
          (· ▸ (mem_filter.mp hv₀).2)⟩
    have hdiv (X : ℕ) (hX : 8 * K₀ < X) (hCX : C.card * X ≤ R₁ * S₁ + X) :
        (C.card : ℝ) ≤ ((R₁ * S₁ : ℕ) : ℝ) / (4 * (K₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 8 * (K₀ : ℝ) < ((R₁ * S₁ : ℕ) : ℝ) := by exact_mod_cast hRS₁_K
      have h2 : 8 * (K₀ : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have h3 : (C.card : ℝ) * X ≤ ((R₁ * S₁ : ℕ) : ℝ) + X := by exact_mod_cast hCX
      nlinarith
    rcases le_or_gt (R₁ * b₂) (S₁ * b₁) with hle | hlt
    · refine hdiv (S₁ * b₁) (by rwa [max_eq_left hle] at hmax) ?_
      have h1 := card_linear_fiber_le (R := R₁) (S := S₁) hb₁ hcop u n₀
      rw [← hCeq] at h1; nlinarith
    · refine hdiv (R₁ * b₂) (by rwa [max_eq_right hlt.le] at hmax) ?_
      have hswap : C.card = ((range S₁ ×ˢ range R₁).filter fun v ↦
          (v.1 + u.2) * b₁ + (v.2 + u.1) * b₂ = n₀).card := by
        rw [hCeq]; refine card_equiv (Equiv.prodComm ℕ ℕ) fun v ↦ ?_
        simp only [A₁, mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h2, h1⟩, by linarith⟩
      have h1 := card_linear_fiber_le (R := S₁) (S := R₁) hb₂ hcop.symm (u.2, u.1) n₀
      rw [← hswap] at h1; nlinarith
  rw [show gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q = ∑ u ∈ A₂,
      (A₁.filter fun v ↦ gev Q α₁ α₂ b₁ b₂ (v.1 + u.1) (v.2 + u.2) = 0).card by
    unfold gzc; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ ↦ ((swap Q).natDegree : ℝ) *
    (((R₁ * S₁ : ℕ) : ℝ) / (4 * (K₀ : ℝ)))) fun u _ ↦ ?_).trans_eq (by
      simp only [sum_const, A₂, card_product, card_range, nsmul_eq_mul]; push_cast; ring)
  have hsub : (A₁.filter fun v ↦ gev Q α₁ α₂ b₁ b₂ (v.1 + u.1) (v.2 + u.2) = 0) ⊆
      q.roots.toFinset.biUnion fun x₀ ↦
        A₁.filter fun v ↦ (((v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ : ℕ) : K) = x₀ := fun v hv ↦ by
    obtain ⟨hv1, hev⟩ := mem_filter.mp hv; rw [gev, hQ_eq, evalEval_C] at hev
    exact mem_biUnion.mpr ⟨_, Multiset.mem_toFinset.mpr ((mem_roots hq_ne).mpr hev),
      mem_filter.mpr ⟨hv1, rfl⟩⟩
  refine le_trans (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le) <|
    ((sum_le_sum fun x₀ _ ↦ hlin u x₀).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans ?_
  gcongr; rw [← show q.natDegree = (swap Q).natDegree by
    rw [hQ_eq, swap_C, natDegree_map_eq_of_injective C_injective]]
  exact (Multiset.toFinset_card_le _).trans (card_roots' q)
private lemma zero_count_type4 [CharZero K] {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {b₁ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (hCase : TwoLogCase α₁ α₂) (R₁ R₂ S₁ S₂ : ℕ) {Q : P2 K} (hQ_irr : Irreducible Q)
    (hQ0 : Q.coeff 0 ≠ 0) (hQx : 1 ≤ (swap Q).natDegree) (hQy : 1 ≤ Q.natDegree) :
    (gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q : ℝ) ≤ ((R₂ * S₂ : ℕ) : ℝ) + ((R₁ * S₁ : ℕ) : ℝ) *
      Real.sqrt (2 * ((R₂ * S₂ : ℕ) : ℝ) * ((swap Q).natDegree : ℝ) * (Q.natDegree : ℝ)) := by
  classical
  set A₁ := range R₁ ×ˢ range S₁; set A₂ := range R₂ ×ˢ range S₂
  set m₁ := R₁ * S₁; set m₂ := R₂ * S₂; set dX := (swap Q).natDegree; set dY := Q.natDegree
  let W (v u : ℕ × ℕ) : Prop := gev Q α₁ α₂ b₁ b₂ (v.1 + u.1) (v.2 + u.2) = 0
  set Zc := gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂ Q
  let φ (u : ℕ × ℕ) : K × K := (((u.1 * b₂ + u.2 * b₁ : ℕ) : K), α₁ ^ u.1 * α₂ ^ u.2)
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have h1 := congrArg Prod.fst huv; have h2 := congrArg Prod.snd huv
    rcases hCase with hInd | ⟨hNR, hα2sq⟩
    · obtain ⟨hr, hs⟩ := hInd ((u.1 : ℤ) - v.1) ((u.2 : ℤ) - v.2) (by
        simp only [zpow_sub₀ hα₁, zpow_sub₀ hα₂, zpow_natCast]
        rwa [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hα₁)
          (pow_ne_zero _ hα₂))])
      exact Prod.ext (by omega) (by omega)
    · have hr : u.1 = v.1 := by
        by_contra hne_r; refine hNR ((2 : ℤ) * ((u.1 : ℤ) - v.1)) (by omega) ?_
        have ha2 (n : ℕ) : (α₂ ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα2sq, one_pow]
        have h := congrArg (· ^ 2) h2; rw [mul_pow, mul_pow, ha2, ha2, mul_one, mul_one] at h
        rw [mul_sub, zpow_sub₀ hα₁, mul_comm (2 : ℤ), zpow_mul, mul_comm (2 : ℤ), zpow_mul,
          zpow_natCast, zpow_natCast, zpow_two, zpow_two, ← sq, ← sq, h,
          div_self (pow_ne_zero _ (pow_ne_zero _ hα₁))]
      have : u.1 * b₂ + u.2 * b₁ = v.1 * b₂ + v.2 * b₁ := Nat.cast_injective h1
      exact Prod.ext hr (by nlinarith)
  let c (u : ℕ × ℕ) : ℕ := (A₁.filter fun v ↦ W v u).card
  have hcs : (Zc : ℝ) ^ 2 ≤ (m₂ : ℝ) * ∑ u ∈ A₂, (c u : ℝ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq A₂ (fun _ ↦ (1 : ℝ)) (fun u ↦ (c u : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    rwa [show Zc = ∑ u ∈ A₂, c u by simp only [Zc, gzc, c, card_filter]; exact sum_comm,
      Nat.cast_sum, show (m₂ : ℝ) = (A₂.card : ℝ) by simp [A₂, m₂]]
  have hoff (v₁) (_ : v₁ ∈ A₁) (v₂) (_ : v₂ ∈ A₁) (hne : v₁ ≠ v₂) :
      (A₂.filter fun u ↦ W v₁ u ∧ W v₂ u).card ≤ 2 * dX * dY := by
    have hμ (v : ℕ × ℕ) : α₁ ^ v.1 * α₂ ^ v.2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hα₁) (pow_ne_zero _ hα₂)
    have hdegX (τ μ) (hm : μ ≠ 0) (j) : ((trXY τ μ Q).coeff j).natDegree ≤ dX := by
      rw [coeff_trXY, natDegree_C_mul (pow_ne_zero j hm), natDegree_comp, natDegree_X_add_C,
        mul_one]; exact (swap_natDegree_le_iff Q dX).mp le_rfl j
    have hdegY (τ μ) : (trXY τ μ Q).natDegree ≤ dY := natDegree_le_iff_coeff_eq_zero.mpr
      fun j hj ↦ by rw [coeff_trXY, coeff_eq_zero_of_natDegree_lt hj, zero_comp, mul_zero]
    rw [← card_image_of_injective _ hφ_inj]
    refine card_common_zeros_le_two_mul_bideg (irreducible_trXY _ (hμ v₁) hQ_irr).ne_zero
      (irreducible_trXY _ (hμ v₂) hQ_irr).ne_zero
      (isRelPrime_trXY_of_ne hα₁ hα₂ (b₂ := b₂) hb₁ hCase hQ_irr hQx hQy hQ0 hne)
      (hdegX _ _ (hμ v₁)) (hdegX _ _ (hμ v₂)) (hdegY _ _) (hdegY _ _) _ fun q hq ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq; obtain ⟨_, hu1, hu2⟩ := mem_filter.mp hu
    have hsh (v : ℕ × ℕ) (hv : W v u) : (trXY ((v.1 * b₂ + v.2 * b₁ : ℕ) : K) (α₁ ^ v.1 * α₂ ^ v.2)
        Q).evalEval (φ u).1 (φ u).2 = 0 := by
      dsimp only [φ]; rw [evalEval_trXY, show ((u.1 * b₂ + u.2 * b₁ : ℕ) : K) +
          ((v.1 * b₂ + v.2 * b₁ : ℕ) : K) = (((v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ : ℕ) : K) by
        push_cast; ring, show (α₁ ^ v.1 * α₂ ^ v.2) * (α₁ ^ u.1 * α₂ ^ u.2) =
        α₁ ^ (v.1 + u.1) * α₂ ^ (v.2 + u.2) by simp only [pow_add]; ring]; exact hv
    exact ⟨hsh v₁ hu1, hsh v₂ hu2⟩
  have hsq_le : ∑ u ∈ A₂, (c u) ^ 2 ≤ Zc + m₁ ^ 2 * (2 * dX * dY) := by
    have hsq_eq : ∑ u ∈ A₂, (c u) ^ 2 =
        ∑ v₁ ∈ A₁, ∑ v₂ ∈ A₁, (A₂.filter fun u ↦ W v₁ u ∧ W v₂ u).card := by
      rw [sum_congr rfl fun u _ ↦ show (c u) ^ 2 = ∑ v₁ ∈ A₁, ∑ v₂ ∈ A₁,
          if W v₁ u ∧ W v₂ u then (1 : ℕ) else 0 by
        simp only [c, card_filter, sq, sum_mul_sum]
        refine sum_congr rfl fun v₁ _ ↦ sum_congr rfl fun v₂ _ ↦ ?_
        by_cases hw1 : W v₁ u <;> by_cases hw2 : W v₂ u <;> simp [hw1, hw2], sum_comm]
      exact sum_congr rfl fun _ _ ↦ by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    rw [hsq_eq]; refine (sum_le_sum (g := fun v₁ ↦ (A₂.filter fun u ↦ W v₁ u).card +
      m₁ * (2 * dX * dY)) fun v₁ hv₁ ↦ ?_).trans_eq (by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        simp only [Zc, gzc, card_filter, A₁, card_product, card_range, m₁]; ring)
    rw [← add_sum_erase _ _ hv₁]; refine Nat.add_le_add (by simp) ((sum_le_sum fun v₂ hv₂ ↦
      hoff v₁ hv₁ v₂ (mem_of_mem_erase hv₂) (ne_of_mem_erase hv₂).symm).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_erase_le.trans (by simp [A₁, m₁]))
  have h1 : (∑ u ∈ A₂, (c u : ℝ) ^ 2) ≤ (Zc : ℝ) + (m₁ : ℝ) ^ 2 * (2 * (dX : ℝ) * (dY : ℝ)) := by
    exact_mod_cast hsq_le
  set R_val : ℝ := (m₁ : ℝ) * Real.sqrt (2 * (m₂ : ℝ) * (dX : ℝ) * (dY : ℝ))
  have hR_sq : R_val ^ 2 = (m₁ : ℝ) ^ 2 * (2 * (m₂ : ℝ) * (dX : ℝ) * (dY : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  by_contra hgt; push Not at hgt
  nlinarith [show (0 : ℝ) ≤ R_val by positivity, show (0 : ℝ) ≤ m₂ by positivity]
/-- Cauchy–Schwarz zero estimate on the Laurent grid `(r * b₂ + s * b₁, α₁ ^ r * α₂ ^ s)`. -/
theorem laurent_zero_estimate [CharZero K] {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {b₁ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hcop : Nat.Coprime b₁ b₂) (hCase : (∀ m n : ℤ, α₁ ^ m * α₂ ^ n =
    1 → m = 0 ∧ n = 0) ∨ ((∀ m : ℤ, m ≠ 0 → α₁ ^ m ≠ 1) ∧ α₂ ^ 2 = 1)) {K₀ L₀ R₁ R₂ S₁ S₂ : ℕ}
    (hK₀ : 1 ≤ K₀) (hL₀ : 1 ≤ L₀) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂)
    (hRS₂ : 36 * K₀ * L₀ < R₂ * S₂) (hRS₁_K : 8 * K₀ < R₁ * S₁) (hmax : 8 * K₀ < max (S₁ * b₁)
    (R₁ * b₂)) (hR₂_L : 4 * L₀ < R₂) {P : Polynomial (Polynomial K)} (hPx : ∀ j, (P.coeff
    j).natDegree < K₀) (hPy : P.natDegree < L₀) (hvan : ∀ r < R₁ + R₂ - 1, ∀ s < S₁ + S₂ - 1,
    P.evalEval ((r * b₂ + s * b₁ : ℕ) : K) (α₁ ^ r * α₂ ^ s) = 0) : P = 0 := by
  classical
  by_contra hP_ne; set A₁ := range R₁ ×ˢ range S₁; set A₂ := range R₂ ×ˢ range S₂
  set m₁ := R₁ * S₁; set m₂ := R₂ * S₂; let Z := gzc α₁ α₂ b₁ b₂ R₁ R₂ S₁ S₂
  have hNR (m : ℤ) (hm : m ≠ 0) (h1 : α₁ ^ m = 1) : False :=
    hCase.elim (fun hI ↦ hm (hI m 0 (by simpa using h1)).1) fun h ↦ h.1 m hm h1
  set f := UniqueFactorizationMonoid.factors P; set F := f.toFinset
  obtain ⟨uP, huP⟩ := UniqueFactorizationMonoid.factors_prod hP_ne
  have hf_irr := @UniqueFactorizationMonoid.irreducible_of_factor _ _ _ P
  have hdeg_hom (e : P2 K ≃+* P2 K) : ∑ Q ∈ F, (e Q).natDegree ≤ (e P).natDegree := by
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le f)
    have h1 : ∑ Q ∈ F, (e Q).natDegree ≤ (f.map fun Q ↦ (e Q).natDegree).sum := by
      rw [ht, Multiset.map_add, Multiset.sum_add]; exact Nat.le_add_right _ _
    have h2 : (f.map fun Q ↦ (e Q).natDegree).sum = (e f.prod).natDegree := by
      rw [map_multiset_prod, natDegree_multiset_prod _ fun h0 ↦ by
        obtain ⟨Q, hQ, hQ0⟩ := Multiset.mem_map.mp h0
        exact (hf_irr Q hQ).ne_zero (e.injective (hQ0.trans (map_zero e).symm)), Multiset.map_map]
      rfl
    rw [← show e f.prod * e uP = e P by simpa [f] using congrArg e huP,
      natDegree_mul (fun h0 ↦ hP_ne (by rw [← huP, e.injective (h0.trans (map_zero e).symm),
        zero_mul])) (fun h0 ↦ uP.ne_zero (e.injective (h0.trans (map_zero e).symm)))]
    exact (h1.trans h2.le).trans (Nat.le_add_right _ _)
  have hsum_dY : ∑ Q ∈ F, Q.natDegree < L₀ := lt_of_le_of_lt (hdeg_hom (RingEquiv.refl _)) hPy
  have hsum_dX : ∑ Q ∈ F, (swap Q).natDegree < K₀ := by
    have h := hdeg_hom (swap (R := K)); change ∑ Q ∈ F, (swap Q).natDegree ≤ (swap P).natDegree at h
    have := (swap_natDegree_le_iff P (K₀ - 1)).mpr fun j ↦ Nat.le_sub_one_of_lt (hPx j); omega
  have hcover : (m₁ : ℝ) * (m₂ : ℝ) ≤ ∑ Q ∈ F, (Z Q : ℝ) := by
    have hnat : m₁ * m₂ ≤ ∑ Q ∈ F, Z Q := by
      refine (le_of_eq (by simp [A₁, A₂, m₁, m₂] : m₁ * m₂ = ∑ _v ∈ A₁, ∑ _u ∈ A₂, (1 : ℕ))).trans
        ((sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ ?_).trans_eq (by
          simp_rw [Z, gzc]; rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]))
      have := mem_range.mp (mem_product.mp hv).1; have := mem_range.mp (mem_product.mp hv).2
      have := mem_range.mp (mem_product.mp hu).1; have := mem_range.mp (mem_product.mp hu).2
      have hmul : (f.prod * ↑uP).evalEval (((v.1 + u.1) * b₂ + (v.2 + u.2) * b₁ : ℕ) : K)
          (α₁ ^ (v.1 + u.1) * α₂ ^ (v.2 + u.2)) = 0 := huP ▸ hvan _ (by omega) _ (by omega)
      rw [evalEval_mul] at hmul
      have h0 := (mul_eq_zero.mp hmul).resolve_right (uP.isUnit.map (evalEvalRingHom _ _)).ne_zero
      rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at h0
      obtain ⟨Q, hQ, hQ0⟩ := Multiset.mem_map.mp h0
      exact (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hQ0 h] : 1 ≤ _).trans
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) (Multiset.mem_toFinset.mpr hQ))
    exact_mod_cast hnat
  let dX (Q : P2 K) : ℝ := (swap Q).natDegree; let dY (Q : P2 K) : ℝ := Q.natDegree
  set M₁ : ℝ := (m₁ : ℝ); set M₂ : ℝ := (m₂ : ℝ)
  have hpt (Q : P2 K) (hQF : Q ∈ F) : (Z Q : ℝ) ≤ dY Q * (M₁ * M₂ / (4 * (L₀ : ℝ))) + dX Q * (M₁ *
    M₂ / (4 * (K₀ : ℝ))) + dX Q * M₂ + M₁ * Real.sqrt (2 * M₂) * Real.sqrt (dX Q * dY Q) := by
    have hirr := hf_irr Q (Multiset.mem_toFinset.mp hQF)
    have hnn : 0 ≤ dY Q * (M₁ * M₂ / (4 * (L₀ : ℝ))) ∧ 0 ≤ dX Q * (M₁ * M₂ / (4 * (K₀ : ℝ))) ∧
        0 ≤ dX Q * M₂ ∧ 0 ≤ M₁ * Real.sqrt (2 * M₂) * Real.sqrt (dX Q * dY Q) :=
      ⟨by positivity, by positivity, by positivity, by positivity⟩
    by_cases hQ0 : Q.coeff 0 = 0
    · obtain ⟨u0, hu0⟩ := irreducible_X.associated_of_dvd hirr (X_dvd_iff.mpr hQ0)
      have hZc0 : Z Q = 0 := sum_eq_zero fun v _ ↦ sum_eq_zero fun u _ ↦
        ite_eq_right_iff.mpr fun hev ↦ by
          rw [gev, ← hu0, evalEval_mul, evalEval_X] at hev
          exact absurd hev (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα₁) (pow_ne_zero _ hα₂))
            (u0.isUnit.map (evalEvalRingHom _ _)).ne_zero)
      rw [hZc0, Nat.cast_zero]; linarith
    · by_cases hQx0 : (swap Q).natDegree = 0
      · linarith [zero_count_type2 hα₁ hα₂ b₁ b₂ hNR R₁ R₂ S₁ S₂ hL₀ hR₂_L hirr.ne_zero hQx0]
      · by_cases hQy0 : Q.natDegree = 0
        · linarith [zero_count_type3 α₁ α₂ hb₁ hb₂ hcop R₂ S₂ hK₀ hRS₁_K hmax hirr.ne_zero hQy0]
        · have h4 := zero_count_type4 hα₁ hα₂ (b₂ := b₂) hb₁ hCase R₁ R₂ S₁ S₂ hirr hQ0
            (Nat.pos_of_ne_zero hQx0) (Nat.pos_of_ne_zero hQy0)
          have : M₂ ≤ dX Q * M₂ := le_mul_of_one_le_left (by positivity)
            (by dsimp [dX]; exact_mod_cast Nat.pos_of_ne_zero hQx0)
          rw [mul_assoc (2 * M₂), Real.sqrt_mul (by positivity)] at h4; linarith
  have hsqrt_sum : ∑ Q ∈ F, Real.sqrt (dX Q * dY Q) ≤ Real.sqrt ((K₀ : ℝ) * (L₀ : ℝ)) :=
    Real.le_sqrt_of_sq_le <| by
      rw [show (∑ Q ∈ F, Real.sqrt (dX Q * dY Q)) = ∑ Q ∈ F, Real.sqrt (dX Q) * Real.sqrt (dY Q)
        from sum_congr rfl fun _ _ ↦ Real.sqrt_mul (by positivity) _]
      refine (sum_mul_sq_le_sq_mul_sq F _ _).trans ?_
      simp_rw [dX, dY, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast hsum_dX.le) (by exact_mod_cast hsum_dY.le)
        (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hsqrt_m2 : Real.sqrt (2 * M₂) * Real.sqrt ((K₀ : ℝ) * (L₀ : ℝ)) ≤ (1 / 4 : ℝ) * M₂ := by
    rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [(by dsimp [M₂]; exact_mod_cast hRS₂.le : (36 * K₀ * L₀ : ℝ) ≤ M₂),
      show 0 ≤ M₂ by positivity]
  have hS4 : ∑ Q ∈ F, (Z Q : ℝ) ≤ (1 / 4 : ℝ) * M₁ * M₂ + (1 / 4 : ℝ) * M₁ * M₂ + (K₀ : ℝ) * M₂ +
      M₁ * (Real.sqrt (2 * M₂) * Real.sqrt ((K₀ : ℝ) * (L₀ : ℝ))) := by
    have h1 := sum_le_sum hpt; simp only [sum_add_distrib, ← sum_mul, ← mul_sum, mul_assoc] at h1
    have h2 := h1.trans (show _ ≤ (L₀ : ℝ) * (M₁ * M₂ / (4 * (L₀ : ℝ))) + (K₀ : ℝ) * (M₁ * M₂ / (4
      * (K₀ : ℝ))) + (K₀ : ℝ) * M₂ + M₁ * (Real.sqrt (2 * M₂) * Real.sqrt ((K₀ : ℝ) * (L₀ : ℝ))) by
      have : ∑ Q ∈ F, dY Q ≤ L₀ := (by dsimp [dY]; exact_mod_cast hsum_dY.le)
      have : ∑ Q ∈ F, dX Q ≤ K₀ := (by dsimp [dX]; exact_mod_cast hsum_dX.le); gcongr)
    rwa [show (L₀ : ℝ) * (M₁ * M₂ / (4 * (L₀ : ℝ))) = (1 / 4 : ℝ) * M₁ * M₂ by
          field_simp [show (L₀ : ℝ) ≠ 0 by positivity],
        show (K₀ : ℝ) * (M₁ * M₂ / (4 * (K₀ : ℝ))) = (1 / 4 : ℝ) * M₁ * M₂ by
          field_simp [show (K₀ : ℝ) ≠ 0 by positivity]] at h2
  have : (8 * K₀ : ℝ) ≤ M₁ := (by dsimp [M₁]; exact_mod_cast hRS₁_K.le)
  have : 0 < M₁ * M₂ := (by dsimp [M₁, M₂]; exact_mod_cast (by nlinarith : 0 < m₁ * m₂))
  nlinarith [mul_le_mul_of_nonneg_left hsqrt_m2 (by positivity : 0 ≤ M₁), show 0 ≤ M₂ by positivity]
/-- Unipotent reduction: replacing `Nat.choose (x j) k` by `x j ^ k / k!` preserves `det`. -/
theorem det_choose_eq_det_pow_div_factorial {F : Type*} [Field F] [CharZero F] {K₀ L₀ : ℕ} (x : Fin
    (K₀ * L₀) → ℕ) (c : Fin L₀ → Fin (K₀ * L₀) → F) : (Matrix.of fun (i j : Fin (K₀ * L₀)) ↦
    (Nat.choose (x j) (finProdFinEquiv.symm i).1.1 : F) * c (finProdFinEquiv.symm i).2 j).det =
    (Matrix.of fun (i j : Fin (K₀ * L₀)) ↦ ((x j : F) ^ (finProdFinEquiv.symm i).1.1 /
    ((finProdFinEquiv.symm i).1.1.factorial : F)) * c (finProdFinEquiv.symm i).2 j).det := by
  let idx : Fin (K₀ * L₀) → ℕ × ℕ := fun i ↦ ((eS i).1.1, (eS i).2.1)
  have hinv_ne : ∀ k : ℕ, ((k.factorial : F))⁻¹ ≠ 0 := fun k ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  let P : ℕ → F[X] := fun k ↦ C ((k.factorial : F))⁻¹ * descPochhammer F k
  let Q : ℕ → F[X] := fun k ↦ C ((k.factorial : F))⁻¹ * X ^ k
  have hP_lc : ∀ k, (P k).leadingCoeff = ((k.factorial : F))⁻¹ := fun k ↦ by
    rw [leadingCoeff_mul, leadingCoeff_C, (monic_descPochhammer F k).leadingCoeff, mul_one]
  have hQ_lc : ∀ k, (Q k).leadingCoeff = ((k.factorial : F))⁻¹ := fun k ↦ by
    rw [leadingCoeff_mul, leadingCoeff_C, (monic_X_pow k).leadingCoeff, mul_one]
  have hdet := LaurentAnalytic.det_eq_of_same_leadingCoeff (idx := idx)
    (fun _ _ h ↦ finProdFinEquiv.symm.injective
      (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))
    (fun i k' hk' ↦ ⟨finProdFinEquiv (⟨k', lt_of_le_of_lt hk' (eS i).1.2⟩,
      (eS i).2), by simp only [idx, Equiv.symm_apply_apply]⟩)
    (fun k ↦ by rw [natDegree_C_mul (hinv_ne k), descPochhammer_natDegree])
    (fun k ↦ by rw [natDegree_C_mul (hinv_ne k), natDegree_X_pow])
    (fun k ↦ (hP_lc k).trans (hQ_lc k).symm) (fun k ↦ (hP_lc k).symm ▸ hinv_ne k)
    (fun j ↦ (x j : F)) (fun l j ↦ if hl : l < L₀ then c ⟨l, hl⟩ j else 0)
  convert hdet using 2 <;> (ext i j; simp only [Matrix.of_apply, idx, P, Q, eval_mul, eval_C,
    eval_pow, eval_X, (eS i).2.2, ↓reduceDIte, Fin.eta, div_eq_inv_mul])
  rw [Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]
private lemma coeff_sum_monomial_fin {R' : Type*} [Semiring R'] {n : ℕ} (g : Fin n → R') (j : ℕ) :
    (∑ i : Fin n, monomial i.1 (g i)).coeff j = if hj : j < n then g ⟨j, hj⟩ else 0 := by
  change (lcoeff R' j) _ = _; rw [map_sum]
  simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply]; split_ifs with hj
  · rw [sum_eq_single ⟨j, hj⟩ (fun _ _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi)
      (fun h ↦ absurd (mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.2) hj
private lemma natDegree_sum_monomial_lt {R' : Type*} [Semiring R'] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → R') : (∑ i : Fin n, monomial i.1 (g i)).natDegree < n := by
  have := natDegree_le_iff_coeff_eq_zero (p := ∑ i : Fin n, monomial i.1 (g i)) (n := n - 1) |>.mpr
    fun j hj ↦ by rw [coeff_sum_monomial_fin, dite_eq_right_iff.mpr fun _ ↦ by omega]
  omega
private noncomputable def laurentMat {K₀ L₀ R S : ℕ} (α₁ α₂ : K) (b₁ b₂ : ℕ)
    (col : Fin (K₀ * L₀) → Fin R × Fin S) : Matrix (Fin (K₀ * L₀)) (Fin (K₀ * L₀)) K :=
  Matrix.of fun i j ↦ (Nat.choose ((col j).1.1 * b₂ + (col j).2.1 * b₁) (eS i).1.1 : K) * α₁ ^
    ((eS i).2.1 * (col j).1.1) * α₂ ^ ((eS i).2.1 * (col j).2.1)
/-- Existence of a nonsingular `(K₀ * L₀) × (K₀ * L₀)` Laurent interpolation minor over `K`. -/
theorem exists_nonsingular_laurent_minor [CharZero K] {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hcop : Nat.Coprime b₁ b₂) (hCase : (∀ m n : ℤ, α₁ ^ m
    * α₂ ^ n = 1 → m = 0 ∧ n = 0) ∨ ((∀ m : ℤ, m ≠ 0 → α₁ ^ m ≠ 1) ∧ α₂ ^ 2 = 1)) {K₀ L₀ R₁ R₂ S₁ S₂
    : ℕ} (hK₀ : 1 ≤ K₀) (hL₀ : 1 ≤ L₀) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂)
    (hRS₂ : 36 * K₀ * L₀ < R₂ * S₂) (hRS₁_K : 8 * K₀ < R₁ * S₁) (hmax : 8 * K₀ < max (S₁ * b₁)
    (R₁ * b₂)) (hR₂_L : 4 * L₀ < R₂) : ∃ col : Fin (K₀ * L₀) → Fin (R₁ + R₂ - 1) × Fin (S₁ + S₂ -
    1), Function.Injective col ∧ (Matrix.of fun (i j : Fin (K₀ * L₀)) ↦ (Nat.choose ((col j).1.1 *
    b₂ + (col j).2.1 * b₁) (finProdFinEquiv.symm i).1.1 : K) * α₁ ^ ((finProdFinEquiv.symm i).2.1 *
    (col j).1.1) * α₂ ^ ((finProdFinEquiv.symm i).2.1 * (col j).2.1)).det ≠ 0 := by
  set R := R₁ + R₂ - 1; set S := S₁ + S₂ - 1; set N := K₀ * L₀
  let A : Matrix (Fin N) (Fin R × Fin S) K := Matrix.of fun i rs ↦ (((rs.1.1 * b₂ + rs.2.1 * b₁ :
    ℕ) : K) ^ (eS i).1.1) * α₁ ^ ((eS i).2.1 * rs.1.1) * α₂ ^ ((eS i).2.1 * rs.2.1)
  have hker_tr : LinearMap.ker Aᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    let fL (l : Fin L₀) : K[X] := ∑ k : Fin K₀, monomial k.1 (w (finProdFinEquiv (k, l)))
    let P : P2 K := ∑ l : Fin L₀, monomial l.1 (fL l)
    have hP0 := laurent_zero_estimate hα₁ hα₂ hb₁ hb₂ hcop hCase hK₀ hL₀ hR₁ hR₂ hS₁ hS₂ hRS₂
      hRS₁_K hmax hR₂_L (P := P) (fun j ↦ by
        rw [show P.coeff j = _ from coeff_sum_monomial_fin fL j]; split_ifs
        · exact natDegree_sum_monomial_lt hK₀ _
        · rw [natDegree_zero]; omega)
      (natDegree_sum_monomial_lt hL₀ fL) (fun r hr s hs ↦ by
        have h1 := congrFun (LinearMap.mem_ker.mp hw) ((⟨r, hr⟩ : Fin R), (⟨s, hs⟩ : Fin S))
        change ∑ i : Fin N, A i (⟨r, hr⟩, ⟨s, hs⟩) * w i = 0 at h1
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right] at h1
        rw [show P = ∑ l : Fin L₀, monomial l.1 (fL l) from rfl, evalEval_finsetSum, ← h1]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
        change (evalRingHom _ (fL l)) * _ = _; rw [show fL l = _ from rfl, map_sum, sum_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        simp only [coe_evalRingHom, eval_monomial, A, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r l.1, mul_comm s l.1]; ring)
    funext i; obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h1 : (P.coeff l.1).coeff k.1 = 0 := by simp [hP0]
    rw [show P.coeff l.1 = _ from coeff_sum_monomial_fin fL l.1] at h1; simp only [l.2, ↓reduceDIte]
      at h1; rw [show (fL l).coeff k.1 = _ from coeff_sum_monomial_fin _ k.1] at h1
    simpa [k.2] using h1
  have hspan : Submodule.span K (Set.range fun j : Fin R × Fin S ↦ fun i : Fin N ↦ A i j) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [show Submodule.span K (Set.range fun j : Fin R × Fin S ↦ fun i : Fin N ↦ A i j) =
        LinearMap.range A.mulVecLin from (Matrix.range_mulVecLin A).symm,
        Module.finrank_fin_fun]; change A.rank = N; rw [← Matrix.rank_transpose]
      have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
      rwa [hker_tr, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent K
    (Set.range fun j : Fin R × Fin S ↦ fun i : Fin N ↦ A i j)
  let _ : Fintype I := ((Set.finite_range _).subset hI_sub).fintype
  let b : Module.Basis I K (Fin N → K) := Module.Basis.mk hI_ind (by
    rw [top_le_iff, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span]; exact hspan)
  let eI : Fin N ≃ I := (Fintype.equivFinOfCardEq (by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm)).symm
  choose col hcol using fun j : Fin N ↦ hI_sub (eI j).2
  let M_pow : Matrix (Fin N) (Fin N) K := Matrix.of fun i j ↦ A i (col j)
  have hM_pow_det : M_pow.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M_pow).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (by
      rw [show M_pow.col = fun j ↦ b (eI j) by
        funext j i; simpa [b, M_pow] using congrFun (hcol j) i]
      exact b.linearIndependent.comp eI eI.injective))).ne_zero
  refine ⟨col, fun j₁ j₂ h12 ↦ eI.injective (Subtype.ext (by rw [← hcol j₁, ← hcol j₂, h12])), ?_⟩
  change (laurentMat α₁ α₂ b₁ b₂ col).det ≠ 0
  rw [show (laurentMat α₁ α₂ b₁ b₂ col).det = (Matrix.diagonal (fun i : Fin N ↦
      ((eS i).1.1.factorial : K)⁻¹) * M_pow).det from
    (congrArg Matrix.det (by ext i j; simp [laurentMat, mul_assoc])).trans
    ((det_choose_eq_det_pow_div_factorial (F := K) (K₀ := K₀) (L₀ := L₀)
        (fun j ↦ (col j).1.1 * b₂ + (col j).2.1 * b₁)
        (fun l j ↦ α₁ ^ (l.1 * (col j).1.1) * α₂ ^ (l.1 * (col j).2.1))).trans
      (congrArg Matrix.det (by ext i j; simp [M_pow, A, Matrix.diagonal_mul, div_eq_inv_mul,
        mul_assoc]))), Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hM_pow_det
end BezoutAndZeroEstimate

section AnalyticVanishingAndSchwarz
open Finset
private lemma sum_ge_choose_two_of_card {T : Finset ℕ} :
    T.card * (T.card - 1) / 2 ≤ ∑ a ∈ T, a := by
  let e := T.orderEmbOfFin rfl; have he : ∀ i : Fin T.card, i.1 ≤ e i := fun ⟨k, hk⟩ ↦
    Nat.rec (fun _ ↦ Nat.zero_le _) (fun m ih h ↦ Nat.succ_le_of_lt ((ih (by omega)).trans_lt
      (e.strictMono (show (⟨m, by omega⟩ : Fin T.card) < ⟨m + 1, h⟩ from by simp)))) k hk
  rw [← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x)]
  refine (sum_le_sum fun i _ ↦ he i).trans_eq ?_
  have him : univ.image (fun i : Fin T.card ↦ e i) = T := by ext a; simp [e]
  conv_rhs => rw [← him]
  exact (sum_image (f := id) fun _ _ _ _ h ↦ e.injective h).symm
private lemma det_eq_sum_perm_row {N : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin N) (Fin N) R) :
    M.det = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : R) * ∏ i : Fin N, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  exact sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
private lemma analyticAt_det_partial {N : ℕ} (I : Finset (Fin N)) (E : Fin N → Fin N → ℂ) (g : Fin
    N → ℂ → ℂ) (hg : ∀ i z, AnalyticAt ℂ (g i) z) (x : Fin N → ℂ) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ
    ↦ (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (w * x j)).det) z := by
  rw [show (fun w : ℂ ↦ (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (w * x j)).det) =
    fun w ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, if i ∈ I then E i (σ
    i) else g i (w * x (σ i)) from funext fun w ↦ det_eq_sum_perm_row _]
  refine analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul (analyticAt_fun_prod _ fun i _ ↦ ?_)
  by_cases hi : i ∈ I <;> simp only [hi, ↓reduceIte]
  · exact analyticAt_const
  · exact (hg i (z * x (σ i))).comp (f := fun w ↦ w * x (σ i)) (analyticAt_id.mul analyticAt_const)
/-- Partial-row Vandermonde vanishing order of `det M_I(z)` at `z = 0`. -/
theorem natCast_le_analyticOrderAt_det_partial_exp {N : ℕ} (I : Finset (Fin N))
    (E : Fin N → Fin N → ℂ) (g : Fin N → ℂ → ℂ) (hg : ∀ i z, AnalyticAt ℂ (g i) z) (x : Fin N → ℂ) :
    (((N - I.card) * (N - I.card - 1) / 2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦
      (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (z * x j)).det) 0 := by
  have hcomp (i j : Fin N) (z : ℂ) : AnalyticAt ℂ (fun w ↦ g i (w * x j)) z :=
    (hg i (z * x j)).comp (f := fun w ↦ w * x j) (analyticAt_id.mul analyticAt_const)
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_det_partial I E g hg x 0)]
  intro m hm; have hcd (σ : Equiv.Perm (Fin N)) :
      ContDiffAt ℂ m (fun z ↦ ∏ i ∈ Iᶜ, g i (z * x (σ i))) 0 :=
    (analyticAt_fun_prod Iᶜ fun i _ ↦ hcomp i (σ i) 0).contDiffAt
  rw [show (fun z : ℂ ↦ (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (z * x j)).det) =
      ∑ σ : Equiv.Perm (Fin N), fun z ↦ ((Equiv.Perm.sign σ : ℂ) * ∏ i ∈ I, E i (σ i)) *
        ∏ i ∈ Iᶜ, g i (z * x (σ i)) by
      funext z; rw [Finset.sum_apply, det_eq_sum_perm_row]; refine sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc, ← prod_mul_prod_compl I]; congr 2
      · exact prod_congr rfl fun i hi ↦ by simp [hi]
      · exact prod_congr rfl fun i hi ↦ by simp [mem_compl.mp hi],
    iteratedDeriv_sum fun σ _ ↦ contDiffAt_const.mul (hcd σ)]
  simp_rw [show ∀ σ : Equiv.Perm (Fin N), iteratedDeriv m (fun z ↦ ((Equiv.Perm.sign σ : ℂ) * ∏ i ∈
    I, E i (σ i)) * ∏ i ∈ Iᶜ, g i (z * x (σ i))) 0 = ∑ l ∈ Iᶜ.piAntidiag m, ((Nat.multinomial Iᶜ l
    : ℂ) * ∏ i ∈ Iᶜ, iteratedDeriv (l i) (g i) 0) * ((Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, if i ∈
    I then E i (σ i) else x (σ i) ^ l i) from fun σ ↦ by
      rw [iteratedDeriv_const_mul _ (hcd σ), iteratedDeriv_finset_prod_of_iteratedDifferentiableAt
        (s := Iᶜ) (fun i _ ↦ (hcomp i (σ i) 0).contDiffAt.iteratedDifferentiableAt), mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      have hpeq : ∏ i ∈ Iᶜ, iteratedDeriv (l i) (fun w ↦ g i (w * x (σ i))) 0 =
          (∏ i ∈ Iᶜ, x (σ i) ^ l i) * (∏ i ∈ Iᶜ, iteratedDeriv (l i) (g i) 0) := by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
        rw [show (fun w ↦ g i (w * x (σ i))) = fun w ↦ g i (x (σ i) * w) by funext w; rw [mul_comm],
          iteratedDeriv_comp_const_mul ((AnalyticOnNhd.contDiff fun z _ ↦ hg i z).of_le le_top)
            (x (σ i))]; simp only [mul_zero]
      rw [hpeq, ← prod_mul_prod_compl I, show ∏ i ∈ I, (if i ∈ I then E i (σ i) else x (σ i) ^ l i)
          = ∏ i ∈ I, E i (σ i) from prod_congr rfl fun i hi ↦ by simp [hi],
        show ∏ i ∈ Iᶜ, (if i ∈ I then E i (σ i) else x (σ i) ^ l i) = ∏ i ∈ Iᶜ, x (σ i) ^ l i from
          prod_congr rfl fun i hi ↦ by simp [mem_compl.mp hi]]; ring]
  rw [sum_comm]; refine sum_eq_zero fun l hl ↦ ?_; rw [← mul_sum]
  let Nd : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if i ∈ I then E i j else x j ^ l i
  rw [show ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N,
      if i ∈ I then E i (σ i) else x (σ i) ^ l i) = Nd.det from (det_eq_sum_perm_row Nd).symm]
  have hni : ¬ Set.InjOn l (↑(Iᶜ) : Set (Fin N)) := fun hinj ↦ by
    have hge := sum_ge_choose_two_of_card (T := Iᶜ.image l)
    rw [card_image_of_injOn hinj, card_compl, Fintype.card_fin,
      sum_image fun _ ha _ hb h ↦ hinj ha hb h, (mem_piAntidiag.mp hl).1] at hge; omega
  rw [Set.InjOn] at hni; push Not at hni; obtain ⟨i₁, hi₁, i₂, hi₂, hl_eq, hne⟩ := hni
  rw [Matrix.det_zero_of_row_eq hne (by funext j; simp [Nd, mem_compl.mp hi₁, mem_compl.mp hi₂,
    hl_eq]), mul_zero]
private lemma det_add_eq_sum_finset {N : ℕ} {R : Type*} [CommRing R]
    (U V : Matrix (Fin N) (Fin N) R) : (U + V).det =
      ∑ I : Finset (Fin N), (Matrix.of fun i j ↦ if i ∈ I then V i j else U i j).det := by
  rw [det_eq_sum_perm_row (U + V), show ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : R) * ∏ i :
    Fin N, (U + V) i (σ i) = ∑ σ : Equiv.Perm (Fin N), ∑ I : Finset (Fin N), (Equiv.Perm.sign σ :
    R) * ∏ i : Fin N, if i ∈ I then V i (σ i) else U i (σ i) from sum_congr rfl fun σ _ ↦ by
        have hadd := prod_add (fun i ↦ V i (σ i)) (fun i ↦ U i (σ i)) univ
        rw [powerset_univ] at hadd; rw [show ∏ i : Fin N, (U + V) i (σ i) = ∏ i : Fin N,
          (V i (σ i) + U i (σ i)) from prod_congr rfl fun _ _ ↦ add_comm _ _, hadd, mul_sum]
        refine sum_congr rfl fun I _ ↦ congrArg _ ?_
        rw [prod_ite, filter_mem_eq_inter, univ_inter]
        exact congrArg _ (prod_congr (by ext; simp) fun _ _ ↦ rfl), sum_comm]
  exact sum_congr rfl fun I _ ↦
    (det_eq_sum_perm_row (Matrix.of fun i j ↦ if i ∈ I then V i j else U i j)).symm
/-- Schwarz multilinear perturbation upper bound on `‖(A(1) + E).det‖`. -/
theorem norm_det_add_le_of_schwarz_perturbation {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ → ℂ) (hg : ∀ i z, AnalyticAt ℂ (g i) z) (x : Fin N → ℂ) (B : Fin N → ℝ)
    (hB : ∀ i, 0 ≤ B i) {ρ ε : ℝ} (hρ : 1 < ρ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ ρ ^ (-(N : ℝ)))
    (hA_bd : ∀ i j, ∀ w : ℂ, ‖w‖ = ρ → ‖g i (w * x j)‖ ≤ B i) (hE_bd : ∀ i j, ‖E i j‖ ≤ ε * B i) :
    ‖((Matrix.of fun i j : Fin N ↦ g i (x j)) + E).det‖ ≤
      (2 : ℝ) ^ N * (N.factorial : ℝ) * ρ ^ (-((N * (N - 1) / 2 : ℕ) : ℝ)) * ∏ i : Fin N, B i := by
  have hρ_pos : 0 < ρ := by linarith
  rw [det_add_eq_sum_finset]; simp only [Matrix.of_apply]
  refine (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ (N.factorial : ℝ) *
    ρ ^ (-((N * (N - 1) / 2 : ℕ) : ℝ)) * ∏ i, B i) fun I _ ↦ ?_).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]; ring)
  let F : ℂ → ℂ := fun z ↦ (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (z * x j)).det
  rw [show (Matrix.of fun i j : Fin N ↦ if i ∈ I then E i j else g i (x j)).det = F 1 by simp [F]]
  set M_sup : ℝ := (N.factorial : ℝ) * ε ^ I.card * ∏ i : Fin N, B i
  have hbd_sph (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) ρ) : ‖F w‖ ≤ M_sup := by
    rw [Metric.mem_sphere, dist_zero_right] at hw; dsimp only [F]; rw [det_eq_sum_perm_row]
    simp only [Matrix.of_apply]
    refine (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ ε ^ I.card * ∏ i, B i)
      fun σ _ ↦ ?_).trans_eq (by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        dsimp [M_sup]; ring)
    rw [norm_mul, norm_prod, show ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [*], one_mul, ← prod_mul_prod_compl I,
      ← prod_mul_prod_compl I, ← mul_assoc]
    refine mul_le_mul ((prod_le_prod₀ (g := fun i ↦ ε * B i) (fun _ _ ↦ norm_nonneg _) fun i hi ↦
        by simp only [hi, ↓reduceIte]; exact hE_bd i (σ i)).trans_eq
        (by rw [prod_mul_distrib, prod_const]))
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ by
        simp only [mem_compl.mp hi, ↓reduceIte]; exact hA_bd i (σ i) w hw)
      (prod_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (pow_nonneg hε_nn _) (prod_nonneg fun i _ ↦ hB i))
  have hschw := TauCeti.norm_le_mul_prod_div_pow (c := (0 : ℂ)) (T := ρ) (M := M_sup) (s := {0})
    (k := fun _ ↦ (N - I.card) * (N - I.card - 1) / 2) (z := (1 : ℂ))
    (fun z _ ↦ analyticAt_det_partial I E g hg x z) (fun w hw ↦ by
      rw [mem_singleton.mp hw]; exact natCast_le_analyticOrderAt_det_partial_exp I E g hg x)
    (by simp [Metric.mem_ball, hρ_pos]) hbd_sph (by simp [Metric.mem_closedBall, hρ.le])
  simp only [prod_singleton, sub_zero, norm_one, norm_zero] at hschw
  have hexp_ge : N * (N - 1) / 2 ≤ N * I.card + (N - I.card) * (N - I.card - 1) / 2 := by
    have ht : I.card ≤ N := by simpa using I.card_le_univ
    set t := I.card; have : 2 * (N * t) + (N - t) * (N - t - 1) = N * (N - 1) + t * (t + 1) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN; · simp at ht; simp [ht]
      rcases Nat.eq_zero_or_pos (N - t) with h0 | hpos
      · rw [show t = N by omega]; simp only [tsub_self, zero_tsub, mul_zero, add_zero]
        zify [hN]; nlinarith
      · zify [ht, hN, hpos]; nlinarith
    omega
  have hpow_le : ε ^ I.card * (1 / ρ) ^ ((N - I.card) * (N - I.card - 1) / 2) ≤
      ρ ^ (-((N * (N - 1) / 2 : ℕ) : ℝ)) := by
    refine (mul_le_mul (pow_le_pow_left₀ hε_nn hε_le _) (le_of_eq (by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hρ_pos.le])) (by positivity)
      (by positivity)).trans ?_
    rw [← Real.rpow_natCast (ρ ^ (-(N : ℝ))), ← Real.rpow_mul hρ_pos.le, ← Real.rpow_add hρ_pos]
    refine Real.rpow_le_rpow_of_exponent_le hρ.le ?_
    have : ((N * (N - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * I.card +
      ((N - I.card) * (N - I.card - 1) / 2 : ℕ) := (by exact_mod_cast hexp_ge); linarith
  have hB0 : 0 ≤ ∏ i : Fin N, B i := prod_nonneg fun i _ ↦ hB i
  exact (hschw.trans_eq (show _ = (N.factorial : ℝ) * (ε ^ I.card * (1 / ρ) ^ ((N - I.card) *
    (N - I.card - 1) / 2)) * ∏ i, B i by dsimp [M_sup]; ring)).trans (by gcongr)
end AnalyticVanishingAndSchwarz
section LaurentTwoLogBounds
open Real
variable {K : Type*} [Field K] [NumberField K]
/-- Explicit degree-4 constant `10 ^ 9 * D ^ 4` in Laurent's two-logarithm lower bound. -/
def laurentConst (D : ℕ) : ℝ := 10 ^ 9 * (D : ℝ) ^ 4
/-- Definition lemma for `laurentConst`. -/
theorem laurentConst_def (D : ℕ) : laurentConst D = 10 ^ 9 * (D : ℝ) ^ 4 := by rfl
/-- The Laurent degree constant vanishes at degree `0`. -/
@[simp] theorem laurentConst_zero : laurentConst 0 = 0 := by simp [laurentConst_def]
/-- Monotonicity of `laurentConst` in the field degree. -/
@[gcongr] theorem laurentConst_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    laurentConst D₁ ≤ laurentConst D₂ := by
  rw [laurentConst_def, laurentConst_def]; gcongr
/-- Logarithmic height floor `20` in Laurent's two-logarithm lower bound. -/
def laurentLogFloor : ℝ := 20
/-- Definition lemma for `laurentLogFloor`. -/
theorem laurentLogFloor_def : laurentLogFloor = 20 := by rfl
/-- Normalized coefficient size `b' = b₁ / (D * a₂) + b₂ / (D * a₁)` for a complex embedding. -/
noncomputable def laurentBPrime (σ : K →+* ℂ) (α₁ α₂ : K) (b₁ b₂ : ℕ) : ℝ := (b₁ : ℝ) /
  ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α₂) + (b₂ : ℝ) / ((Module.finrank ℚ K : ℝ) *
  modifiedLogHeight σ α₁)
/-- Definition lemma for `laurentBPrime`. -/
theorem laurentBPrime_def (σ : K →+* ℂ) (α₁ α₂ : K) (b₁ b₂ : ℕ) :
    laurentBPrime σ α₁ α₂ b₁ b₂ = (b₁ : ℝ) / ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α₂) +
      (b₂ : ℝ) / ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α₁) := by rfl
/-- `laurentBPrime` vanishes when both exponents are `0`. -/
@[simp] theorem laurentBPrime_zero_zero (σ : K →+* ℂ) (α₁ α₂ : K) :
    laurentBPrime σ α₁ α₂ 0 0 = 0 := by simp [laurentBPrime_def]
/-- Monotonicity of `laurentBPrime` in the exponents `b₁` and `b₂`. -/
@[gcongr] theorem laurentBPrime_mono (σ : K →+* ℂ) (α₁ α₂ : K) {b₁ b₁' b₂ b₂' : ℕ}
    (h₁ : b₁ ≤ b₁') (h₂ : b₂ ≤ b₂') :
    laurentBPrime σ α₁ α₂ b₁ b₂ ≤ laurentBPrime σ α₁ α₂ b₁' b₂' := by
  have := modifiedLogHeight_nonneg σ α₁; have := modifiedLogHeight_nonneg σ α₂
  rw [laurentBPrime_def, laurentBPrime_def]; gcongr
/-- Normalized coefficient size `b'` for a real embedding. -/
noncomputable def laurentBPrimeReal (σ : K →+* ℝ) (α₁ α₂ : K) (b₁ b₂ : ℕ) : ℝ := (b₁ : ℝ) /
  ((Module.finrank ℚ K : ℝ) * modifiedLogHeightReal σ α₂) + (b₂ : ℝ) / ((Module.finrank ℚ K : ℝ) *
  modifiedLogHeightReal σ α₁)
/-- Definition lemma for `laurentBPrimeReal`. -/
theorem laurentBPrimeReal_def (σ : K →+* ℝ) (α₁ α₂ : K) (b₁ b₂ : ℕ) :
    laurentBPrimeReal σ α₁ α₂ b₁ b₂ = (b₁ : ℝ) / ((Module.finrank ℚ K : ℝ) *
      modifiedLogHeightReal σ α₂) + (b₂ : ℝ) / ((Module.finrank ℚ K : ℝ) *
        modifiedLogHeightReal σ α₁) := by rfl
/-- `laurentBPrimeReal` vanishes when both exponents are `0`. -/
@[simp] theorem laurentBPrimeReal_zero_zero (σ : K →+* ℝ) (α₁ α₂ : K) :
    laurentBPrimeReal σ α₁ α₂ 0 0 = 0 := by simp [laurentBPrimeReal_def]
/-- Monotonicity of `laurentBPrimeReal` in the exponents `b₁` and `b₂`. -/
@[gcongr] theorem laurentBPrimeReal_mono (σ : K →+* ℝ) (α₁ α₂ : K) {b₁ b₁' b₂ b₂' : ℕ}
    (h₁ : b₁ ≤ b₁') (h₂ : b₂ ≤ b₂') :
    laurentBPrimeReal σ α₁ α₂ b₁ b₂ ≤ laurentBPrimeReal σ α₁ α₂ b₁' b₂' := by
  have := modifiedLogHeightReal_nonneg σ α₁; have := modifiedLogHeightReal_nonneg σ α₂
  rw [laurentBPrimeReal_def, laurentBPrimeReal_def]; gcongr
private noncomputable abbrev Bnd (σ : K →+* ℂ) (α₁ α₂ : K) (H : ℝ) : ℝ := -(laurentConst
    (Module.finrank ℚ K)) * modifiedLogHeight σ α₁ * modifiedLogHeight σ α₂ * H ^ 2
private lemma choose_le_pow_div_fact (x k : ℕ) : (Nat.choose x k : ℝ) ≤ (x : ℝ) ^ k / k.factorial :=
  (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr (by exact_mod_cast (by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow x k :
      Nat.choose x k * k.factorial ≤ x ^ k))
private lemma log_fact_le (N : ℕ) : log (N.factorial : ℝ) ≤ (N : ℝ) * log (N : ℝ) := by
  simpa [log_pow] using log_le_log (by exact_mod_cast Nat.factorial_pos N)
    (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
private lemma pow_div_fact_le_exp {X lam : ℝ} {K₀ k : ℕ} (hX : 0 ≤ X) (hlam1 : 1 ≤ lam) (hk : k ≤
    K₀) (hXK : X ≤ lam * (K₀ : ℝ)) : X ^ k / k.factorial ≤ exp ((K₀ : ℝ) * (1 + log lam)) := by
  refine (by gcongr : _ ≤ (lam * (K₀ : ℝ)) ^ k / k.factorial).trans ?_; rw [mul_pow, mul_div_assoc]
  refine (mul_le_mul (pow_le_pow_right₀ hlam1 hk) (pow_div_factorial_le_exp (K₀ : ℝ) (by positivity)
    k) (by positivity) (by positivity)).trans_eq ?_
  rw [show lam ^ K₀ = exp (log lam) ^ K₀ by rw [exp_log (by linarith)], ← exp_nat_mul,
    ← exp_add]; congr 1; ring
private lemma small_bprime_bd (σ : K →+* ℂ) {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {l₁ l₂ : ℂ}
    (hl₁ : Complex.exp l₁ = σ α₁) (hl₂ : Complex.exp l₂ = σ α₂) {b₁ b₂ : ℕ} (hne : α₁ ^ (-(b₁ : ℤ))
    * α₂ ^ (b₂ : ℤ) ≠ 1) {H : ℝ} (hH20 : 20 ≤ H) (hΛ_lt : ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ < 1)
    (hsm : laurentBPrime σ α₁ α₂ b₁ b₂ ≤ 2000) : Bnd σ α₁ α₂ H ≤ log ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖
    := by
  set d : ℝ := (Module.finrank ℚ K : ℝ); set a₁ := modifiedLogHeight σ α₁
  set a₂ := modifiedLogHeight σ α₂; have hd1 : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have ha₁ := modifiedLogHeight_pos σ α₁; have ha₂ := modifiedLogHeight_pos σ α₂
  have hd2a : 1 ≤ d ^ 2 * a₁ * a₂ := by
    nlinarith [one_le_finrank_mul_modifiedLogHeight σ α₁, one_le_finrank_mul_modifiedLogHeight σ α₂]
  have hliou := liouville_prod_zpow_sub_one_ge σ ![α₁, α₂] ![-(b₁ : ℤ), (b₂ : ℤ)]
    (fun i ↦ by fin_cases i <;> assumption) (by simpa [Fin.prod_univ_two] using hne)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.natAbs_neg, Int.natAbs_natCast] at hliou
  rw [show σ α₁ ^ (-(b₁ : ℤ)) * σ α₂ ^ (b₂ : ℤ) = Complex.exp ((b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁) by
    rw [← hl₁, ← hl₂, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring] at hliou
  have hlog_ge : -d * (log 2 + (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) - log 2 ≤
      log ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ := by
    rw [← log_exp (-d * (log 2 + (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) - log 2)]
    refine log_le_log (exp_pos _) ?_; rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]
    have := absLogHeight₁_le_modifiedLogHeight σ α₁; have := absLogHeight₁_le_modifiedLogHeight σ α₂
    have := exp_le_exp.mpr (by nlinarith [show (b₁ : ℝ) * NumberField.absLogHeight₁ α₁ +
      (b₂ : ℝ) * NumberField.absLogHeight₁ α₂ ≤ (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂ by gcongr] :
      -d * (log 2 + (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) ≤ -d * (log 2 +
        ((b₁ : ℝ) * NumberField.absLogHeight₁ α₁ + (b₂ : ℝ) * NumberField.absLogHeight₁ α₂)))
    linarith [norm_cexp_sub_one_le_two_mul_norm hΛ_lt.le]
  have hba : (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂ ≤ 2000 * d * a₁ * a₂ := by
    rw [laurentBPrime_def] at hsm; rw [show (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂ =
      ((b₁ : ℝ) / (d * a₂) + (b₂ : ℝ) / (d * a₁)) * (d * a₁ * a₂) by
      dsimp [a₁, a₂]; field_simp [(by positivity : d ≠ 0), ha₁.ne', ha₂.ne']]
    exact (mul_le_mul_of_nonneg_right hsm (by positivity)).trans_eq (by ring)
  rw [Bnd, laurentConst_def]; have : d ^ 2 ≤ d ^ 4 := by nlinarith [sq_nonneg (d - 1)]
  have : d ^ 3 ≤ d ^ 4 := by nlinarith [sq_nonneg d]
  nlinarith [show d * ((b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) ≤ 2000 * (d ^ 2 * a₁ * a₂) by nlinarith,
    show d * log 2 ≤ d ^ 3 * a₁ * a₂ by nlinarith [log_two_lt_d9], show 0 ≤ d ^ 4 * a₁ * a₂ by
    positivity, show 0 ≤ a₁ * a₂ by positivity, show (400 : ℝ) ≤ H ^ 2 by nlinarith, log_two_lt_d9]
private lemma one_log_bd (σ : K →+* ℂ) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hα1 : α ≠ 1) {l : ℂ}
    (hl : Complex.exp l = σ α) {m : ℕ} (hm : 1 ≤ m) {H : ℝ} (hH20 : 20 ≤ H) :
    Bnd σ α β H ≤ log ((m : ℝ) * ‖l‖) := by
  have hmono := log_le_log (norm_pos_iff.mpr fun h0 : l = 0 ↦ hα1 (σ.injective (by
    rw [← hl, h0, Complex.exp_zero, map_one])))
    (le_mul_of_one_le_left (norm_nonneg l) (by exact_mod_cast hm : (1 : ℝ) ≤ m))
  rcases le_or_gt 1 ‖l‖ with hbig | hlt
  · have := modifiedLogHeight_nonneg σ α; have := modifiedLogHeight_nonneg σ β
    rw [Bnd, laurentConst_def]; linarith [log_nonneg hbig, show 0 ≤ 10 ^ 9 *
      (Module.finrank ℚ K : ℝ) ^ 4 * modifiedLogHeight σ α * modifiedLogHeight σ β * H ^ 2 by
      positivity]
  · have h1 : Bnd σ α β H ≤ log ‖l‖ := by
      simpa using small_bprime_bd σ hα hβ hl (Complex.exp_log ((map_ne_zero σ).mpr hβ))
        (b₁ := 1) (b₂ := 0) (by simpa using inv_ne_one.mpr hα1) hH20 (by simpa using hlt) (by
          rw [laurentBPrime_def]; simp only [Nat.cast_one, Nat.cast_zero, zero_div, add_zero]
          exact (div_le_one_of_le₀ (one_le_finrank_mul_modifiedLogHeight σ β)
            (mul_nonneg (Nat.cast_nonneg _) (modifiedLogHeight_nonneg σ β))).trans (by norm_num))
    exact h1.trans hmono
private lemma det_contra {d n k l r s a₁ a₂ H logDet half : ℝ} (hd1 : 1 ≤ d) (ha₁ : 0 < a₁) (ha₂ :
    0 < a₂) (hda₁ : 1 ≤ d * a₁) (hda₂ : 1 ≤ d * a₂) (hH20 : 20 ≤ H) (hl0 : 0 ≤ l) (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s) (hl : l ≤ 31 * d * H) (hr : r ≤ 100001 * d ^ 2 * a₂ * H) (hs : s ≤ 100001 * d ^ 2
    * a₁ * H) (hk : k ≤ 6000001 * d ^ 3 * a₁ * a₂ * H) (hn_lo : 180000000 * (d ^ 4 * a₁ * a₂ * H ^
    2) ≤ n) (hn_hi : n ≤ 190000000 * (d ^ 4 * a₁ * a₂ * H ^ 2)) (hh : n * (n - 1) ≤ 2 * half + 1)
    (hlo : -n * (d * log n + d * k * (1 + H) + 2 * d * l * r * a₁ + 2 * d * l * s * a₂) ≤ logDet)
    (hhi : logDet ≤ n * log 2 + n * log n - half + n * (k * (2 + H) + 3 * l * (2 * r * d * a₁ + 2 *
    s * d * a₂ + 1))) : False := by
  set U := d ^ 4 * a₁ * a₂ * H ^ 2; set X := d * log n + d * k * (1 + H) + 2 * d * l * r * a₁ +
    2 * d * l * s * a₂; set Y := k * (2 + H) + 3 * l * (2 * r * d * a₁ + 2 * s * d * a₂ + 1)
  have hd2a : 1 ≤ d ^ 2 * a₁ * a₂ := by nlinarith
  have hU : 400 ≤ U := by nlinarith [show 1 ≤ d ^ 2 * (d ^ 2 * a₁ * a₂) by nlinarith,
    show U = (d ^ 2 * (d ^ 2 * a₁ * a₂)) * H ^ 2 by dsimp [U]; ring]
  have hn : 0 < n := by linarith
  have hhalf : n * (89000000 * U) ≤ half := by nlinarith
  have ht1 : (d + 1) * log n ≤ 60000 * U := by
    have hsq : log n ≤ 2 * sqrt n := by
      have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hn); rw [log_sqrt hn.le] at h1; linarith
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_sq_le_sq ?_ (by linarith))
    rw [mul_pow, mul_pow, sq_sqrt hn.le]
    have hd2U : d ^ 2 ≤ U := by nlinarith [show 1 ≤ (d ^ 2 * a₁ * a₂) * H ^ 2 by nlinarith,
      show U = d ^ 2 * ((d ^ 2 * a₁ * a₂) * H ^ 2) by dsimp [U]; ring]
    nlinarith [mul_le_mul (show (d + 1) ^ 2 ≤ 4 * d ^ 2 by nlinarith) hn_hi hn.le (by positivity),
      mul_le_mul_of_nonneg_right hd2U (by linarith : 0 ≤ U)]
  have ht2 : d * k * (1 + H) + k * (2 + H) ≤ 14000000 * U := by
    have := mul_le_mul hk (by nlinarith : d * (1 + H) + (2 + H) ≤ 2.2 * d * H) (by positivity)
      (by positivity); linarith [show (6000001 * d ^ 3 * a₁ * a₂ * H) * (2.2 * d * H) =
      13200002.2 * U by dsimp [U]; ring]
  have hLR (A x y : ℝ) (hA0 : 0 ≤ A) (_ : 0 < x) (_ : 0 < y) (hxy : x * y = a₁ * a₂)
      (hA : A ≤ 100001 * d ^ 2 * y * H) : 8 * d * l * A * x ≤ 25000000 * U := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hl hA hA0 (by positivity))
      (by positivity : 0 ≤ 8 * d * x)
    linarith [show 8 * d * x * ((31 * d * H) * (100001 * d ^ 2 * y * H)) = 24800248 * U by
      dsimp [U]; rw [mul_assoc (d ^ 4), ← hxy]; ring]
  have := hLR r a₁ a₂ hr0 ha₁ ha₂ rfl hr; have := hLR s a₂ a₁ hs0 ha₂ ha₁ (mul_comm _ _) hs
  have ht5 : log 2 + 3 * l ≤ 100 * U := by
    have : d * H ≤ U := by nlinarith [show 1 ≤ d * (d ^ 2 * a₁ * a₂) * H by nlinarith,
      show U = (d * H) * (d * (d ^ 2 * a₁ * a₂) * H) by dsimp [U]; ring]
    linarith [log_two_lt_d9]
  have h1 := mul_lt_mul_of_pos_left (by dsimp [X, Y]; linarith : X + log 2 + log n + Y <
    89000000 * U) hn
  linarith [hlo.trans hhi, show n * (X + log 2 + log n + Y) = n * X + n * log 2 + n * log n + n * Y
    by ring]
private lemma schwarz_upper_bd (σ : K →+* ℂ) {α₁ α₂ : K} {l₁
    l₂ : ℂ} (hl₁ : Complex.exp l₁ = σ α₁) (hl₂ : Complex.exp l₂ = σ α₂) {b₁ b₂ K₀ L₀ R₁ S₁ : ℕ}
    (hb₂ : 1 ≤ b₂) (hL₀ : 1 ≤ L₀) {a₁ a₂ H : ℝ} (hH20 : 20 ≤ H) (hl1 : ‖l₁‖ ≤ (Module.finrank ℚ K :
    ℝ) * a₁) (hl2 : ‖l₂‖ ≤ (Module.finrank ℚ K : ℝ) * a₂) (col : Fin (K₀ * L₀) → Fin (R₁ + R₁ - 1)
    × Fin (S₁ + S₁ - 1)) (hXK : ((2 * R₁ * b₂ + 2 * S₁ * b₁ : ℕ) : ℝ) ≤ exp H * (K₀ : ℝ)) (hΛ : 4 *
    (L₀ : ℝ) * (S₁ : ℝ) * ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ ≤ exp (-((K₀ * L₀ : ℕ) : ℝ))) (hpos : 0 <
    ‖((laurentMat α₁ α₂ b₁ b₂ col).map σ).det‖) : log ‖((laurentMat α₁ α₂ b₁ b₂ col).map σ).det‖ ≤
    ((K₀ * L₀ : ℕ) : ℝ) * log 2 + ((K₀ * L₀ : ℕ) : ℝ) * log ((K₀ * L₀ : ℕ) : ℝ) - ((K₀ * L₀ * (K₀ *
    L₀ - 1) / 2 : ℕ) : ℝ) + ((K₀ * L₀ : ℕ) : ℝ) * ((K₀ : ℝ) * (2 + H) + 3 * (L₀ : ℝ) * (2 * (R₁ :
    ℝ) * (Module.finrank ℚ K : ℝ) * a₁ + 2 * (S₁ : ℝ) * (Module.finrank ℚ K : ℝ) * a₂ + 1)) := by
  let d : ℝ := Module.finrank ℚ K; let N := K₀ * L₀; let Λ : ℂ := (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁
  let k (i : Fin N) := (eS i).1.1; let l (i : Fin N) := (eS i).2.1
  let r (j : Fin N) := (col j).1.1; let s (j : Fin N) := (col j).2.1
  set ρ : ℝ := exp 1; have hρ1 : 1 < ρ := one_lt_exp_iff.mpr one_pos; set β : ℂ := l₁ / (b₂ : ℂ)
  set xC : Fin N → ℂ := fun j ↦ ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  let g (i : Fin N) (w : ℂ) := (w ^ k i / ((k i).factorial : ℂ)) * Complex.exp ((l i : ℂ) * β * w)
  have hgan (i : Fin N) (z : ℂ) : AnalyticAt ℂ (g i) z := ((analyticAt_id.pow _).div
    analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mul
    (analyticAt_const.mul analyticAt_id).cexp
  set M_pw : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    ((xC j) ^ k i / ((k i).factorial : ℂ)) * ((σ α₁) ^ (l i * r j) * (σ α₂) ^ (l i * s j))
  set E : Matrix (Fin N) (Fin N) ℂ := M_pw - Matrix.of fun i j ↦ g i (xC j)
  have hβx (j : Fin N) : β * xC j = (r j : ℂ) * l₁ + (s j : ℂ) * l₂ - (s j : ℂ) / b₂ * Λ := by
    have : (b₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [β, xC, Λ]; push_cast; field_simp [this]; ring
  have h4LS1 : 4 * (L₀ : ℝ) * (S₁ : ℝ) * ‖Λ‖ ≤ 1 :=
    hΛ.trans (exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ N by positivity]))
  have hrn (j : Fin N) : r j ≤ 2 * R₁ := by have := (col j).1.2; dsimp [r]; omega
  have hsn (j : Fin N) : s j ≤ 2 * S₁ := by have := (col j).2.2; dsimp [s]; omega
  set M := 2 * (R₁ : ℝ) * d * a₁ + 2 * (S₁ : ℝ) * d * a₂ + 1
  have hβx_bd (j : Fin N) : ‖β * xC j‖ ≤ M := by
    rw [hβx]; refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul, norm_div, Complex.norm_natCast]
    have hr : (r j : ℝ) ≤ 2 * R₁ := (by exact_mod_cast hrn j)
    have hs : (s j : ℝ) ≤ 2 * S₁ := (by exact_mod_cast hsn j)
    have : (s j : ℝ) / b₂ * ‖Λ‖ ≤ 1 := (mul_le_mul_of_nonneg_right (((div_le_self (by positivity)
      (by exact_mod_cast hb₂ : (1 : ℝ) ≤ b₂)).trans hs).trans (by
        nlinarith [show (1 : ℝ) ≤ L₀ by exact_mod_cast hL₀, show (0 : ℝ) ≤ S₁ by positivity]))
      (norm_nonneg Λ)).trans h4LS1
    linarith [mul_le_mul hr hl1 (norm_nonneg _) (by positivity),
      mul_le_mul hs hl2 (norm_nonneg _) (by positivity)]
  set B₀ : ℝ := exp ((K₀ : ℝ) * (2 + H) + 3 * (L₀ : ℝ) * M)
  have hg_bd (i j : Fin N) (w : ℂ) (hw : ‖w‖ ≤ ρ) : ‖g i (w * xC j)‖ ≤ B₀ := by
    dsimp [g]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp]
    refine (mul_le_mul ?_ ?_ (exp_pos _).le (exp_pos _).le).trans_eq (exp_add _ _).symm
    · have hwx : ‖w * xC j‖ ≤ exp (1 + H) * (K₀ : ℝ) := by
        rw [norm_mul, show ‖xC j‖ = (r j * b₂ + s j * b₁ : ℕ) from Complex.norm_natCast _, exp_add,
          mul_assoc (exp 1)]
        refine (mul_le_mul hw (by exact_mod_cast (Nat.add_le_add (Nat.mul_le_mul_right b₂ (hrn j))
          (Nat.mul_le_mul_right b₁ (hsn j))) : ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ _)
          (by positivity) (by positivity)).trans (mul_le_mul_of_nonneg_left hXK (exp_pos 1).le)
      exact (pow_div_fact_le_exp (norm_nonneg _) (one_le_exp (by linarith)) (eS i).1.2.le
        hwx).trans_eq (by rw [log_exp]; congr 1; ring)
    · refine exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [show (l i : ℂ) * β * (w * xC j) = ((l i : ℂ) * w) * (β * xC j) by ring,
        norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul ((mul_le_mul (by exact_mod_cast (eS i).2.2.le)
        (hw.trans (by linarith [exp_one_lt_d9] : ρ ≤ 3)) (norm_nonneg _) (by positivity)).trans_eq
        (mul_comm _ _)) (hβx_bd j) (norm_nonneg _) (by positivity)
  have hE_bd (i j : Fin N) : ‖E i j‖ ≤ (4 * (L₀ : ℝ) * (S₁ : ℝ) * ‖Λ‖) * B₀ := by
    set δ : ℂ := (l i : ℂ) * ((s j : ℂ) / (b₂ : ℂ)) * Λ
    have hE_eq : E i j = g i (xC j) * (Complex.exp δ - 1) := by
      have : (σ α₁) ^ (l i * r j) * (σ α₂) ^ (l i * s j) =
          Complex.exp ((l i : ℂ) * β * xC j) * Complex.exp δ := by
        rw [← hl₁, ← hl₂, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
          ← Complex.exp_add, mul_assoc (l i : ℂ), hβx]; congr 1; dsimp [δ]; push_cast; ring
      dsimp [E, M_pw, g]; rw [this]; ring
    have hδ : ‖δ‖ ≤ 2 * (L₀ : ℝ) * (S₁ : ℝ) * ‖Λ‖ := by
      dsimp [δ]; simp only [norm_mul, norm_div, Complex.norm_natCast]
      have h1 := mul_le_mul (by exact_mod_cast (eS i).2.2.le : (l i : ℝ) ≤ L₀)
        ((div_le_self (by positivity) (by exact_mod_cast hb₂ : (1 : ℝ) ≤ b₂)).trans
          (by exact_mod_cast hsn j : (s j : ℝ) ≤ 2 * S₁)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Λ)
    rw [hE_eq, norm_mul, mul_comm]; exact mul_le_mul ((norm_cexp_sub_one_le_two_mul_norm (hδ.trans
      (by nlinarith [show (0 : ℝ) ≤ (L₀ : ℝ) * S₁ * ‖Λ‖ by positivity]))).trans (by linarith))
      (by simpa using hg_bd i j 1 (by rw [norm_one]; exact hρ1.le)) (norm_nonneg _) (by positivity)
  have hschw := norm_det_add_le_of_schwarz_perturbation E g hgan xC (fun _ ↦ B₀)
    (fun _ ↦ (exp_pos _).le) hρ1 (by positivity) (by
      rw [rpow_def_of_pos (exp_pos 1), log_exp, one_mul]; exact hΛ)
    (fun i j w hw ↦ hg_bd i j w hw.le) hE_bd
  rw [← show M_pw = (Matrix.of fun i j ↦ g i (xC j)) + E by ext i j; simp [E],
    ← show ((laurentMat α₁ α₂ b₁ b₂ col).map σ).det = M_pw.det by
      rw [show (laurentMat α₁ α₂ b₁ b₂ col).map σ = Matrix.of fun i j ↦ (Nat.choose (r j * b₂ +
          s j * b₁) (k i) : ℂ) * ((σ α₁) ^ (l i * r j) * (σ α₂) ^ (l i * s j)) by
        ext i j; simp [laurentMat, k, l, r, s, eS, map_mul, map_pow, mul_assoc]]
      exact det_choose_eq_det_pow_div_factorial (F := ℂ) (K₀ := K₀) (L₀ := L₀)
        (fun j ↦ r j * b₂ + s j * b₁)
        (fun l' j ↦ (σ α₁) ^ (l'.1 * r j) * (σ α₂) ^ (l'.1 * s j))] at hschw
  have hlg := log_le_log hpos hschw
  rw [log_mul (by positivity) (Finset.prod_pos fun _ _ ↦ exp_pos _).ne',
    log_mul (by positivity) (rpow_pos_of_pos (exp_pos 1) _).ne',
    log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos N).ne'), log_pow,
    log_rpow (exp_pos 1), log_exp, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    log_pow, log_exp] at hlg; have hNf := log_fact_le N; dsimp only [N, d, M] at hlg hNf; linarith
private lemma laurentMat_row_logHeightAff_le (σ : K →+* ℂ) {α₁ α₂ : K} {b₁ b₂ K₀ L₀ R₁ S₁ : ℕ} {H :
    ℝ} (hH0 : 0 ≤ H) (col : Fin (K₀ * L₀) → Fin (R₁ + R₁ - 1) × Fin (S₁ + S₁ - 1)) (hXK : ((2 * R₁ *
    b₂ + 2 * S₁ * b₁ : ℕ) : ℝ) ≤ exp H * (K₀ : ℝ)) (i : Fin (K₀ * L₀)) : Height.logHeightAff (fun j
    : Fin (K₀ * L₀) ↦ laurentMat α₁ α₂ b₁ b₂ col i j) ≤ (Module.finrank ℚ K : ℝ) * ((K₀ : ℝ) * (1 +
    H) + (2 * L₀ * R₁ : ℕ) * modifiedLogHeight σ α₁ + (2 * L₀ * S₁ : ℕ) * modifiedLogHeight σ α₂) :=
  by let e := eS i
     have hr (j : Fin (K₀ * L₀)) : (col j).1.1 ≤ 2 * R₁ := by have := (col j).1.2; omega
     have hs (j : Fin (K₀ * L₀)) : (col j).2.1 ≤ 2 * S₁ := by have := (col j).2.2; omega
     have h1 := logHeightAff_intCast_mul_pow_mul_pow_le (α₁ := α₁) (α₂ := α₂) (R := 2 * L₀ * R₁)
       (S := 2 * L₀ * S₁) (C := exp ((K₀ : ℝ) * (1 + H))) (one_le_exp (by positivity))
       (c := fun j : Fin (K₀ * L₀) ↦ (Nat.choose ((col j).1.1 * b₂ + (col j).2.1 * b₁) e.1.1 : ℤ))
       (r := fun j ↦ e.2.1 * (col j).1.1) (s := fun j ↦ e.2.1 * (col j).2.1) (fun j ↦ by
         have hnat : (col j).1.1 * b₂ + (col j).2.1 * b₁ ≤ 2 * R₁ * b₂ + 2 * S₁ * b₁ :=
           Nat.add_le_add (Nat.mul_le_mul_right b₂ (hr j)) (Nat.mul_le_mul_right b₁ (hs j))
         have hxs : (((col j).1.1 * b₂ + (col j).2.1 * b₁ : ℕ) : ℝ) ≤ exp H * (K₀ : ℝ) :=
           le_trans (by exact_mod_cast hnat) hXK
         rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
         exact (choose_le_pow_div_fact _ _).trans ((pow_div_fact_le_exp (Nat.cast_nonneg _)
           (one_le_exp hH0) e.1.2.le hxs).trans_eq (by rw [log_exp])))
       (fun j ↦ (Nat.mul_le_mul e.2.2.le (hr j)).trans_eq (by ring))
       (fun j ↦ (Nat.mul_le_mul e.2.2.le (hs j)).trans_eq (by ring))
     rw [show (fun j ↦ laurentMat α₁ α₂ b₁ b₂ col i j) = fun j ↦ (((Nat.choose ((col j).1.1 * b₂ +
         (col j).2.1 * b₁) e.1.1 : ℤ) : K)) * α₁ ^ (e.2.1 * (col j).1.1) *
         α₂ ^ (e.2.1 * (col j).2.1) by funext j; simp [laurentMat, e, eS]]
     refine h1.trans ?_; rw [log_exp]; have := absLogHeight₁_le_modifiedLogHeight σ α₁
     have := absLogHeight₁_le_modifiedLogHeight σ α₂; gcongr
private lemma two_log_coprime (σ : K →+* ℂ) {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {l₁ l₂ : ℂ}
    (hl₁ : Complex.exp l₁ = σ α₁) (hl₂ : Complex.exp l₂ = σ α₂) (hln₁ : ‖l₁‖ / (Module.finrank ℚ K
    : ℝ) ≤ modifiedLogHeight σ α₁) (hln₂ : ‖l₂‖ / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeight σ
    α₂) (hCase : TwoLogCase α₁ α₂) {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hcop : Nat.Coprime b₁
    b₂) (hΛ : (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁ ≠ 0) : Bnd σ α₁ α₂ (max (log (laurentBPrime σ α₁ α₂ b₁
    b₂)) laurentLogFloor) ≤ log ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ := by
  set D := Module.finrank ℚ K; set d : ℝ := (D : ℝ); set a₁ := modifiedLogHeight σ α₁
  set a₂ := modifiedLogHeight σ α₂; have hd1 : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have hdp : 0 < d := by positivity
  have ha₁ := modifiedLogHeight_pos σ α₁; have ha₂ := modifiedLogHeight_pos σ α₂
  have hda₁ := one_le_finrank_mul_modifiedLogHeight σ α₁
  have hda₂ := one_le_finrank_mul_modifiedLogHeight σ α₂
  set Λ : ℂ := (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁; set b' := laurentBPrime σ α₁ α₂ b₁ b₂
  set H := max (log b') laurentLogFloor
  have hH20 : (20 : ℝ) ≤ H := laurentLogFloor_def ▸ le_max_right _ _
  have hbp_p : 0 < b' := by dsimp [b']; rw [laurentBPrime_def]; positivity
  by_cases hΛ_big : 1 ≤ ‖Λ‖
  · rw [Bnd, laurentConst_def]; linarith [log_nonneg hΛ_big, show 0 ≤ 10 ^ 9 * d ^ 4 * a₁ * a₂ *
      H ^ 2 by positivity]
  push Not at hΛ_big; by_cases hsm : b' ≤ 2000
  · refine small_bprime_bd σ hα₁ hα₂ hl₁ hl₂ (fun h1 ↦ ?_) hH20 hΛ_big hsm
    rcases hCase with hInd | ⟨hNR, hα2sq⟩; · have := (hInd _ _ h1).1; omega
    have h := congrArg (· ^ 2) h1; rw [one_pow, mul_pow, show (α₂ ^ (b₂ : ℤ)) ^ 2 = 1 by
      rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, hα2sq, one_pow], mul_one, ← zpow_natCast,
      ← zpow_mul] at h
    exact hNR (-(2 * b₁ : ℤ)) (by omega)
      (by simpa [show (-(b₁ : ℤ)) * 2 = -(2 * b₁ : ℤ) by ring] using h)
  push Not at hsm; by_contra hcontra; push Not at hcontra
  set V : ℝ := d ^ 3 * a₁ * a₂ * H; set U : ℝ := d ^ 4 * a₁ * a₂ * H ^ 2
  have hU_p : 0 < U := by positivity
  have hΛ_lt : log ‖Λ‖ < -10 ^ 9 * U := by
    rw [Bnd, laurentConst_def] at hcontra; dsimp [U]; linarith
  have hceil (c x : ℝ) (hc : 1 ≤ c) (hx : 1 ≤ x) :
      ∃ n : ℕ, c * x ≤ n ∧ (n : ℝ) ≤ (c + 1) * x ∧ 1 ≤ n :=
    ⟨Nat.ceil (c * x), Nat.le_ceil _,
      by linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ c * x)).le],
      Nat.ceil_pos.mpr (by positivity)⟩
  obtain ⟨L₀, hL₀_lo, hL₀_hi, hL₀_p⟩ := hceil 30 (d * H) (by norm_num) (by nlinarith)
  obtain ⟨R₁, hR₁_lo, hR₁_hi, hR₁_p⟩ := hceil 100000 (d ^ 2 * a₂ * H) (by norm_num) (by nlinarith)
  obtain ⟨S₁, hS₁_lo, hS₁_hi, hS₁_p⟩ := hceil 100000 (d ^ 2 * a₁ * H) (by norm_num) (by nlinarith)
  obtain ⟨K₀, hK₀_lo, hK₀_hi, hK₀_p⟩ := hceil 6000000 V (by norm_num)
    (by dsimp [V]; nlinarith [show 1 ≤ d * (d ^ 2 * a₁ * a₂) by nlinarith])
  set N := K₀ * L₀; have hN_eq : (N : ℝ) = (K₀ : ℝ) * (L₀ : ℝ) := Nat.cast_mul _ _
  have hN_lo : 180000000 * U ≤ (N : ℝ) := hN_eq ▸ (by dsimp [U, V]; ring_nf; rfl :
    180000000 * U ≤ _).trans (mul_le_mul hK₀_lo hL₀_lo (by positivity) (by positivity))
  have hN_hi : (N : ℝ) ≤ 190000000 * U := by
    have := hN_eq ▸ mul_le_mul hK₀_hi hL₀_hi (by positivity) (by positivity)
    linarith [show (6000001 * V) * (31 * (d * H)) = 186000031 * U by dsimp [U, V]; ring]
  have hRS₂ : 36 * K₀ * L₀ < R₁ * S₁ := by
    have := mul_le_mul hR₁_lo hS₁_lo (by positivity) (by positivity)
    have hlt : ((36 * K₀ * L₀ : ℕ) : ℝ) < ((R₁ * S₁ : ℕ) : ℝ) := by
      push_cast; linarith [show (100000 * (d ^ 2 * a₂ * H)) * (100000 * (d ^ 2 * a₁ * H)) =
        10 ^ 10 * U by dsimp [U]; ring,
        show (36 : ℝ) * (K₀ : ℝ) * (L₀ : ℝ) = 36 * (N : ℝ) by rw [hN_eq]; ring]
    exact_mod_cast hlt
  have hbp_lin (c : ℝ) : c * V * b' =
      c * d ^ 2 * a₁ * H * (b₁ : ℝ) + c * d ^ 2 * a₂ * H * (b₂ : ℝ) := by
    dsimp [b']; rw [laurentBPrime_def]
    change c * (d ^ 3 * a₁ * a₂ * H) * ((b₁ : ℝ) / (d * a₂) + (b₂ : ℝ) / (d * a₁)) = _
    dsimp [a₁, a₂]; field_simp [hdp.ne', ha₁.ne', ha₂.ne']
  have hmax : 8 * K₀ < max (S₁ * b₁) (R₁ * b₂) := by
    have : 100000 * (d ^ 2 * a₁ * H) * (b₁ : ℝ) ≤ (S₁ : ℝ) * (b₁ : ℝ) := by gcongr
    have : 100000 * (d ^ 2 * a₂ * H) * (b₂ : ℝ) ≤ (R₁ : ℝ) * (b₂ : ℝ) := by gcongr
    have hlt : ((8 * K₀ : ℕ) : ℝ) < ((max (S₁ * b₁) (R₁ * b₂) : ℕ) : ℝ) := by
      push_cast
      have := (mul_lt_mul_of_pos_right hsm (by positivity : 0 < 100000 * V)).trans_eq (mul_comm _ _)
      linarith [hbp_lin 100000, le_max_left ((S₁ : ℝ) * b₁) ((R₁ : ℝ) * b₂),
        le_max_right ((S₁ : ℝ) * b₁) ((R₁ : ℝ) * b₂)]
    exact_mod_cast hlt
  obtain ⟨col, _, hdet_ne⟩ := exists_nonsingular_laurent_minor hα₁ hα₂ hb₁ hb₂ hcop hCase hK₀_p
    hL₀_p hR₁_p hR₁_p hS₁_p hS₁_p hRS₂ (lt_of_le_of_lt (by nlinarith) hRS₂) hmax
    (by exact_mod_cast (by push_cast; nlinarith [show d * H ≤ d ^ 2 * a₂ * H by nlinarith] :
      ((4 * L₀ : ℕ) : ℝ) < R₁))
  have hXK : ((2 * R₁ * b₂ + 2 * S₁ * b₁ : ℕ) : ℝ) ≤ exp H * (K₀ : ℝ) :=
    (show ((2 * R₁ * b₂ + 2 * S₁ * b₁ : ℕ) : ℝ) ≤ b' * (K₀ : ℝ) by
      push_cast; linarith [hbp_lin 200002,
        mul_le_mul_of_nonneg_right hR₁_hi (by positivity : (0 : ℝ) ≤ b₂),
        mul_le_mul_of_nonneg_right hS₁_hi (by positivity : (0 : ℝ) ≤ b₁),
        mul_le_mul_of_nonneg_left hK₀_lo hbp_p.le, show 0 ≤ V * b' by positivity]).trans
      (mul_le_mul_of_nonneg_right (by rw [← exp_log hbp_p]; exact exp_le_exp.mpr (le_max_left _ _))
        (by positivity))
  have hliou := liouville_det_norm_ge_of_row_logHeightAff_le σ (laurentMat α₁ α₂ b₁ b₂ col) hdet_ne
    _ (laurentMat_row_logHeightAff_le σ (by linarith) col hXK)
  have hlo : -(N : ℝ) * (d * log (N : ℝ) + d * (K₀ : ℝ) * (1 + H) + 2 * d * (L₀ : ℝ) * (R₁ : ℝ) *
    a₁ + 2 * d * (L₀ : ℝ) * (S₁ : ℝ) * a₂) ≤ log ‖((laurentMat α₁ α₂ b₁ b₂ col).map σ).det‖ := by
    have hNf := log_fact_le N; have hlg := log_le_log (exp_pos _) hliou; rw [log_exp] at hlg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
    push_cast at hlg; rw [hN_eq] at hNf ⊢; dsimp only [N, d, D] at hNf hlg ⊢
    linarith [mul_le_mul_of_nonneg_left hNf hdp.le]
  have hΛ_tiny : 4 * (L₀ : ℝ) * (S₁ : ℝ) * ‖Λ‖ ≤ exp (-(N : ℝ)) := by
    have hp : 0 < 4 * (L₀ : ℝ) * (S₁ : ℝ) := by positivity
    have h4LS : 4 * (L₀ : ℝ) * (S₁ : ℝ) ≤ 13000000 * U := by
      have := mul_le_mul hL₀_hi hS₁_hi (by positivity) (by positivity)
      have : d ^ 3 * a₁ * H ^ 2 ≤ U := (le_mul_of_one_le_right (by positivity) hda₂).trans_eq
        (by dsimp [U]; ring)
      linarith [show 4 * ((31 * (d * H)) * (100001 * (d ^ 2 * a₁ * H))) =
        12400124 * (d ^ 3 * a₁ * H ^ 2) by ring]
    rw [← exp_log (mul_pos hp (norm_pos_iff.mpr hΛ))]
    refine exp_le_exp.mpr (by rw [log_mul hp.ne' (norm_pos_iff.mpr hΛ).ne']
                              linarith [log_le_sub_one_of_pos hp])
  have hh : (N : ℝ) * ((N : ℝ) - 1) ≤ 2 * ((N * (N - 1) / 2 : ℕ) : ℝ) + 1 := by
    rw [← show ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.mul_pos hK₀_p hL₀_p), Nat.cast_one]]
    exact_mod_cast (by omega : N * (N - 1) ≤ 2 * (N * (N - 1) / 2) + 1)
  exact det_contra hd1 ha₁ ha₂ hda₁ hda₂ hH20 (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by dsimp [V] at hK₀_hi; linarith) hN_lo hN_hi hh hlo
    (schwarz_upper_bd σ hl₁ hl₂ hb₂ hL₀_p hH20
      ((div_le_iff₀ hdp).mp hln₁ |>.trans_eq (mul_comm _ _))
      ((div_le_iff₀ hdp).mp hln₂ |>.trans_eq (mul_comm _ _)) col hXK hΛ_tiny
      (lt_of_lt_of_le (exp_pos _) hliou))
private lemma two_log_int (σ : K →+* ℂ) {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {l₁ l₂ : ℂ} (hl₁
    : Complex.exp l₁ = σ α₁) (hl₂ : Complex.exp l₂ = σ α₂) (hln₁ : ‖l₁‖ / (Module.finrank ℚ K : ℝ)
    ≤ modifiedLogHeight σ α₁) (hln₂ : ‖l₂‖ / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeight σ α₂)
    (hinv : modifiedLogHeight σ α₂⁻¹ = modifiedLogHeight σ α₂) (hCase : TwoLogCase α₁ α₂) {b₁ b₂ :
    ℤ} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) (hα₂1 : b₁ = 0 → α₂ ≠ 1) (hΛ : (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁ ≠ 0) :
    Bnd σ α₁ α₂ (max (log (laurentBPrime σ α₁ α₂ b₁.natAbs b₂.natAbs)) laurentLogFloor) ≤ log ‖(b₂
    : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ := by
  have habs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  by_cases hb₁ : b₁ = 0
  · subst hb₁; have h1 := one_log_bd σ hα₂ hα₁ (hα₂1 rfl) hl₂ (Int.natAbs_pos.mpr
      (hb.resolve_left (by omega))) (H := max (log (laurentBPrime σ α₁ α₂ 0 b₂.natAbs))
      laurentLogFloor) (laurentLogFloor_def ▸ le_max_right _ _); rw [Bnd] at h1 ⊢
    simp only [Int.cast_zero, zero_mul, sub_zero, norm_mul, Complex.norm_intCast, habs,
      Int.natAbs_zero]; linarith
  by_cases hb₂ : b₂ = 0
  · subst hb₂; have h1 := one_log_bd σ hα₁ hα₂ (fun h1 ↦ hCase.elim
      (fun hI ↦ by have := (hI 1 0 (by simp [h1])).1; omega)
      fun h ↦ h.1 1 one_ne_zero (by simp [h1])) hl₁ (Int.natAbs_pos.mpr hb₁)
      (H := max (log (laurentBPrime σ α₁ α₂ b₁.natAbs 0)) laurentLogFloor)
      (laurentLogFloor_def ▸ le_max_right _ _); rw [Bnd] at h1 ⊢
    simp only [Int.cast_zero, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_intCast, habs,
      Int.natAbs_zero]; exact h1
  clear hb hα₂1; wlog h1 : 0 < b₁ generalizing b₁ b₂
  · have hEq : ‖((-b₂ : ℤ) : ℂ) * l₂ - ((-b₁ : ℤ) : ℂ) * l₁‖ = ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ := by
      push_cast; rw [← norm_neg]; congr 1; ring
    have hc := this (b₁ := -b₁) (b₂ := -b₂)
      (fun h0 ↦ hΛ (by rw [← norm_eq_zero, ← hEq, h0, norm_zero])) (by omega) (by omega) (by omega)
    rwa [Int.natAbs_neg, Int.natAbs_neg, hEq] at hc
  wlog h2 : 0 < b₂ generalizing α₂ l₂ b₂
  · have hEq : ((-b₂ : ℤ) : ℂ) * (-l₂) - (b₁ : ℂ) * l₁ = (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁ := by
      push_cast; ring
    have hc := this (α₂ := α₂⁻¹) (inv_ne_zero hα₂) (l₂ := -l₂)
      (by rw [Complex.exp_neg, hl₂, map_inv₀]) (by simpa [norm_neg, hinv] using hln₂)
      (by rw [inv_inv, hinv]) (hCase.elim (fun hI ↦ Or.inl fun m n h ↦ by
        rw [inv_zpow, ← zpow_neg] at h; obtain ⟨hm, hn⟩ := hI m (-n) h; exact ⟨hm, by omega⟩)
        fun ⟨hNR, hsq⟩ ↦ Or.inr ⟨hNR, by rw [inv_pow, hsq, inv_one]⟩)
      (b₂ := -b₂) (by rwa [hEq]) (by omega) (by omega)
    rwa [Bnd, hinv, Int.natAbs_neg, show laurentBPrime σ α₁ α₂⁻¹ b₁.natAbs b₂.natAbs =
      laurentBPrime σ α₁ α₂ b₁.natAbs b₂.natAbs by simp [laurentBPrime_def, hinv], hEq] at hc
  lift b₁ to ℕ using h1.le; lift b₂ to ℕ using h2.le
  simp only [Int.natAbs_natCast, Int.cast_natCast] at hΛ ⊢
  set g := Nat.gcd b₁ b₂; have hg : 0 < g := Nat.gcd_pos_of_pos_left b₂ (by omega)
  set c₁ := b₁ / g; set c₂ := b₂ / g
  have hc₁ : 1 ≤ c₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left b₁ b₂)) hg
  have hΛ_eq : (b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁ = (g : ℂ) * ((c₂ : ℂ) * l₂ - (c₁ : ℂ) * l₁) := by
    rw [← (by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left b₁ b₂) : (c₁ : ℂ) * g = b₁),
      ← (by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right b₁ b₂) : (c₂ : ℂ) * g = b₂)]; ring
  have hΛ' : (c₂ : ℂ) * l₂ - (c₁ : ℂ) * l₁ ≠ 0 := fun h0 ↦ hΛ (by rw [hΛ_eq, h0, mul_zero])
  have ha₁ := modifiedLogHeight_pos σ α₁; have ha₂ := modifiedLogHeight_pos σ α₂
  have hd : 0 < (Module.finrank ℚ K : ℝ) := (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
  have hbp_le : laurentBPrime σ α₁ α₂ c₁ c₂ ≤ laurentBPrime σ α₁ α₂ b₁ b₂ := by
    rw [laurentBPrime_def, laurentBPrime_def]; gcongr <;> exact_mod_cast Nat.div_le_self _ g
  have hsq : (max (log (laurentBPrime σ α₁ α₂ c₁ c₂)) laurentLogFloor) ^ 2 ≤ (max (log
    (laurentBPrime σ α₁ α₂ b₁ b₂)) laurentLogFloor) ^ 2 := pow_le_pow_left₀ (le_trans (by
      rw [laurentLogFloor_def]; norm_num) (le_max_right _ _)) (max_le_max_right laurentLogFloor
        (log_le_log (by rw [laurentBPrime_def]; positivity) hbp_le)) 2
  have hnorm_le : ‖(c₂ : ℂ) * l₂ - (c₁ : ℂ) * l₁‖ ≤ ‖(b₂ : ℂ) * l₂ - (b₁ : ℂ) * l₁‖ := by
    rw [hΛ_eq, norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hg)
  have := log_le_log (norm_pos_iff.mpr hΛ') hnorm_le
  have : 0 ≤ laurentConst (Module.finrank ℚ K) * modifiedLogHeight σ α₁ * modifiedLogHeight σ α₂ :=
    by rw [laurentConst_def]; positivity
  have hcop := two_log_coprime σ hα₁ hα₂ hl₁ hl₂ hln₁ hln₂ hCase hc₁ (Nat.div_pos (Nat.le_of_dvd
    (by omega) (Nat.gcd_dvd_right b₁ b₂)) hg) (Nat.coprime_div_gcd_div_gcd hg) hΛ'
  rw [Bnd] at hcop ⊢; nlinarith
/-- **Signed-integer real two-logarithm Laurent theorem**: for any `b₁, b₂ : ℤ` not both zero. -/
theorem laurent_two_log_real_int (σ : K →+* ℝ) {α₁ α₂ : K} (hα₁ : 0 < σ α₁) (hα₂ : 0 < σ α₂)
    (hindep : ∀ m n : ℤ, α₁ ^ m * α₂ ^ n = 1 → m = 0 ∧ n = 0) {b₁ b₂ : ℤ} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeightReal σ α₁ * modifiedLogHeightReal σ α₂
    * (max (log (laurentBPrimeReal σ α₁ α₂ b₁.natAbs b₂.natAbs)) laurentLogFloor) ^ 2 ≤
    log |(b₂ : ℝ) * log (σ α₂) - (b₁ : ℝ) * log (σ α₁)| := by
  let σC : K →+* ℂ := Complex.ofRealHom.comp σ
  have hEq := @modifiedLogHeightReal_eq_modifiedLogHeight K _ _ σ
  have hΛ_ne : (b₂ : ℝ) * log (σ α₂) - (b₁ : ℝ) * log (σ α₁) ≠ 0 := fun h0 ↦ by
    have heq := congrArg exp (sub_eq_zero.mp h0)
    rw [mul_comm (b₂ : ℝ), ← rpow_def_of_pos hα₂, rpow_intCast, mul_comm (b₁ : ℝ),
      ← rpow_def_of_pos hα₁, rpow_intCast] at heq
    have ⟨h1, h2⟩ := hindep (-b₁) b₂ (σ.injective (by rw [map_mul, map_zpow₀, map_zpow₀, zpow_neg,
      heq, inv_mul_cancel₀ (zpow_ne_zero _ hα₁.ne'), map_one])); omega
  have hC : (b₂ : ℂ) * (log (σ α₂) : ℂ) - (b₁ : ℂ) * (log (σ α₁) : ℂ) =
      (((b₂ : ℝ) * log (σ α₂) - (b₁ : ℝ) * log (σ α₁) : ℝ) : ℂ) := by push_cast; ring
  have hcore := two_log_int σC (fun h ↦ by rw [h, map_zero] at hα₁; exact lt_irrefl 0 hα₁)
    (fun h ↦ by rw [h, map_zero] at hα₂; exact lt_irrefl 0 hα₂) (l₁ := (log (σ α₁) : ℂ))
    (l₂ := (log (σ α₂) : ℂ)) (by simp [σC, ← Complex.ofReal_exp, exp_log hα₁])
    (by simp [σC, ← Complex.ofReal_exp, exp_log hα₂])
    (by rw [Complex.norm_real, Real.norm_eq_abs, ← hEq hα₁]; exact
      abs_log_div_finrank_le_modifiedLogHeightReal σ α₁)
    (by rw [Complex.norm_real, Real.norm_eq_abs, ← hEq hα₂]; exact
      abs_log_div_finrank_le_modifiedLogHeightReal σ α₂)
    (by rw [← hEq (by rw [map_inv₀]; exact inv_pos.mpr hα₂), modifiedLogHeightReal_inv σ hα₂,
      hEq hα₂]) (Or.inl hindep) hb (fun _ h ↦ by have := (hindep 0 1 (by simp [h])).2; omega)
    (by rw [hC]; exact Complex.ofReal_ne_zero.mpr hΛ_ne)
  rwa [Bnd, ← hEq hα₁, ← hEq hα₂, show laurentBPrime σC α₁ α₂ b₁.natAbs b₂.natAbs =
      laurentBPrimeReal σ α₁ α₂ b₁.natAbs b₂.natAbs by
    rw [laurentBPrime_def, laurentBPrimeReal_def, ← hEq hα₁, ← hEq hα₂],
    hC, Complex.norm_real, Real.norm_eq_abs] at hcore
/-- **Laurent's effective two-logarithm lower bound** for real embeddings `σ : K →+* ℝ`. -/
theorem laurent_two_log_real (σ : K →+* ℝ) {α₁ α₂ : K} (hα₁ : 0 < σ α₁) (hα₂ : 0 < σ α₂) (hindep :
    ∀ m n : ℤ, α₁ ^ m * α₂ ^ n = 1 → m = 0 ∧ n = 0) {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (_hb₂ : 1 ≤ b₂) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeightReal σ α₁ * modifiedLogHeightReal σ α₂
    * (max (Real.log (laurentBPrimeReal σ α₁ α₂ b₁ b₂)) laurentLogFloor) ^ 2 ≤ Real.log |(b₂ : ℝ) *
    Real.log (σ α₂) - (b₁ : ℝ) * Real.log (σ α₁)| := by
  simpa using laurent_two_log_real_int σ hα₁ hα₂ hindep (b₁ := (b₁ : ℤ)) (b₂ := (b₂ : ℤ))
    (Or.inl (by omega))
/-- **Complex logarithm plus `i π` Laurent theorem** for non-root-of-unity `α ∈ K`. -/
theorem laurent_one_log_and_pi_I (σ : K →+* ℂ) {α : K} (hα : α ≠ 0)
    (hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1) {b₁ b₂ : ℤ} (hb₁ : b₁ ≠ 0)
    (hΛ : (b₂ : ℂ) * (Real.pi * Complex.I) - (b₁ : ℂ) * Complex.log (σ α) ≠ 0) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeight σ α * modifiedLogHeight σ (-1) *
      (max (Real.log (laurentBPrime σ α (-1) b₁.natAbs b₂.natAbs)) laurentLogFloor) ^ 2 ≤
    Real.log ‖(b₂ : ℂ) * (Real.pi * Complex.I) - (b₁ : ℂ) * Complex.log (σ α)‖ := by
  have h1 : Complex.log (σ (-1 : K)) = Real.pi * Complex.I := by
    rw [map_neg, map_one, Complex.log_neg_one]
  exact two_log_int σ hα (neg_ne_zero.mpr one_ne_zero) (Complex.exp_log ((map_ne_zero σ).mpr hα))
    (by rw [← h1, Complex.exp_log ((map_ne_zero σ).mpr (neg_ne_zero.mpr one_ne_zero))])
    (norm_log_div_finrank_le_modifiedLogHeight σ α)
    (by rw [← h1]; exact norm_log_div_finrank_le_modifiedLogHeight σ (-1))
    (by rw [inv_neg, inv_one]) (Or.inr ⟨hNoRoot, by norm_num⟩) (Or.inl hb₁) (fun h ↦ absurd h hb₁)
    hΛ
/-- `2` and `3` are multiplicatively independent in `ℚ`. -/
theorem two_three_mul_independent : ∀ m n : ℤ, (2 : ℚ) ^ m * (3 : ℚ) ^ n = 1 → m = 0 ∧ n = 0 := by
  have hpow (a b : ℕ) (hab : (2 : ℚ) ^ a = (3 : ℚ) ^ b) : a = 0 ∧ b = 0 := by
    have hnat : 2 ^ a = 3 ^ b := by exact_mod_cast hab
    have hcop := (by norm_num : Nat.Coprime 2 3).pow a b; rw [hnat, Nat.coprime_self] at hcop
    have hb0 : b = 0 := by by_contra hb; exact absurd (hcop ▸ dvd_pow_self 3 hb) (by norm_num)
    rw [hb0, pow_zero] at hnat
    exact ⟨by by_contra ha; exact absurd (hnat ▸ dvd_pow_self 2 ha) (by norm_num), hb0⟩
  intro m n h; wlog hm : 0 ≤ m generalizing m n
  · obtain ⟨h1, _h2⟩ :=
      this (-m) (-n) (by rw [zpow_neg, zpow_neg, ← mul_inv, h, inv_one]) (by omega)
    exact ⟨by omega, by omega⟩
  lift m to ℕ using hm; rcases le_total 0 n with hn | hn
  · lift n to ℕ using hn; have ⟨h1, h2⟩ := mul_eq_one.mp (by exact_mod_cast h : 2 ^ m * 3 ^ n = 1)
    exact ⟨by exact_mod_cast (hpow m 0 (by exact_mod_cast h1)).1,
      by exact_mod_cast (hpow 0 n (by exact_mod_cast h2.symm)).2⟩
  · lift -n to ℕ using (by omega) with k hk; rw [show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast,
      zpow_natCast, mul_inv_eq_one₀ (by positivity)] at h
    obtain ⟨h1, h2⟩ := hpow m k h; exact ⟨by omega, by omega⟩
/-- Effective lower bound on `|2 ^ b₁ - 3 ^ b₂|` for `b₁, b₂ ≥ 1` under standard Lean axioms. -/
theorem effective_lower_bound_two_pow_sub_three_pow {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    (2 : ℝ) ^ b₁ * Real.exp (-(laurentConst 1 * Real.log 3 + 1) *
      (max (Real.log ((b₁ : ℝ) / Real.log 3 + (b₂ : ℝ))) laurentLogFloor) ^ 2) ≤
    |(2 : ℝ) ^ b₁ - (3 : ℝ) ^ b₂| := by
  have h := laurent_two_log_real (Rat.castHom ℝ) (α₁ := (2 : ℚ)) (α₂ := (3 : ℚ))
    (by norm_num) (by norm_num) two_three_mul_independent hb₁ hb₂
  rw [laurentBPrimeReal_def, Module.finrank_self, modifiedLogHeightReal_rat_two,
    modifiedLogHeightReal_rat_three] at h
  simp only [Nat.cast_one, one_mul, div_one, mul_one, Rat.coe_castHom, Rat.cast_ofNat] at h
  set Λ : ℝ := (b₂ : ℝ) * log 3 - (b₁ : ℝ) * log 2
  set H : ℝ := max (log ((b₁ : ℝ) / log 3 + (b₂ : ℝ))) laurentLogFloor
  have h20 : (20 : ℝ) ≤ H := laurentLogFloor_def ▸ le_max_right _ _
  have hHsq : (400 : ℝ) ≤ H ^ 2 := by nlinarith
  have h2 : log 2 < 1 := by linarith [log_two_lt_d9]
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hexpL : exp Λ = (3 : ℝ) ^ b₂ / (2 : ℝ) ^ b₁ := by
    dsimp [Λ]; rw [exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num)]
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
    have hr : (3 : ℝ) ^ b₂ = (2 : ℝ) ^ b₁ :=
      (div_eq_one_iff_eq (by positivity)).mp (by rw [← hexpL, h0, exp_zero])
    have := (two_three_mul_independent (b₁ : ℤ) (-(b₂ : ℤ)) (by rw [zpow_neg, zpow_natCast,
      zpow_natCast, (by exact_mod_cast hr.symm : (2 : ℚ) ^ b₁ = (3 : ℚ) ^ b₂),
      mul_inv_cancel₀ (by positivity)])).1; omega
  have hh : exp (-(laurentConst 1 * log 3 + 1) * H ^ 2) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div]]
    refine exp_le_exp.mpr ?_; rw [laurentConst_def]; simp; nlinarith
  have hL : exp (-(laurentConst 1 * log 3 + 1) * H ^ 2) ≤ |Λ| / 2 := by
    have h1 := exp_le_exp.mpr (by nlinarith :
      -(laurentConst 1 * log 3 + 1) * H ^ 2 ≤ -(laurentConst 1) * log 3 * H ^ 2 - log 2)
    rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [show exp (-(laurentConst 1) * log 3 * H ^ 2) ≤ |Λ| by
      rw [← exp_log (abs_pos.mpr hΛ_ne)]; exact exp_le_exp.mpr h]
  rw [← show (2 : ℝ) ^ b₁ * |exp Λ - 1| = |(2 : ℝ) ^ b₁ - (3 : ℝ) ^ b₂| by
    rw [abs_sub_comm ((2 : ℝ) ^ b₁), show (3 : ℝ) ^ b₂ - (2 : ℝ) ^ b₁ = (2 : ℝ) ^ b₁ * (exp Λ - 1)
      by rw [hexpL]; field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ b₁)]]
  exact mul_le_mul_of_nonneg_left ((le_min hh hL).trans (min_half_div_two_le_abs_exp_sub_one Λ))
    (by positivity)
/- Concrete witness for `effective_lower_bound_two_pow_sub_three_pow` at `(b₁, b₂) = (3, 2)`. -/
example :
    |(2 : ℝ) ^ (3 : ℕ) - (3 : ℝ) ^ (2 : ℕ)| = 1 ∧
    (2 : ℝ) ^ (3 : ℕ) * Real.exp (-(laurentConst 1 * Real.log 3 + 1) *
      (max (Real.log ((3 : ℝ) / Real.log 3 + (2 : ℝ))) laurentLogFloor) ^ 2) ≤
    |(2 : ℝ) ^ (3 : ℕ) - (3 : ℝ) ^ (2 : ℕ)| :=
  ⟨by norm_num, effective_lower_bound_two_pow_sub_three_pow (by norm_num) (by norm_num)⟩
end LaurentTwoLogBounds
end PaperLib.NumberField.BakerThueMahler
