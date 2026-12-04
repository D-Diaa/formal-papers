module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearRigidityStep

/-!
# Complete Proof of Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity

This module completes the constructive proof (under standard Lean axioms) of the
Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity Theorem
(`MvPolynomial.isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_proof`)
by combining:
1. Induction on `m : ℕ` for the unperturbed base quotients `BaseQuot (monomialFactorProd d b) f`
   using `MvPolynomial.mk_X_none_mem_kerSubalgebra_fiberQuot` with `ε = 0`.
2. Factorization of every nonzero univariate polynomial `a i = X ^ k_i * b_i` with `b_i(0) ≠ 0`,
   reduction of the perturbed monomial linear hypersurface quotient to
   `FiberQuot Q' (d i₀) (b i₀) f 1`, and contradiction with Makar–Limanov triviality via
   `fiberQuotHahnHom`.
-/

public section

universe u

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra Algebra.HigherDerivation

section ProofHelpers

private lemma factor_zero_root_aux {K : Type*} [Field K] :
    ∀ (n : ℕ) (p : Polynomial K), p.natDegree ≤ n → p ≠ 0 →
      ∃ (k : ℕ) (b : Polynomial K), b.eval 0 ≠ 0 ∧ p = Polynomial.X ^ k * b
  | 0, p, hdeg, hp => by
    refine ⟨0, p, fun h0 ↦ hp ?_, by simp⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at h0 ⊢
    rw [Polynomial.eval_C] at h0
    rw [h0, map_zero]
  | n + 1, p, hdeg, hp => by
    by_cases hp0 : p.eval 0 = 0
    · have hX : Polynomial.X ∣ p := by
        simpa [sub_zero] using Polynomial.dvd_iff_isRoot.mpr hp0
      rcases hX with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h ↦ hp (by rw [hq, h, mul_zero])
      have hqdeg : q.natDegree ≤ n := by
        have : p.natDegree = q.natDegree + 1 := by
          rw [hq, Polynomial.natDegree_X_mul hq0]
        omega
      obtain ⟨k, b, hb0, hqb⟩ := factor_zero_root_aux n q hqdeg hq0
      refine ⟨k + 1, b, hb0, ?_⟩
      rw [hq, hqb, pow_succ', mul_assoc]
    · exact ⟨0, p, hp0, by simp⟩

private lemma factor_zero_root {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    ∃ (k : ℕ) (b : Polynomial K), b.eval 0 ≠ 0 ∧ p = Polynomial.X ^ k * b :=
  factor_zero_root_aux p.natDegree p le_rfl hp

private def optionFinEquiv {m : ℕ} (j : Fin (m + 1)) : Option (Fin m) ≃ Fin (m + 1) :=
  let e0 : Option (Fin m) ≃ Fin (m + 1) :=
    { toFun := Option.elim' 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k }
  e0.trans (Equiv.swap 0 j)

private lemma optionFinEquiv_none {m : ℕ} (j : Fin (m + 1)) :
    optionFinEquiv j none = j := by
  simp [optionFinEquiv]

private lemma rename_monomialFactorProd {K : Type*} [Field K] {m : ℕ}
    (j : Fin (m + 1)) (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → Polynomial K) :
    rename (optionFinEquiv j)
      (fiberCoeff (monomialFactorProd (fun k : Fin m ↦ d (optionFinEquiv j (some k)))
        (fun k : Fin m ↦ b (optionFinEquiv j (some k)))) (d j) (b j)) =
      monomialFactorProd d b := by
  let e := optionFinEquiv j
  have hren_aeval : ∀ (v : Option (Fin m)) (p : Polynomial K),
      rename e (Polynomial.aeval (X v) p) = Polynomial.aeval (X (e v)) p := fun v p ↦ by
    rw [← Polynomial.aeval_algHom_apply, rename_X]
  change rename e (fiberCoeff _ (d j) (b j)) = _
  rw [fiberCoeff_def, map_mul, map_mul, map_pow, rename_X, hren_aeval, optionFinEquiv_none,
    rename_rename, monomialFactorProd_def, monomialFactorProd_def, map_prod]
  rw [← Fintype.prod_equiv e (fun x : Option (Fin m) ↦ X (e x) ^ d (e x) *
      Polynomial.aeval (X (e x)) (b (e x)))
    (fun i : Fin (m + 1) ↦ X i ^ d i * Polynomial.aeval (X i) (b i)) (fun _ ↦ rfl),
    Fintype.prod_option, optionFinEquiv_none]
  rw [mul_assoc, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, rename_X, ← Polynomial.aeval_algHom_apply, rename_X]
  rfl

private lemma rename_fiberPoly_eq_linearHypersurface {K : Type*} [Field K] {m : ℕ}
    (j : Fin (m + 1)) (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    rename (Equiv.sumCongr (optionFinEquiv j) (Equiv.refl (Unit ⊕ Fin 2)))
      (fiberPoly (monomialFactorProd (fun k : Fin m ↦ d (optionFinEquiv j (some k)))
        (fun k : Fin m ↦ b (optionFinEquiv j (some k)))) (d j) (b j) f ε) =
      linearHypersurface (monomialFactorProd d b) f (C ε * X j) := by
  let e := optionFinEquiv j
  change rename (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2))) (fiberPoly _ (d j) (b j) f ε) = _
  rw [fiberPoly_def, linearHypersurface_def, linearHypersurface_def, map_add, map_add, map_mul,
    rename_X, rename_rename, rename_rename, rename_rename]
  have h1 : (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2)) : _ → _) ∘ Sum.inl = Sum.inl ∘ e := rfl
  have h2 : (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2)) : _ → _) ∘ (Sum.inr ∘ Sum.inr) =
      Sum.inr ∘ Sum.inr := rfl
  rw [h1, h2, ← rename_rename, rename_monomialFactorProd j d b]
  congr 1
  rw [map_mul, map_mul, rename_C, rename_C, rename_X, rename_X, Function.comp_apply,
    optionFinEquiv_none]

private noncomputable def quotLinearHypersurfaceEquivFiberQuot {K : Type*} [Field K] {m : ℕ}
    (j : Fin (m + 1)) (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    (MvPolynomial (Fin (m + 1) ⊕ Unit ⊕ Fin 2) K ⧸
      Ideal.span {linearHypersurface (monomialFactorProd d b) f (C ε * X j)}) ≃ₐ[K]
      FiberQuot (monomialFactorProd (fun k : Fin m ↦ d (optionFinEquiv j (some k)))
        (fun k : Fin m ↦ b (optionFinEquiv j (some k)))) (d j) (b j) f ε :=
  let e := optionFinEquiv j
  let eAmb : MvPolynomial (Option (Fin m) ⊕ Unit ⊕ Fin 2) K ≃ₐ[K]
      MvPolynomial (Fin (m + 1) ⊕ Unit ⊕ Fin 2) K :=
    renameEquiv K (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2)))
  (Ideal.quotientEquivAlg _ _ eAmb (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congr_arg (fun p ↦ Ideal.span {p})
      (rename_fiberPoly_eq_linearHypersurface j d b f ε).symm)).symm

private lemma mk_X_inl_mem_kerSubalgebra_baseQuot_monomial {K : Type*} [Field K] [Infinite K]
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)))) :
    ∀ (m : ℕ) (d : Fin m → ℕ) (b : Fin m → Polynomial K),
      (∀ i, 2 ≤ d i) → (∀ i, (b i).eval 0 ≠ 0) →
      ∀ (D : HigherDerivation K (BaseQuot (monomialFactorProd d b) f)) (hD : D.IsLFI) (j : Fin m),
        Ideal.Quotient.mk (Ideal.span {basePoly (monomialFactorProd d b) f}) (X (Sum.inl j)) ∈
          D.kerSubalgebra hD.1
  | 0, _, _, _, _, _, _, j => Fin.elim0 j
  | m + 1, d, b, hd, hb, D, hD, j => by
    let e := optionFinEquiv j
    let d' : Fin m → ℕ := fun k ↦ d (e (some k))
    let b' : Fin m → Polynomial K := fun k ↦ b (e (some k))
    let Q' := monomialFactorProd d' b'
    have hQ' : Q' ≠ 0 := by
      rw [ne_eq, monomialFactorProd_eq_zero_iff]
      rintro ⟨k, hk⟩
      exact hb (e (some k)) (by change Polynomial.eval 0 (b' k) = 0; rw [hk, Polynomial.eval_zero])
    have hbase_eq : Ideal.span {basePoly (monomialFactorProd d b) f} =
        Ideal.span {linearHypersurface (monomialFactorProd d b) f (C 0 * X j)} := by
      simp [basePoly_def]
    let eQ : BaseQuot (monomialFactorProd d b) f ≃ₐ[K] FiberQuot Q' (d j) (b j) f 0 :=
      (Ideal.quotientEquivAlgOfEq K hbase_eq).trans
        (quotLinearHypersurfaceEquivFiberQuot j d b f 0)
    let D' := D.conjAlgEquiv eQ
    have hD' : D'.IsLFI := hD.conjAlgEquiv eQ
    have hx_none : Ideal.Quotient.mk (Ideal.span {fiberPoly Q' (d j) (b j) f 0})
        (X (Sum.inl none)) ∈ D'.kerSubalgebra hD'.1 :=
      mk_X_none_mem_kerSubalgebra_fiberQuot hQ' (hd j) (hb j) hf hnlin 0
        (mk_X_inl_mem_kerSubalgebra_baseQuot_monomial hf hnlin m d' b'
          (fun k ↦ hd (e (some k))) (fun k ↦ hb (e (some k)))) hD'
    have heQ_symm_x : eQ.symm (Ideal.Quotient.mk (Ideal.span {fiberPoly Q' (d j) (b j) f 0})
        (X (Sum.inl none))) =
        Ideal.Quotient.mk (Ideal.span {basePoly (monomialFactorProd d b) f}) (X (Sum.inl j)) := by
      change Ideal.Quotient.mk _ (rename (Equiv.sumCongr e (Equiv.refl _)) (X (Sum.inl none))) = _
      rw [rename_X]
      change Ideal.Quotient.mk _ (X (Sum.inl (e none))) = _
      rw [optionFinEquiv_none]
    intro n hn
    have h0 : D' n (Ideal.Quotient.mk _ (X (Sum.inl none))) = 0 := hx_none n hn
    change eQ (D n (eQ.symm (Ideal.Quotient.mk _ (X (Sum.inl none))))) = 0 at h0
    rw [heQ_symm_x] at h0
    exact eQ.injective (h0.trans (map_zero _).symm)

end ProofHelpers

/-- Complete proof (under standard Lean axioms) of the **Ghosh–Gupta–Pal Linear Hypersurface
Makar–Limanov Rigidity Dichotomy**: over any infinite field `K` of arbitrary characteristic, if
`∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`, `f ∈ K[Z_0, Z_1]` is irreducible, and the monomial linear
hypersurface quotient `K[X_0, ..., X_{m-1}, Y, Z_0, Z_1] / (G_{r, a, f, i₀})` is Makar–Limanov
trivial over `K`, then either `f` is linearizable over `K` or `f ∈ K[u]` for some coordinate
`u` of `K[Z_0, Z_1]`. -/
theorem isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_proof
    {K : Type u} [Field K] [Infinite K] {m : ℕ} (i₀ : Fin m)
    (r : Fin m → ℕ) (a : Fin m → Polynomial K) {f : MvPolynomial (Fin 2) K}
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) (hf : Irreducible f)
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) := by
  by_contra hnlin
  cases m with
  | zero => exact Fin.elim0 i₀
  | succ m' =>
    let k : Fin (m' + 1) → ℕ := fun i ↦ Classical.choose (factor_zero_root (ha i))
    let b : Fin (m' + 1) → Polynomial K := fun i ↦
      Classical.choose (Classical.choose_spec (factor_zero_root (ha i)))
    have hb0 : ∀ i, (b i).eval 0 ≠ 0 := fun i ↦
      (Classical.choose_spec (Classical.choose_spec (factor_zero_root (ha i)))).1
    have ha_eq : ∀ i, a i = Polynomial.X ^ k i * b i := fun i ↦
      (Classical.choose_spec (Classical.choose_spec (factor_zero_root (ha i)))).2
    let d : Fin (m' + 1) → ℕ := fun i ↦ r i + k i
    have hd : ∀ i, 2 ≤ d i := fun i ↦ le_trans (hr i) (Nat.le_add_right _ _)
    have hprod_eq : monomialFactorProd r a = monomialFactorProd d b := by
      rw [monomialFactorProd_def, monomialFactorProd_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ha_eq i, map_mul, map_pow, Polynomial.aeval_X, ← mul_assoc, ← pow_add]
    have hpoly_eq : Ideal.span {monomialLinearHypersurface r a f i₀} =
        Ideal.span {linearHypersurface (monomialFactorProd d b) f (C 1 * X i₀)} := by
      rw [monomialLinearHypersurface_def, hprod_eq, map_one, one_mul]
    let e := optionFinEquiv i₀
    let d' : Fin m' → ℕ := fun j ↦ d (e (some j))
    let b' : Fin m' → Polynomial K := fun j ↦ b (e (some j))
    let Q' := monomialFactorProd d' b'
    have hQ' : Q' ≠ 0 := by
      rw [ne_eq, monomialFactorProd_eq_zero_iff]
      rintro ⟨j, hj⟩
      exact hb0 (e (some j)) (by change Polynomial.eval 0 (b' j) = 0; rw [hj, Polynomial.eval_zero])
    let eQ : (MvPolynomial (Fin (m' + 1) ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀}) ≃ₐ[K]
        FiberQuot Q' (d i₀) (b i₀) f 1 :=
      (Ideal.quotientEquivAlgOfEq K hpoly_eq).trans
        (quotLinearHypersurfaceEquivFiberQuot i₀ d b f 1)
    have hML' : Algebra.IsMakarLimanovTrivial K (FiberQuot Q' (d i₀) (b i₀) f 1) :=
      eQ.isMakarLimanovTrivial_iff.mp hML
    have hx_ML : Ideal.Quotient.mk (Ideal.span {fiberPoly Q' (d i₀) (b i₀) f 1})
        (X (Sum.inl none)) ∈
        Algebra.makarLimanovSubalgebra K (FiberQuot Q' (d i₀) (b i₀) f 1) := by
      rw [Algebra.mem_makarLimanovSubalgebra_iff]
      intro D hD
      exact mk_X_none_mem_kerSubalgebra_fiberQuot hQ' (hd i₀) (hb0 i₀) hf hnlin 1
        (mk_X_inl_mem_kerSubalgebra_baseQuot_monomial hf hnlin m' d' b'
          (fun j ↦ hd (e (some j))) (fun j ↦ hb0 (e (some j)))) hD
    rw [hML'] at hx_ML
    rcases Algebra.mem_bot.mp hx_ML with ⟨c, hc⟩
    let R₀ := MvPolynomial (Option (Fin m') ⊕ Fin 2) K
    let L₀ := FractionRing R₀
    let P := fiberCoeff Q' (d i₀) (b i₀)
    have hP : P ≠ 0 := fiberCoeff_ne_zero hQ' (d i₀) (hb0 i₀)
    let φ : FiberQuot Q' (d i₀) (b i₀) f 1 →ₐ[K] L₀ :=
      Ideal.Quotient.liftₐ (Ideal.span {fiberPoly Q' (d i₀) (b i₀) f 1})
        (linearHypersurfaceFracHom P f (C 1 * X none)) fun a ha ↦ by
          rw [fiberPoly_def, ← ker_linearHypersurfaceFracHom hP
            (exists_mem_support_ne_zero_of_irreducible hf) (C 1 * X none)] at ha
          exact ha
    have hφ := congr_arg φ hc
    rw [AlgHom.commutes] at hφ
    have hX : φ (Ideal.Quotient.mk _ (X (Sum.inl none))) =
        algebraMap R₀ L₀ (X (Sum.inl none)) := by
      change linearHypersurfaceFracHom P f (C 1 * X none) (X (Sum.inl none)) = _
      change aeval _ (X (Sum.inl none)) = _
      simp
      rfl
    have hC : algebraMap K L₀ c = algebraMap R₀ L₀ (C c) := by
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K R₀ L₀]
    rw [hX, hC] at hφ
    have hpoly : (C c : R₀) = X (Sum.inl none) := IsFractionRing.injective R₀ L₀ hφ
    have h0 := congr_arg (eval (0 : Option (Fin m') ⊕ Fin 2 → K)) hpoly
    have h1 := congr_arg (eval (fun _ : Option (Fin m') ⊕ Fin 2 ↦ (1 : K))) hpoly
    simp only [eval_C, eval_X, Pi.zero_apply] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)

end MvPolynomial
