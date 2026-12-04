/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BrillNoetherFormula
import PaperLib.AlgebraicGeometry.ModuliCurveK3.EvalBundleKernel
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Cohomology
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Divisor
import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Brill–Noether Existence Theorem

This module proves the characteristic-free **Brill–Noether existence theorem**
(`AlgebraicGeometry.brillNoether_existence`): over an algebraically closed field $k$, every
algebraic function field $F / k$ of genus $g$ and every pair of natural numbers $r, d$ with
non-negative Brill–Noether number $\rho(g, r, d) = g - (r + 1)(g - d + r) \ge 0$ admits a divisor
$D$ of degree $d$ with $\dim_k L(D) \ge r + 1$.

The proof combines:
- the boundary cases $r = 0$ and $d \ge g + r$ (direct from Riemann–Roch), and
- for $r \ge 1$ and $d < g + r$, the evaluation bundle $E_n$ on $C^n$ ($n = g - s$,
  $s = g + r - d \ge 1$) for the smooth proper two-chart curve model $C$ of $F / k$, together
  with its line-bundle filtration (`EvalBundleFiltration`), fiber-kernel bound
  (`EvalBundleKernel`), Koszul pushforward vanishing (`FlagBundleKoszul`), geometric–algebraic
  Euler-characteristic comparison (`CurveProductEuler`), and non-vanishing of the twisted Koszul
  integral (`BrillNoetherFormula`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherFormula
open scoped BigOperators

namespace AlgebraicGeometry

universe u

/-! ### 1. Algebraic Exponential Identity and Invertible Sheaf Powers -/

private lemma expNilp_nat_smul {g n : ℕ} {x : EvenCohom g n} (hx : x.HasMinDeg 2) (m : ℕ) :
    EvenCohom.expNilp ((m : ℚ) • x) = EvenCohom.expNilp x ^ m := by
  induction m with
  | zero => simp [EvenCohom.expNilp_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul, EvenCohom.expNilp_add (hx.smul _) hx, ih, pow_succ]

private lemma lineBundleClass_pullback_pow {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : LineBundleClass Y) (m : ℕ) :
    LineBundleClass.pullback f (a ^ m) = LineBundleClass.pullback f a ^ m := by
  induction m with
  | zero => simp [LineBundleClass.pullback_one]
  | succ m ih => rw [pow_succ, LineBundleClass.pullback_mul, ih, pow_succ]

private noncomputable def globalSectionsLinearEquiv (k : Type u) [CommRing k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {M N : X.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  map_add' := map_add _
  map_smul' c x := by
    simp only [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      Scheme.Modules.Hom.app_smul]
  left_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  right_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]

private lemma eulerDegree_pow_of_smooth (k : Type u) [Field k] {C : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (a : LineBundleClass C) (m : ℕ) :
    LineBundleClass.eulerDegree k (a ^ m) = (m : ℤ) * LineBundleClass.eulerDegree k a := by
  induction m with
  | zero => simp [LineBundleClass.eulerDegree_one]
  | succ m ih =>
    rw [pow_succ, LineBundleClass.eulerDegree_mul_of_smooth, ih, Nat.cast_succ]
    ring

private lemma exists_invertibleSheaf_tensorPow {X : Scheme.{u}}
    (L : InvertibleSheaf X) (e : ℕ) :
    ∃ M : InvertibleSheaf X,
      Nonempty ((bnTensPow ((InvertibleSheaf.toFiniteLocallyFree X).obj L) e).obj ≅ M.obj) ∧
      LineBundleClass.mk M = LineBundleClass.mk L ^ e := by
  induction e with
  | zero =>
    refine ⟨InvertibleSheaf.trivial X, ⟨?_⟩, ?_⟩
    · exact (InvertibleSheaf.trivialObjIsoUnit X).symm
    · simp
  | succ e ih =>
    obtain ⟨M', ⟨eM'⟩, hM'⟩ := ih
    refine ⟨InvertibleSheaf.tensorProduct M' L, ⟨?_⟩, ?_⟩
    · exact (eM' ⊗ᵢ Iso.refl L.obj) ≪≫ (InvertibleSheaf.tensorProductObjIso M' L).symm
    · rw [LineBundleClass.mk_tensorProduct, hM', pow_succ]

private lemma exists_invertibleSheaf_tensorProdPow {X : Scheme.{u}} :
    ∀ {m : ℕ} (L : Fin m → InvertibleSheaf X) (e : Fin m → ℕ),
      ∃ M : InvertibleSheaf X,
        Nonempty
          ((tensorProdPow (fun i ↦ (InvertibleSheaf.toFiniteLocallyFree X).obj (L i)) e).obj ≅
            M.obj) ∧
        LineBundleClass.mk M = ∏ i : Fin m, LineBundleClass.mk (L i) ^ e i
  | 0, _, _ => by
    refine ⟨InvertibleSheaf.trivial X, ⟨?_⟩, ?_⟩
    · exact (InvertibleSheaf.trivialObjIsoUnit X).symm
    · simp
  | m + 1, L, e => by
    obtain ⟨M₁, ⟨e₁⟩, h₁⟩ := exists_invertibleSheaf_tensorProdPow
      (fun i : Fin m ↦ L i.castSucc) (fun i : Fin m ↦ e i.castSucc)
    obtain ⟨M₂, ⟨e₂⟩, h₂⟩ := exists_invertibleSheaf_tensorPow (L (Fin.last m)) (e (Fin.last m))
    refine ⟨InvertibleSheaf.tensorProduct M₁ M₂, ⟨?_⟩, ?_⟩
    · exact (e₁ ⊗ᵢ e₂) ≪≫ (InvertibleSheaf.tensorProductObjIso M₁ M₂).symm
    · rw [LineBundleClass.mk_tensorProduct, h₁, h₂, Fin.prod_univ_castSucc]

/-! ### 2. Monomial Euler-Characteristic Evaluation for the Evaluation Bundle -/

private lemma hasFiniteCohom_and_eulerChar_evalFilPiece_monomial
    (k : Type u) [Field k] (C : Scheme.{u}) [Scheme.Over C (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] (g n r ℓ : ℕ)
    (hχC : eulerChar k (𝟙_ C.Modules) = 1 - (g : ℤ))
    (hωC : (InvertibleSheaf.relativeDifferentials k C).eulerDegree k = 2 * (g : ℤ) - 2)
    (M O1 : InvertibleSheaf C)
    (hMdeg : M.eulerDegree k = 2 * (g : ℤ) - 2 - (r : ℤ))
    (hO1deg : O1.eulerDegree k = 1) (e : Fin n → ℕ) :
    let L : Fin n → FiniteLocallyFreeSheaf (curvePow k C n) := fun j ↦
      (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj (evalFilPiece k C M j.rev)
    let T : FiniteLocallyFreeSheaf (curvePow k C n) :=
      tensorProdPow (fun a : Fin n ↦
        (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
          ((InvertibleSheaf.pullback (curvePowProj k C a)).obj O1)) (fun _ ↦ ℓ)
    HasFiniteCohom k (curvePow k C n) ((tensorProdPow L e).obj ⊗ T.obj) ∧
      (eulerChar k ((tensorProdPow L e).obj ⊗ T.obj) : ℚ) =
        EvenCohom.integral
          ((∏ j : Fin n, EvenCohom.expNilp (EvenCohom.chernRoot g n r j.rev) ^ e j) *
            (EvenCohom.todd g n * EvenCohom.expNilp ((ℓ : ℚ) • EvenCohom.eSumPt g n))) := by
  intro L T
  obtain ⟨M₁, ⟨e₁⟩, hM₁⟩ := exists_invertibleSheaf_tensorProdPow
    (fun j : Fin n ↦ evalFilPiece k C M j.rev) e
  obtain ⟨M₂, ⟨e₂⟩, hM₂⟩ := exists_invertibleSheaf_tensorProdPow
    (fun a : Fin n ↦ (InvertibleSheaf.pullback (curvePowProj k C a)).obj O1) (fun _ ↦ ℓ)
  let Mtot : InvertibleSheaf (curvePow k C n) := InvertibleSheaf.tensorProduct M₁ M₂
  let etot : (tensorProdPow L e).obj ⊗ T.obj ≅ Mtot.obj :=
    (e₁ ⊗ᵢ e₂) ≪≫ (InvertibleSheaf.tensorProductObjIso M₁ M₂).symm
  let Lfac : Fin n → LineBundleClass C :=
    fun a ↦ LineBundleClass.mk M ^ e a.rev * LineBundleClass.mk O1 ^ ℓ
  let tfac : Fin n → Fin n → ℕ := fun _ a ↦ e a.rev
  have hMtot_eq : LineBundleClass.mk Mtot = diagTwist k C Lfac tfac := by
    have hrev : (∏ j : Fin n, LineBundleClass.mk (evalFilPiece k C M j.rev) ^ e j) =
        ∏ a : Fin n, LineBundleClass.mk (evalFilPiece k C M a) ^ e a.rev :=
      Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by simp
    have hdiag_fac :
        (∏ a : Fin n,
            (∏ b : Fin n, if h : b < a then diagClassPic k C b a (ne_of_lt h) else 1) ^ e a.rev) =
        ∏ b : Fin n, ∏ a : Fin n,
          if h : b < a then diagClassPic k C b a (ne_of_lt h) ^ tfac b a else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp [tfac]
    have hM₁_exp : LineBundleClass.mk M₁ =
        (∏ a : Fin n,
          LineBundleClass.pullback (curvePowProj k C a) (LineBundleClass.mk M) ^ e a.rev) *
        (∏ b : Fin n, ∏ a : Fin n,
          if h : b < a then diagClassPic k C b a (ne_of_lt h) ^ tfac b a else 1) := by
      rw [hM₁, hrev]
      have h1 : (∏ a : Fin n, LineBundleClass.mk (evalFilPiece k C M a) ^ e a.rev) =
          ∏ a : Fin n,
            (LineBundleClass.pullback (curvePowProj k C a) (LineBundleClass.mk M) ^ e a.rev *
              (∏ b : Fin n,
                if h : b < a then diagClassPic k C b a (ne_of_lt h) else 1) ^ e a.rev) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [lineBundleClass_evalFilPiece_eq_ite, mul_pow]
      rw [h1, Finset.prod_mul_distrib, hdiag_fac]
    have hM₂_exp : LineBundleClass.mk M₂ =
        ∏ a : Fin n,
          LineBundleClass.pullback (curvePowProj k C a) (LineBundleClass.mk O1) ^ ℓ := by
      rw [hM₂]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [LineBundleClass.pullback_mk]
    have hbox : (∏ a : Fin n, LineBundleClass.pullback (curvePowProj k C a) (Lfac a)) =
        (∏ a : Fin n,
          LineBundleClass.pullback (curvePowProj k C a) (LineBundleClass.mk M) ^ e a.rev) *
        (∏ a : Fin n,
          LineBundleClass.pullback (curvePowProj k C a) (LineBundleClass.mk O1) ^ ℓ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp only [Lfac, LineBundleClass.pullback_mul, lineBundleClass_pullback_pow]
    rw [diagTwist_def]
    dsimp only [Mtot]
    rw [LineBundleClass.mk_tensorProduct, hM₁_exp, hM₂_exp, hbox]
    ac_rfl
  obtain ⟨hfin_dt, hchi_dt⟩ :=
    hasFiniteCohomClass_and_eulerCharClass_diagTwist k C g hχC hωC n Lfac tfac
  rw [← hMtot_eq, hasFiniteCohomClass_mk] at hfin_dt
  rw [← hMtot_eq, eulerCharClass_mk] at hchi_dt
  have hfin : HasFiniteCohom k (curvePow k C n) ((tensorProdPow L e).obj ⊗ T.obj) :=
    HasFiniteCohom.of_iso k etot.symm hfin_dt
  refine ⟨hfin, ?_⟩
  rw [eulerChar_congr k etot, hchi_dt, EvenCohom.diagIntegral_eq]
  have hdeg : ∀ a : Fin n,
      (LineBundleClass.eulerDegree k (Lfac a) : ℚ) =
        (e a.rev : ℚ) * (2 * (g : ℚ) - 2 - (r : ℚ)) + (ℓ : ℚ) := by
    intro a
    have h1 : LineBundleClass.eulerDegree k (Lfac a) =
        (e a.rev : ℤ) * (2 * (g : ℤ) - 2 - (r : ℤ)) + (ℓ : ℤ) := by
      dsimp only [Lfac]
      rw [LineBundleClass.eulerDegree_mul_of_smooth, eulerDegree_pow_of_smooth,
        eulerDegree_pow_of_smooth, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
        hMdeg, hO1deg, mul_one]
    rw [h1]
    push_cast
    ring
  have hexp_eq :
      (∑ a : Fin n, (LineBundleClass.eulerDegree k (Lfac a) : ℚ) • EvenCohom.ePt a) -
        ∑ b : Fin n, ∑ a : Fin n,
          (if b < a then (tfac b a : ℚ) • EvenCohom.eDelta b a else 0) =
      (∑ j : Fin n, (e j : ℚ) • EvenCohom.chernRoot g n r j.rev) +
        (ℓ : ℚ) • EvenCohom.eSumPt g n := by
    have hsum_rev : (∑ j : Fin n, (e j : ℚ) • EvenCohom.chernRoot g n r j.rev) =
        ∑ a : Fin n, (e a.rev : ℚ) • EvenCohom.chernRoot g n r a :=
      Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp
    rw [hsum_rev, EvenCohom.eSumPt_eq, Finset.smul_sum]
    have hpt :
        (∑ a : Fin n, (LineBundleClass.eulerDegree k (Lfac a) : ℚ) • EvenCohom.ePt (g := g) a) =
        (∑ a : Fin n,
          (e a.rev : ℚ) • ((2 * (g : ℚ) - 2 - (r : ℚ)) • EvenCohom.ePt (g := g) a)) +
        ∑ a : Fin n, (ℓ : ℚ) • EvenCohom.ePt (g := g) a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hdeg a, add_smul, mul_smul]
    have hdel : (∑ b : Fin n, ∑ a : Fin n,
          (if b < a then (tfac b a : ℚ) • EvenCohom.eDelta (g := g) b a else 0)) =
        ∑ a : Fin n, (e a.rev : ℚ) •
          ∑ b ∈ Finset.univ.filter (· < a), EvenCohom.eDelta (g := g) b a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum, Finset.sum_filter]
    have hcr : (∑ a : Fin n, (e a.rev : ℚ) • EvenCohom.chernRoot g n r a) =
        (∑ a : Fin n, (e a.rev : ℚ) • ((2 * (g : ℚ) - 2 - (r : ℚ)) • EvenCohom.ePt a)) -
        ∑ a : Fin n, (e a.rev : ℚ) •
          ∑ b ∈ Finset.univ.filter (· < a), EvenCohom.eDelta b a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [EvenCohom.chernRoot_eq, EvenCohom.chernRootGen_eq, smul_sub]
    rw [hpt, hdel, hcr]
    abel
  have hprod_exp :
      EvenCohom.expNilp
          ((∑ j : Fin n, (e j : ℚ) • EvenCohom.chernRoot g n r j.rev) +
            (ℓ : ℚ) • EvenCohom.eSumPt g n) =
        (∏ j : Fin n, EvenCohom.expNilp (EvenCohom.chernRoot g n r j.rev) ^ e j) *
          EvenCohom.expNilp ((ℓ : ℚ) • EvenCohom.eSumPt g n) := by
    have hmin1 : (∑ j : Fin n, (e j : ℚ) • EvenCohom.chernRoot g n r j.rev).HasMinDeg 2 :=
      EvenCohom.HasMinDeg.sum fun j _ ↦ (EvenCohom.hasMinDeg_chernRoot g n r j.rev).smul _
    have hmin2 : ((ℓ : ℚ) • EvenCohom.eSumPt g n).HasMinDeg 2 :=
      EvenCohom.hasMinDeg_eSumPt.smul _
    rw [EvenCohom.expNilp_add hmin1 hmin2,
      EvenCohom.expNilp_sum Finset.univ _
        fun j _ ↦ (EvenCohom.hasMinDeg_chernRoot g n r j.rev).smul _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact expNilp_nat_smul (EvenCohom.hasMinDeg_chernRoot g n r j.rev) (e j)
  rw [EvenCohom.diagClass_eq, hexp_eq, hprod_exp]
  congr 1
  ring

/-! ### 4. Brill–Noether Existence Theorem -/

/-- **Brill–Noether existence theorem.** Over an algebraically closed field `k`, for every
algebraic function field `F / k` of genus `g` and all `r, d : ℕ` with non-negative Brill–Noether
number `ρ(g, r, d) = g - (r + 1) * (g - d + r) ≥ 0`, there exists a divisor `D` of degree `d`
with `r + 1 ≤ dim_k L(D)`. -/
theorem brillNoether_existence (k : Type u) [Field k] [IsAlgClosed k]
    (F : Type u) [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F)
    (r d : ℕ) (hρ : 0 ≤ brillNoetherNumber (TauCeti.genus k F : ℤ) (r : ℤ) (d : ℤ)) :
    ∃ D : TauCeti.Divisor k F,
      TauCeti.Divisor.degree D = (d : ℤ) ∧
      r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) := by
  set g : ℕ := TauCeti.genus k F with hg_def
  have hk : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨P₀⟩ := TauCeti.Place.nonempty hF
  have hP₀ : P₀.degree = 1 :=
    TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P₀ hF
  obtain ⟨K, hK⟩ := TauCeti.exists_isRiemannRochDivisor hF hk
  have hKdeg : TauCeti.Divisor.degree K = 2 * (g : ℤ) - 2 := hK.degree_eq hF hk
  -- Boundary case 1: `r = 0`.
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨(d : ℤ) • WeilDivisor.ofPoint P₀, ?_, ?_⟩
    · rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
    · have h0 : (0 : TauCeti.Divisor k F) ≤ (d : ℤ) • WeilDivisor.ofPoint P₀ :=
        zsmul_nonneg (WeilDivisor.ofPoint_nonneg P₀) (Nat.cast_nonneg d)
      have h1 : (1 : F) ∈ TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P₀) :=
        TauCeti.one_mem_riemannRochSpace_iff.mpr h0
      have hne : TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P₀) ≠ ⊥ := by
        intro hbot
        have : (1 : F) = 0 := by
          rw [hbot] at h1
          exact h1
        exact one_ne_zero this
      have _ : FiniteDimensional k
          (TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P₀)) :=
        TauCeti.finiteDimensional_riemannRochSpace hF _
      rw [← TauCeti.Divisor.dim_def]
      exact (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hne
  -- Boundary case 2: `g + r ≤ d`.
  by_cases hd_ge : g + r ≤ d
  · refine ⟨(d : ℤ) • WeilDivisor.ofPoint P₀, ?_, ?_⟩
    · rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
    · have hrr := (TauCeti.Divisor.isRiemannRochDivisor_iff.mp hK)
        ((d : ℤ) • WeilDivisor.ofPoint P₀)
      rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, Nat.cast_one,
        mul_one, TauCeti.Divisor.dim_def] at hrr
      omega
  -- Main Brill–Noether case: `1 ≤ r` and `d < g + r`.
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hd_lt : d < g + r := Nat.lt_of_not_ge hd_ge
  set s : ℕ := g + r - d with hs_def
  have hs : 1 ≤ s := by omega
  have hbn : (r + 1) * s ≤ g := by
    rw [brillNoetherNumber_def] at hρ
    have hsz : (g : ℤ) - (d : ℤ) + (r : ℤ) = (s : ℤ) := by omega
    rw [hsz] at hρ
    have hmul : (((r + 1) * s : ℕ) : ℤ) ≤ (g : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp hmul
  set n : ℕ := g - s with hn_def
  set v : ℕ := n - r + s with hv_def
  have hrs_le : r * s ≤ n := by
    have : r * s + s = (r + 1) * s := by ring
    omega
  have hrn : r ≤ n := le_trans (Nat.le_mul_of_pos_right r hs) hrs_le
  have hv_eq : v = g - r := by omega
  -- Construct the smooth proper curve model `C` of `F / k`.
  obtain ⟨x, hxt⟩ := hF.exists_transcendental
  have hx : x ≠ 0 := hxt.ne_zero
  let C : Scheme.{u} := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  have _ : IsProper (C ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.twoChartModel.isProper
  have _ : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField hxt
  have _ : IsNoetherian C :=
    TauCeti.AlgebraicGeometry.twoChartModel.isNoetherian
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    inferInstance
  have hco : ∀ y : C, Order.coheight y ≤ 1 :=
    TauCeti.AlgebraicGeometry.twoChartModel.coheight_le_one
  have _ : ConnectedSpace C := inferInstance
  -- Verify `χ(𝒪_C) = 1 - g` and `deg(Ω_{C/k}) = 2g - 2`.
  have hχC : eulerChar k (𝟙_ C.Modules) = 1 - (g : ℤ) := by
    have hrr0 :=
      TauCeti.AlgebraicGeometry.twoChartModel.eulerCharBelow_sheaf_eq_degree_add_one_sub_genus
        (hF := hF) (hx := hx) hxt hk 0
    simp only [map_zero, zero_add] at hrr0
    obtain ⟨W₀, W₁, hW₀, hW₁, hWcov⟩ := C.exists_two_affine_opens_of_smooth (k := k)
    have hvanO : ∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology (𝟙_ C.Modules) q) :=
      subsingleton_cohomology_of_two_le_of_isAffineOpen (𝟙_ C.Modules) hW₀ hW₁ (hW₀.inf hW₁) hWcov
    have hunit_eq : eulerCharBelow k C (𝟙_ C.Modules) 2 =
        eulerCharBelow k C (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor C)) 2 :=
      eulerCharBelow_congr k (SchemeWeilDivisor.unitIsoSheafZero hco) 2
    rw [eulerChar_eq_eulerCharBelow_of_vanish k hvanO, hunit_eq, hrr0]
  have hωC : (InvertibleSheaf.relativeDifferentials k C).eulerDegree k = 2 * (g : ℤ) - 2 :=
    TauCeti.AlgebraicGeometry.twoChartModel.eulerDegree_relativeDifferentials hxt hk
  have _ := finiteDimensional_cohomology_one_trivial_of_isProper k (X := C)
    (TauCeti.AlgebraicGeometry.twoChartModel.topologicalKrullDim_eq_one hxt)
  -- Set `M = 𝒪_C(K - r·P₀)` and `O1 = 𝒪_C(P₀)`.
  let D_M : TauCeti.Divisor k F := K - (r : ℤ) • WeilDivisor.ofPoint P₀
  let D_M_sch : SchemeWeilDivisor C :=
    (TauCeti.AlgebraicGeometry.twoChartModel.equivDivisor hxt).symm D_M
  let M : InvertibleSheaf C := SchemeWeilDivisor.toInvertibleSheaf hco D_M_sch
  have hM_eq : LineBundleClass.mk M = SchemeWeilDivisor.toLineBundleClass hco D_M_sch :=
    ((SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hco).mpr ⟨Iso.refl _⟩).symm
  have hMdeg : M.eulerDegree k = 2 * (g : ℤ) - 2 - (r : ℤ) := by
    rw [← LineBundleClass.eulerDegree_mk, hM_eq,
      LineBundleClass.eulerDegree_toLineBundleClass k hco D_M_sch,
      TauCeti.AlgebraicGeometry.twoChartModel.relativeDegree_equivDivisor_symm,
      TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      hKdeg, hP₀, Nat.cast_one, mul_one]
  let D_P₀_sch : SchemeWeilDivisor C :=
    (TauCeti.AlgebraicGeometry.twoChartModel.equivDivisor hxt).symm (WeilDivisor.ofPoint P₀)
  let O1 : InvertibleSheaf C := SchemeWeilDivisor.toInvertibleSheaf hco D_P₀_sch
  have hO1_eq : LineBundleClass.mk O1 = SchemeWeilDivisor.toLineBundleClass hco D_P₀_sch :=
    ((SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hco).mpr ⟨Iso.refl _⟩).symm
  have hO1deg : O1.eulerDegree k = 1 := by
    rw [← LineBundleClass.eulerDegree_mk, hO1_eq,
      LineBundleClass.eulerDegree_toLineBundleClass k hco D_P₀_sch,
      TauCeti.AlgebraicGeometry.twoChartModel.relativeDegree_equivDivisor_symm,
      TauCeti.Divisor.degree_ofPoint, hP₀, Nat.cast_one]
  -- Exhibit `v` linearly independent global sections of `M`.
  let eM_obj : M.obj ≅ SchemeWeilDivisor.sheaf D_M_sch :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hco D_M_sch)
  let eM_sec : Γ(M.obj, ⊤) ≃ₗ[k] ↥(TauCeti.riemannRochSpace D_M) :=
    (globalSectionsLinearEquiv k eM_obj).trans
      ((TauCeti.AlgebraicGeometry.twoChartModel.globalSectionsEquivRiemannRochSpace hxt
          D_M_sch).trans
        (LinearEquiv.ofEq _ _
          (congrArg TauCeti.riemannRochSpace (AddEquiv.apply_symm_apply _ _))))
  have _ : FiniteDimensional k ↥(TauCeti.riemannRochSpace D_M) :=
    TauCeti.finiteDimensional_riemannRochSpace hF D_M
  have _ : FiniteDimensional k Γ(M.obj, ⊤) := eM_sec.symm.finiteDimensional
  have hv_le : v ≤ Module.finrank k Γ(M.obj, ⊤) := by
    rw [eM_sec.finrank_eq]
    have hrrM := (TauCeti.Divisor.isRiemannRochDivisor_iff.mp hK) D_M
    have hsubK : K - D_M = (r : ℤ) • WeilDivisor.ofPoint P₀ := by
      dsimp only [D_M]
      abel
    have hdegM : TauCeti.Divisor.degree D_M = 2 * (g : ℤ) - 2 - (r : ℤ) := by
      dsimp only [D_M]
      rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
        hKdeg, hP₀, Nat.cast_one, mul_one]
    have hdim_pos : 1 ≤ TauCeti.Divisor.dim ((r : ℤ) • WeilDivisor.ofPoint P₀) := by
      have h0 : (0 : TauCeti.Divisor k F) ≤ (r : ℤ) • WeilDivisor.ofPoint P₀ :=
        zsmul_nonneg (WeilDivisor.ofPoint_nonneg P₀) (Nat.cast_nonneg r)
      have h1 : (1 : F) ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint P₀) :=
        TauCeti.one_mem_riemannRochSpace_iff.mpr h0
      have hne : TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint P₀) ≠ ⊥ := by
        intro hbot
        have : (1 : F) = 0 := by
          rw [hbot] at h1
          exact h1
        exact one_ne_zero this
      exact (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hne
    rw [hdegM, hsubK] at hrrM
    rw [← TauCeti.Divisor.dim_def]
    omega
  let bM := Module.finBasis k Γ(M.obj, ⊤)
  let sec : Fin v → (𝟙_ C.Modules ⟶ M.obj) :=
    fun j ↦ M.obj.unitHomEquivTop.symm (bM ⟨j.1, lt_of_lt_of_le j.2 hv_le⟩)
  have hsec_ind : LinearIndependent k (fun j : Fin v ↦ M.obj.unitHomEquivTop (sec j)) := by
    have hfun : (fun j : Fin v ↦ M.obj.unitHomEquivTop (sec j)) =
        fun j : Fin v ↦ bM ⟨j.1, lt_of_lt_of_le j.2 hv_le⟩ := by
      funext j
      exact Equiv.apply_symm_apply _ _
    rw [hfun]
    exact bM.linearIndependent.comp (fun j : Fin v ↦ ⟨j.1, lt_of_lt_of_le j.2 hv_le⟩)
      fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  -- Proof by contradiction.
  by_contra hno
  push Not at hno
  -- Step 1: Under `hno`, the dualized Koszul evaluation map on `X_r` must be an epimorphism.
  have hepi : Epi (evalFlagKoszulMap k C n r v M sec) := by
    by_contra hnot
    obtain ⟨P, hP_sec, hker_le⟩ :=
      exists_point_high_kernel_of_not_epi k C M sec hsec_ind hnot
    have hdimC : topologicalKrullDim C = 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
    let pt : Fin n → CodimensionOnePoint C := fun a ↦
      ⟨P a (IsLocalRing.closedPoint k),
        coheight_eq_of_isClosed_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
          (isClosed_singleton_of_section (hP_sec a))⟩
    have hker_cart : ∀ a : Fin n, (P a).ker.IsEffectiveCartier := fun a ↦
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (P a) (hP_sec a)).isEffectiveCartier
    have hprod_cart : (∏ a : Fin n, (P a).ker).IsEffectiveCartier :=
      TauCeti.isEffectiveCartier_prod fun a _ ↦ hker_cart a
    let E_sch : SchemeWeilDivisor C := ∑ a : Fin n, WeilDivisor.ofPoint (pt a)
    have hclass_prod : LineBundleClass.mk hprod_cart.toInvertibleSheaf =
        SchemeWeilDivisor.toLineBundleClass hco (-E_sch) := by
      have h1 := LineBundleClass.mk_toInvertibleSheaf_prod (s := (Finset.univ : Finset (Fin n)))
        (I := fun a ↦ (P a).ker) (fun a _ ↦ hker_cart a)
      have h2 : LineBundleClass.mk hprod_cart.toInvertibleSheaf =
          ∏ a : Fin n, LineBundleClass.mk (hker_cart a).toInvertibleSheaf := by
        rw [LineBundleClass.mk_toInvertibleSheaf_congr hprod_cart
          (TauCeti.isEffectiveCartier_prod fun a _ ↦ hker_cart a) rfl, h1]
        exact Finset.prod_attach Finset.univ
          (fun a ↦ LineBundleClass.mk (hker_cart a).toInvertibleSheaf)
      have h3 : ∀ a : Fin n, LineBundleClass.mk (hker_cart a).toInvertibleSheaf =
          SchemeWeilDivisor.toLineBundleClass hco (-WeilDivisor.ofPoint (pt a)) := by
        intro a
        rw [Eq.comm, SchemeWeilDivisor.toLineBundleClass_eq_mk_iff]
        refine ⟨?_⟩
        have _ : IsClosedImmersion (P a) :=
          Scheme.Hom.isClosedImmersion_of_comp_eq_id (P a) (hP_sec a)
        exact eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hco _) ≪≫
          (Scheme.Hom.kerSheafIsoNegPoint (P a) (x := pt a) rfl hco).symm ≪≫
          (eqToIso (hker_cart a).toInvertibleSheaf_obj).symm
      have h4 : ∀ s : Finset (Fin n),
          SchemeWeilDivisor.toLineBundleClass hco (-(∑ a ∈ s, WeilDivisor.ofPoint (pt a))) =
            ∏ a ∈ s, SchemeWeilDivisor.toLineBundleClass hco (-WeilDivisor.ofPoint (pt a)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [SchemeWeilDivisor.toLineBundleClass_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, neg_add, SchemeWeilDivisor.toLineBundleClass_add,
            Finset.prod_insert ha, ih]
      rw [h2, Finset.prod_congr rfl fun a _ ↦ h3 a, ← h4]
    have hclass_tens :
        LineBundleClass.mk (InvertibleSheaf.tensorProduct M hprod_cart.toInvertibleSheaf) =
          SchemeWeilDivisor.toLineBundleClass hco (D_M_sch - E_sch) := by
      rw [LineBundleClass.mk_tensorProduct, hM_eq, hclass_prod, sub_eq_add_neg,
        SchemeWeilDivisor.toLineBundleClass_add]
    obtain ⟨e_tens⟩ :=
      (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff (hX := hco)).mp hclass_tens.symm
    let e_sheaf : M.obj ⊗ (∏ a : Fin n, (P a).ker).sheaf ≅
        SchemeWeilDivisor.sheaf (D_M_sch - E_sch) :=
      (Iso.refl M.obj ⊗ᵢ (eqToIso hprod_cart.toInvertibleSheaf_obj).symm) ≪≫
        (InvertibleSheaf.tensorProductObjIso M hprod_cart.toInvertibleSheaf).symm ≪≫
        e_tens.symm ≪≫ eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hco (D_M_sch - E_sch))
    let E_div : TauCeti.Divisor k F :=
      TauCeti.AlgebraicGeometry.twoChartModel.equivDivisor hxt E_sch
    have hE_deg : TauCeti.Divisor.degree E_div = (n : ℤ) := by
      dsimp only [E_div, E_sch]
      rw [TauCeti.AlgebraicGeometry.twoChartModel.degree_equivDivisor, map_sum]
      have hterm : ∀ a : Fin n,
          SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) (WeilDivisor.ofPoint (pt a)) = 1 :=
        fun a ↦ TauCeti.AlgebraicGeometry.relativeDegree_ofPoint_of_section (hP_sec a)
          (x₀ := pt a) rfl
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
      simp
    let D : TauCeti.Divisor k F := (r : ℤ) • WeilDivisor.ofPoint P₀ + E_div
    have hD_deg : TauCeti.Divisor.degree D = (d : ℤ) := by
      dsimp only [D]
      rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
        hP₀, Nat.cast_one, mul_one, hE_deg]
      omega
    have hKD_eq : K - D = TauCeti.AlgebraicGeometry.twoChartModel.equivDivisor hxt
        (D_M_sch - E_sch) := by
      rw [map_sub, AddEquiv.apply_symm_apply]
      dsimp only [D, D_M, E_div]
      abel
    let e_glob : Γ(M.obj ⊗ (∏ a : Fin n, (P a).ker).sheaf, ⊤) ≃ₗ[k]
        ↥(TauCeti.riemannRochSpace (K - D)) :=
      (globalSectionsLinearEquiv k e_sheaf).trans
        ((TauCeti.AlgebraicGeometry.twoChartModel.globalSectionsEquivRiemannRochSpace hxt
            (D_M_sch - E_sch)).trans
          (LinearEquiv.ofEq _ _ (congrArg TauCeti.riemannRochSpace hKD_eq.symm)))
    have hdimKD : s ≤ TauCeti.Divisor.dim (K - D) := by
      rw [TauCeti.Divisor.dim_def, ← e_glob.finrank_eq]
      have hvs : v - (n - r) = s := by omega
      omega
    have hrrD := (TauCeti.Divisor.isRiemannRochDivisor_iff.mp hK) D
    rw [hD_deg, TauCeti.Divisor.dim_def] at hrrD
    have hD_big : r + 1 ≤ Module.finrank k (TauCeti.riemannRochSpace D) := by omega
    exact absurd hD_big (not_le.mpr (hno D hD_deg))
  -- Step 2: Vanishing of all twisted Koszul pushforward integrals contradicts the formula.
  have hvan : ∀ ℓ : ℕ,
      EvenCohom.integral
        (EvenCohom.koszulPush r v (fun a ↦ EvenCohom.expNilp (EvenCohom.chernRoot g n r a)) *
          EvenCohom.todd g n * EvenCohom.expNilp ((ℓ : ℚ) • EvenCohom.eSumPt g n)) = 0 := by
    intro ℓ
    have _ : IsProper (curvePow k C n ↘ Spec (.of k)) := instIsProperCurvePow k C n
    let L : Fin n → FiniteLocallyFreeSheaf (curvePow k C n) := fun j ↦
      (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj (evalFilPiece k C M j.rev)
    let T : FiniteLocallyFreeSheaf (curvePow k C n) :=
      tensorProdPow (fun a : Fin n ↦
        (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
          ((InvertibleSheaf.pullback (curvePowProj k C a)).obj O1)) (fun _ ↦ ℓ)
    have hzero := integral_koszulPush_eq_zero_of_epi k hrn (evalBundle k C n M) L
      (hasLineBundleFiltration_evalBundle k C n M) T
      (fun j ↦ EvenCohom.expNilp (EvenCohom.chernRoot g n r j.rev))
      (EvenCohom.todd g n * EvenCohom.expNilp ((ℓ : ℚ) • EvenCohom.eSumPt g n))
      (fun e ↦ hasFiniteCohom_and_eulerChar_evalFilPiece_monomial k C g n r ℓ
        hχC hωC M O1 hMdeg hO1deg e)
      (evalFlagKoszulMap k C n r v M sec)
    have hperm :
        EvenCohom.koszulPush r v
            (fun j : Fin n ↦ EvenCohom.expNilp (EvenCohom.chernRoot g n r j.rev)) =
          EvenCohom.koszulPush r v
            (fun a : Fin n ↦ EvenCohom.expNilp (EvenCohom.chernRoot g n r a)) :=
      koszulPush_comp_perm r v
        (fun a : Fin n ↦ EvenCohom.expNilp (EvenCohom.chernRoot g n r a)) Fin.revPerm
    rw [hperm, ← mul_assoc] at hzero
    exact hzero
  obtain ⟨ℓ, hℓ⟩ :=
    BrillNoetherFormula.exists_koszulPush_eval_ne_zero hr hs hbn hn_def
  exact hℓ (hvan ℓ)

end AlgebraicGeometry

end

end
