module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2PowDuality
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Generic Parameter Field $\mathbb{C}(X)$, Localization, and Contravariant Anisotropy

This module develops the field-theoretic and Hermitian-form infrastructure on the generic rational
function field $\mathbb{C}(X) = \mathrm{RatFunc}\,\mathbb{C}$ needed for Lusztig divided powers,
complete reducibility, and specialization to the root of unity $v_0 = e^{\pi i / (3(k + 4))}$:

- `g2RatParam`: the generic unit $X \in \mathbb{C}(X)^\times$, proved to satisfy `ValidParam`,
  $X^2 + 1 \neq 0$, and $X^{12} + 1 \neq 0$.
- `laurentSpec`: specialization ring homomorphism `laurentSubring g2RatParam →+* F` sending
  $X \mapsto v$ for any field `F` and unit `v : Fˣ`, built from injectivity of
  `TauCeti.laurentEval g2RatParam`.
- `conjRatFunc`, `ratFuncAt`, and `evalAt`: coefficientwise complex conjugation on $\mathbb{C}(X)$
  and the local specialization subring $\{f \in \mathbb{C}(X) \mid \mathrm{denom}(f)(c) \neq 0\}$
  with evaluation `evalAt c : ratFuncAt c →+* ℂ`.
- `powFormK`, `powFormK_anisotropic`, `powFormK_actE_adj`, `powFormK_actF_adj`, and
  `powFormK_isCompl_orth`: the sesquilinear contravariant form on $V^{\otimes n}_{\mathbb{C}(X)}$,
  proved anisotropic via polynomial specialization at positive integers, yielding orthogonal
  complements `U ⊕ U^⊥ = ⊤` for every submodule `U`.
- `g2RootOfUnityUnit`: the root-of-unity unit $v_0 = e^{\pi i / (3(k + 4))} \in \mathbb{C}^\times$
  with `IsPrimitiveRoot` properties for $v_0^2$ and $(v_0^3)^2$, `ValidParam`, $v_0^2 + 1 \neq 0$,
  and $v_0^{12} + 1 \neq 0$ for all $k \ge 1$.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section GenericRatFunc

open scoped LaurentPolynomial

/-! ### 1. Generic Parameter `g2RatParam` and `laurentSpec` -/

/-- The generic quantum parameter $X \in \mathbb{C}(X)^\times$. -/
noncomputable def g2RatParam : (RatFunc ℂ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

@[simp] lemma g2RatParam_val : (g2RatParam : RatFunc ℂ) = RatFunc.X := rfl

lemma g2RatParam_pow_ne_one {n : ℕ} (hn : n ≠ 0) :
    (g2RatParam : RatFunc ℂ) ^ n ≠ 1 := by
  intro h
  have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ n) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]
    exact h
  have h2 : (Polynomial.X : Polynomial ℂ) ^ n = 1 := RatFunc.algebraMap_injective ℂ h1
  have hdeg := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  exact hn hdeg

lemma g2RatParam_zpow_ne_one {n : ℤ} (hn : n ≠ 0) :
    (g2RatParam : RatFunc ℂ) ^ n ≠ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by omega
    simpa [zpow_natCast] using g2RatParam_pow_ne_one hm
  · have hm : m ≠ 0 := by omega
    intro h
    rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    exact g2RatParam_pow_ne_one hm h

lemma g2RatParam_valid : ValidParam g2RatParam where
  denom_ne_zero := by
    intro i h
    have h0 : (g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ) -
        (g2RatParam : RatFunc ℂ) ^ (-(g2Deg i : ℤ)) = 0 := h
    have h1 : (g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ) =
        (g2RatParam : RatFunc ℂ) ^ (-(g2Deg i : ℤ)) := sub_eq_zero.mp h0
    have h2 : (g2RatParam : RatFunc ℂ) ^ (2 * (g2Deg i : ℤ)) = 1 := by
      have hm := congrArg (· * (g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ)) h1
      rw [← zpow_add₀ g2RatParam.ne_zero, ← zpow_add₀ g2RatParam.ne_zero, neg_add_cancel,
        zpow_zero] at hm
      simpa [two_mul] using hm
    refine g2RatParam_zpow_ne_one ?_ h2
    fin_cases i <;> decide

lemma g2RatParam_sq_add_one_ne_zero : (g2RatParam : RatFunc ℂ) ^ 2 + 1 ≠ 0 := by
  intro h
  have h2 : (g2RatParam : RatFunc ℂ) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h
  have h4 : (g2RatParam : RatFunc ℂ) ^ 4 = 1 := by
    calc (g2RatParam : RatFunc ℂ) ^ 4 = ((g2RatParam : RatFunc ℂ) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h2]
      _ = 1 := by ring
  exact g2RatParam_pow_ne_one (by decide : 4 ≠ 0) h4

lemma g2RatParam_pow12_add_one_ne_zero : (g2RatParam : RatFunc ℂ) ^ 12 + 1 ≠ 0 := by
  intro h
  have h12 : (g2RatParam : RatFunc ℂ) ^ 12 = -1 := eq_neg_of_add_eq_zero_left h
  have h24 : (g2RatParam : RatFunc ℂ) ^ 24 = 1 := by
    calc (g2RatParam : RatFunc ℂ) ^ 24 = ((g2RatParam : RatFunc ℂ) ^ 12) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h12]
      _ = 1 := by ring
  exact g2RatParam_pow_ne_one (by decide : 24 ≠ 0) h24

private lemma laurentEval_toLaurent_mem {F : Type*} [Field F] [Algebra ℤ F] (v : Fˣ)
    (f : Polynomial ℤ) :
    TauCeti.laurentEval (R := ℤ) v f.toLaurent ∈ laurentSubring v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (laurentSubring v).add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C, map_pow,
      Polynomial.toLaurent_X, map_mul, map_pow, AlgHom.apply_laurentPolynomial_C, eq_intCast,
      TauCeti.laurentEval_T, zpow_one]
    exact (laurentSubring v).mul_mem (intCast_mem _ a) (pow_mem (mem_laurentSubring_v v) n)

lemma mem_laurentSubring_laurentEval {F : Type*} [Field F] [Algebra ℤ F] (v : Fˣ)
    (p : ℤ[T;T⁻¹]) :
    TauCeti.laurentEval (R := ℤ) v p ∈ laurentSubring v := by
  induction p using LaurentPolynomial.induction_on_mul_T with
  | mul_T f n =>
    rw [map_mul, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val]
    exact (laurentSubring v).mul_mem (laurentEval_toLaurent_mem v f) (mem_laurentSubring_zpow v _)

private lemma laurentEval_toLaurent_g2RatParam (f : Polynomial ℤ) :
    TauCeti.laurentEval (R := ℤ) g2RatParam f.toLaurent =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.map (Int.castRingHom ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C, map_pow,
      Polynomial.toLaurent_X, map_mul, map_pow, AlgHom.apply_laurentPolynomial_C, eq_intCast,
      TauCeti.laurentEval_T, zpow_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X]
    have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C ((Int.castRingHom ℂ) a)) =
        (a : RatFunc ℂ) := by
      rw [eq_intCast, Polynomial.C_eq_intCast, map_intCast]
    rw [hC, g2RatParam_val]

lemma laurentEval_g2RatParam_injective :
    Function.Injective (TauCeti.laurentEval (R := ℤ) g2RatParam) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  induction p using LaurentPolynomial.induction_on_mul_T with
  | mul_T f n =>
    rw [map_mul, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val] at hp
    have hnz : (g2RatParam : RatFunc ℂ) ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ g2RatParam.ne_zero
    have hf0 : TauCeti.laurentEval (R := ℤ) g2RatParam f.toLaurent = 0 :=
      (mul_eq_zero.mp hp).resolve_right hnz
    rw [laurentEval_toLaurent_g2RatParam] at hf0
    have hmap0 : f.map (Int.castRingHom ℂ) = 0 :=
      RatFunc.algebraMap_injective ℂ (by rw [hf0, map_zero])
    have hf : f = 0 := Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (by rw [hmap0, Polynomial.map_zero])
    rw [hf, map_zero, zero_mul]

lemma laurentSubring_g2RatParam_eq_range :
    laurentSubring g2RatParam =
      (TauCeti.laurentEval (R := ℤ) g2RatParam).toRingHom.range := by
  apply le_antisymm
  · apply laurentSubring_le_of_mem
    · exact ⟨LaurentPolynomial.T 1, by simp [TauCeti.laurentEval_T]⟩
    · exact ⟨LaurentPolynomial.T (-1), by simp [TauCeti.laurentEval_T]⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_laurentSubring_laurentEval g2RatParam p

/-- Ring isomorphism `ℤ[T; T⁻¹] ≃+* laurentSubring g2RatParam`. -/
noncomputable def laurentRatEquiv : ℤ[T;T⁻¹] ≃+* laurentSubring g2RatParam :=
  RingEquiv.ofBijective
    ((TauCeti.laurentEval (R := ℤ) g2RatParam).toRingHom.codRestrict
      (laurentSubring g2RatParam) (mem_laurentSubring_laurentEval g2RatParam))
    ⟨fun _ _ h ↦ laurentEval_g2RatParam_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
       rw [laurentSubring_g2RatParam_eq_range] at hx
       obtain ⟨p, hp⟩ := hx
       exact ⟨p, Subtype.ext hp⟩⟩

/-- Specialization ring homomorphism `laurentSubring g2RatParam →+* F` sending `X ↦ v`. -/
noncomputable def laurentSpec {F : Type*} [Field F] (v : Fˣ) :
    laurentSubring g2RatParam →+* F :=
  (TauCeti.laurentEval (R := ℤ) v).toRingHom.comp laurentRatEquiv.symm.toRingHom

lemma laurentSpec_laurentEval {F : Type*} [Field F] [inst : Algebra ℤ F] (v : Fˣ)
    (p : ℤ[T;T⁻¹]) :
    laurentSpec v ⟨TauCeti.laurentEval (R := ℤ) g2RatParam p,
      mem_laurentSubring_laurentEval g2RatParam p⟩ = TauCeti.laurentEval (R := ℤ) v p := by
  have hA : Ring.toIntAlgebra F = inst := Subsingleton.elim _ _
  subst hA
  change TauCeti.laurentEval (R := ℤ) v (laurentRatEquiv.symm (laurentRatEquiv p)) = _
  rw [RingEquiv.symm_apply_apply]

lemma laurentSpec_v {F : Type*} [Field F] (v : Fˣ) :
    laurentSpec v ⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ = (v : F) := by
  have h := laurentSpec_laurentEval v (LaurentPolynomial.T 1)
  simpa [TauCeti.laurentEval_T] using h

lemma laurentSpec_v_inv {F : Type*} [Field F] (v : Fˣ) :
    laurentSpec v ⟨(g2RatParam : RatFunc ℂ)⁻¹, mem_laurentSubring_v_inv g2RatParam⟩ =
      (v : F)⁻¹ := by
  have h := laurentSpec_laurentEval v (LaurentPolynomial.T (-1))
  simpa [TauCeti.laurentEval_T] using h

lemma laurentSpec_zpow {F : Type*} [Field F] (v : Fˣ) (n : ℤ) :
    laurentSpec v ⟨(g2RatParam : RatFunc ℂ) ^ n, mem_laurentSubring_zpow g2RatParam n⟩ =
      (v : F) ^ n :=
  map_zpow_of_map_v (laurentSpec v) (mem_laurentSubring_v g2RatParam)
    (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) n

/-! ### 2. Coefficientwise Conjugation `conjRatFunc` and Local Ring `ratFuncAt` -/

/-- Coefficientwise complex conjugation on `Polynomial ℂ`. -/
noncomputable def polyConj : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.mapRingHom (starRingEnd ℂ)

lemma polyConj_invol (p : Polynomial ℂ) : polyConj (polyConj p) = p := by
  simp only [polyConj, Polynomial.coe_mapRingHom, Polynomial.map_map]
  have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z; simp
  rw [hid, Polynomial.map_id]

lemma polyConj_injective : Function.Injective polyConj :=
  Function.LeftInverse.injective polyConj_invol

lemma polyConj_nonZeroDivisors :
    nonZeroDivisors (Polynomial ℂ) ≤ (nonZeroDivisors (Polynomial ℂ)).comap polyConj := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) (polyConj_injective (by rw [h0, map_zero]))

/-- Coefficientwise complex conjugation on `RatFunc ℂ` fixing `X`. -/
noncomputable def conjRatFunc : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom polyConj polyConj_nonZeroDivisors

lemma conjRatFunc_algebraMap (p : Polynomial ℂ) :
    conjRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyConj p) := by
  have h := RatFunc.map_apply_div polyConj polyConj_nonZeroDivisors p 1
  simpa [conjRatFunc, RatFunc.mapRingHom] using h

@[simp] lemma conjRatFunc_X : conjRatFunc (RatFunc.X : RatFunc ℂ) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, conjRatFunc_algebraMap]
  simp [polyConj]

lemma conjRatFunc_g2RatParam : conjRatFunc (g2RatParam : RatFunc ℂ) = g2RatParam :=
  conjRatFunc_X

lemma conjRatFunc_zpow (n : ℤ) :
    conjRatFunc ((g2RatParam : RatFunc ℂ) ^ n) = (g2RatParam : RatFunc ℂ) ^ n := by
  rw [map_zpow₀, conjRatFunc_g2RatParam]

lemma conjRatFunc_invol (x : RatFunc ℂ) : conjRatFunc (conjRatFunc x) = x := by
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀, conjRatFunc_algebraMap,
    conjRatFunc_algebraMap, conjRatFunc_algebraMap, conjRatFunc_algebraMap,
    polyConj_invol, polyConj_invol]

lemma conjRatFunc_eq_self_of_mem_laurent {x : RatFunc ℂ} (hx : x ∈ laurentSubring g2RatParam) :
    conjRatFunc x = x := by
  rw [laurentSubring_g2RatParam_eq_range] at hx
  obtain ⟨p, rfl⟩ := hx
  change conjRatFunc (TauCeti.laurentEval (R := ℤ) g2RatParam p) =
    TauCeti.laurentEval (R := ℤ) g2RatParam p
  induction p using LaurentPolynomial.induction_on_mul_T with
  | mul_T f n =>
    rw [map_mul, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, map_mul,
      conjRatFunc_zpow, laurentEval_toLaurent_g2RatParam, conjRatFunc_algebraMap]
    congr 2
    simp only [polyConj, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    ext k; simp

lemma conjRatFunc_g2FundFormWt (a : Fin 7) :
    conjRatFunc (g2FundFormWt g2RatParam a) = g2FundFormWt g2RatParam a := by
  change conjRatFunc (if a.1 = 3 then 1 + (g2RatParam : RatFunc ℂ) ^ (-2 : ℤ) else 1) =
    if a.1 = 3 then 1 + (g2RatParam : RatFunc ℂ) ^ (-2 : ℤ) else 1
  split_ifs
  · rw [map_add, map_one, conjRatFunc_zpow]
  · rw [map_one]

lemma conjRatFunc_g2PowFormWt {n : ℕ} (p : g2FundPowIdx n) :
    conjRatFunc (g2PowFormWt g2RatParam p) = g2PowFormWt g2RatParam p := by
  rw [g2PowFormWt_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ conjRatFunc_g2FundFormWt _

lemma polyConj_eval_ofReal (p : Polynomial ℂ) (t : ℝ) :
    (polyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  have h := Polynomial.eval_map_apply (starRingEnd ℂ) (t : ℂ) (p := p)
  have ht : starRingEnd ℂ (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  rw [ht] at h
  exact h

/-- Local subring of rational functions in `RatFunc ℂ` regular at `c : ℂ`. -/
def ratFuncAt (c : ℂ) : Subring (RatFunc ℂ) where
  carrier := { x | x.denom.eval c ≠ 0 }
  mul_mem' {x y} hx hy := by
    intro h0
    obtain ⟨q, hq⟩ := RatFunc.denom_mul_dvd x y
    have he := congrArg (Polynomial.eval c) hq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at he
    exact mul_ne_zero hx hy he
  one_mem' := by simp [RatFunc.denom_one]
  add_mem' {x y} hx hy := by
    intro h0
    obtain ⟨q, hq⟩ := RatFunc.denom_add_dvd x y
    have he := congrArg (Polynomial.eval c) hq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at he
    exact mul_ne_zero hx hy he
  zero_mem' := by simp [RatFunc.denom_zero]
  neg_mem' {x} hx := by
    intro h0
    have hneg : -x = (-1) * x := by ring
    obtain ⟨q, hq⟩ := RatFunc.denom_mul_dvd (-1 : RatFunc ℂ) x
    rw [← hneg] at hq
    have hdm1 : ((-1 : RatFunc ℂ).denom) = 1 := by
      simpa using RatFunc.denom_algebraMap (K := ℂ) (-1 : Polynomial ℂ)
    rw [hdm1, one_mul] at hq
    have he := congrArg (Polynomial.eval c) hq
    rw [Polynomial.eval_mul, h0, zero_mul] at he
    exact hx he

/-- Evaluation ring homomorphism `ratFuncAt c →+* ℂ` sending `f ↦ f.num(c) / f.denom(c)`. -/
noncomputable def evalAt (c : ℂ) : ratFuncAt c →+* ℂ where
  toFun x := x.1.num.eval c / x.1.denom.eval c
  map_one' := by simp [RatFunc.num_one, RatFunc.denom_one]
  map_mul' x y := by
    have hxy := congrArg (Polynomial.eval c) (RatFunc.num_denom_mul x.1 y.1)
    simp only [Polynomial.eval_mul] at hxy
    have hx : x.1.denom.eval c ≠ 0 := x.2
    have hy : y.1.denom.eval c ≠ 0 := y.2
    have hxy0 : (x.1 * y.1).denom.eval c ≠ 0 := ((ratFuncAt c).mul_mem x.2 y.2)
    change (x.1 * y.1).num.eval c / (x.1 * y.1).denom.eval c =
      (x.1.num.eval c / x.1.denom.eval c) * (y.1.num.eval c / y.1.denom.eval c)
    field_simp
    linear_combination hxy
  map_zero' := by simp [RatFunc.num_zero]
  map_add' x y := by
    have hxy := congrArg (Polynomial.eval c) (RatFunc.num_denom_add x.1 y.1)
    simp only [Polynomial.eval_mul, Polynomial.eval_add] at hxy
    have hx : x.1.denom.eval c ≠ 0 := x.2
    have hy : y.1.denom.eval c ≠ 0 := y.2
    have hxy0 : (x.1 + y.1).denom.eval c ≠ 0 := ((ratFuncAt c).add_mem x.2 y.2)
    change (x.1 + y.1).num.eval c / (x.1 + y.1).denom.eval c =
      x.1.num.eval c / x.1.denom.eval c + y.1.num.eval c / y.1.denom.eval c
    field_simp
    linear_combination hxy

lemma mem_ratFuncAt_algebraMap (c : ℂ) (p : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∈ ratFuncAt c := by
  change (algebraMap (Polynomial ℂ) (RatFunc ℂ) p).denom.eval c ≠ 0
  rw [RatFunc.denom_algebraMap]
  simp

lemma evalAt_algebraMap (c : ℂ) (p : Polynomial ℂ) :
    evalAt c ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, mem_ratFuncAt_algebraMap c p⟩ =
      p.eval c := by
  change (algebraMap (Polynomial ℂ) (RatFunc ℂ) p).num.eval c /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) p).denom.eval c = p.eval c
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

lemma mem_ratFuncAt_X (c : ℂ) : (g2RatParam : RatFunc ℂ) ∈ ratFuncAt c := by
  rw [g2RatParam_val, ← RatFunc.algebraMap_X]
  exact mem_ratFuncAt_algebraMap c Polynomial.X

lemma evalAt_X (c : ℂ) : evalAt c ⟨(g2RatParam : RatFunc ℂ), mem_ratFuncAt_X c⟩ = c := by
  have h := evalAt_algebraMap c Polynomial.X
  simpa [RatFunc.algebraMap_X] using h

lemma mem_ratFuncAt_inv {c : ℂ} {x : RatFunc ℂ} (hx : x ∈ ratFuncAt c)
    (hne : evalAt c ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ ratFuncAt c := by
  have hxnum : x.num.eval c ≠ 0 := by
    intro h0
    apply hne
    change x.num.eval c / x.denom.eval c = 0
    rw [h0, zero_div]
  intro h0
  obtain ⟨q, hq⟩ := RatFunc.denom_inv_dvd x
  have he := congrArg (Polynomial.eval c) hq
  rw [Polynomial.eval_mul, h0, zero_mul] at he
  exact hxnum he

lemma evalAt_inv {c : ℂ} {x : RatFunc ℂ} (hx : x ∈ ratFuncAt c)
    (hne : evalAt c ⟨x, hx⟩ ≠ 0) :
    evalAt c ⟨x⁻¹, mem_ratFuncAt_inv hx hne⟩ = (evalAt c ⟨x, hx⟩)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h0; apply hne; change x.num.eval c / x.denom.eval c = 0
    rw [h0, RatFunc.num_zero, Polynomial.eval_zero, zero_div]
  have hmul : (⟨x⁻¹, mem_ratFuncAt_inv hx hne⟩ : ratFuncAt c) * ⟨x, hx⟩ = 1 :=
    Subtype.ext (inv_mul_cancel₀ hx0)
  have he := congrArg (evalAt c) hmul
  rw [map_mul, map_one] at he
  exact eq_inv_of_mul_eq_one_left he

lemma mem_ratFuncAt_X_inv {c : ℂ} (hc : c ≠ 0) : (g2RatParam : RatFunc ℂ)⁻¹ ∈ ratFuncAt c :=
  mem_ratFuncAt_inv (mem_ratFuncAt_X c) (by rw [evalAt_X]; exact hc)

lemma evalAt_X_inv {c : ℂ} (hc : c ≠ 0) :
    evalAt c ⟨(g2RatParam : RatFunc ℂ)⁻¹, mem_ratFuncAt_X_inv hc⟩ = c⁻¹ := by
  rw [evalAt_inv (mem_ratFuncAt_X c) (by rw [evalAt_X]; exact hc), evalAt_X]

lemma laurentSubring_le_ratFuncAt {c : ℂ} (hc : c ≠ 0) :
    laurentSubring g2RatParam ≤ ratFuncAt c :=
  laurentSubring_le_of_mem (mem_ratFuncAt_X c) (mem_ratFuncAt_X_inv hc)

lemma evalAt_eq_laurentSpec {c : ℂ} (hc : c ≠ 0) (x : laurentSubring g2RatParam) :
    evalAt c ⟨x.1, laurentSubring_le_ratFuncAt hc x.2⟩ =
      laurentSpec (Units.mk0 c hc) x := by
  rcases x with ⟨x, hx⟩
  have hxr := hx
  rw [laurentSubring_g2RatParam_eq_range] at hxr
  obtain ⟨p, rfl⟩ := hxr
  change evalAt c ⟨TauCeti.laurentEval (R := ℤ) g2RatParam p, _⟩ =
    laurentSpec (Units.mk0 c hc) ⟨TauCeti.laurentEval (R := ℤ) g2RatParam p, hx⟩
  rw [laurentSpec_laurentEval]
  let f : ℤ[T;T⁻¹] →ₐ[ℤ] ℂ :=
    RingHom.toIntAlgHom
      ((evalAt c).comp ((Subring.inclusion (laurentSubring_le_ratFuncAt hc)).comp
        laurentRatEquiv.toRingHom))
  have huniq : f = TauCeti.laurentEval (R := ℤ) (Units.mk0 c hc) := by
    apply TauCeti.laurentEval_unique
    change evalAt c ⟨TauCeti.laurentEval (R := ℤ) g2RatParam (LaurentPolynomial.T 1), _⟩ = c
    have h1 : TauCeti.laurentEval (R := ℤ) g2RatParam (LaurentPolynomial.T 1) =
        (g2RatParam : RatFunc ℂ) := by simp [TauCeti.laurentEval_T]
    have hsub : (⟨TauCeti.laurentEval (R := ℤ) g2RatParam (LaurentPolynomial.T 1),
        laurentSubring_le_ratFuncAt hc
          (mem_laurentSubring_laurentEval g2RatParam (LaurentPolynomial.T 1))⟩ : ratFuncAt c) =
        ⟨(g2RatParam : RatFunc ℂ), mem_ratFuncAt_X c⟩ := Subtype.ext h1
    rw [hsub, evalAt_X]
  exact congrArg (fun g : ℤ[T;T⁻¹] →ₐ[ℤ] ℂ ↦ g p) huniq

/-! ### 3. Anisotropic Contravariant Form `powFormK` on $V^{\otimes n}_{\mathbb{C}(X)}$ -/

/-- Numerator polynomial $X^{2n} h^{\otimes n}(p) \in \mathbb{C}[X]$ for the contravariant form. -/
noncomputable def g2PowFormPoly : ∀ {n : ℕ}, g2FundPowIdx n → Polynomial ℂ
  | 0, _ => 1
  | _ + 1, (p, a) =>
      g2PowFormPoly p * (if a.1 = 3 then Polynomial.X ^ 2 + 1 else Polynomial.X ^ 2)

lemma algebraMap_g2PowFormPoly : ∀ {n : ℕ} (p : g2FundPowIdx n),
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (g2PowFormPoly p) =
      (g2RatParam : RatFunc ℂ) ^ (2 * n) * g2PowFormWt g2RatParam p
  | 0, _ => by
      change algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 = (g2RatParam : RatFunc ℂ) ^ 0 * 1
      simp
  | n + 1, (p, a) => by
      have ih := algebraMap_g2PowFormPoly p
      change algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (g2PowFormPoly p * (if a.1 = 3 then Polynomial.X ^ 2 + 1 else Polynomial.X ^ 2)) =
        (g2RatParam : RatFunc ℂ) ^ (2 * (n + 1)) *
          (g2PowFormWt g2RatParam p * g2FundFormWt g2RatParam a)
      rw [map_mul, ih]
      have ha : algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (if a.1 = 3 then Polynomial.X ^ 2 + 1 else Polynomial.X ^ 2) =
          (g2RatParam : RatFunc ℂ) ^ 2 * g2FundFormWt g2RatParam a := by
        change algebraMap (Polynomial ℂ) (RatFunc ℂ)
            (if a.1 = 3 then Polynomial.X ^ 2 + 1 else Polynomial.X ^ 2) =
          (g2RatParam : RatFunc ℂ) ^ 2 *
            (if a.1 = 3 then 1 + (g2RatParam : RatFunc ℂ) ^ (-2 : ℤ) else 1)
        split_ifs
        · rw [map_add, map_pow, RatFunc.algebraMap_X, map_one, g2RatParam_val]
          have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
          rw [zpow_neg, zpow_two]
          field_simp
        · rw [map_pow, RatFunc.algebraMap_X, g2RatParam_val, mul_one]
      rw [ha]
      ring

lemma g2PowFormPoly_eval_pos {t : ℝ} (ht : t ≠ 0) :
    ∀ {n : ℕ} (p : g2FundPowIdx n),
      ∃ r : ℝ, 0 < r ∧ (g2PowFormPoly p).eval (t : ℂ) = (r : ℂ)
  | 0, _ => ⟨1, one_pos, by simp [g2PowFormPoly]⟩
  | _ + 1, (p, a) => by
      obtain ⟨r, hr, hre⟩ := g2PowFormPoly_eval_pos ht p
      change ∃ r' : ℝ, 0 < r' ∧
        (g2PowFormPoly p * (if a.1 = 3 then Polynomial.X ^ 2 + 1 else Polynomial.X ^ 2)).eval
          (t : ℂ) = (r' : ℂ)
      rw [Polynomial.eval_mul, hre]
      split_ifs
      · refine ⟨r * (t ^ 2 + 1), mul_pos hr (by positivity), ?_⟩
        simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      · refine ⟨r * t ^ 2, mul_pos hr (sq_pos_of_ne_zero ht), ?_⟩
        simp [Polynomial.eval_pow, Polynomial.eval_X]

/-- Sesquilinear contravariant form on $V^{\otimes n}_{\mathbb{C}(X)}$, linear in the second
argument and `conjRatFunc`-semilinear in the first. -/
noncomputable def powFormK {n : ℕ} (x y : g2FundPowIdx n → RatFunc ℂ) : RatFunc ℂ :=
  ∑ p : g2FundPowIdx n, g2PowFormWt g2RatParam p * conjRatFunc (x p) * y p

lemma powFormK_add_right {n : ℕ} (x y z : g2FundPowIdx n → RatFunc ℂ) :
    powFormK x (y + z) = powFormK x y + powFormK x z := by
  simp only [powFormK, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma powFormK_smul_right {n : ℕ} (x y : g2FundPowIdx n → RatFunc ℂ) (c : RatFunc ℂ) :
    powFormK x (c • y) = c * powFormK x y := by
  simp only [powFormK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

lemma powFormK_add_left {n : ℕ} (x y z : g2FundPowIdx n → RatFunc ℂ) :
    powFormK (x + y) z = powFormK x z + powFormK y z := by
  simp only [powFormK, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]

lemma powFormK_smul_left {n : ℕ} (x y : g2FundPowIdx n → RatFunc ℂ) (c : RatFunc ℂ) :
    powFormK (c • x) y = conjRatFunc c * powFormK x y := by
  simp only [powFormK, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Anisotropy of `powFormK`**: `powFormK x x = 0` implies `x = 0` over `RatFunc ℂ`. -/
theorem powFormK_anisotropic {n : ℕ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : powFormK x x = 0) : x = 0 := by
  by_contra hne
  have hex : ∃ a₀ : g2FundPowIdx n, x a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨a₀, ha₀⟩ := hex
  let D : Polynomial ℂ := ∏ p : g2FundPowIdx n, (x p).denom
  let P : g2FundPowIdx n → Polynomial ℂ :=
    fun p ↦ (x p).num * ∏ q ∈ Finset.univ.erase p, (x q).denom
  have hPx (p : g2FundPowIdx n) :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P p) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) D * x p := by
    have hDmul : D = (x p).denom * ∏ q ∈ Finset.univ.erase p, (x q).denom :=
      (Finset.mul_prod_erase Finset.univ (fun q ↦ (x q).denom) (Finset.mem_univ p)).symm
    have hdn : algebraMap (Polynomial ℂ) (RatFunc ℂ) (x p).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (x p))
    calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (P p)
        = algebraMap (Polynomial ℂ) (RatFunc ℂ) (x p).num *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ q ∈ Finset.univ.erase p, (x q).denom) := by
          simp only [P, map_mul]
      _ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (x p).denom *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ q ∈ Finset.univ.erase p, (x q).denom)) *
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (x p).num /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (x p).denom) := by field_simp
      _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) D * x p := by
          rw [← map_mul, ← hDmul, RatFunc.num_div_denom]
  have hPa0 : P a₀ ≠ 0 := by
    refine mul_ne_zero (RatFunc.num_ne_zero ha₀) ?_
    exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ RatFunc.denom_ne_zero (x q)
  let S : Polynomial ℂ := ∑ p : g2FundPowIdx n, g2PowFormPoly p * polyConj (P p) * P p
  have hS0 : S = 0 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_zero]
    have hcalc : algebraMap (Polynomial ℂ) (RatFunc ℂ) S =
        (g2RatParam : RatFunc ℂ) ^ (2 * n) *
          (conjRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) D) * powFormK x x := by
      simp only [S, powFormK, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [algebraMap_g2PowFormPoly, ← conjRatFunc_algebraMap, hPx p, map_mul]
      ring
    rw [hcalc, hx, mul_zero]
  let I : Finset ℕ := Finset.Icc 1 ((P a₀).natDegree + 1)
  have hm_ex : ∃ m ∈ I, (P a₀).eval ((m : ℝ) : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : I.image (fun m : ℕ ↦ ((m : ℝ) : ℂ)) ⊆ (P a₀).roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨m, hmI, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPa0, Polynomial.IsRoot.def]
      exact hall m hmI
    have hcard1 : (I.image (fun m : ℕ ↦ ((m : ℝ) : ℂ))).card = (P a₀).natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · simp [I]
      · intro a b hab; exact Nat.cast_injective (Complex.ofReal_injective hab)
    have hcard2 : (P a₀).roots.toFinset.card ≤ (P a₀).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P a₀))
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨m, hmI, hmne⟩ := hm_ex
  have hmpos : (m : ℝ) ≠ 0 := by
    have : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    positivity
  have hSeval : S.eval ((m : ℝ) : ℂ) = 0 := by rw [hS0, Polynomial.eval_zero]
  have hre0 : (S.eval ((m : ℝ) : ℂ)).re = 0 := by rw [hSeval, Complex.zero_re]
  have hterm_re (p : g2FundPowIdx n) :
      ∃ r : ℝ, 0 < r ∧
        ((g2PowFormPoly p * polyConj (P p) * P p).eval ((m : ℝ) : ℂ)).re =
          r * ‖(P p).eval ((m : ℝ) : ℂ)‖ ^ 2 := by
    obtain ⟨r, hr, hre⟩ := g2PowFormPoly_eval_pos hmpos p
    refine ⟨r, hr, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hre, polyConj_eval_ofReal,
      mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : 0 < (S.eval ((m : ℝ) : ℂ)).re := by
    have hsum_eval : S.eval ((m : ℝ) : ℂ) =
        ∑ p : g2FundPowIdx n, (g2PowFormPoly p * polyConj (P p) * P p).eval ((m : ℝ) : ℂ) :=
      map_sum (Polynomial.evalRingHom ((m : ℝ) : ℂ)) _ _
    rw [hsum_eval, Complex.re_sum]
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · obtain ⟨r, hr, hEq⟩ := hterm_re p
      rw [hEq]
      exact mul_nonneg hr.le (sq_nonneg _)
    · obtain ⟨r, hr, hEq⟩ := hterm_re a₀
      rw [hEq]
      exact mul_pos hr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hmne))
  linarith

private lemma pow_actE_entry_laurent (i : Fin 2) :
    ∀ (n : ℕ) (a b : g2FundPowIdx n),
      g2PowActE g2RatParam n i (Pi.single b 1) a ∈ laurentSubring g2RatParam
  | 0, (), () => (laurentSubring g2RatParam).zero_mem
  | n + 1, (a₁, a₂), (b₁, b₂) => by
      let idV : Module.End (RatFunc ℂ) (Fin 7 → RatFunc ℂ) := LinearMap.id
      let opK : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
        diagEnd fun p ↦ (g2RatParam : RatFunc ℂ) ^
          g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i))
      change (kronMap (g2PowActE g2RatParam n i) idV +
        kronMap opK (g2FundActE g2RatParam i)) (Pi.single (b₁, b₂) 1) (a₁, a₂) ∈
        laurentSubring g2RatParam
      rw [LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single, LinearMap.id_apply]
      refine (laurentSubring g2RatParam).add_mem ?_ ?_
      · refine (laurentSubring g2RatParam).mul_mem (pow_actE_entry_laurent i n a₁ b₁) ?_
        by_cases h : a₂ = b₂
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · refine (laurentSubring g2RatParam).mul_mem ?_ ?_
        · change (g2RatParam : RatFunc ℂ) ^
              g2WeightForm3 (g2PowWt a₁) (g2RootVec (g2UnitDeg i)) *
              (Pi.single b₁ (1 : RatFunc ℂ) : g2FundPowIdx n → RatFunc ℂ) a₁ ∈ _
          refine (laurentSubring g2RatParam).mul_mem (mem_laurentSubring_zpow _ _) ?_
          by_cases h : a₁ = b₁
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · have hq2 : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ∈
              laurentSubring g2RatParam :=
            (laurentSubring g2RatParam).add_mem (mem_laurentSubring_v _)
              (mem_laurentSubring_v_inv _)
          fin_cases i <;> fin_cases b₂ <;> fin_cases a₂ <;>
            simp [g2FundActE_single_vec, g2Q2_def, hq2]

private lemma pow_actF_entry_laurent (i : Fin 2) :
    ∀ (n : ℕ) (a b : g2FundPowIdx n),
      g2PowActF g2RatParam n i (Pi.single b 1) a ∈ laurentSubring g2RatParam
  | 0, (), () => (laurentSubring g2RatParam).zero_mem
  | n + 1, (a₁, a₂), (b₁, b₂) => by
      let idP : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) := LinearMap.id
      let opKInv : Module.End (RatFunc ℂ) (Fin 7 → RatFunc ℂ) :=
        diagEnd fun a ↦ (g2RatParam : RatFunc ℂ) ^
          (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))
      change (kronMap (g2PowActF g2RatParam n i) opKInv +
        kronMap idP (g2FundActF g2RatParam i)) (Pi.single (b₁, b₂) 1) (a₁, a₂) ∈
        laurentSubring g2RatParam
      rw [LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single, LinearMap.id_apply]
      refine (laurentSubring g2RatParam).add_mem ?_ ?_
      · refine (laurentSubring g2RatParam).mul_mem (pow_actF_entry_laurent i n a₁ b₁) ?_
        change (g2RatParam : RatFunc ℂ) ^
            (-g2WeightForm3 (g2FundWt a₂) (g2RootVec (g2UnitDeg i))) *
            (Pi.single b₂ (1 : RatFunc ℂ) : Fin 7 → RatFunc ℂ) a₂ ∈ _
        refine (laurentSubring g2RatParam).mul_mem (mem_laurentSubring_zpow _ _) ?_
        by_cases h : a₂ = b₂
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · refine (laurentSubring g2RatParam).mul_mem ?_ ?_
        · by_cases h : a₁ = b₁
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · have hq2 : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ∈
              laurentSubring g2RatParam :=
            (laurentSubring g2RatParam).add_mem (mem_laurentSubring_v _)
              (mem_laurentSubring_v_inv _)
          fin_cases i <;> fin_cases b₂ <;> fin_cases a₂ <;>
            simp [g2FundActF_single_vec, g2Q2_def, hq2]

/-- Contravariant adjointness of `g2PowActE` with respect to `powFormK`. -/
theorem powFormK_actE_adj (n : ℕ) (i : Fin 2)
    (x y : g2FundPowIdx n → RatFunc ℂ) :
    let opK : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
      diagEnd fun p ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt p) (g2SimpleRoot i)
    powFormK x (g2PowActE g2RatParam n i y) =
      powFormK (((g2RatParam : RatFunc ℂ) ^ (-(g2Deg i : ℤ))) •
        (g2PowActF g2RatParam n i (opK x))) y := by
  intro opK
  have hvec (z : g2FundPowIdx n → RatFunc ℂ) :
      z = ∑ b : g2FundPowIdx n, z b • Pi.single b (1 : RatFunc ℂ) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hE (a : g2FundPowIdx n) :
      g2PowActE g2RatParam n i y a =
        ∑ b : g2FundPowIdx n, y b * g2PowActE g2RatParam n i (Pi.single b 1) a := by
    conv_lhs => rw [hvec y]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hFK (b : g2FundPowIdx n) :
      g2PowActF g2RatParam n i (opK x) b =
        ∑ a : g2FundPowIdx n,
          (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i) *
            x a * g2PowActF g2RatParam n i (Pi.single a 1) b := by
    have hopK : opK x =
        ∑ a : g2FundPowIdx n,
          ((g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i) * x a) •
            Pi.single a (1 : RatFunc ℂ) := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, mul_one]; rfl
      · intro c _ hca; simp [Pi.single_eq_of_ne (Ne.symm hca)]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hopK, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [powFormK, Pi.smul_apply, smul_eq_mul, hE, hFK]
  simp_rw [map_mul, map_sum, conjRatFunc_zpow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hFconj : conjRatFunc (g2PowActF g2RatParam n i (Pi.single a 1) b) =
      g2PowActF g2RatParam n i (Pi.single a 1) b :=
    conjRatFunc_eq_self_of_mem_laurent (pow_actF_entry_laurent i n b a)
  rw [map_mul, map_mul, conjRatFunc_zpow, hFconj]
  have hadj : g2PowFormWt g2RatParam a * g2PowActE g2RatParam n i (Pi.single b 1) a =
      g2PowFormWt g2RatParam b * (g2RatParam : RatFunc ℂ) ^ (-(g2Deg i : ℤ)) *
        g2PowActF g2RatParam n i (Pi.single a 1) b *
        (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i) :=
    g2PowFormWt_actE_adj g2RatParam_valid g2RatParam_sq_add_one_ne_zero i n a b
  linear_combination conjRatFunc (x a) * y b * hadj

/-- Contravariant adjointness of `g2PowActF` with respect to `powFormK`. -/
theorem powFormK_actF_adj (n : ℕ) (i : Fin 2)
    (x y : g2FundPowIdx n → RatFunc ℂ) :
    let opKInv : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
      diagEnd fun p ↦ (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 (g2PowWt p) (g2SimpleRoot i))
    powFormK x (g2PowActF g2RatParam n i y) =
      powFormK (((g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ)) •
        (opKInv (g2PowActE g2RatParam n i x))) y := by
  intro opKInv
  have hvec (z : g2FundPowIdx n → RatFunc ℂ) :
      z = ∑ b : g2FundPowIdx n, z b • Pi.single b (1 : RatFunc ℂ) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hF (a : g2FundPowIdx n) :
      g2PowActF g2RatParam n i y a =
        ∑ b : g2FundPowIdx n, y b * g2PowActF g2RatParam n i (Pi.single b 1) a := by
    conv_lhs => rw [hvec y]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hKE (b : g2FundPowIdx n) :
      opKInv (g2PowActE g2RatParam n i x) b =
        (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
          ∑ a : g2FundPowIdx n, x a * g2PowActE g2RatParam n i (Pi.single a 1) b := by
    change (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
        g2PowActE g2RatParam n i x b = _
    congr 1
    conv_lhs => rw [hvec x]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [powFormK, Pi.smul_apply, smul_eq_mul, hF, hKE]
  simp_rw [map_mul, map_sum, conjRatFunc_zpow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hEconj : conjRatFunc (g2PowActE g2RatParam n i (Pi.single a 1) b) =
      g2PowActE g2RatParam n i (Pi.single a 1) b :=
    conjRatFunc_eq_self_of_mem_laurent (pow_actE_entry_laurent i n b a)
  rw [map_mul, hEconj]
  have hadj : g2PowFormWt g2RatParam a * g2PowActF g2RatParam n i (Pi.single b 1) a =
      g2PowFormWt g2RatParam b * (g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ) *
        (g2RatParam : RatFunc ℂ) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
        g2PowActE g2RatParam n i (Pi.single a 1) b :=
    g2PowFormWt_actF_adj g2RatParam_valid g2RatParam_sq_add_one_ne_zero i n a b
  linear_combination conjRatFunc (x a) * y b * hadj

/-- Weight-space projection onto weight `μ` in `g2FundPowIdx n → F`. -/
def g2WtProj {F : Type*} [Field F] (n : ℕ) (μ : ℤ × ℤ) :
    Module.End F (g2FundPowIdx n → F) where
  toFun x p := if g2PowWt p = μ then x p else 0
  map_add' _ _ := by funext p; by_cases h : g2PowWt p = μ <;> simp [h]
  map_smul' _ _ := by funext p; by_cases h : g2PowWt p = μ <;> simp [h]

@[simp] lemma g2WtProj_apply {F : Type*} [Field F] (n : ℕ) (μ : ℤ × ℤ)
    (x : g2FundPowIdx n → F) (p : g2FundPowIdx n) :
    g2WtProj n μ x p = if g2PowWt p = μ then x p else 0 := rfl

lemma powFormK_wtProj_adj {n : ℕ} (μ : ℤ × ℤ) (x y : g2FundPowIdx n → RatFunc ℂ) :
    powFormK x (g2WtProj n μ y) = powFormK (g2WtProj n μ x) y := by
  simp only [powFormK, g2WtProj_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Orthogonal complement of a submodule `U` with respect to `powFormK`. -/
def powFormKOrth {n : ℕ} (U : Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)) :
    Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) where
  carrier := { y | ∀ x ∈ U, powFormK x y = 0 }
  add_mem' {y z} hy hz x hx := by rw [powFormK_add_right, hy x hx, hz x hx, add_zero]
  zero_mem' x _ := by simp [powFormK]
  smul_mem' c {y} hy x hx := by rw [powFormK_smul_right, hy x hx, mul_zero]

/-- Every submodule `U` of $V^{\otimes n}_{\mathbb{C}(X)}$ has `powFormKOrth U` as a direct-sum
complement (`U ⊕ U^⊥ = ⊤`). -/
theorem powFormK_isCompl_orth {n : ℕ}
    (U : Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)) :
    IsCompl U (powFormKOrth U) := by
  have hdisj : Disjoint U (powFormKOrth U) := by
    rw [Submodule.disjoint_def]
    intro x hxU hxO
    exact powFormK_anisotropic (hxO x hxU)
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  let b := Module.finBasis (RatFunc ℂ) U
  let Φ : (g2FundPowIdx n → RatFunc ℂ) →ₗ[RatFunc ℂ] (Fin (Module.finrank (RatFunc ℂ) U) →
      RatFunc ℂ) :=
    { toFun := fun y j ↦ powFormK (b j).1 y
      map_add' := fun y z ↦ by funext j; exact powFormK_add_right _ _ _
      map_smul' := fun c y ↦ by funext j; exact powFormK_smul_right _ _ _ }
  have hker : LinearMap.ker Φ ≤ powFormKOrth U := by
    intro y hy x hx
    have hxrepr : x = ∑ j, b.repr ⟨x, hx⟩ j • (b j).1 := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at h1
      exact h1.symm
    rw [hxrepr]
    have hlin : ∀ (s : Finset (Fin (Module.finrank (RatFunc ℂ) U)))
        (c : Fin (Module.finrank (RatFunc ℂ) U) → RatFunc ℂ),
        powFormK (∑ j ∈ s, c j • (b j).1) y =
          ∑ j ∈ s, conjRatFunc (c j) * powFormK (b j).1 y := by
      intro s c
      classical
      induction s using Finset.induction_on with
      | empty => simp [powFormK]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, powFormK_add_left, powFormK_smul_left, ih]
    rw [hlin]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : powFormK (b j).1 y = 0 := congrFun (LinearMap.mem_ker.mp hy) j
    rw [hj, mul_zero]
  have hker_le := Submodule.finrank_mono hker
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank (RatFunc ℂ) (LinearMap.range Φ) ≤ Module.finrank (RatFunc ℂ) U := by
    calc Module.finrank (RatFunc ℂ) (LinearMap.range Φ)
        ≤ Module.finrank (RatFunc ℂ) (Fin (Module.finrank (RatFunc ℂ) U) → RatFunc ℂ) :=
          Submodule.finrank_le _
      _ = Module.finrank (RatFunc ℂ) U := by simp
  have hsum : Module.finrank (RatFunc ℂ) (U ⊔ powFormKOrth U : Submodule _ _) =
      Module.finrank (RatFunc ℂ) U + Module.finrank (RatFunc ℂ) (powFormKOrth U) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U (powFormKOrth U)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hge : Module.finrank (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) ≤
      Module.finrank (RatFunc ℂ) (U ⊔ powFormKOrth U : Submodule _ _) := by
    omega
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hge)

/-! ### 4. Root of Unity $v_0 = e^{\pi i / (3(k + 4))}$ -/

/-- The level-$k$ affine $\mathfrak{g}_2$ root of unity as a unit in `ℂˣ`. -/
noncomputable def g2RootOfUnityUnit (k : ℕ) : ℂˣ :=
  Units.mk0 (g2RootOfUnity k) (g2RootOfUnity_ne_zero k)

@[simp] lemma g2RootOfUnityUnit_val (k : ℕ) :
    (g2RootOfUnityUnit k : ℂ) = g2RootOfUnity k := rfl

lemma g2RootOfUnityUnit_sq_isPrimitiveRoot (k : ℕ) :
    IsPrimitiveRoot ((g2RootOfUnityUnit k : ℂ) ^ 2) (3 * (k + 4)) := by
  have hne : 3 * (k + 4) ≠ 0 := by omega
  have heq : (g2RootOfUnityUnit k : ℂ) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / ((3 * (k + 4) : ℕ) : ℂ)) := by
    rw [g2RootOfUnityUnit_val, g2RootOfUnity_def, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [heq]
  exact Complex.isPrimitiveRoot_exp (3 * (k + 4)) hne

lemma g2RootOfUnityUnit_pow6_isPrimitiveRoot (k : ℕ) :
    IsPrimitiveRoot (((g2RootOfUnityUnit k : ℂ) ^ 3) ^ 2) (k + 4) := by
  have hne : k + 4 ≠ 0 := by omega
  have hk4 : ((k : ℂ) + 4) ≠ 0 := by exact_mod_cast hne
  have heq : ((g2RootOfUnityUnit k : ℂ) ^ 3) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / ((k + 4 : ℕ) : ℂ)) := by
    rw [g2RootOfUnityUnit_val, show (g2RootOfUnity k ^ 3) ^ 2 = g2RootOfUnity k ^ (6 : ℤ) by
      norm_cast; ring, g2RootOfUnity_zpow]
    congr 1; push_cast; field_simp; ring
  rw [heq]
  exact Complex.isPrimitiveRoot_exp (k + 4) hne

lemma g2RootOfUnityUnit_valid (k : ℕ) : ValidParam (g2RootOfUnityUnit k) where
  denom_ne_zero := by
    intro i h
    have h0 : (g2RootOfUnityUnit k : ℂ) ^ (g2Deg i : ℤ) =
        (g2RootOfUnityUnit k : ℂ) ^ (-(g2Deg i : ℤ)) := sub_eq_zero.mp h
    have hsq : ((g2RootOfUnityUnit k : ℂ) ^ (g2Deg i)) ^ 2 = 1 := by
      have hm := congrArg (· * (g2RootOfUnityUnit k : ℂ) ^ (g2Deg i : ℤ)) h0
      rw [← zpow_add₀ (g2RootOfUnityUnit k).ne_zero, ← zpow_add₀ (g2RootOfUnityUnit k).ne_zero,
        neg_add_cancel, zpow_zero, ← Nat.cast_add, zpow_natCast] at hm
      simpa [sq, ← pow_add] using hm
    fin_cases i
    · have hprim := g2RootOfUnityUnit_sq_isPrimitiveRoot k
      have hdvd := hprim.dvd_of_pow_eq_one 1 (by simpa [g2Deg_zero] using hsq)
      have hle := Nat.le_of_dvd one_pos hdvd
      omega
    · have hprim := g2RootOfUnityUnit_pow6_isPrimitiveRoot k
      have hdvd := hprim.dvd_of_pow_eq_one 1 (by simpa [g2Deg_one] using hsq)
      have hle := Nat.le_of_dvd one_pos hdvd
      omega

lemma g2RootOfUnityUnit_sq_add_one_ne_zero (k : ℕ) :
    (g2RootOfUnityUnit k : ℂ) ^ 2 + 1 ≠ 0 := by
  intro h
  have h2 : (g2RootOfUnityUnit k : ℂ) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h
  have h4 : ((g2RootOfUnityUnit k : ℂ) ^ 2) ^ 2 = 1 := by rw [h2]; ring
  have hdvd := (g2RootOfUnityUnit_sq_isPrimitiveRoot k).dvd_of_pow_eq_one 2 h4
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

lemma g2RootOfUnityUnit_pow12_add_one_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    (g2RootOfUnityUnit k : ℂ) ^ 12 + 1 ≠ 0 := by
  intro h
  have h12 : (g2RootOfUnityUnit k : ℂ) ^ 12 = -1 := eq_neg_of_add_eq_zero_left h
  have h24 : ((g2RootOfUnityUnit k : ℂ) ^ 2) ^ 12 = 1 := by
    calc ((g2RootOfUnityUnit k : ℂ) ^ 2) ^ 12
        = ((g2RootOfUnityUnit k : ℂ) ^ 12) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h12]
      _ = 1 := by ring
  have hdvd := (g2RootOfUnityUnit_sq_isPrimitiveRoot k).dvd_of_pow_eq_one 12 h24
  have hle := Nat.le_of_dvd (by decide : 0 < 12) hdvd
  omega

end GenericRatFunc

end G2Quantum

end CategoryTheory
