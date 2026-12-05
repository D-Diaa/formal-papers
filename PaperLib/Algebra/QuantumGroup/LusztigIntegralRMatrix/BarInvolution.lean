/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.LusztigBraidAutomorphisms

/-!
# Lusztig Bar Involution and Bar-Twisted Coproduct

This module constructs the bar involutions on $\mathcal{A} = \mathbb{Z}[v, v^{-1}]$,
$\mathbb{Q}(v)$, $U_{\mathbb{Q}(v)}(D)$, and Lusztig's integral form $U_{\mathcal{A}}(D)$,
together with the unconditional bar-twisted coproduct $\overline{\Delta}$ intertwining $\Delta$
via $\overline{\Delta}(\psi(x)) = (\psi \otimes \psi)(\Delta(x))$.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `barLaurent`, `barGenericField`, `barAlgebra`, `barAlgebra_eDiv`, `barAlgebra_fDiv`,
  `barAlgebra_barAlgebra`, `barIntegral`, `barComul`, `barAlgebraTensor`,
  `barComul_comp_barAlgebra`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.

## Tags

quantum group, Lusztig bar involution, bar-twisted coproduct
-/

public noncomputable section

open scoped BigOperators TensorProduct

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo RestrictScalars

universe u v w

private abbrev toGen {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* GenericEnveloping D :=
  (ringEquiv LaurentRing GenericField (QuantizedEnveloping D genericV)).symm

private lemma toGen_algebraMap_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (a : LaurentRing) (x : QuantizedEnveloping D genericV) :
    toGen D (algebraMap LaurentRing GenericField a • x) = a • toGen D x := rfl

section BarInvolution

/-- Involutive bar automorphism $\overline{(\cdot)} : \mathcal{A} \xrightarrow{\sim}
\mathcal{A}$ sending $T_n \mapsto T_{-n}$. -/
def barLaurent : LaurentRing ≃+* LaurentRing := (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

@[simp] theorem barLaurent_T (n : ℤ) :
    barLaurent (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := LaurentPolynomial.invert_T n

@[simp] theorem barLaurent_barLaurent (p : LaurentRing) : barLaurent (barLaurent p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    rw [map_mul, map_mul, barLaurent_T, barLaurent_T, neg_neg]; simp [barLaurent]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private def barGenericFieldHom : GenericField →+* GenericField :=
  IsFractionRing.lift (g := (algebraMap LaurentRing GenericField).comp barLaurent.toRingHom)
    ((IsFractionRing.injective LaurentRing GenericField).comp barLaurent.injective)

private lemma barGenericFieldHom_algebraMap (a : LaurentRing) :
    barGenericFieldHom (algebraMap LaurentRing GenericField a) =
      algebraMap LaurentRing GenericField (barLaurent a) := IsFractionRing.lift_algebraMap _ a

private lemma barGenericFieldHom_comp :
    barGenericFieldHom.comp barGenericFieldHom = RingHom.id GenericField :=
  IsFractionRing.ringHom_ext (A := LaurentRing) fun a ↦ by simp [barGenericFieldHom_algebraMap]

/-- Unique extension of `barLaurent` to an involutive automorphism of $\mathbb{Q}(v)$. -/
def barGenericField : GenericField ≃+* GenericField :=
  RingEquiv.ofRingHom barGenericFieldHom barGenericFieldHom
    barGenericFieldHom_comp barGenericFieldHom_comp

@[simp] theorem barGenericField_algebraMap (a : LaurentRing) :
    barGenericField (algebraMap LaurentRing GenericField a) =
      algebraMap LaurentRing GenericField (barLaurent a) := barGenericFieldHom_algebraMap a

@[simp] theorem barGenericField_genericV : barGenericField genericV = genericV⁻¹ := by
  conv_lhs => rw [genericV_def]
  rw [barGenericField_algebraMap, barLaurent_T, algebraMap_T, zpow_neg_one]

@[simp] theorem barGenericField_barGenericField (c : GenericField) :
    barGenericField (barGenericField c) = c := RingHom.congr_fun barGenericFieldHom_comp c

private lemma barGenericField_qRoot {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    barGenericField (qRoot D genericV i) = (qRoot D genericV i)⁻¹ := by
  rw [qRoot_def, map_pow, barGenericField_genericV, inv_pow]

private lemma barGenericField_quantumInteger {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (m : ℤ) :
    barGenericField (TauCeti.quantumInteger (qRoot D genericV i) m) =
      TauCeti.quantumInteger (qRoot D genericV i) m := by
  conv_lhs => rw [TauCeti.quantumInteger_def]
  rw [map_div₀, map_sub, map_sub, map_zpow₀, map_zpow₀, map_inv₀, barGenericField_qRoot,
    ← TauCeti.quantumInteger_def, TauCeti.quantumInteger_inv]

private lemma barGenericField_quantumFactorial {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (n : ℕ) :
    barGenericField (TauCeti.quantumFactorial (qRoot D genericV i) n) =
      TauCeti.quantumFactorial (qRoot D genericV i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [TauCeti.quantumFactorial_succ, map_mul, ih, barGenericField_quantumInteger]

private lemma barGenericField_quantumBinomial {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (n k : ℕ) :
    barGenericField (TauCeti.quantumBinomial (qRoot D genericV i) n k) =
      TauCeti.quantumBinomial (qRoot D genericV i) n k := by
  by_cases hkn : k ≤ n
  · rw [TauCeti.quantumBinomial_eq_div (quantumFactorial_qRoot_genericV_ne_zero D i n) hkn,
      map_div₀, map_mul, barGenericField_quantumFactorial, barGenericField_quantumFactorial,
      barGenericField_quantumFactorial]
  · rw [TauCeti.quantumBinomial_eq_zero_of_lt (qRoot D genericV i) (Nat.lt_of_not_ge hkn), map_zero]

private structure BarTwist (A : Type w) where of :: val : A

private lemma BarTwist.ext {A : Type w} {x y : BarTwist A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private local instance instRingBarTwist {A : Type w} [Ring A] : Ring (BarTwist A) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := BarTwist.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := BarTwist.ext (zero_add _)
  add_zero _ := BarTwist.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := BarTwist.ext (zero_nsmul _)
  nsmul_succ _ _ := BarTwist.ext (succ_nsmul _ _)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := BarTwist.ext (zero_zsmul _)
  zsmul_succ' n x := BarTwist.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := BarTwist.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := BarTwist.ext (neg_add_cancel _)
  add_comm _ _ := BarTwist.ext (add_comm _ _)
  mul x y := ⟨x.val * y.val⟩
  left_distrib _ _ _ := BarTwist.ext (left_distrib _ _ _)
  right_distrib _ _ _ := BarTwist.ext (right_distrib _ _ _)
  zero_mul _ := BarTwist.ext (zero_mul _)
  mul_zero _ := BarTwist.ext (mul_zero _)
  mul_assoc _ _ _ := BarTwist.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := BarTwist.ext (one_mul _)
  mul_one _ := BarTwist.ext (mul_one _)
  npow n x := ⟨x.val ^ n⟩
  npow_zero _ := BarTwist.ext (pow_zero _)
  npow_succ _ _ := BarTwist.ext (pow_succ _ _)

@[local simp] private lemma barTwist_val_zero {A : Type w} [Ring A] :
    (0 : BarTwist A).val = 0 := rfl

@[local simp] private lemma barTwist_val_one {A : Type w} [Ring A] :
    (1 : BarTwist A).val = 1 := rfl

@[local simp] private lemma barTwist_val_add {A : Type w} [Ring A] (x y : BarTwist A) :
    (x + y).val = x.val + y.val := rfl

@[local simp] private lemma barTwist_val_neg {A : Type w} [Ring A] (x : BarTwist A) :
    (-x).val = -x.val := rfl

@[local simp] private lemma barTwist_val_sub {A : Type w} [Ring A] (x y : BarTwist A) :
    (x - y).val = x.val - y.val := by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

@[local simp] private lemma barTwist_val_mul {A : Type w} [Ring A] (x y : BarTwist A) :
    (x * y).val = x.val * y.val := rfl

@[local simp] private lemma barTwist_val_pow {A : Type w} [Ring A] (x : BarTwist A) (n : ℕ) :
    (x ^ n).val = x.val ^ n := rfl

private local instance instAlgebraBarTwist {A : Type w} [Ring A] [Algebra GenericField A] :
    Algebra GenericField (BarTwist A) where
  smul c x := ⟨barGenericField c • x.val⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap GenericField A (barGenericField c)⟩
      map_one' := BarTwist.ext (by simp)
      map_mul' := fun _ _ ↦ BarTwist.ext (by simp)
      map_zero' := BarTwist.ext (by simp)
      map_add' := fun _ _ ↦ BarTwist.ext (by simp) }
  commutes' c x := BarTwist.ext (Algebra.commutes (barGenericField c) x.val)
  smul_def' c x := BarTwist.ext (Algebra.smul_def (barGenericField c) x.val)

@[local simp] private lemma barTwist_val_smul {A : Type w} [Ring A] [Algebra GenericField A]
    (c : GenericField) (x : BarTwist A) : (c • x).val = barGenericField c • x.val := rfl

@[local simp] private lemma barTwist_val_algebraMap {A : Type w} [Ring A] [Algebra GenericField A]
    (c : GenericField) :
    (algebraMap GenericField (BarTwist A) c).val = algebraMap GenericField A (barGenericField c) :=
  rfl

private lemma barTwist_val_sum {A : Type w} [Ring A] {ι : Type*} (s : Finset ι)
    (f : ι → BarTwist A) : (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, barTwist_val_add, ih]

private lemma barTwist_serre {I : Type u} (D : TauCeti.SymmetrizableDatum I) {i j : I}
    {x y : QuantizedEnveloping D genericV}
    (h : quantumSerreTerm (qRoot D genericV i) (serreExponent D i j) x y = 0) :
    quantumSerreTerm (qRoot D genericV i) (serreExponent D i j)
      (⟨x⟩ : BarTwist _) (⟨y⟩ : BarTwist _) = 0 := by
  apply BarTwist.ext; rw [barTwist_val_zero, quantumSerreTerm_def, barTwist_val_sum]
  have ht : ∀ r ∈ Finset.range (serreExponent D i j + 1),
      (((-1 : GenericField) ^ r *
        TauCeti.quantumBinomial (qRoot D genericV i) (serreExponent D i j) r) •
          ((⟨x⟩ : BarTwist _) ^ (serreExponent D i j - r) * ⟨y⟩ * ⟨x⟩ ^ r)).val =
      ((-1 : GenericField) ^ r *
        TauCeti.quantumBinomial (qRoot D genericV i) (serreExponent D i j) r) •
          (x ^ (serreExponent D i j - r) * y * x ^ r) := fun r _ ↦ by
    simp [barGenericField_quantumBinomial]
  rw [Finset.sum_congr rfl ht, ← quantumSerreTerm_def]; exact h

private def barAlgebraHom {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV →ₐ[GenericField] BarTwist (QuantizedEnveloping D genericV) :=
  lift D genericV (fun i ↦ ⟨e D genericV i⟩) (fun i ↦ ⟨f D genericV i⟩)
    (fun i ↦ ⟨kInv D genericV i⟩) (fun i ↦ ⟨k D genericV i⟩)
    ⟨fun i ↦ BarTwist.ext (by simp [kInv_mul_k]), fun i ↦ BarTwist.ext (by simp [k_mul_kInv]),
     fun i j ↦ BarTwist.ext (by simp [kInv_mul_kInv]),
     fun i j ↦ BarTwist.ext <| by
       simp only [barTwist_val_mul, barTwist_val_smul, map_zpow₀, barGenericField_genericV,
         inv_zpow, ← zpow_neg, kInv_mul_e],
     fun i j ↦ BarTwist.ext <| by
       simp only [barTwist_val_mul, barTwist_val_smul, map_zpow₀, barGenericField_genericV,
         inv_zpow, ← zpow_neg, neg_neg, kInv_mul_f],
     fun i ↦ BarTwist.ext <| by
       simp only [barTwist_val_sub, barTwist_val_mul, barTwist_val_smul, map_inv₀, map_sub,
         barGenericField_qRoot, inv_inv]
       rw [← neg_sub (qRoot D genericV i), inv_neg, neg_smul, ← smul_neg, neg_sub, e_mul_f_same],
     fun hij ↦ BarTwist.ext (by simp [e_mul_f_of_ne D genericV hij]),
     fun hij ↦ barTwist_serre D (serre_e D genericV hij),
     fun hij ↦ barTwist_serre D (serre_f D genericV hij)⟩

private def barAlgebraRingHom {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV →+* QuantizedEnveloping D genericV where
  toFun x := (barAlgebraHom D x).val
  map_one' := by rw [map_one, barTwist_val_one]
  map_mul' x y := by rw [map_mul, barTwist_val_mul]
  map_zero' := by rw [map_zero, barTwist_val_zero]
  map_add' x y := by rw [map_add, barTwist_val_add]

private lemma barAlgebraRingHom_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (c : GenericField) (x : QuantizedEnveloping D genericV) :
    barAlgebraRingHom D (c • x) = barGenericField c • barAlgebraRingHom D x := by
  change (barAlgebraHom D (c • x)).val = _; rw [map_smul, barTwist_val_smul]; rfl

private lemma barAlgebraRingHom_comp {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    (barAlgebraRingHom D).comp (barAlgebraRingHom D) = RingHom.id _ := by
  let φ : QuantizedEnveloping D genericV →ₐ[GenericField] QuantizedEnveloping D genericV :=
    { toRingHom := (barAlgebraRingHom D).comp (barAlgebraRingHom D)
      commutes' := fun c ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, RingHom.coe_comp, Function.comp_apply,
          Algebra.algebraMap_eq_smul_one, barAlgebraRingHom_smul, barGenericField_barGenericField,
          map_one] }
  have h : φ = AlgHom.id GenericField _ := hom_ext_of_k D genericV
    (fun i ↦ by change (barAlgebraHom D (barAlgebraHom D (e D genericV i)).val).val = _
                simp [barAlgebraHom])
    (fun i ↦ by change (barAlgebraHom D (barAlgebraHom D (f D genericV i)).val).val = _
                simp [barAlgebraHom])
    (fun i ↦ by change (barAlgebraHom D (barAlgebraHom D (k D genericV i)).val).val = _
                simp [barAlgebraHom])
  exact RingHom.ext fun x ↦ AlgHom.congr_fun h x

/-- Involutive bar automorphism $\psi : U_{\mathbb{Q}(v)}(D) \xrightarrow{\sim}
U_{\mathbb{Q}(v)}(D)$ fixing $E_i, F_i$ and swapping $K_i \leftrightarrow K_i^{-1}$. -/
def barAlgebra {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* QuantizedEnveloping D genericV :=
  RingEquiv.ofRingHom (barAlgebraRingHom D) (barAlgebraRingHom D)
    (barAlgebraRingHom_comp D) (barAlgebraRingHom_comp D)

@[simp] theorem barAlgebra_e {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    barAlgebra D (e D genericV i) = e D genericV i := by
  change (barAlgebraHom D (e D genericV i)).val = _; simp [barAlgebraHom]

@[simp] theorem barAlgebra_f {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    barAlgebra D (f D genericV i) = f D genericV i := by
  change (barAlgebraHom D (f D genericV i)).val = _; simp [barAlgebraHom]

@[simp] theorem barAlgebra_k {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    barAlgebra D (k D genericV i) = kInv D genericV i := by
  change (barAlgebraHom D (k D genericV i)).val = _; simp [barAlgebraHom]

@[simp] theorem barAlgebra_kInv {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    barAlgebra D (kInv D genericV i) = k D genericV i := by
  change (barAlgebraHom D (kInv D genericV i)).val = _; simp [barAlgebraHom]

/-- Scalar semilinearity of the bar involution: $\psi(c x) = \overline{c}\,\psi(x)$. -/
theorem barAlgebra_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I) (c : GenericField)
    (x : QuantizedEnveloping D genericV) :
    barAlgebra D (c • x) = barGenericField c • barAlgebra D x := barAlgebraRingHom_smul D c x

@[simp] theorem barAlgebra_eDiv {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) (n : ℕ) :
    barAlgebra D (eDiv D genericV i n) = eDiv D genericV i n := by
  rw [eDiv_def, barAlgebra_smul, map_inv₀, barGenericField_quantumFactorial, map_pow, barAlgebra_e]

@[simp] theorem barAlgebra_fDiv {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) (n : ℕ) :
    barAlgebra D (fDiv D genericV i n) = fDiv D genericV i n := by
  rw [fDiv_def, barAlgebra_smul, map_inv₀, barGenericField_quantumFactorial, map_pow, barAlgebra_f]

@[simp] theorem barAlgebra_barAlgebra {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (x : QuantizedEnveloping D genericV) : barAlgebra D (barAlgebra D x) = x :=
  RingHom.congr_fun (barAlgebraRingHom_comp D) x

private lemma barAlgebra_mem_lusztigForm {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (barAlgebra D x) ∈ lusztigForm D :=
  lusztigForm_induction D
    (p := fun y ↦ toGen D (barAlgebra D ((toGen D).symm y)) ∈ lusztigForm D)
    (fun i n ↦ by change toGen D (barAlgebra D (eDiv D genericV i n)) ∈ _
                  rw [barAlgebra_eDiv]; exact eDiv_mem_lusztigForm D i n)
    (fun i n ↦ by change toGen D (barAlgebra D (fDiv D genericV i n)) ∈ _
                  rw [barAlgebra_fDiv]; exact fDiv_mem_lusztigForm D i n)
    (fun i ↦ by change toGen D (barAlgebra D (k D genericV i)) ∈ _
                rw [barAlgebra_k]; exact kInv_mem_lusztigForm D i)
    (fun i ↦ by change toGen D (barAlgebra D (kInv D genericV i)) ∈ _
                rw [barAlgebra_kInv]; exact k_mem_lusztigForm D i)
    (fun a ↦ by
      change toGen D (barAlgebra D (algebraMap GenericField _
        (algebraMap LaurentRing GenericField a))) ∈ _
      rw [Algebra.algebraMap_eq_smul_one, barAlgebra_smul, map_one, barGenericField_algebraMap,
        toGen_algebraMap_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      exact (lusztigForm D).algebraMap_mem (barLaurent a))
    (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, map_add]; exact (lusztigForm D).add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul, map_mul, map_mul]; exact (lusztigForm D).mul_mem ha hb) hx

/-- Restriction of the bar involution to Lusztig's integral form $U_{\mathcal{A}}(D)$. -/
def barIntegral {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    lusztigForm D ≃+* lusztigForm D :=
  let f : lusztigForm D →+* lusztigForm D :=
    { toFun := fun u ↦ ⟨toGen D (barAlgebra D ((toGen D).symm u.1)),
        barAlgebra_mem_lusztigForm D u.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  RingEquiv.ofRingHom f f (RingHom.ext fun u ↦ Subtype.ext (by simp [f]))
    (RingHom.ext fun u ↦ Subtype.ext (by simp [f]))

@[simp] theorem barIntegral_coe {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (u : lusztigForm D) :
    ((barIntegral D u : lusztigForm D) : GenericEnveloping D) =
      ((barAlgebra D (u : GenericEnveloping D) : QuantizedEnveloping D genericV) :
        GenericEnveloping D) := by rfl

@[simp] theorem barIntegral_barIntegral {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (u : lusztigForm D) : barIntegral D (barIntegral D u) = u := by
  apply Subtype.ext; rw [barIntegral_coe, barIntegral_coe]
  exact congrArg (toGen D) (barAlgebra_barAlgebra D ((toGen D).symm u.1))

/-- The unconditional bar-twisted coproduct
$\overline{\Delta} : U_q(D) \to U_q(D) \otimes_K U_q(D)$. -/
def barComul {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    QuantizedEnveloping D q →ₐ[K] QuantizedEnveloping D q ⊗[K] QuantizedEnveloping D q :=
  (Algebra.TensorProduct.comm K _ _).toAlgHom.comp <|
    (Algebra.TensorProduct.map (invParam D q).symm.toAlgHom (invParam D q).symm.toAlgHom).comp <|
      (comul D q⁻¹).comp (invParam D q).toAlgHom

@[simp] theorem barComul_e {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K]
    (q : K) (i : I) :
    barComul D q (e D q i) = e D q i ⊗ₜ[K] 1 + kInv D q i ⊗ₜ[K] e D q i := by
  dsimp only [barComul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [invParam_e, comul_apply, comul_f]; simp [add_comm]

@[simp] theorem barComul_f {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K]
    (q : K) (i : I) :
    barComul D q (f D q i) = f D q i ⊗ₜ[K] k D q i + 1 ⊗ₜ[K] f D q i := by
  dsimp only [barComul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [invParam_f, comul_apply, comul_e]; simp [add_comm]

@[simp] theorem barComul_k {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K]
    (q : K) (i : I) : barComul D q (k D q i) = k D q i ⊗ₜ[K] k D q i := by
  dsimp only [barComul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [invParam_k, comul_apply, comul_k]; simp

@[simp] theorem barComul_kInv {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v}
    [Field K] (q : K) (i : I) :
    barComul D q (kInv D q i) = kInv D q i ⊗ₜ[K] kInv D q i := by
  dsimp only [barComul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [invParam_kInv, comul_apply, comul_kInv]; simp

private def barAlgebraTensorAlgHom {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) →ₐ[GenericField]
      BarTwist (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
  Algebra.TensorProduct.lift
    { toFun := fun x ↦ ⟨barAlgebra D x ⊗ₜ[GenericField] 1⟩
      map_one' := BarTwist.ext (by simp [Algebra.TensorProduct.one_def])
      map_mul' := fun _ _ ↦ BarTwist.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_zero' := BarTwist.ext (by simp)
      map_add' := fun _ _ ↦ BarTwist.ext (by simp [TensorProduct.add_tmul])
      commutes' := fun c ↦ BarTwist.ext <| by
        simp only [Algebra.algebraMap_eq_smul_one, barAlgebra_smul, map_one, barTwist_val_smul,
          barTwist_val_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] }
    { toFun := fun y ↦ ⟨1 ⊗ₜ[GenericField] barAlgebra D y⟩
      map_one' := BarTwist.ext (by simp [Algebra.TensorProduct.one_def])
      map_mul' := fun _ _ ↦ BarTwist.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_zero' := BarTwist.ext (by simp)
      map_add' := fun _ _ ↦ BarTwist.ext (by simp [TensorProduct.tmul_add])
      commutes' := fun c ↦ BarTwist.ext <| by
        simp only [Algebra.algebraMap_eq_smul_one, barAlgebra_smul, map_one, barTwist_val_smul,
          barTwist_val_one, Algebra.TensorProduct.one_def, TensorProduct.tmul_smul] }
    (fun _ _ ↦ show Commute _ _ from BarTwist.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul]))

private lemma barAlgebraTensorAlgHom_tmul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (x y : QuantizedEnveloping D genericV) :
    (barAlgebraTensorAlgHom D (x ⊗ₜ[GenericField] y)).val =
      barAlgebra D x ⊗ₜ[GenericField] barAlgebra D y := by
  rw [barAlgebraTensorAlgHom, Algebra.TensorProduct.lift_tmul, barTwist_val_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Tensor-square bar involution $\psi \otimes \psi$ on
$U_{\mathbb{Q}(v)}(D) \otimes_{\mathbb{Q}(v)} U_{\mathbb{Q}(v)}(D)$. -/
def barAlgebraTensor {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) ≃+*
      (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
  let f : (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) →+*
      (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
    { toFun := fun z ↦ (barAlgebraTensorAlgHom D z).val
      map_one' := by rw [map_one, barTwist_val_one]
      map_mul' := fun x y ↦ by rw [map_mul, barTwist_val_mul]
      map_zero' := by rw [map_zero, barTwist_val_zero]
      map_add' := fun x y ↦ by rw [map_add, barTwist_val_add] }
  have hinv : f.comp f = RingHom.id _ := by
    let φ : (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV)
        →ₐ[GenericField]
          (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
      { toRingHom := f.comp f
        commutes' := fun c ↦ by
          change (barAlgebraTensorAlgHom D (barAlgebraTensorAlgHom D
            (algebraMap GenericField _ c)).val).val = algebraMap GenericField _ c
          rw [AlgHom.commutes, barTwist_val_algebraMap, AlgHom.commutes, barTwist_val_algebraMap,
            barGenericField_barGenericField] }
    have h : φ = AlgHom.id GenericField _ := by
      apply Algebra.TensorProduct.ext
      · ext x
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply]
        change (barAlgebraTensorAlgHom D
          (barAlgebraTensorAlgHom D (x ⊗ₜ[GenericField] 1)).val).val = _
        rw [barAlgebraTensorAlgHom_tmul, barAlgebraTensorAlgHom_tmul, barAlgebra_barAlgebra,
          barAlgebra_barAlgebra]
      · ext y; simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
        change (barAlgebraTensorAlgHom D
          (barAlgebraTensorAlgHom D (1 ⊗ₜ[GenericField] y)).val).val = _
        rw [barAlgebraTensorAlgHom_tmul, barAlgebraTensorAlgHom_tmul, barAlgebra_barAlgebra,
          barAlgebra_barAlgebra]
    exact RingHom.ext fun z ↦ AlgHom.congr_fun h z
  RingEquiv.ofRingHom f f hinv hinv

@[simp] theorem barAlgebraTensor_tmul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (x y : QuantizedEnveloping D genericV) :
    barAlgebraTensor D (x ⊗ₜ[GenericField] y) = barAlgebra D x ⊗ₜ[GenericField] barAlgebra D y :=
  barAlgebraTensorAlgHom_tmul D x y

/-- $\overline{\Delta}(\psi(x)) = (\psi \otimes \psi)(\Delta(x))$. -/
theorem barComul_comp_barAlgebra {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (x : QuantizedEnveloping D genericV) :
    barComul D genericV (barAlgebra D x) = barAlgebraTensor D (comul D genericV x) := by
  let lhs : QuantizedEnveloping D genericV →ₐ[GenericField]
      BarTwist (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
    { toFun := fun z ↦ ⟨barComul D genericV (barAlgebra D z)⟩
      map_one' := BarTwist.ext (by simp)
      map_mul' := fun _ _ ↦ BarTwist.ext (by simp)
      map_zero' := BarTwist.ext (by simp)
      map_add' := fun _ _ ↦ BarTwist.ext (by simp)
      commutes' := fun c ↦ BarTwist.ext <| by
        simp only [Algebra.algebraMap_eq_smul_one, barAlgebra_smul, map_one, map_smul,
          barTwist_val_smul, barTwist_val_one] }
  let rhs : QuantizedEnveloping D genericV →ₐ[GenericField]
      BarTwist (QuantizedEnveloping D genericV ⊗[GenericField] QuantizedEnveloping D genericV) :=
    (barAlgebraTensorAlgHom D).comp (comul D genericV)
  have h : lhs = rhs := hom_ext_of_k D genericV
    (fun i ↦ BarTwist.ext <| by
      change barComul D genericV (barAlgebra D (e D genericV i)) =
        barAlgebraTensor D (comul D genericV (e D genericV i))
      rw [comul_apply, comul_e]; simp)
    (fun i ↦ BarTwist.ext <| by
      change barComul D genericV (barAlgebra D (f D genericV i)) =
        barAlgebraTensor D (comul D genericV (f D genericV i))
      rw [comul_apply, comul_f]; simp)
    (fun i ↦ BarTwist.ext <| by
      change barComul D genericV (barAlgebra D (k D genericV i)) =
        barAlgebraTensor D (comul D genericV (k D genericV i))
      rw [comul_apply, comul_k]; simp)
  exact congrArg BarTwist.val (AlgHom.congr_fun h x)

-- Non-vacuity and non-degeneracy witnesses
example : barLaurent (LaurentPolynomial.T 1) ≠ LaurentPolynomial.T 1 := by
  intro h
  have hc := congrArg (fun p : LaurentRing ↦ p.coeff 1) h
  simp at hc

end BarInvolution

end PaperLib.DrinfeldJimbo.Lusztig
