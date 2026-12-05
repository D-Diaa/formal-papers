/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RepresentationTheory.Coinduced
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Local L- and Epsilon-Factors of Weil-Deligne Representations
Local $L$- and $\varepsilon$-factors for Weil-Deligne representations $(\rho, N)$ of a Weil group
$W$ relative to normal inertia $I \trianglelefteq W$, scale character $\chi : W \to k^\times$, and
Frobenius lift $\Phi \in W$ (Tate 1979, Corvallis, §4.1.6): $\varepsilon(\rho, N; T) =
\varepsilon_0(\rho; T) \cdot \delta_I(\rho, N, \Phi; T)$ with $\delta_I \in k[T, T^{-1}]^\times$.
-/
public section
open Polynomial LaurentPolynomial
open Representation (IntertwiningMap unramifiedMonodromySubmodule frobeniusUnramifiedEndo
  weilDeligneInvLFactor weilDeligneDualEndo isMonodromy_zero)
namespace PaperLib.RepresentationTheory.SmoothAdmissible
/-! ### Laurent monomial units and substitution homomorphisms -/
section LaurentCalculus
variable {k : Type*} [CommRing k]
/-- The monomial unit `u * T^m` in `(LaurentPolynomial k)ˣ`. -/
@[expose] noncomputable def laurentUnit (u : kˣ) (m : ℤ) : (LaurentPolynomial k)ˣ where
  val := LaurentPolynomial.C (u : k) * LaurentPolynomial.T m
  inv := LaurentPolynomial.C ((u⁻¹ : kˣ) : k) * LaurentPolynomial.T (-m)
  val_inv := by rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, ← T_add, add_neg_cancel,
    T_zero, mul_one]
  inv_val := by rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, ← T_add, neg_add_cancel,
    T_zero, mul_one]

@[simp] theorem val_laurentUnit (u : kˣ) (m : ℤ) :
    (laurentUnit u m : LaurentPolynomial k) = LaurentPolynomial.C (u : k) * T m := rfl

@[simp] theorem laurentUnit_one : laurentUnit (1 : kˣ) (0 : ℤ) = 1 := Units.ext (by simp)

@[simp] theorem laurentUnit_mul (u₁ u₂ : kˣ) (m₁ m₂ : ℤ) :
    laurentUnit u₁ m₁ * laurentUnit u₂ m₂ = laurentUnit (u₁ * u₂) (m₁ + m₂) :=
  Units.ext (by simp only [Units.val_mul, val_laurentUnit, map_mul, T_add]; ring)

@[simp] theorem laurentUnit_inv (u : kˣ) (m : ℤ) :
    (laurentUnit u m)⁻¹ = laurentUnit u⁻¹ (-m) := Units.ext rfl

private theorem laurentUnit_zpow (u : kˣ) (m n : ℤ) :
    laurentUnit u m ^ n = laurentUnit (u ^ n) (n * m) := by
  have hp : ∀ j : ℕ, laurentUnit u m ^ j = laurentUnit (u ^ j) (j * m) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, laurentUnit_mul, pow_succ]; congr 1; push_cast; ring
  cases n with
  | ofNat j => simp [hp]
  | negSucc j => simp only [zpow_negSucc, hp, laurentUnit_inv]; congr 1; rw [Int.negSucc_eq]
                 push_cast; ring

/-- Ring endomorphism `T ↦ u * T^s` on `LaurentPolynomial k`. -/
noncomputable def laurentSubst (u : kˣ) (s : ℤ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (laurentUnit u s)

@[simp] theorem laurentSubst_C (u : kˣ) (s : ℤ) (a : k) :
    laurentSubst u s (LaurentPolynomial.C a) = LaurentPolynomial.C a := by simp [laurentSubst]

@[simp] theorem laurentSubst_T (u : kˣ) (s m : ℤ) :
    laurentSubst u s (T m) = LaurentPolynomial.C ((u ^ m : kˣ) : k) * T (m * s) := by
  simp [laurentSubst, laurentUnit_zpow]

theorem laurentSubst_laurentUnit (u v : kˣ) (s m : ℤ) :
    Units.map (laurentSubst u s).toMonoidHom (laurentUnit v m) =
      laurentUnit (v * u ^ m) (m * s) := Units.ext <| by
  change laurentSubst u s (LaurentPolynomial.C (v : k) * T m) = _
  rw [map_mul, laurentSubst_C, laurentSubst_T, val_laurentUnit, Units.val_mul, map_mul, mul_assoc]

/-- Scaling endomorphism `T ↦ c * T` on `LaurentPolynomial k`. -/
noncomputable abbrev laurentScale (c : kˣ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  laurentSubst c 1

/-- Dual evaluation involution `T ↦ c * T⁻¹` on `LaurentPolynomial k`. -/
noncomputable abbrev laurentDualEval (c : kˣ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  laurentSubst c (-1)

/-- Residue-degree substitution `T ↦ T^f` on `LaurentPolynomial k`. -/
noncomputable abbrev laurentPower (f : ℕ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  laurentSubst (1 : kˣ) (f : ℤ)

/-- The dual evaluation `T ↦ c * T⁻¹` is an involution on `LaurentPolynomial k`. -/
theorem laurentDualEval_involutive (c : kˣ) (p : LaurentPolynomial k) :
    laurentDualEval c (laurentDualEval c p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T r n =>
    simp only [map_mul, laurentSubst_C, laurentSubst_T, mul_neg, mul_one, neg_neg]
    rw [← mul_assoc, ← mul_assoc]; congr 1
    rw [mul_assoc, ← map_mul, ← Units.val_mul, zpow_neg, mul_inv_cancel]; simp
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]

/-- Substitution `T ↦ T^f` agrees on polynomials with `p.comp (X ^ f)`. -/
theorem laurentPower_toLaurent (f : ℕ) (p : k[X]) :
    laurentPower f (toLaurent p) = toLaurent (p.comp (X ^ f)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [add_comp, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
    simp only [map_mul, map_pow, toLaurent_C, toLaurent_X, laurentSubst_C, laurentSubst_T,
      one_zpow, Units.val_one, map_one, one_mul, T_pow]; congr 2; push_cast; ring
end LaurentCalculus
/-! ### Determinant characters, exact sequences, and cyclic block-shift matrices -/
section DetAndExactLinearAlgebra
section CommRingDet
variable {k W V V₁ V₂ : Type*} [CommRing k] [Group W] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
/-- The determinant character `w ↦ det(ρ(w)) ∈ kˣ` of a group representation. -/
@[expose] noncomputable def detChar (ρ : Representation k W V) : W →* kˣ :=
  (Units.map LinearMap.det).comp (MonoidHom.toHomUnits ρ)

@[simp] theorem val_detChar_apply (ρ : Representation k W V) (w : W) :
    (detChar ρ w : k) = LinearMap.det (ρ w) := rfl

/-- Equivalent representations have equal determinant characters. -/
theorem detChar_eq_of_equiv {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    (e : ρ₁.Equiv ρ₂) : detChar ρ₁ = detChar ρ₂ := by
  ext w; change LinearMap.det (ρ₁ w) = LinearMap.det (ρ₂ w)
  rw [show ρ₂ w = (e.toLinearEquiv : V₁ →ₗ[k] V₂) ∘ₗ ρ₁ w ∘ₗ (e.toLinearEquiv.symm : V₂ →ₗ[k] V₁)
    from LinearMap.ext fun v ↦ by
      have h := IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap w (e.symm v)
      change e (ρ₁ w (e.symm v)) = ρ₂ w (e (e.symm v)) at h; rw [e.apply_symm_apply] at h
      exact h.symm, LinearMap.det_conj]

/-- The determinant character of the contragredient is the inverse determinant character. -/
theorem detChar_dual [Module.Finite k V] [Module.Free k V] (ρ : Representation k W V) :
    detChar ρ.dual = (detChar ρ)⁻¹ := by ext w; exact LinearMap.det_dualMap (ρ w⁻¹)

/-- Twisting by a linear character `ψ` multiplies `detChar` by `ψ ^ dim(V)`. -/
theorem detChar_charTwist [Module.Free k V] (ψ : W →* kˣ) (ρ : Representation k W V) :
    detChar (ρ.charTwist ψ) = detChar ρ * ψ ^ Module.finrank k V := by
  ext w; simp [Representation.charTwist_apply, LinearMap.det_smul, mul_comm]
end CommRingDet
section FieldExact
variable {k W V₁ V₂ V₃ : Type*} [Field k] [Group W] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
private theorem projectiveCharpolyRev_of_equiv [Module.Finite k V₁] [Module.Finite k V₂]
    (e : V₁ ≃ₗ[k] V₂) {T₁ : Module.End k V₁} {T₂ : Module.End k V₂}
    (h : e.toLinearMap ∘ₗ T₁ = T₂ ∘ₗ e.toLinearMap) :
    LinearMap.projectiveCharpolyRev T₁ = LinearMap.projectiveCharpolyRev T₂ := by
  classical
  let b := Module.Free.chooseBasis k V₁
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev (b.map e)]; congr 1; ext i j
  have h1 : T₂ (e (b j)) = e (T₁ (b j)) := (LinearMap.congr_fun h (b j)).symm
  simp [LinearMap.toMatrix_apply, Module.Basis.map_repr, h1]

/-- Multiplicativity of `finrank`, `det`, and `projectiveCharpolyRev` on short exact sequences. -/
theorem exactSequence_det_and_charpolyRev [Module.Finite k V₁] [Module.Finite k V₂]
    [Module.Finite k V₃] {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    {T₁ : Module.End k V₁} {T₂ : Module.End k V₂} {T₃ : Module.End k V₃}
    (hT₁ : f ∘ₗ T₁ = T₂ ∘ₗ f) (hT₃ : g ∘ₗ T₂ = T₃ ∘ₗ g) :
    Module.finrank k V₂ = Module.finrank k V₁ + Module.finrank k V₃ ∧
      LinearMap.det T₂ = LinearMap.det T₁ * LinearMap.det T₃ ∧
      LinearMap.projectiveCharpolyRev T₂ =
        LinearMap.projectiveCharpolyRev T₁ * LinearMap.projectiveCharpolyRev T₃ := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  have hgs : ∀ x, g (s x) = x := LinearMap.congr_fun hs
  have hgf : ∀ x, g (f x) = 0 := fun x ↦ LinearMap.mem_ker.mp (hfg ▸ LinearMap.mem_range_self f x)
  let e : (V₁ × V₃) ≃ₗ[k] V₂ := LinearEquiv.ofBijective (f.coprod s) ⟨fun ⟨x₁, x₃⟩ ⟨y₁, y₃⟩ hxy ↦ by
    have hsub : f (x₁ - y₁) + s (x₃ - y₃) = 0 := by
      have h0 : (f x₁ + s x₃) - (f y₁ + s y₃) = 0 := sub_eq_zero.mpr hxy
      rw [map_sub, map_sub]; abel_nf at h0 ⊢; exact h0
    have hx₃ : x₃ = y₃ := sub_eq_zero.mp <| by
      have h0 := congrArg g hsub; rw [map_add, hgf, zero_add, hgs, map_zero] at h0; exact h0
    subst hx₃; exact Prod.ext (hf (sub_eq_zero.mp (by simpa [sub_self, map_zero] using hsub))) rfl,
    fun v₂ ↦ let ⟨v₁, hv₁⟩ := hfg ▸ (LinearMap.mem_ker.mpr (by rw [map_sub, hgs, sub_self]) :
        v₂ - s (g v₂) ∈ LinearMap.ker g)
      ⟨(v₁, g v₂), by simp [LinearMap.coprod_apply, hv₁]⟩⟩
  have he : ∀ p : V₁ × V₃, e p = f p.1 + s p.2 := fun _ ↦ rfl
  let b₁ := Module.finBasis k V₁; let b₃ := Module.finBasis k V₃
  let b13 := b₁.prod b₃; let b₂ := b13.map e
  let T' : Module.End k (V₁ × V₃) := e.symm.toLinearMap ∘ₗ T₂ ∘ₗ e.toLinearMap
  have hmat_eq : LinearMap.toMatrix b₂ b₂ T₂ = LinearMap.toMatrix b13 b13 T' := by
    ext i j; simp [b₂, T', LinearMap.toMatrix_apply, Module.Basis.map_repr]
  have hT'_fst : ∀ v₁, T' (v₁, 0) = (T₁ v₁, 0) := fun v₁ ↦ e.injective <| by
    rw [show e (T' (v₁, 0)) = T₂ (e (v₁, 0)) by simp [T'], he, he, map_zero, add_zero, add_zero]
    exact (LinearMap.congr_fun hT₁ v₁).symm
  have hT'_snd : ∀ v₃, (T' (0, v₃)).2 = T₃ v₃ := fun v₃ ↦ by
    have hge : ∀ p : V₁ × V₃, g (e p) = p.2 := fun p ↦ by rw [he, map_add, hgf, zero_add, hgs]
    have h0 : e (T' (0, v₃)) = T₂ (s v₃) := by
      rw [show e (T' (0, v₃)) = T₂ (e (0, v₃)) by simp [T'], he, map_zero, zero_add]
    rw [← hge (T' (0, v₃)), h0, ← LinearMap.comp_apply, hT₃, LinearMap.comp_apply, hgs]
  let B := Matrix.of fun i j ↦ b₁.repr (T' (0, b₃ j)).1 i
  have hblocks : LinearMap.toMatrix b13 b13 T' =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ T₁) B 0 (LinearMap.toMatrix b₃ b₃ T₃) := by
    ext i j; cases i <;> cases j <;> simp [b13, B, LinearMap.toMatrix_apply, hT'_fst, hT'_snd,
      Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
  exact ⟨by rw [← LinearEquiv.finrank_eq e, Module.finrank_prod],
    by rw [← LinearMap.det_toMatrix b₂, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₃,
      hmat_eq, hblocks, Matrix.det_fromBlocks_zero₂₁],
    by rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b₂,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev b₁,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev b₃,
      hmat_eq, hblocks, Matrix.charpolyRev_fromBlocks_zero₂₁]⟩

/-- Determinant character is multiplicative on short exact sequences over a field `k`. -/
theorem detChar_exactSequence_mult [Module.Finite k V₁] [Module.Finite k V₂] [Module.Finite k V₃]
    {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂} {ρ₃ : Representation k W V₃}
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃) (hf : Function.Injective f)
    (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    detChar ρ₂ = detChar ρ₁ * detChar ρ₃ := by
  ext w; change LinearMap.det (ρ₂ w) = LinearMap.det (ρ₁ w) * LinearMap.det (ρ₃ w)
  exact (exactSequence_det_and_charpolyRev hf hg hfg
    (LinearMap.ext fun v ↦ IntertwiningMap.isIntertwining ρ₁ ρ₂ f w v)
    (LinearMap.ext fun v ↦ IntertwiningMap.isIntertwining ρ₂ ρ₃ g w v)).2.1
end FieldExact
section CyclicShift
variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
/-- Cyclic block-shift endomorphism on `Fin f → M`. -/
def cyclicShiftEndo (f : ℕ) [NeZero f] (A : Module.End k M) : Module.End k (Fin f → M) where
  toFun u j :=
    if h : j.1 + 1 < f then u ⟨j.1 + 1, h⟩ else A (u ⟨0, Nat.pos_of_ne_zero (NeZero.ne f)⟩)
  map_add' _ _ := funext fun j ↦ by by_cases h : j.1 + 1 < f <;> simp [h]
  map_smul' _ _ := funext fun j ↦ by by_cases h : j.1 + 1 < f <;> simp [h]

@[simp] theorem cyclicShiftEndo_apply_lt {f : ℕ} [NeZero f] (A : Module.End k M) (u : Fin f → M)
    (j : Fin f) (hj : j.1 + 1 < f) : cyclicShiftEndo f A u j = u ⟨j.1 + 1, hj⟩ := by
  simp [cyclicShiftEndo, hj]

@[simp] theorem cyclicShiftEndo_apply_last {f : ℕ} [NeZero f] (A : Module.End k M) (u : Fin f → M)
    (j : Fin f) (hj : ¬ j.1 + 1 < f) :
    cyclicShiftEndo f A u j = A (u ⟨0, Nat.pos_of_ne_zero (NeZero.ne f)⟩) := by
  simp [cyclicShiftEndo, hj]

private def cyclicBlockMatrix {R ι : Type*} [CommRing R] [DecidableEq ι]
    (n : ℕ) (t s : R) (A : Matrix ι ι R) : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦ (if r = c ∧ i = j then 1 else 0) -
    if h : r.1 + 1 < n + 1 then (if c = ⟨r.1 + 1, h⟩ ∧ i = j then t else 0)
    else if c.1 = 0 then s * A i j else 0

private theorem det_cyclicBlockMatrix {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (n : ℕ) (t : R) (A : Matrix ι ι R) :
    ∀ s : R, (cyclicBlockMatrix n t s A).det = (1 - (t ^ n * s) • A).det := by
  induction n with
  | zero => intro s; let e : Fin 1 × ι ≃ ι := ⟨Prod.snd, fun i ↦ (0, i),
      fun ⟨r, _⟩ ↦ Prod.ext (Subsingleton.elim r 0).symm rfl, fun _ ↦ rfl⟩
            rw [← Matrix.det_reindex_self e]; congr 1; ext i j
            simp [e, cyclicBlockMatrix, Matrix.one_apply]
  | succ n ih =>
    intro s; let e : (Fin (n + 2) × ι) ≃ (ι ⊕ (Fin (n + 1) × ι)) :=
      ⟨fun p ↦ if h : p.1.1 = 0 then Sum.inl p.2 else Sum.inr (⟨p.1.1 - 1, by omega⟩, p.2),
       fun | Sum.inl i => (0, i) | Sum.inr ⟨r, i⟩ => (r.succ, i),
       fun ⟨r, _⟩ ↦ by by_cases h : r.1 = 0 <;> simp only [h, ↓reduceDIte]
                       · exact Prod.ext (Fin.ext h.symm) rfl
                       · exact Prod.ext (Fin.ext (by simp; omega)) rfl,
       fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl⟩
    let B : Matrix ι (Fin (n + 1) × ι) R :=
      Matrix.of fun i ⟨c, j⟩ ↦ if c.1 = 0 ∧ i = j then -t else 0
    let C : Matrix (Fin (n + 1) × ι) ι R :=
      Matrix.of fun ⟨r, i⟩ j ↦ if r.1 = n then -(s * A i j) else 0
    let D : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R := Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
      (if r = c ∧ i = j then 1 else 0) -
        if h : r.1 + 1 < n + 1 then (if c = ⟨r.1 + 1, h⟩ ∧ i = j then t else 0) else 0
    have hblock : Matrix.reindex e e (cyclicBlockMatrix (n + 1) t s A) =
        Matrix.fromBlocks (1 : Matrix ι ι R) B C D := by
      ext x y; rcases x with i | ⟨r, i⟩ <;> rcases y with j | ⟨c, j⟩
      · have hlt : (0 : ℕ) + 1 < n + 2 := by omega
        change cyclicBlockMatrix (n + 1) t s A (0, i) (0, j) = (1 : Matrix ι ι R) i j
        simp only [cyclicBlockMatrix, Matrix.of_apply, Matrix.one_apply, Fin.val_zero, hlt,
          ↓reduceDIte, show (0 : Fin (n + 2)) ≠ ⟨1, hlt⟩ from fun h ↦ by
            simpa using congrArg Fin.val h, false_and, ↓reduceIte, sub_zero, true_and]
      · have hlt : (0 : ℕ) + 1 < n + 2 := by omega
        change cyclicBlockMatrix (n + 1) t s A (0, i) (c.succ, j) = B i (c, j)
        simp only [cyclicBlockMatrix, Matrix.of_apply, B, Fin.val_zero, hlt, ↓reduceDIte,
          (Fin.succ_ne_zero c).symm, false_and, ↓reduceIte,
          show (c.succ = ⟨1, hlt⟩) ↔ c.1 = 0 by rw [Fin.ext_iff]; simp, zero_sub]
        split_ifs <;> simp
      · change cyclicBlockMatrix (n + 1) t s A (r.succ, i) (0, j) = C (r, i) j
        simp only [cyclicBlockMatrix, Matrix.of_apply, C, Fin.succ_ne_zero r, false_and,
          ↓reduceIte, zero_sub]; by_cases hlt : r.succ.1 + 1 < n + 2
        · simp only [hlt, ↓reduceDIte, show (0 : Fin (n + 2)) ≠ ⟨r.succ.1 + 1, hlt⟩ from
            fun h ↦ by simpa using congrArg Fin.val h, false_and, ↓reduceIte, neg_zero,
            show r.1 ≠ n by simp at hlt; omega]
        · simp only [hlt, ↓reduceDIte, Fin.val_zero, ↓reduceIte, show r.1 = n by simp at hlt; omega]
      · change cyclicBlockMatrix (n + 1) t s A (r.succ, i) (c.succ, j) = D (r, i) (c, j)
        simp only [cyclicBlockMatrix, Matrix.of_apply, D, Fin.succ_inj]
        by_cases hlt : r.1 + 1 < n + 1
        · have hlt' : r.succ.1 + 1 < n + 2 := by simp [hlt]
          simp only [hlt, hlt', ↓reduceDIte, show (c.succ = ⟨r.succ.1 + 1, hlt'⟩) ↔
            (c = ⟨r.1 + 1, hlt⟩) by rw [Fin.ext_iff, Fin.ext_iff]; simp]
        · simp only [hlt, Fin.val_succ, show ¬ r.1 + 1 + 1 < n + 1 + 1 by omega, ↓reduceDIte,
            Nat.succ_ne_zero, ↓reduceIte]
    have : Invertible (1 : Matrix ι ι R) := invertibleOne
    rw [← Matrix.det_reindex_self e, hblock, Matrix.det_fromBlocks₁₁]
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul]
    rw [show D - C * B = cyclicBlockMatrix n t (t * s) A by
      ext ⟨r, i⟩ ⟨c, j⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, D, C, B, cyclicBlockMatrix, Matrix.of_apply]
      rw [show (∑ m : ι, (if r.1 = n then -(s * A i m) else 0) *
          (if c.1 = 0 ∧ m = j then -t else 0)) = if r.1 = n ∧ c.1 = 0 then (t * s) * A i j else 0
        by rw [Finset.sum_eq_single j (fun _ _ hm ↦ by simp [hm])
             (fun h ↦ (h (Finset.mem_univ j)).elim)]
           by_cases hr : r.1 = n <;> by_cases hc : c.1 = 0 <;>
             simp [hr, hc, mul_comm, mul_left_comm]]
      by_cases hlt : r.1 + 1 < n + 1
      · simp [hlt, show r.1 ≠ n by omega]
      · by_cases hc : c.1 = 0 <;> simp [show r.1 = n by omega, hc], ih (t * s)]
    congr 2; rw [pow_succ, mul_assoc]

/-- Reversed characteristic polynomial of `cyclicShiftEndo`: `det(I - X S_f A) = det(I - X^f A)`. -/
theorem projectiveCharpolyRev_cyclicShiftEndo [Module.Finite k M] [Module.Free k M] (f : ℕ)
    [NeZero f] (A : Module.End k M) : LinearMap.projectiveCharpolyRev (cyclicShiftEndo f A) =
      (LinearMap.projectiveCharpolyRev A).comp (X ^ f) := by
  classical
  cases f with | zero => exact (NeZero.ne 0 rfl).elim | succ n =>
    let bM := Module.Free.chooseBasis k M; let ι := Module.Free.ChooseBasisIndex k M
    let eProd : (Fin (n + 1) → M) ≃ₗ[k] (Fin (n + 1) × ι → k) :=
      ⟨⟨⟨fun u p ↦ bM.repr (u p.1) p.2, fun _ _ ↦ funext fun _ ↦ by simp⟩,
        fun _ _ ↦ funext fun _ ↦ by simp⟩, fun v r ↦ bM.equivFun.symm fun i ↦ v (r, i),
       fun u ↦ funext fun r ↦ bM.equivFun.symm_apply_apply (u r), fun v ↦ funext fun ⟨r, i⟩ ↦ by
         change bM.equivFun (bM.equivFun.symm (fun j ↦ v (r, j))) i = v (r, i)
         rw [LinearEquiv.apply_symm_apply]⟩
    let b := (Pi.basisFun k (Fin (n + 1) × ι)).map eProd.symm
    let Am := LinearMap.toMatrix bM bM A; let Sm := LinearMap.toMatrix b b (cyclicShiftEndo _ A)
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev bM]
    have hb_apply : ∀ (c : Fin (n + 1)) (j : ι) (r : Fin (n + 1)),
        b (c, j) r = if r = c then bM j else 0 := fun c j r ↦ by
      simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]
      change bM.equivFun.symm (fun i ↦ Pi.single (M := fun _ ↦ k) (c, j) (1 : k) (r, i)) = _
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte]; apply bM.equivFun.injective; ext i
        simp [Pi.single_apply]
      · simp only [hrc, ↓reduceIte]; apply bM.equivFun.injective; ext i; simp [hrc]
    have hmat : 1 - (X : k[X]) • Sm.map Polynomial.C =
        cyclicBlockMatrix n (X : k[X]) (X : k[X]) (Am.map Polynomial.C) := by
      refine Matrix.ext fun ⟨r, i⟩ ⟨c, j⟩ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, cyclicBlockMatrix, Matrix.of_apply, Prod.mk.injEq, Sm, Am,
        LinearMap.toMatrix_apply, b, Module.Basis.map_repr, LinearEquiv.symm_symm]
      change (if r = c ∧ i = j then (1 : k[X]) else 0) -
        X * Polynomial.C (bM.repr (cyclicShiftEndo (n + 1) A (b (c, j)) r) i) = _
      congr 1; by_cases hr : r.1 + 1 < n + 1
      · simp only [hr, ↓reduceDIte, cyclicShiftEndo_apply_lt _ _ _ hr, hb_apply]
        by_cases hc : c = ⟨r.1 + 1, hr⟩
        · subst hc; by_cases hij : i = j <;> simp [hij]
        · simp [Ne.symm hc, hc]
      · simp only [hr, ↓reduceDIte, cyclicShiftEndo_apply_last _ _ _ hr, hb_apply]
        by_cases hc : c.1 = 0
        · have hc0 : c = 0 := Fin.ext hc; subst hc0; simp
        · simp [show (0 : Fin (n + 1)) ≠ c from fun h ↦ hc (congrArg Fin.val h).symm, hc]
    change (1 - (X : k[X]) • Sm.map Polynomial.C).det = _
    rw [hmat, det_cyclicBlockMatrix, ← pow_succ]
    change _ = compRingHom ((X : k[X]) ^ (n + 1)) (1 - (X : k[X]) • Am.map Polynomial.C).det
    rw [RingHom.map_det]; congr 1; refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
    rw [show compRingHom ((X : k[X]) ^ (n + 1)) (if i = j then (1 : k[X]) else 0) =
      if i = j then (1 : k[X]) else 0 by split_ifs <;> simp]; congr 1
    change (X : k[X]) ^ (n + 1) * Polynomial.C (Am i j) =
      ((X : k[X]).comp (X ^ (n + 1))) * ((Polynomial.C (Am i j)).comp (X ^ (n + 1)))
    simp [C_comp, X_comp]
end CyclicShift
/-- Signed determinant identity `(-1)^(f · dim M) · det(S_f(A)) = (-1)^(dim M) · det(A)`. -/
theorem signed_det_cyclicShiftEndo {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Module.Finite k M] (f : ℕ) [NeZero f] (A : Module.End k M) :
    (-1 : k) ^ (f * Module.finrank k M) * LinearMap.det (cyclicShiftEndo f A) =
      (-1 : k) ^ Module.finrank k M * LinearMap.det A := by
  have h1 := LinearMap.coeff_projectiveCharpolyRev_finrank (cyclicShiftEndo f A)
  rw [show Module.finrank k (Fin f → M) = f * Module.finrank k M by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul], projectiveCharpolyRev_cyclicShiftEndo f A] at h1
  rw [← h1, ← LinearMap.coeff_projectiveCharpolyRev_finrank A]
  have hcoeff : ∀ (p : k[X]) (d : ℕ), (p.comp (X ^ f)).coeff (f * d) = p.coeff d := fun p d ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => simp [add_comp, hp, hq]
    | monomial n a =>
      simp only [monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
      by_cases hnd : n = d; · rw [hnd]; simp
      · simp [show f * d ≠ f * n from fun h ↦ hnd (Nat.mul_left_cancel
          (Nat.pos_of_ne_zero (NeZero.ne f)) h).symm, hnd]
  exact hcoeff (LinearMap.projectiveCharpolyRev A) (Module.finrank k M)
end DetAndExactLinearAlgebra
/-! ### Monodromy quotient and Tate's monodromy correction factor `δ_I(ρ, N, Φ; T)` -/
section MonodromyEpsilon
variable {k W V : Type*} [Field k] [Group W] [AddCommGroup V] [Module k V]
/-- The `I`-invariant submodule `V^I` of a representation `ρ`. -/
@[expose] noncomputable def inertiaInvariants (I : Subgroup W) (ρ : Representation k W V) :
    Submodule k V := Representation.invariants (ρ.comp I.subtype)

theorem mem_inertiaInvariants_iff {I : Subgroup W} {ρ : Representation k W V} {v : V} :
    v ∈ inertiaInvariants I ρ ↔ ∀ σ ∈ I, ρ σ v = v :=
  ⟨fun h σ hσ ↦ h ⟨σ, hσ⟩, fun h σ ↦ h σ.1 σ.2⟩

private theorem mem_inertiaInvariants_apply (I : Subgroup W) [I.Normal] (ρ : Representation k W V)
    (w : W) {v : V} (hv : v ∈ inertiaInvariants I ρ) :
    ρ w v ∈ inertiaInvariants I ρ := mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
  calc ρ σ (ρ w v) = ρ (w * (w⁻¹ * σ * w)) v := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]; congr 1; group
    _ = ρ w (ρ (w⁻¹ * σ * w) v) := by rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    _ = ρ w v := by rw [(mem_inertiaInvariants_iff.mp hv) _ (‹I.Normal›.conj_mem' σ hσ w)]

/-- Frobenius endomorphism restricted to `V^I`. -/
noncomputable def frobeniusInertiaEndo (I : Subgroup W) [I.Normal]
    (ρ : Representation k W V) (Φ : W) : Module.End k (inertiaInvariants I ρ) :=
  (ρ Φ).restrict fun _ hv ↦ mem_inertiaInvariants_apply I ρ Φ hv

/-- Evaluating `frobeniusInertiaEndo I ρ Φ` on `v ∈ V^I` agrees with `ρ Φ v`. -/
theorem coe_frobeniusInertiaEndo_apply (I : Subgroup W) [I.Normal] (ρ : Representation k W V)
    (Φ : W) (v : inertiaInvariants I ρ) : (frobeniusInertiaEndo I ρ Φ v).1 = ρ Φ v.1 := by rfl

private noncomputable abbrev monodromyKernelInInertia (I : Subgroup W) (ρ : Representation k W V)
    (N : Module.End k V) : Submodule k (inertiaInvariants I ρ) :=
  (unramifiedMonodromySubmodule I ρ N).comap (inertiaInvariants I ρ).subtype

private theorem mem_monodromyKernelInInertia_iff {I : Subgroup W} {ρ : Representation k W V}
    {N : Module.End k V} {v : inertiaInvariants I ρ} :
    v ∈ monodromyKernelInInertia I ρ N ↔ N v.1 = 0 := by
  simp only [monodromyKernelInInertia, Submodule.mem_comap, Submodule.coe_subtype,
    Representation.mem_unramifiedMonodromySubmodule_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_inertiaInvariants_iff.mp v.2, h⟩⟩

private noncomputable def monodromyKernelInInertiaEquiv (I : Subgroup W) (ρ : Representation k W V)
    (N : Module.End k V) :
    monodromyKernelInInertia I ρ N ≃ₗ[k] unramifiedMonodromySubmodule I ρ N :=
  ⟨⟨⟨fun v ↦ ⟨v.1.1, Representation.mem_unramifiedMonodromySubmodule_iff.mpr
      ⟨mem_inertiaInvariants_iff.mp v.1.2, mem_monodromyKernelInInertia_iff.mp v.2⟩⟩,
    fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun v ↦ ⟨⟨v.1, mem_inertiaInvariants_iff.mpr
      (Representation.mem_unramifiedMonodromySubmodule_iff.mp v.2).1⟩,
    mem_monodromyKernelInInertia_iff.mpr
      (Representation.mem_unramifiedMonodromySubmodule_iff.mp v.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The Tate monodromy quotient `V^I / V^I_{N=0}`. -/
abbrev monodromyQuotient (I : Subgroup W) (ρ : Representation k W V) (N : Module.End k V) :
    Type _ :=
  inertiaInvariants I ρ ⧸ (unramifiedMonodromySubmodule I ρ N).comap (inertiaInvariants I ρ).subtype

/-- Frobenius endomorphism induced on `monodromyQuotient`. -/
noncomputable def frobeniusMonodromyQuotientEndo (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ : W) :
    Module.End k (monodromyQuotient I ρ N) :=
  Submodule.mapQ _ _ (frobeniusInertiaEndo I ρ Φ) fun v hv ↦ by
    rw [mem_monodromyKernelInInertia_iff] at hv; rw [Submodule.mem_comap,
      mem_monodromyKernelInInertia_iff]; change N (ρ Φ v.1) = 0
    rw [hN.apply_rho_apply, hv, map_zero, smul_zero]

/-- Action of `frobeniusMonodromyQuotientEndo` on quotient classes `Submodule.Quotient.mk v`. -/
theorem frobeniusMonodromyQuotientEndo_mk (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ : W)
    (v : inertiaInvariants I ρ) :
    frobeniusMonodromyQuotientEndo I hN Φ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (frobeniusInertiaEndo I ρ Φ v) := by rfl

private theorem frobeniusMonodromyQuotientEndo_mul (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ₁ Φ₂ : W) :
    frobeniusMonodromyQuotientEndo I hN (Φ₁ * Φ₂) =
      frobeniusMonodromyQuotientEndo I hN Φ₁ ∘ₗ frobeniusMonodromyQuotientEndo I hN Φ₂ :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ congrArg Submodule.Quotient.mk <|
    Subtype.ext (by change ρ (Φ₁ * Φ₂) v.1 = ρ Φ₁ (ρ Φ₂ v.1); simp [Module.End.mul_eq_comp])

private theorem frobeniusMonodromyQuotientEndo_one (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) :
    frobeniusMonodromyQuotientEndo I hN 1 = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ congrArg Submodule.Quotient.mk <|
    Subtype.ext (by change ρ 1 v.1 = v.1; simp)

private noncomputable def frobeniusMonodromyQuotientDetUnit (I : Subgroup W) [I.Normal]
    {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N)
    (Φ : W) : kˣ where
  val := LinearMap.det (frobeniusMonodromyQuotientEndo I hN Φ)
  inv := LinearMap.det (frobeniusMonodromyQuotientEndo I hN Φ⁻¹)
  val_inv := by rw [← LinearMap.det_comp, ← frobeniusMonodromyQuotientEndo_mul, mul_inv_cancel,
    frobeniusMonodromyQuotientEndo_one, LinearMap.det_id]
  inv_val := by rw [← LinearMap.det_comp, ← frobeniusMonodromyQuotientEndo_mul, inv_mul_cancel,
    frobeniusMonodromyQuotientEndo_one, LinearMap.det_id]

/-- **Tate's Monodromy Correction Factor** `δ_I(ρ, N, Φ; T) ∈ k[T, T⁻¹]ˣ`. -/
noncomputable def monodromyEpsilonFactor (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ : W) :
    (LaurentPolynomial k)ˣ :=
  laurentUnit ((-1 : kˣ) ^ Module.finrank k (monodromyQuotient I ρ N) *
      frobeniusMonodromyQuotientDetUnit I hN Φ) (Module.finrank k (monodromyQuotient I ρ N) : ℤ)

/-- Explicit Laurent-polynomial formula for `monodromyEpsilonFactor`. -/
theorem val_monodromyEpsilonFactor (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ : W) :
    (monodromyEpsilonFactor I hN Φ : LaurentPolynomial k) =
      LaurentPolynomial.C ((-1 : k) ^ Module.finrank k (monodromyQuotient I ρ N) *
        LinearMap.det (frobeniusMonodromyQuotientEndo I hN Φ)) *
        T (Module.finrank k (monodromyQuotient I ρ N) : ℤ) := by
  simp [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit]

/-- For zero monodromy `N = 0`, `δ_I(ρ, 0, Φ; T) = 1`. -/
theorem monodromyEpsilonFactor_zero (I : Subgroup W) [I.Normal] (χ : W →* kˣ)
    (ρ : Representation k W V) (Φ : W) : monodromyEpsilonFactor I (isMonodromy_zero χ ρ) Φ = 1 := by
  have : Subsingleton (monodromyQuotient I ρ 0) := by
    change Subsingleton (inertiaInvariants I ρ ⧸ monodromyKernelInInertia I ρ 0)
    rw [Submodule.eq_top_iff'.mpr fun _ ↦ mem_monodromyKernelInInertia_iff.mpr rfl]; infer_instance
  exact Units.ext (by simp [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit,
    Module.finrank_zero_of_subsingleton, LinearMap.det_eq_one_of_subsingleton])

/-- Right-multiplying `Φ` by `σ ∈ I` leaves `monodromyEpsilonFactor` unchanged. -/
theorem monodromyEpsilonFactor_mul_mem (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N) (Φ : W)
    {σ : W} (hσ : σ ∈ I) : monodromyEpsilonFactor I hN (Φ * σ) = monodromyEpsilonFactor I hN Φ := by
  have hF : frobeniusMonodromyQuotientEndo I hN (Φ * σ) = frobeniusMonodromyQuotientEndo I hN Φ :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ congrArg Submodule.Quotient.mk <|
      Subtype.ext (by change ρ (Φ * σ) v.1 = ρ Φ v.1; rw [map_mul, Module.End.mul_eq_comp,
        LinearMap.comp_apply, (mem_inertiaInvariants_iff.mp v.2) σ hσ])
  exact Units.ext (by simp [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit, hF])

/-- Equivalence invariance of `monodromyEpsilonFactor` under Weil-Deligne isomorphisms. -/
theorem Equiv.monodromyEpsilonFactor_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂} {N₁ : Module.End k V₁}
    {N₂ : Module.End k V₂} (hN₁ : ρ₁.IsMonodromy χ N₁) (hN₂ : ρ₂.IsMonodromy χ N₂)
    (e : ρ₁.Equiv ρ₂) (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (Φ : W) :
    monodromyEpsilonFactor I hN₁ Φ = monodromyEpsilonFactor I hN₂ Φ := by
  let eI : inertiaInvariants I ρ₁ ≃ₗ[k] inertiaInvariants I ρ₂ :=
    ⟨⟨⟨fun v ↦ ⟨e v.1, mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
        simpa [(mem_inertiaInvariants_iff.mp v.2) σ hσ] using
          (IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap σ v.1).symm⟩,
      fun _ _ ↦ Subtype.ext (map_add e _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul e _ _)⟩,
     fun w ↦ ⟨e.symm w.1, mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
        simpa [(mem_inertiaInvariants_iff.mp w.2) σ hσ] using
          (IntertwiningMap.isIntertwining ρ₂ ρ₁ e.symm.toIntertwiningMap σ w.1).symm⟩,
     fun v ↦ Subtype.ext (e.symm_apply_apply v.1), fun w ↦ Subtype.ext (e.apply_symm_apply w.1)⟩
  have hker : (monodromyKernelInInertia I ρ₁ N₁).map eI.toLinearMap =
      monodromyKernelInInertia I ρ₂ N₂ := by
    ext w; simp only [Submodule.mem_map, mem_monodromyKernelInInertia_iff]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ ?_, fun hw ↦ ⟨eI.symm w, ?_, eI.apply_symm_apply w⟩⟩
    · subst hvw; change N₂ (e.toIntertwiningMap v.1) = 0; rw [← he.apply v.1, hv, map_zero]
    · change N₁ (e.symm.toIntertwiningMap w.1) = 0
      rw [← (e.symm_isWeilDeligneHom he).apply w.1, hw, map_zero]
  let eQ := Submodule.Quotient.equiv _ _ eI hker
  have hconj : frobeniusMonodromyQuotientEndo I hN₂ Φ =
      (eQ : _ →ₗ[k] _) ∘ₗ frobeniusMonodromyQuotientEndo I hN₁ Φ ∘ₗ (eQ.symm : _ →ₗ[k] _) :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦ congrArg Submodule.Quotient.mk <|
      Subtype.ext (by
        have h := IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap Φ (e.symm w.1)
        change e (ρ₁ Φ (e.symm w.1)) = ρ₂ Φ (e (e.symm w.1)) at h
        rw [e.apply_symm_apply] at h; exact h.symm)
  exact Units.ext (by simp only [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit,
    val_laurentUnit, Units.val_mul, Units.val_pow_eq_pow_val, eQ.finrank_eq, hconj,
    LinearMap.det_conj])

/-- Unramified character-twist scaling (Tate 1979): `δ_I(ρ ⊗ ω, N, Φ; T) = δ_I(ρ, N, Φ; ω(Φ) T)`. -/
theorem monodromyEpsilonFactor_charTwist (I : Subgroup W) [I.Normal]
    {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V} (hN : ρ.IsMonodromy χ N)
    (ω : W →* kˣ) (hIω : I ≤ ω.ker) (Φ : W) :
    monodromyEpsilonFactor I ((Representation.isMonodromy_charTwist_iff ω χ ρ N).mpr hN) Φ =
      Units.map (laurentScale (ω Φ)).toMonoidHom (monodromyEpsilonFactor I hN Φ) := by
  have hIeq : inertiaInvariants I (ρ.charTwist ω) = inertiaInvariants I ρ := by
    ext v; simp only [mem_inertiaInvariants_iff, Representation.charTwist_apply_apply]
    exact ⟨fun h σ hσ ↦ by have h1 : ω σ = 1 := hIω hσ; simpa [h1] using h σ hσ,
      fun h σ hσ ↦ by have h1 : ω σ = 1 := hIω hσ; simp [h1, h σ hσ]⟩
  let eI : inertiaInvariants I (ρ.charTwist ω) ≃ₗ[k] inertiaInvariants I ρ :=
    LinearEquiv.ofEq _ _ hIeq
  have hker : (monodromyKernelInInertia I (ρ.charTwist ω) N).map eI.toLinearMap =
      monodromyKernelInInertia I ρ N := by
    ext v; simp only [Submodule.mem_map, mem_monodromyKernelInInertia_iff]
    exact ⟨fun ⟨_, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨eI.symm v, hv, eI.apply_symm_apply v⟩⟩
  let eQ := Submodule.Quotient.equiv _ _ eI hker
  have hconj : frobeniusMonodromyQuotientEndo I ((Representation.isMonodromy_charTwist_iff ω χ ρ
      N).mpr hN) Φ = (eQ.symm : _ →ₗ[k] _) ∘ₗ ((ω Φ : k) • frobeniusMonodromyQuotientEndo I hN Φ)
        ∘ₗ ((eQ.symm).symm : _ →ₗ[k] _) :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ eQ.injective <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_symm, LinearMap.smul_apply]
      change Submodule.Quotient.mk (eI (frobeniusInertiaEndo I (ρ.charTwist ω) Φ v)) =
        (ω Φ : k) • Submodule.Quotient.mk (frobeniusInertiaEndo I ρ Φ (eI v))
      rw [← Submodule.Quotient.mk_smul]; exact congrArg Submodule.Quotient.mk
        (Subtype.ext (Representation.charTwist_apply_apply ω ρ Φ v.1))
  apply Units.ext; simp only [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit,
    laurentSubst_laurentUnit, val_laurentUnit, Units.val_mul, Units.val_pow_eq_pow_val,
    eQ.finrank_eq, hconj, LinearMap.det_conj, LinearMap.det_smul, zpow_natCast, mul_one]
  congr 1; exact congrArg LaurentPolynomial.C (by ring)

/-- **Tate Duality (Tate 1979)**: `δ_I(ρ, N, Φ; T) · δ_I(ρ^∨, N^∨, Φ; χ(Φ) T⁻¹) = 1`. -/
theorem monodromyEpsilonFactor_duality [Module.Finite k V]
    (I : Subgroup W) [I.Normal] {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}
    (hIχ : I ≤ χ.ker) (hN : ρ.IsMonodromy χ N) (Φ : W) (hDualI : Function.Bijective
      (fun φ : inertiaInvariants I ρ.dual ↦ φ.1.comp (inertiaInvariants I ρ).subtype)) :
    monodromyEpsilonFactor I hN Φ *
      Units.map (laurentDualEval (χ Φ)).toMonoidHom (monodromyEpsilonFactor I hN.dual Φ) = 1 := by
  classical
  let N_I : Module.End k (inertiaInvariants I ρ) := N.restrict fun v hv ↦
    mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
      rw [hN.apply, (mem_inertiaInvariants_iff.mp hv) σ hσ]; have h1 : χ σ = 1 := hIχ hσ; simp [h1]
  have hker_N_I : LinearMap.ker N_I = monodromyKernelInInertia I ρ N := by
    ext v; rw [LinearMap.mem_ker, mem_monodromyKernelInInertia_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  let F_I_inv := frobeniusInertiaEndo I ρ Φ⁻¹; let R := LinearMap.range N_I
  let eNR : monodromyQuotient I ρ N ≃ₗ[k] R :=
    (Submodule.quotEquivOfEq _ _ hker_N_I.symm).trans N_I.quotKerEquivRange
  let F_R_inv : Module.End k R := F_I_inv.restrict fun x ⟨v, hv⟩ ↦
    ⟨(((χ Φ)⁻¹ : kˣ) : k) • F_I_inv v, by
      subst hv; rw [map_smul]; apply Subtype.ext
      have h := hN.apply Φ⁻¹ v.1; rw [congrArg Units.val (map_inv χ Φ)] at h; exact h.symm⟩
  let F_Q := frobeniusMonodromyQuotientEndo I hN Φ
  let F_Q_inv := frobeniusMonodromyQuotientEndo I hN Φ⁻¹
  have hFQ_mul : F_Q ∘ₗ F_Q_inv = LinearMap.id := by
    rw [← frobeniusMonodromyQuotientEndo_mul, mul_inv_cancel, frobeniusMonodromyQuotientEndo_one]
  have hconj2 : F_R_inv =
      (eNR : _ →ₗ[k] _) ∘ₗ ((((χ Φ)⁻¹ : kˣ) : k) • F_Q_inv) ∘ₗ (eNR.symm : _ →ₗ[k] _) := by
    have hNR : F_R_inv ∘ₗ eNR.toLinearMap = eNR.toLinearMap ∘ₗ ((((χ Φ)⁻¹ : kˣ) : k) • F_Q_inv) :=
      Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ Subtype.ext <| Subtype.ext <| by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul]
        change ρ Φ⁻¹ (N v.1) = (((χ Φ)⁻¹ : kˣ) : k) • N (ρ Φ⁻¹ v.1)
        have h := hN.apply Φ⁻¹ v.1; rw [congrArg Units.val (map_inv χ Φ)] at h; exact h
    exact LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun hNR (eNR.symm x)
  let eDual : inertiaInvariants I ρ.dual ≃ₗ[k] Module.Dual k (inertiaInvariants I ρ) :=
    LinearEquiv.ofBijective ⟨⟨fun φ ↦ φ.1.comp (inertiaInvariants I ρ).subtype, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ hDualI
  have heDual_ker : (monodromyKernelInInertia I ρ.dual (weilDeligneDualEndo N)).map
      eDual.toLinearMap = R.dualAnnihilator := by
    ext ψ; simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator]
    refine ⟨fun ⟨φ, hφ, hφψ⟩ w ⟨v, hv⟩ ↦ ?_, fun hψ ↦ ⟨eDual.symm ψ, ?_, eDual.apply_symm_apply ψ⟩⟩
    · subst hφψ; subst hv
      have h0 := LinearMap.congr_fun (mem_monodromyKernelInInertia_iff.mp hφ) v.1
      rwa [Representation.weilDeligneDualEndo_apply_apply, LinearMap.zero_apply, neg_eq_zero] at h0
    · rw [mem_monodromyKernelInInertia_iff]
      have hmem : weilDeligneDualEndo N (eDual.symm ψ).1 ∈ inertiaInvariants I ρ.dual :=
        mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
          rw [hN.dual.apply, (mem_inertiaInvariants_iff.mp (eDual.symm ψ).2) σ hσ]
          have h1 : χ σ = 1 := hIχ hσ; simp [h1]
      exact congrArg Subtype.val (eDual.injective <| LinearMap.ext fun v ↦ by
        have hval : (eDual ⟨weilDeligneDualEndo N (eDual.symm ψ).1, hmem⟩) v =
            -(eDual (eDual.symm ψ) (N_I v)) :=
          Representation.weilDeligneDualEndo_apply_apply N (eDual.symm ψ).1 v.1
        rw [hval, eDual.apply_symm_apply, hψ (N_I v) (LinearMap.mem_range_self N_I v), neg_zero,
          map_zero, LinearMap.zero_apply] :
        (⟨weilDeligneDualEndo N (eDual.symm ψ).1, hmem⟩ : inertiaInvariants I ρ.dual) = 0)
  let resR := R.subtype.dualMap; have hresR_ker : LinearMap.ker resR = R.dualAnnihilator := by
    ext ψ; simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
    exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h x hx⟩
  let eQDual : monodromyQuotient I ρ.dual (weilDeligneDualEndo N) ≃ₗ[k] Module.Dual k R :=
    (Submodule.Quotient.equiv _ _ eDual heDual_ker).trans <|
      (Submodule.quotEquivOfEq _ _ hresR_ker.symm).trans <| LinearMap.quotKerEquivOfSurjective resR
        fun θ ↦ let ⟨ψ, hψ⟩ := θ.exists_extend; ⟨ψ, LinearMap.ext fun x ↦ LinearMap.congr_fun hψ x⟩
  let F_Q_dual := frobeniusMonodromyQuotientEndo I hN.dual Φ
  have hconj1 : F_R_inv.dualMap = (eQDual : _ →ₗ[k] _) ∘ₗ F_Q_dual ∘ₗ (eQDual.symm : _ →ₗ[k] _) :=
    LinearMap.ext fun θ ↦ by
      have heF : F_R_inv.dualMap ∘ₗ eQDual.toLinearMap = eQDual.toLinearMap ∘ₗ F_Q_dual :=
        Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
      simpa using LinearMap.congr_fun heF (eQDual.symm θ)
  let r : ℕ := Module.finrank k (monodromyQuotient I ρ N)
  have hr_dual : Module.finrank k (monodromyQuotient I ρ.dual (weilDeligneDualEndo N)) = r := by
    rw [eQDual.finrank_eq, Subspace.dual_finrank_eq, eNR.finrank_eq.symm]
  have hdet_Q_dual : LinearMap.det F_Q_dual = (((χ Φ)⁻¹ : kˣ) : k) ^ r * LinearMap.det F_Q_inv := by
    rw [← LinearMap.det_conj F_Q_dual eQDual, ← hconj1, LinearMap.det_dualMap, hconj2,
      LinearMap.det_conj, LinearMap.det_smul]
  apply Units.ext; simp only [monodromyEpsilonFactor, laurentSubst_laurentUnit, laurentUnit_mul,
    val_laurentUnit, Units.val_one, hr_dual, mul_neg, mul_one]
  rw [show (((-1 : kˣ) ^ r * frobeniusMonodromyQuotientDetUnit I hN Φ *
        ((-1 : kˣ) ^ r * frobeniusMonodromyQuotientDetUnit I hN.dual Φ * (χ Φ) ^ (r : ℤ)) : kˣ) :
        k) = 1 by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, frobeniusMonodromyQuotientDetUnit,
        zpow_natCast, Units.val_neg, Units.val_one]
      change (-1 : k) ^ r * LinearMap.det F_Q *
        ((-1 : k) ^ r * LinearMap.det F_Q_dual * (χ Φ : k) ^ r) = 1; rw [hdet_Q_dual]
      calc _ = ((-1 : k) ^ r * (-1 : k) ^ r) * (LinearMap.det F_Q * LinearMap.det F_Q_inv) *
            ((((χ Φ)⁻¹ : kˣ) : k) ^ r * (χ Φ : k) ^ r) := by ring
        _ = 1 := by rw [← mul_pow, show (-1 : k) * -1 = 1 by norm_num, one_pow,
            ← LinearMap.det_comp, hFQ_mul, LinearMap.det_id, ← mul_pow, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, one_pow]; ring,
    map_one, one_mul, show (r : ℤ) + -(r : ℤ) = 0 from add_neg_cancel _, T_zero]

/-- Characteristic-zero compact-open discharge of dual inertia restriction. -/
theorem bijective_dualInertiaRestriction_of_isCompact [CharZero k] [TopologicalSpace W]
    [IsTopologicalGroup W] [Module.Finite k V] (I : OpenSubgroup W) (hI : IsCompact (I : Set W))
    {ρ : Representation k W V} (hρ : ρ.IsSmooth) : Function.Bijective
      (fun φ : inertiaInvariants I.toSubgroup ρ.dual ↦
        φ.1.comp (inertiaInvariants I.toSubgroup ρ).subtype) := by
  have hsm : ρ.dual.smoothSubmodule = ⊤ := by
    classical
    rw [Submodule.eq_top_iff']; intro φ; let b := Module.Free.chooseBasis k V
    choose U hU using fun i ↦ Representation.isSmooth_iff.mp hρ (b i)
    let U₀ : OpenSubgroup W := Finset.univ.inf U
    refine ⟨U₀, fun g hg ↦ b.ext fun i ↦ ?_⟩; change φ (ρ g⁻¹ (b i)) = φ (b i)
    rw [hU i g⁻¹ ((IsConcreteLE.le_iff.mp (Finset.inf_le (Finset.mem_univ i))) (U₀.inv_mem hg))]
  let eTop : inertiaInvariants I.toSubgroup ρ.dual ≃ₗ[k]
      Representation.invariants (V := ρ.dual.smoothSubmodule)
        (ρ.smoothDual.comp I.toSubgroup.subtype) :=
    ⟨⟨⟨fun φ ↦ ⟨⟨φ.1, hsm ▸ Submodule.mem_top⟩, fun g ↦ Subtype.ext (φ.2 g)⟩, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩, fun ψ ↦ ⟨ψ.1.1, fun g ↦ congrArg Subtype.val (ψ.2 g)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (fun φ : inertiaInvariants I.toSubgroup ρ.dual ↦
        φ.1.comp (inertiaInvariants I.toSubgroup ρ).subtype) =
      (Representation.smoothDualInvariantsEquiv hρ I hI) ∘ eTop from
    funext fun φ ↦ (Representation.smoothDualInvariantsEquiv_def hρ I hI (eTop φ)).symm]
  exact (Representation.smoothDualInvariantsEquiv hρ I hI).bijective.comp eTop.bijective
end MonodromyEpsilon
/-! ### Coinduced Weil-Deligne representations and Mackey induction invariance -/
section CoinducedWeilDeligne
variable {k W U : Type*} [Field k] [Group W] [AddCommGroup U] [Module k U]
/-- Canonical coinduced `χ`-monodromy operator on `Representation.coindV H.subtype τ`. -/
@[expose] def coindMonodromyEndo (χ : W →* kˣ) (H : Subgroup W) {τ : Representation k H U}
    {N_H : Module.End k U} (hN : τ.IsMonodromy (χ.comp H.subtype) N_H) :
    Module.End k (Representation.coindV H.subtype τ) where
  toFun φ := ⟨fun x ↦ (χ x : k) • N_H (φ.1 x), fun h x ↦ by
    change (χ (h.1 * x) : k) • N_H (φ.1 (H.subtype h * x)) = τ h ((χ x : k) • N_H (φ.1 x))
    rw [φ.2 h x, map_mul, Units.val_mul, mul_smul, map_smul, smul_comm (χ h.1 : k) (χ x : k)]
    congr 1; exact (hN.apply h (φ.1 x)).symm⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by dsimp; rw [map_add, smul_add])
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by dsimp; rw [map_smul, smul_comm])

/-- Pointwise formula `(coindMonodromyEndo χ H hN φ) x = χ(x) • N_H (φ x)`. -/
theorem coindMonodromyEndo_apply (χ : W →* kˣ) (H : Subgroup W) {τ : Representation k H U}
    {N_H : Module.End k U} (hN : τ.IsMonodromy (χ.comp H.subtype) N_H)
    (φ : Representation.coindV H.subtype τ) (x : W) :
    (coindMonodromyEndo χ H hN φ).1 x = (χ x : k) • N_H (φ.1 x) := rfl

/-- `coindMonodromyEndo` is a `χ`-monodromy operator for `Representation.coind H.subtype τ`. -/
theorem isMonodromy_coind (χ : W →* kˣ) (H : Subgroup W) {τ : Representation k H U}
    {N_H : Module.End k U} (hN : τ.IsMonodromy (χ.comp H.subtype) N_H) :
    (Representation.coind H.subtype τ).IsMonodromy χ (coindMonodromyEndo χ H hN) := by
  rw [Representation.isMonodromy_iff]; intro w; ext φ x
  change (χ (x * w) : k) • N_H (φ.1 (x * w)) = (χ w : k) • ((χ x : k) • N_H (φ.1 (x * w)))
  rw [map_mul, Units.val_mul, mul_comm (χ x : k), mul_smul]

/-- Nilpotency and monodromy transfer to coinduced Weil-Deligne representations. -/
theorem isWeilDeligne_coind (χ : W →* kˣ) (H : Subgroup W) {τ : Representation k H U}
    {N_H : Module.End k U} (hWD : τ.IsWeilDeligne (χ.comp H.subtype) N_H) :
    (Representation.coind H.subtype τ).IsWeilDeligne χ
      (coindMonodromyEndo χ H hWD.isMonodromy) := by
  refine Representation.isWeilDeligne_iff.mpr ⟨?_, isMonodromy_coind χ H hWD.isMonodromy⟩
  obtain ⟨m, hm⟩ := hWD.isNilpotent; refine ⟨m, ?_⟩
  have hpow : ∀ n (φ : Representation.coindV H.subtype τ) x,
      (((coindMonodromyEndo χ H hWD.isMonodromy) ^ n) φ).1 x = (χ x : k) ^ n • (N_H ^ n) (φ.1 x) :=
    fun n ↦ by induction n with
      | zero => intro _ _; simp
      | succ n ih => intro φ x; rw [pow_succ', mul_apply_eq_comp, pow_succ', pow_succ',
          mul_apply_eq_comp]
                     change (χ x : k) • N_H ((((coindMonodromyEndo χ H hWD.isMonodromy) ^ n) φ).1 x)
                       = _; rw [ih, map_smul, smul_smul]
  ext φ x; rw [hpow m φ x, hm, LinearMap.zero_apply, smul_zero]; rfl

/-- Unramified Frobenius tower predicate for `H ≤ W` of residue degree `f ≥ 1`. -/
@[expose] def IsUnramifiedFrobeniusTower (I H : Subgroup W) (Φ_F : W) (f : ℕ) (Φ_H : H) : Prop :=
  (1 ≤ f) ∧ (∃ σ₀ ∈ I, (Φ_H : W) = Φ_F ^ f * σ₀) ∧
  (∀ w : W, ∃ (h : H) (j : Fin f) (σ : I), w = (h : W) * Φ_F ^ (j : ℕ) * (σ : W)) ∧
  (∀ (j₁ j₂ : Fin f) (h : H) (σ : I),
    (h : W) * Φ_F ^ (j₁ : ℕ) * (σ : W) = Φ_F ^ (j₂ : ℕ) → j₁ = j₂)

private noncomputable def coindInertiaEquiv (I : Subgroup W) [I.Normal] (H : Subgroup W)
    (Φ_F : W) (f : ℕ) (Φ_H : H) (htower : IsUnramifiedFrobeniusTower I H Φ_F f Φ_H)
    (τ : Representation k H U) : inertiaInvariants I (Representation.coind H.subtype τ) ≃ₗ[k]
      (Fin f → inertiaInvariants (I.subgroupOf H) τ) := by
  classical
  have hfix : ∀ (φ : inertiaInvariants I (Representation.coind H.subtype τ)) (x σ : W),
      σ ∈ I → φ.1.1 (x * σ) = φ.1.1 x := fun φ x σ hσ ↦
    congrArg (fun ψ : Representation.coindV H.subtype τ ↦ ψ.1 x)
      ((mem_inertiaInvariants_iff.mp φ.2) σ hσ)
  have hto : ∀ (φ : inertiaInvariants I (Representation.coind H.subtype τ)) (j : Fin f),
      φ.1.1 (Φ_F ^ (j : ℕ)) ∈ inertiaInvariants (I.subgroupOf H) τ := fun φ j ↦
    mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
      have h1 := hfix φ (Φ_F ^ (j : ℕ)) _ (‹I.Normal›.conj_mem' σ.1 hσ (Φ_F ^ (j : ℕ)))
      rw [show Φ_F ^ (j : ℕ) * ((Φ_F ^ (j : ℕ))⁻¹ * (σ : W) * Φ_F ^ (j : ℕ)) =
          H.subtype σ * Φ_F ^ (j : ℕ) by change _ = (σ : W) * _; group, φ.1.2 σ _] at h1; exact h1
  refine LinearEquiv.ofBijective
    ⟨⟨fun φ j ↦ ⟨φ.1.1 (Φ_F ^ (j : ℕ)), hto φ j⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ ⟨?_, ?_⟩
  · intro φ₁ φ₂ heq; apply Subtype.ext; apply Subtype.ext; ext w
    obtain ⟨h, j, σ, rfl⟩ := htower.2.2.1 w
    have h1 : φ₁.1.1 (Φ_F ^ (j : ℕ)) = φ₂.1.1 (Φ_F ^ (j : ℕ)) := congrArg (fun g ↦ (g j).1) heq
    rw [hfix φ₁ _ _ σ.2, hfix φ₂ _ _ σ.2]
    change φ₁.1.1 (H.subtype h * Φ_F ^ (j : ℕ)) = φ₂.1.1 (H.subtype h * Φ_F ^ (j : ℕ))
    rw [φ₁.1.2 h _, φ₂.1.2 h _, h1]
  · intro u
    have hwelldef : ∀ (h₁ h₂ : H) (j₁ j₂ : Fin f) (σ₁ σ₂ : I),
        (h₁ : W) * Φ_F ^ (j₁ : ℕ) * (σ₁ : W) = (h₂ : W) * Φ_F ^ (j₂ : ℕ) * (σ₂ : W) →
        τ h₁ (u j₁).1 = τ h₂ (u j₂).1 := fun h₁ h₂ j₁ j₂ σ₁ σ₂ heq ↦ by
      have hrel : ((h₂⁻¹ * h₁ : H) : W) * Φ_F ^ (j₁ : ℕ) * ((σ₁ * σ₂⁻¹ : I) : W) =
          Φ_F ^ (j₂ : ℕ) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        simpa [mul_assoc] using congrArg (fun x ↦ (h₂ : W)⁻¹ * x * (σ₂ : W)⁻¹) heq
      have hj : j₁ = j₂ := htower.2.2.2 j₁ j₂ (h₂⁻¹ * h₁) (σ₁ * σ₂⁻¹) hrel; subst hj
      have hconj_I : ((h₂⁻¹ * h₁ : H) : W) ∈ I := by
        rw [show ((h₂⁻¹ * h₁ : H) : W) =
              Φ_F ^ (j₁ : ℕ) * ((σ₁ * σ₂⁻¹ : I) : W)⁻¹ * (Φ_F ^ (j₁ : ℕ))⁻¹ by
            simpa [mul_assoc] using
              congrArg (fun x ↦ x * ((σ₁ * σ₂⁻¹ : I) : W)⁻¹ * (Φ_F ^ (j₁ : ℕ))⁻¹) hrel]
        exact ‹I.Normal›.conj_mem _ (I.inv_mem (σ₁ * σ₂⁻¹).2) (Φ_F ^ (j₁ : ℕ))
      calc τ h₁ (u j₁).1 = τ (h₂ * (h₂⁻¹ * h₁)) (u j₁).1 := by simp
        _ = τ h₂ (τ (h₂⁻¹ * h₁) (u j₁).1) := by simp [Module.End.mul_eq_comp]
        _ = τ h₂ (u j₁).1 := by rw [(mem_inertiaInvariants_iff.mp (u j₁).2) (h₂⁻¹ * h₁) hconj_I]
    choose hOf jOf σOf hdecomp using htower.2.2.1; let fn : W → U := fun w ↦ τ (hOf w) (u (jOf w)).1
    have hfn_eq : ∀ (h : H) (j : Fin f) (σ : I), fn ((h : W) * Φ_F ^ (j : ℕ) * (σ : W)) =
        τ h (u j).1 := fun h j σ ↦ hwelldef _ h _ j _ σ (hdecomp _).symm
    refine ⟨⟨⟨fn, fun h w ↦ ?_⟩, mem_inertiaInvariants_iff.mpr fun σ hσ ↦ ?_⟩, ?_⟩
    · obtain ⟨h', j', σ', rfl⟩ := htower.2.2.1 w
      rw [show H.subtype h * ((h' : W) * Φ_F ^ (j' : ℕ) * (σ' : W)) =
          ((h * h' : H) : W) * Φ_F ^ (j' : ℕ) * (σ' : W) by simp [mul_assoc], hfn_eq, hfn_eq]
      simp [Module.End.mul_eq_comp]
    · apply Subtype.ext; ext w; obtain ⟨h', j', σ', rfl⟩ := htower.2.2.1 w
      change fn ((h' : W) * Φ_F ^ (j' : ℕ) * (σ' : W) * σ) = fn _
      rw [show (h' : W) * Φ_F ^ (j' : ℕ) * (σ' : W) * σ =
          (h' : W) * Φ_F ^ (j' : ℕ) * ((σ' * ⟨σ, hσ⟩ : I) : W) by simp [mul_assoc], hfn_eq, hfn_eq]
    · ext j; change fn (Φ_F ^ (j : ℕ)) = (u j).1
      rw [show Φ_F ^ (j : ℕ) = ((1 : H) : W) * Φ_F ^ (j : ℕ) * ((1 : I) : W) by simp, hfn_eq,
        map_one]; rfl

/-- Finite-dimensionality of `V^I_{N=0}` for a coinduced representation along a tower. -/
theorem moduleFinite_coindUnramified [Module.Finite k U] (I : Subgroup W) [I.Normal]
    (H : Subgroup W) (χ : W →* kˣ) (Φ_F : W) (f : ℕ) (Φ_H : H)
    (htower : IsUnramifiedFrobeniusTower I H Φ_F f Φ_H) {τ : Representation k H U}
    {N_H : Module.End k U} (hN : τ.IsMonodromy (χ.comp H.subtype) N_H) :
    Module.Finite k (unramifiedMonodromySubmodule I (Representation.coind H.subtype τ)
      (coindMonodromyEndo χ H hN)) := by
  let I_F := inertiaInvariants I (Representation.coind H.subtype τ)
  have : Module.Finite k I_F := Module.Finite.equiv (coindInertiaEquiv I H Φ_F f Φ_H htower τ).symm
  have : IsNoetherian k I_F := isNoetherian_of_isNoetherianRing_of_finite k I_F
  have : Module.Finite k (monodromyKernelInInertia I (Representation.coind H.subtype τ)
      (coindMonodromyEndo χ H hN)) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.equiv (monodromyKernelInInertiaEquiv I _ _)

/-- Induction invariance of `weilDeligneInvLFactor` and `monodromyEpsilonFactor` along a tower. -/
theorem coind_lFactor_and_monodromyEpsilon [Module.Finite k U]
    (I : Subgroup W) [I.Normal] (H : Subgroup W) (χ : W →* kˣ) (Φ_F : W) (f : ℕ) (Φ_H : H)
    (htower : IsUnramifiedFrobeniusTower I H Φ_F f Φ_H)
    {τ : Representation k H U} {N_H : Module.End k U} (hN : τ.IsMonodromy (χ.comp H.subtype) N_H) :
    have : (I.subgroupOf H).Normal := Subgroup.normal_subgroupOf
    have : Module.Finite k (unramifiedMonodromySubmodule I (Representation.coind H.subtype τ)
        (coindMonodromyEndo χ H hN)) := moduleFinite_coindUnramified I H χ Φ_F f Φ_H htower hN
    have : Module.Projective k (unramifiedMonodromySubmodule I (Representation.coind H.subtype τ)
        (coindMonodromyEndo χ H hN)) :=
      have := Module.Free.of_divisionRing k (unramifiedMonodromySubmodule I
        (Representation.coind H.subtype τ) (coindMonodromyEndo χ H hN)); .of_free
    weilDeligneInvLFactor I (isMonodromy_coind χ H hN) Φ_F =
      (weilDeligneInvLFactor (I.subgroupOf H) hN Φ_H).comp (X ^ f) ∧
    monodromyEpsilonFactor I (isMonodromy_coind χ H hN) Φ_F =
      Units.map (laurentPower f).toMonoidHom (monodromyEpsilonFactor (I.subgroupOf H) hN Φ_H) := by
  have : (I.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  have : NeZero f := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one htower.1)⟩
  let ρ_F := Representation.coind H.subtype τ; let N_F := coindMonodromyEndo χ H hN
  let eI := coindInertiaEquiv I H Φ_F f Φ_H htower τ; let I_F := inertiaInvariants I ρ_F
  let K_F := monodromyKernelInInertia I ρ_F N_F; let M_F := unramifiedMonodromySubmodule I ρ_F N_F
  have : Module.Finite k I_F := Module.Finite.equiv eI.symm
  have : Module.Finite k M_F := moduleFinite_coindUnramified I H χ Φ_F f Φ_H htower hN
  have : Module.Projective k M_F := have := Module.Free.of_divisionRing k M_F; .of_free
  have heI_F : eI.toLinearMap ∘ₗ frobeniusInertiaEndo I ρ_F Φ_F =
      cyclicShiftEndo f (frobeniusInertiaEndo (I.subgroupOf H) τ Φ_H) ∘ₗ eI.toLinearMap := by
    ext φ j; by_cases hj : j.1 + 1 < f
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, cyclicShiftEndo_apply_lt _ _ _ hj]
      change φ.1.1 (Φ_F ^ (j : ℕ) * Φ_F) = φ.1.1 (Φ_F ^ (j.1 + 1)); rw [pow_succ]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, cyclicShiftEndo_apply_last _ _ _ hj]
      obtain ⟨σ₀, hσ₀, hΦH⟩ := htower.2.1
      have hfix : φ.1.1 (Φ_F ^ f * σ₀) = φ.1.1 (Φ_F ^ f) := congrArg
        (fun ψ : Representation.coindV H.subtype τ ↦ ψ.1 (Φ_F ^ f))
        ((mem_inertiaInvariants_iff.mp φ.2) σ₀ hσ₀)
      change φ.1.1 (Φ_F ^ (j : ℕ) * Φ_F) = τ Φ_H (φ.1.1 (Φ_F ^ 0))
      rw [← pow_succ, show j.1 + 1 = f by omega, ← hfix, ← hΦH, pow_zero]; simpa using φ.1.2 Φ_H 1
  let K_H := monodromyKernelInInertia (I.subgroupOf H) τ N_H
  have hker_map : K_F.map eI.toLinearMap = Submodule.pi Set.univ (fun _ : Fin f ↦ K_H) := by
    ext u; simp only [K_F, K_H, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      mem_monodromyKernelInInertia_iff]
    refine ⟨fun ⟨φ, hφ, hu⟩ j ↦ ?_, fun hu ↦ ⟨eI.symm u, ?_, eI.apply_symm_apply u⟩⟩
    · subst hu; exact (smul_eq_zero.mp (congrArg (fun ψ : Representation.coindV H.subtype τ ↦
        ψ.1 (Φ_F ^ (j : ℕ))) hφ)).resolve_left (Units.ne_zero (χ (Φ_F ^ (j : ℕ))))
    · apply Subtype.ext; ext w; obtain ⟨h, j, σ, rfl⟩ := htower.2.2.1 w
      have hfix : (eI.symm u).1.1 ((h : W) * Φ_F ^ (j : ℕ) * (σ : W)) =
          (eI.symm u).1.1 (H.subtype h * Φ_F ^ (j : ℕ)) := congrArg
        (fun ψ : Representation.coindV H.subtype τ ↦ ψ.1 ((h : W) * Φ_F ^ (j : ℕ)))
        ((mem_inertiaInvariants_iff.mp (eI.symm u).2) σ.1 σ.2)
      have hu_eq : (eI.symm u).1.1 (Φ_F ^ (j : ℕ)) = (u j).1 :=
        congrArg (fun g ↦ (g j).1) (eI.apply_symm_apply u)
      change (χ _ : k) • N_H ((eI.symm u).1.1 _) = 0
      rw [hfix, (eI.symm u).1.2 h _, hu_eq, hN.apply_rho_apply, hu j, map_zero, smul_zero,
        smul_zero]
  let eU : M_F ≃ₗ[k] (Fin f → unramifiedMonodromySubmodule (I.subgroupOf H) τ N_H) :=
    (monodromyKernelInInertiaEquiv I _ _).symm.trans <| (eI.submoduleMap K_F).trans <|
    (LinearEquiv.ofEq _ _ hker_map).trans <|
    ⟨⟨⟨fun x j ↦ monodromyKernelInInertiaEquiv (I.subgroupOf H) τ N_H ⟨x.1 j, x.2 j trivial⟩,
       fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
     fun y ↦ ⟨fun j ↦ ((monodromyKernelInInertiaEquiv (I.subgroupOf H) τ N_H).symm (y j)).1,
       fun j _ ↦ ((monodromyKernelInInertiaEquiv (I.subgroupOf H) τ N_H).symm (y j)).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let piF : I_F →ₗ[k] (Fin f → monodromyQuotient (I.subgroupOf H) τ N_H) :=
    (LinearMap.pi fun j ↦ K_H.mkQ.comp (LinearMap.proj j)).comp eI.toLinearMap
  have hpiF_ker : LinearMap.ker piF = K_F := by
    ext φ; have hmem : eI φ ∈ K_F.map eI.toLinearMap ↔ φ ∈ K_F :=
      ⟨fun ⟨ψ, hψ, h⟩ ↦ eI.injective h ▸ hψ, fun h ↦ ⟨φ, h, rfl⟩⟩
    rw [← hmem, hker_map]; simp [piF, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero]
  let eQ : monodromyQuotient I ρ_F N_F ≃ₗ[k] (Fin f → monodromyQuotient (I.subgroupOf H) τ N_H) :=
    (Submodule.quotEquivOfEq _ _ hpiF_ker.symm).trans <| LinearMap.quotKerEquivOfSurjective piF
      fun y ↦ by choose v hv using fun j ↦ Submodule.Quotient.mk_surjective _ (y j)
                 exact ⟨eI.symm v, by simp [piF, funext_iff, hv]⟩
  refine ⟨?_, ?_⟩
  · rw [Representation.weilDeligneInvLFactor_def, Representation.weilDeligneInvLFactor_def,
      ← projectiveCharpolyRev_cyclicShiftEndo f (frobeniusUnramifiedEndo (I.subgroupOf H) hN Φ_H)]
    refine projectiveCharpolyRev_of_equiv eU (LinearMap.ext fun v ↦ funext fun j ↦ Subtype.ext ?_)
    let vI := ((monodromyKernelInInertiaEquiv I _ _).symm v).1
    have hstep := congrArg (fun g ↦ (g j).1) (LinearMap.congr_fun heI_F vI)
    have hlhs : (eU (frobeniusUnramifiedEndo I (isMonodromy_coind χ H hN) Φ_F v) j).1 =
        (eI (frobeniusInertiaEndo I ρ_F Φ_F vI) j).1 := by
      change (eI ((monodromyKernelInInertiaEquiv I _ _).symm _).1 j).1 = _
      rw [show ((monodromyKernelInInertiaEquiv I _ _).symm
            (frobeniusUnramifiedEndo I (isMonodromy_coind χ H hN) Φ_F v)).1 =
          frobeniusInertiaEndo I ρ_F Φ_F vI from
        Subtype.ext (Representation.coe_frobeniusUnramifiedEndo_apply _ _ _ _)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hlhs]
    by_cases hj : j.1 + 1 < f
    · rw [cyclicShiftEndo_apply_lt _ _ _ hj]
      change (eI (frobeniusInertiaEndo I ρ_F Φ_F vI) j).1 = (eI vI ⟨j.1 + 1, hj⟩).1
      simpa [hj] using hstep
    · rw [cyclicShiftEndo_apply_last _ _ _ hj, Representation.coe_frobeniusUnramifiedEndo_apply]
      change (eI (frobeniusInertiaEndo I ρ_F Φ_F vI) j).1 = τ Φ_H (eI vI ⟨0, _⟩).1
      simpa [hj, frobeniusInertiaEndo] using hstep
  · have hQ_conj : frobeniusMonodromyQuotientEndo I (isMonodromy_coind χ H hN) Φ_F =
        (eQ.symm : _ →ₗ[k] _) ∘ₗ cyclicShiftEndo f
          (frobeniusMonodromyQuotientEndo (I.subgroupOf H) hN Φ_H) ∘ₗ
          ((eQ.symm).symm : _ →ₗ[k] _) :=
      Submodule.linearMap_qext _ <| LinearMap.ext fun φ ↦ eQ.injective <| by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          LinearEquiv.symm_symm]; funext j
        have hstep := congrArg (fun g ↦ g j) (LinearMap.congr_fun heI_F φ)
        change Submodule.Quotient.mk (eI (frobeniusInertiaEndo I _ Φ_F φ) j) =
          cyclicShiftEndo f (frobeniusMonodromyQuotientEndo (I.subgroupOf H) hN Φ_H)
            (fun l ↦ Submodule.Quotient.mk (eI φ l)) j
        by_cases hj : j.1 + 1 < f
        · rw [cyclicShiftEndo_apply_lt _ _ _ hj]
          exact congrArg Submodule.Quotient.mk (by simpa [hj] using hstep)
        · rw [cyclicShiftEndo_apply_last _ _ _ hj]
          exact congrArg Submodule.Quotient.mk (by simpa [hj] using hstep)
    have hrank : Module.finrank k (monodromyQuotient I (Representation.coind H.subtype τ)
        (coindMonodromyEndo χ H hN)) = f * Module.finrank k (monodromyQuotient (I.subgroupOf H)
        τ N_H) := by rw [eQ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    apply Units.ext; simp only [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit,
      laurentSubst_laurentUnit, val_laurentUnit, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, one_zpow, mul_one, hrank, hQ_conj, LinearMap.det_conj,
      Nat.cast_mul, mul_comm (f : ℤ)]
    congr 1; exact congrArg LaurentPolynomial.C
      (signed_det_cyclicShiftEndo f (frobeniusMonodromyQuotientEndo (I.subgroupOf H) hN Φ_H))
end CoinducedWeilDeligne
/-! ### Weil-Deligne Local Factor Package and Headline Theorems -/
section WeilDeligneLocalFactorTheory
/-- Pure-data package attaching to `(ρ, N)` over `(W, I, χ, Φ)` its Weil local constant `ε₀`. -/
structure WeilDeligneLocalFactor (k W V : Type*) [Field k] [Group W] [AddCommGroup V]
    [Module k V] (I : Subgroup W) (χ : W →* kˣ) (Φ : W) where
  /-- Underlying representation `ρ : W → Aut_k(V)`. -/
  rep : Representation k W V
  /-- Monodromy endomorphism `N ∈ End_k(V)`. -/
  monodromy : Module.End k V
  /-- Underlying Weil-representation local constant `ε₀(ρ; T) ∈ k[T, T⁻¹]ˣ`. -/
  weilEpsilon : (LaurentPolynomial k)ˣ

/-- Canonical alias for `WeilDeligneLocalFactor`. -/
abbrev WeilDeligneLocalFactorDatum := WeilDeligneLocalFactor
namespace WeilDeligneLocalFactor
variable {k W V : Type*} [Field k] [Group W] [AddCommGroup V] [Module k V]
  {I : Subgroup W} {χ : W →* kˣ} {Φ : W} (D : WeilDeligneLocalFactor k W V I χ Φ)
/-- The Weil-Deligne inverse local `L`-polynomial `P_I(ρ, N, Φ; X) ∈ k[X]`. -/
@[expose] noncomputable def invLFactor [I.Normal] [Module.Finite k V]
    (hN : D.rep.IsMonodromy χ D.monodromy) : k[X] := weilDeligneInvLFactor I hN Φ

theorem invLFactor_eq [I.Normal] [Module.Finite k V] (hN : D.rep.IsMonodromy χ D.monodromy) :
    D.invLFactor hN = weilDeligneInvLFactor I hN Φ := rfl

/-- The full Weil-Deligne local `ε`-factor `ε(ρ, N; T) = ε₀(ρ; T) · δ_I(ρ, N, Φ; T)`. -/
@[expose] noncomputable def epsilonFactor [I.Normal] (hN : D.rep.IsMonodromy χ D.monodromy) :
    (LaurentPolynomial k)ˣ := D.weilEpsilon * monodromyEpsilonFactor I hN Φ

theorem epsilonFactor_eq [I.Normal] (hN : D.rep.IsMonodromy χ D.monodromy) :
    D.epsilonFactor hN = D.weilEpsilon * monodromyEpsilonFactor I hN Φ := rfl

/-- The monodromy contribution `dim_k(V^I / V^I_{N=0})` to the Artin conductor. -/
@[expose] noncomputable def artinConductorJump : ℕ :=
  Module.finrank k (monodromyQuotient I D.rep D.monodromy)

/-- Explicit formula for `artinConductorJump`. -/
theorem artinConductorJump_eq :
    D.artinConductorJump = Module.finrank k (monodromyQuotient I D.rep D.monodromy) := rfl

/-- The contragredient datum `(ρ^∨, N^∨)` with dual Weil constant `ε₀Dual`. -/
@[expose] def dual (ε₀Dual : (LaurentPolynomial k)ˣ) :
    WeilDeligneLocalFactor k W (Module.Dual k V) I χ Φ :=
  ⟨D.rep.dual, weilDeligneDualEndo D.monodromy, ε₀Dual⟩

/-- Coinduced Weil-Deligne local factor datum along `H ≤ W`. -/
@[expose] def coind {H : Subgroup W} {Φ_H : H}
    (D_H : WeilDeligneLocalFactor k H V (I.subgroupOf H) (χ.comp H.subtype) Φ_H)
    (hN : D_H.rep.IsMonodromy (χ.comp H.subtype) D_H.monodromy) (ε₀Ind : (LaurentPolynomial k)ˣ) :
    WeilDeligneLocalFactor k W (Representation.coindV H.subtype D_H.rep) I χ Φ :=
  ⟨Representation.coind H.subtype D_H.rep, coindMonodromyEndo χ H hN, ε₀Ind⟩
end WeilDeligneLocalFactor
section MainTheorems
variable {k W V V₁ V₂ V₃ : Type*} [Field k] [Group W] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
private theorem exact_restrict_range_eq_ker {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃}
    (hfg : LinearMap.range f = LinearMap.ker g) {S₁ : Submodule k V₁} {S₂ : Submodule k V₂}
    {S₃ : Submodule k V₃} (hfS : ∀ v ∈ S₁, f v ∈ S₂) (hgS : ∀ v ∈ S₂, g v ∈ S₃)
    (hback : ∀ v₁, f v₁ ∈ S₂ → v₁ ∈ S₁) :
    LinearMap.range (f.restrict hfS) = LinearMap.ker (g.restrict hgS) := by
  have hfg_mem : ∀ v₂ : V₂, (∃ v₁ : V₁, f v₁ = v₂) ↔ g v₂ = 0 := fun v₂ ↦ by
    simpa [LinearMap.mem_range, LinearMap.mem_ker] using SetLike.ext_iff.mp hfg v₂
  ext ⟨v₂, hv₂⟩; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨⟨v₁, _⟩, hv⟩ ↦ Subtype.ext ((hfg_mem v₂).mp ⟨v₁, congrArg Subtype.val hv⟩),
    fun hgv ↦ let ⟨v₁, hv₁⟩ := (hfg_mem v₂).mpr (congrArg Subtype.val hgv)
      ⟨⟨v₁, hback v₁ (hv₁.symm ▸ hv₂)⟩, Subtype.ext hv₁⟩⟩

private theorem intertwining_mem_inertia (I : Subgroup W) {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} (f : IntertwiningMap ρ₁ ρ₂) {v : V₁}
    (hv : v ∈ inertiaInvariants I ρ₁) : f v ∈ inertiaInvariants I ρ₂ :=
  mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
    rw [← IntertwiningMap.isIntertwining ρ₁ ρ₂ f σ v, (mem_inertiaInvariants_iff.mp hv) σ hσ]

private theorem intertwining_mem_unramified (I : Subgroup W) {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (f : IntertwiningMap ρ₁ ρ₂) (hfN : f.IsWeilDeligneHom N₁ N₂) {v : V₁}
    (hv : v ∈ unramifiedMonodromySubmodule I ρ₁ N₁) :
    f v ∈ unramifiedMonodromySubmodule I ρ₂ N₂ :=
  Representation.mem_unramifiedMonodromySubmodule_iff.mpr
    ⟨mem_inertiaInvariants_iff.mp (intertwining_mem_inertia I f (mem_inertiaInvariants_iff.mpr
      (Representation.mem_unramifiedMonodromySubmodule_iff.mp hv).1)),
     by rw [← hfN.apply v, (Representation.mem_unramifiedMonodromySubmodule_iff.mp hv).2, map_zero]⟩

/-- **Exact-Sequence Multiplicativity of Weil-Deligne Local `L`- and `ε`-Factors** (Tate 1979). -/
theorem weilDeligne_epsilon_exactSequence_mult [Module.Finite k V₁] [Module.Finite k V₂]
    [Module.Finite k V₃] {I : Subgroup W} [I.Normal] {χ : W →* kˣ} {Φ : W}
    (D₁ : WeilDeligneLocalFactorDatum k W V₁ I χ Φ) (D₂ : WeilDeligneLocalFactorDatum k W V₂ I χ Φ)
    (D₃ : WeilDeligneLocalFactorDatum k W V₃ I χ Φ)
    (hN₁ : D₁.rep.IsMonodromy χ D₁.monodromy) (hN₂ : D₂.rep.IsMonodromy χ D₂.monodromy)
    (hN₃ : D₃.rep.IsMonodromy χ D₃.monodromy) (f : IntertwiningMap D₁.rep D₂.rep)
    (g : IntertwiningMap D₂.rep D₃.rep) (hf : Function.Injective f)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (hfN : f.IsWeilDeligneHom D₁.monodromy D₂.monodromy)
    (hgN : g.IsWeilDeligneHom D₂.monodromy D₃.monodromy)
    (hgI : ∀ v₃ ∈ inertiaInvariants I D₃.rep, ∃ v₂ ∈ inertiaInvariants I D₂.rep, g v₂ = v₃)
    (hgK : ∀ v₃ ∈ unramifiedMonodromySubmodule I D₃.rep D₃.monodromy,
      ∃ v₂ ∈ unramifiedMonodromySubmodule I D₂.rep D₂.monodromy, g v₂ = v₃)
    (hε₀ : D₂.weilEpsilon = D₁.weilEpsilon * D₃.weilEpsilon) :
    D₂.invLFactor hN₂ = D₁.invLFactor hN₁ * D₃.invLFactor hN₃ ∧
      D₂.epsilonFactor hN₂ = D₁.epsilonFactor hN₁ * D₃.epsilonFactor hN₃ := by
  let I₁ := inertiaInvariants I D₁.rep; let I₂ := inertiaInvariants I D₂.rep
  let I₃ := inertiaInvariants I D₃.rep
  let U₁ := unramifiedMonodromySubmodule I D₁.rep D₁.monodromy
  let U₂ := unramifiedMonodromySubmodule I D₂.rep D₂.monodromy
  let U₃ := unramifiedMonodromySubmodule I D₃.rep D₃.monodromy
  let fI := f.toLinearMap.restrict (p := I₁) (q := I₂) fun _ ↦ intertwining_mem_inertia I f
  let gI := g.toLinearMap.restrict (p := I₂) (q := I₃) fun _ ↦ intertwining_mem_inertia I g
  have hfgI : LinearMap.range fI = LinearMap.ker gI := exact_restrict_range_eq_ker hfg _ _
    fun v₁ hv₁ ↦ mem_inertiaInvariants_iff.mpr fun σ hσ ↦ hf <| by
      rw [IntertwiningMap.isIntertwining D₁.rep D₂.rep f σ v₁]
      exact (mem_inertiaInvariants_iff.mp hv₁) σ hσ
  let fU := f.toLinearMap.restrict (p := U₁) (q := U₂) fun _ ↦ intertwining_mem_unramified I f hfN
  let gU := g.toLinearMap.restrict (p := U₂) (q := U₃) fun _ ↦ intertwining_mem_unramified I g hgN
  have hfgU : LinearMap.range fU = LinearMap.ker gU := exact_restrict_range_eq_ker hfg _ _
    fun v₁ hv₁ ↦ Representation.mem_unramifiedMonodromySubmodule_iff.mpr
      ⟨fun σ hσ ↦ hf (by rw [IntertwiningMap.isIntertwining D₁.rep D₂.rep f σ v₁]
                         exact (Representation.mem_unramifiedMonodromySubmodule_iff.mp hv₁).1 σ hσ),
       hf (by rw [hfN.apply v₁, map_zero]
              exact (Representation.mem_unramifiedMonodromySubmodule_iff.mp hv₁).2)⟩
  let fQ := Submodule.mapQ (monodromyKernelInInertia I D₁.rep D₁.monodromy)
    (monodromyKernelInInertia I D₂.rep D₂.monodromy) fI fun v hv ↦ by
      rw [Submodule.mem_comap, mem_monodromyKernelInInertia_iff]; change D₂.monodromy (f v.1) = 0
      rw [← hfN.apply v.1, mem_monodromyKernelInInertia_iff.mp hv, map_zero]
  let gQ := Submodule.mapQ (monodromyKernelInInertia I D₂.rep D₂.monodromy)
    (monodromyKernelInInertia I D₃.rep D₃.monodromy) gI fun v hv ↦ by
      rw [Submodule.mem_comap, mem_monodromyKernelInInertia_iff]; change D₃.monodromy (g v.1) = 0
      rw [← hgN.apply v.1, mem_monodromyKernelInInertia_iff.mp hv, map_zero]
  have hfQ_inj : Function.Injective fQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr <| mem_monodromyKernelInInertia_iff.mpr <| hf <| by
      rw [hfN.apply v₁.1, map_zero]
      exact mem_monodromyKernelInInertia_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
  have hgQ_surj : Function.Surjective gQ := fun q₃ ↦ by
    obtain ⟨v₃, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
    obtain ⟨v₂, hv₂, hgv⟩ := hgI v₃.1 v₃.2
    exact ⟨Submodule.Quotient.mk ⟨v₂, hv₂⟩, congrArg Submodule.Quotient.mk (Subtype.ext hgv)⟩
  have hfgQ : LinearMap.range fQ = LinearMap.ker gQ := by
    ext q₂; obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    simp only [LinearMap.mem_range, LinearMap.mem_ker]; refine ⟨?_, fun hgv ↦ ?_⟩
    · rintro ⟨q₁, hq₁⟩; obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      rw [← hq₁]; change Submodule.Quotient.mk (gI (fI v₁)) = 0
      rw [LinearMap.mem_ker.mp (hfgI ▸ LinearMap.mem_range_self fI v₁)]; rfl
    · obtain ⟨w₂, hw₂U, hgw₂⟩ := hgK (gI v₂).1 <|
        Representation.mem_unramifiedMonodromySubmodule_iff.mpr
          ⟨mem_inertiaInvariants_iff.mp (gI v₂).2,
           mem_monodromyKernelInInertia_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp hgv)⟩
      let w₂I : I₂ := ⟨w₂, mem_inertiaInvariants_iff.mpr
        (Representation.mem_unramifiedMonodromySubmodule_iff.mp hw₂U).1⟩
      obtain ⟨v₁, hv₁⟩ := hfgI.symm ▸ (LinearMap.mem_ker.mpr (by
        rw [map_sub, sub_eq_zero]; exact Subtype.ext hgw₂.symm) : v₂ - w₂I ∈ LinearMap.ker gI)
      refine ⟨Submodule.Quotient.mk v₁, ?_⟩
      change Submodule.Quotient.mk (fI v₁) = Submodule.Quotient.mk v₂
      rw [hv₁, Submodule.Quotient.eq]
      simpa using Submodule.neg_mem (monodromyKernelInInertia I D₂.rep D₂.monodromy)
        (mem_monodromyKernelInInertia_iff.mpr
          (Representation.mem_unramifiedMonodromySubmodule_iff.mp hw₂U).2)
  have hU_res := exactSequence_det_and_charpolyRev
    (T₁ := frobeniusUnramifiedEndo I hN₁ Φ) (T₂ := frobeniusUnramifiedEndo I hN₂ Φ)
    (T₃ := frobeniusUnramifiedEndo I hN₃ Φ) (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
    (fun ⟨v₃, hv₃⟩ ↦ let ⟨v₂, hv₂, hgv⟩ := hgK v₃ hv₃; ⟨⟨v₂, hv₂⟩, Subtype.ext hgv⟩) hfgU
    (LinearMap.ext fun v ↦ Subtype.ext (by
      change f (frobeniusUnramifiedEndo I hN₁ Φ v).1 = (frobeniusUnramifiedEndo I hN₂ Φ (fU v)).1
      simp only [Representation.coe_frobeniusUnramifiedEndo_apply]
      exact IntertwiningMap.isIntertwining D₁.rep D₂.rep f Φ v.1))
    (LinearMap.ext fun v ↦ Subtype.ext (by
      change g (frobeniusUnramifiedEndo I hN₂ Φ v).1 = (frobeniusUnramifiedEndo I hN₃ Φ (gU v)).1
      simp only [Representation.coe_frobeniusUnramifiedEndo_apply]
      exact IntertwiningMap.isIntertwining D₂.rep D₃.rep g Φ v.1))
  have hQ_res := exactSequence_det_and_charpolyRev
    (T₁ := frobeniusMonodromyQuotientEndo I hN₁ Φ) (T₂ := frobeniusMonodromyQuotientEndo I hN₂ Φ)
    (T₃ := frobeniusMonodromyQuotientEndo I hN₃ Φ) hfQ_inj hgQ_surj hfgQ
    (Submodule.linearMap_qext _ (LinearMap.ext fun v₁ ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (IntertwiningMap.isIntertwining D₁.rep D₂.rep f Φ v₁.1))))
    (Submodule.linearMap_qext _ (LinearMap.ext fun v₂ ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (IntertwiningMap.isIntertwining D₂.rep D₃.rep g Φ v₂.1))))
  have hδ : monodromyEpsilonFactor I hN₂ Φ =
      monodromyEpsilonFactor I hN₁ Φ * monodromyEpsilonFactor I hN₃ Φ := by
    simp only [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit, laurentUnit_mul]
    exact congrArg₂ laurentUnit (Units.ext (by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, hQ_res.1, hQ_res.2.1, pow_add]; ring))
      (by rw [hQ_res.1, Nat.cast_add])
  exact ⟨by simpa only [WeilDeligneLocalFactor.invLFactor,
      Representation.weilDeligneInvLFactor_def] using hU_res.2.2,
    by simp only [WeilDeligneLocalFactor.epsilonFactor, hε₀, hδ]; rw [mul_mul_mul_comm]⟩

/-- Compact-open characteristic-zero specialization of `weilDeligne_epsilon_exactSequence_mult`. -/
theorem weilDeligne_epsilon_exactSequence_mult_of_isCompact [CharZero k] [TopologicalSpace W]
    [IsTopologicalGroup W] [Module.Finite k V₁] [Module.Finite k V₂] [Module.Finite k V₃]
    (I : OpenSubgroup W) [I.toSubgroup.Normal] (hIcomp : IsCompact (I : Set W)) {χ : W →* kˣ}
    {Φ : W} (D₁ : WeilDeligneLocalFactorDatum k W V₁ I.toSubgroup χ Φ)
    (D₂ : WeilDeligneLocalFactorDatum k W V₂ I.toSubgroup χ Φ)
    (D₃ : WeilDeligneLocalFactorDatum k W V₃ I.toSubgroup χ Φ) (hsm₂ : D₂.rep.IsSmooth)
    (hN₁ : D₁.rep.IsMonodromy χ D₁.monodromy) (hN₂ : D₂.rep.IsMonodromy χ D₂.monodromy)
    (hN₃ : D₃.rep.IsMonodromy χ D₃.monodromy) (f : IntertwiningMap D₁.rep D₂.rep)
    (g : IntertwiningMap D₂.rep D₃.rep) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (hfN : f.IsWeilDeligneHom D₁.monodromy D₂.monodromy)
    (hgN : g.IsWeilDeligneHom D₂.monodromy D₃.monodromy)
    (hgK : ∀ v₃ ∈ unramifiedMonodromySubmodule I.toSubgroup D₃.rep D₃.monodromy,
      ∃ v₂ ∈ unramifiedMonodromySubmodule I.toSubgroup D₂.rep D₂.monodromy, g v₂ = v₃)
    (hε₀ : D₂.weilEpsilon = D₁.weilEpsilon * D₃.weilEpsilon) :
    D₂.invLFactor hN₂ = D₁.invLFactor hN₁ * D₃.invLFactor hN₃ ∧
      D₂.epsilonFactor hN₂ = D₁.epsilonFactor hN₁ * D₃.epsilonFactor hN₃ :=
  weilDeligne_epsilon_exactSequence_mult D₁ D₂ D₃ hN₁ hN₂ hN₃ f g hf hfg hfN hgN
    (fun v₃ hv₃ ↦ by
      obtain ⟨⟨v₂, hv₂⟩, hgv⟩ := Representation.invariants_surjective_of_surjective g hsm₂ hg I
        hIcomp (⟨v₃, hv₃⟩ : Representation.invariants (D₃.rep.comp I.toSubgroup.subtype))
      exact ⟨v₂, hv₂, by simpa [IntertwiningMap.coe_invariantsMap_apply,
        IntertwiningMap.coe_res] using congrArg Subtype.val hgv⟩) hgK hε₀

/-- **Induction Invariance of Weil-Deligne Local `ε`-Factors in Virtual Degree Zero**. -/
theorem weilDeligne_epsilon_induction_invariance [Module.Finite k V₁] [Module.Finite k V₂]
    {I : Subgroup W} [I.Normal] (H : Subgroup W) {χ : W →* kˣ} {Φ_F : W} (f : ℕ) {Φ_H : H}
    (htower : IsUnramifiedFrobeniusTower I H Φ_F f Φ_H)
    (D₁ : WeilDeligneLocalFactorDatum k H V₁ (I.subgroupOf H) (χ.comp H.subtype) Φ_H)
    (D₂ : WeilDeligneLocalFactorDatum k H V₂ (I.subgroupOf H) (χ.comp H.subtype) Φ_H)
    (hN₁ : D₁.rep.IsMonodromy (χ.comp H.subtype) D₁.monodromy)
    (hN₂ : D₂.rep.IsMonodromy (χ.comp H.subtype) D₂.monodromy)
    (lam ε₀Ind₁ ε₀Ind₂ : (LaurentPolynomial k)ˣ) (hInd₁ : ε₀Ind₁ = lam ^ Module.finrank k V₁ *
      Units.map (laurentPower f).toMonoidHom D₁.weilEpsilon)
    (hInd₂ : ε₀Ind₂ = lam ^ Module.finrank k V₂ *
      Units.map (laurentPower f).toMonoidHom D₂.weilEpsilon)
    (hdim : Module.finrank k V₁ = Module.finrank k V₂) :
    have : (I.subgroupOf H).Normal := Subgroup.normal_subgroupOf
    (D₁.coind (I := I) (χ := χ) (Φ := Φ_F) hN₁ ε₀Ind₁).epsilonFactor (isMonodromy_coind χ H hN₁) *
      ((D₂.coind (I := I) (χ := χ) (Φ := Φ_F) hN₂ ε₀Ind₂).epsilonFactor
        (isMonodromy_coind χ H hN₂))⁻¹ =
      Units.map (laurentPower f).toMonoidHom (D₁.epsilonFactor hN₁ * (D₂.epsilonFactor hN₂)⁻¹) := by
  have : (I.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  have h1 := (coind_lFactor_and_monodromyEpsilon I H χ Φ_F f Φ_H htower hN₁).2
  have h2 := (coind_lFactor_and_monodromyEpsilon I H χ Φ_F f Φ_H htower hN₂).2
  simp only [WeilDeligneLocalFactor.epsilonFactor, WeilDeligneLocalFactor.coind,
    hInd₁, hInd₂, hdim, h1, h2, map_mul, map_inv, mul_inv_rev]
  exact (show ∀ a b c d e : (LaurentPolynomial k)ˣ, a * b * c * (d * (e * a⁻¹)) = b * c * (d * e)
    from fun a b c d e ↦ by rw [show a * b * c * (d * (e * a⁻¹)) = a * a⁻¹ * (b * c * (d * e)) by
      simp only [mul_assoc, mul_left_comm, mul_comm], mul_inv_cancel, one_mul]) _ _ _ _ _

/-- Unramified character-twist scaling (Tate 1979): `ε(ρ ⊗ ω, N; T) = ε(ρ, N; ω(Φ) · T)`. -/
theorem weilDeligne_epsilon_unramifiedTwist {I : Subgroup W} [I.Normal]
    {χ : W →* kˣ} {Φ : W} (D : WeilDeligneLocalFactorDatum k W V I χ Φ)
    (hN : D.rep.IsMonodromy χ D.monodromy) (ω : W →* kˣ) (hIω : I ≤ ω.ker) :
    let D_ω : WeilDeligneLocalFactorDatum k W V I χ Φ :=
      ⟨D.rep.charTwist ω, D.monodromy, Units.map (laurentScale (ω Φ)).toMonoidHom D.weilEpsilon⟩
    D_ω.epsilonFactor ((Representation.isMonodromy_charTwist_iff ω χ D.rep D.monodromy).mpr hN) =
      Units.map (laurentScale (ω Φ)).toMonoidHom (D.epsilonFactor hN) := by
  simp only [WeilDeligneLocalFactor.epsilonFactor, map_mul,
    monodromyEpsilonFactor_charTwist I hN ω hIω Φ]

/-- **Functional Equation for Weil-Deligne Local `ε`-Factors (Tate 1979, §3.4.5 & §4.1.6)**. -/
theorem weilDeligne_epsilon_functional_equation [Module.Finite k V] {I : Subgroup W} [I.Normal]
    {χ : W →* kˣ} {Φ : W} (D : WeilDeligneLocalFactorDatum k W V I χ Φ) (hIχ : I ≤ χ.ker)
    (hN : D.rep.IsMonodromy χ D.monodromy) (hDualI : Function.Bijective
      (fun φ : inertiaInvariants I D.rep.dual ↦ φ.1.comp (inertiaInvariants I D.rep).subtype))
    (ε₀Dual : (LaurentPolynomial k)ˣ) (a₀ : W)
    (hFE₀ : D.weilEpsilon * Units.map (laurentDualEval (χ Φ)).toMonoidHom ε₀Dual =
      laurentUnit (detChar D.rep a₀) 0) :
    D.epsilonFactor hN * Units.map (laurentDualEval (χ Φ)).toMonoidHom
        ((D.dual ε₀Dual).epsilonFactor hN.dual) = laurentUnit (detChar D.rep a₀) 0 := by
  have hδ := monodromyEpsilonFactor_duality I hIχ hN Φ hDualI
  simp only [WeilDeligneLocalFactor.epsilonFactor, WeilDeligneLocalFactor.dual, map_mul]
  rw [mul_mul_mul_comm, hFE₀, hδ, mul_one]
end MainTheorems
end WeilDeligneLocalFactorTheory
/-! ### Closed 0-binder ground evaluations and drop-one sharpness counterexamples -/
section GroundEvaluationsAndCounterexamples
open Representation (steinbergRep steinbergMonodromy steinbergScaleChar isMonodromy_steinbergRep)
private theorem bot_dualInertia_bijective {W V : Type*} [Group W] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ W V) : Function.Bijective (fun φ : inertiaInvariants (⊥ : Subgroup W)
      ρ.dual ↦ φ.1.comp (inertiaInvariants (⊥ : Subgroup W) ρ).subtype) := by
  have hmem : ∀ v : V, v ∈ inertiaInvariants (⊥ : Subgroup W) ρ := fun _ ↦
    mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by rw [Subgroup.mem_bot.mp hσ, map_one]; rfl
  refine ⟨fun _ _ h ↦ Subtype.ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h ⟨x, hmem x⟩),
    fun ψ ↦ ⟨⟨⟨⟨fun x ↦ ψ ⟨x, hmem x⟩, fun x y ↦ map_add ψ ⟨x, hmem x⟩ ⟨y, hmem y⟩⟩,
      fun c x ↦ by simpa using map_smul ψ c ⟨x, hmem x⟩⟩, mem_inertiaInvariants_iff.mpr fun σ hσ ↦
        by rw [Subgroup.mem_bot.mp hσ, map_one]; rfl⟩, LinearMap.ext fun ⟨_, _⟩ ↦ rfl⟩⟩

private noncomputable def steinbergMonodromyQuotEquiv
    {ρ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ)} :
    monodromyQuotient (⊥ : Subgroup (Multiplicative ℤ)) ρ steinbergMonodromy ≃ₗ[ℚ] ℚ := by
  let qMap : inertiaInvariants (⊥ : Subgroup (Multiplicative ℤ)) ρ →ₗ[ℚ] ℚ :=
    ⟨⟨fun v ↦ v.1 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hqKer : LinearMap.ker qMap = monodromyKernelInInertia _ ρ steinbergMonodromy := by
    ext v; simp only [LinearMap.mem_ker, mem_monodromyKernelInInertia_iff, qMap, LinearMap.coe_mk,
      AddHom.coe_mk]; exact ⟨fun hv1 ↦ funext fun i ↦ by fin_cases i <;> simp [hv1],
      fun hN ↦ by simpa using congrFun hN 0⟩
  exact (Submodule.quotEquivOfEq _ _ hqKer.symm).trans (LinearMap.quotKerEquivOfSurjective qMap
    fun c ↦ ⟨⟨fun i ↦ if i = 1 then c else 0, mem_inertiaInvariants_iff.mpr fun σ hσ ↦ by
      rw [Subgroup.mem_bot.mp hσ, map_one]; rfl⟩, by simp [qMap]⟩)

/-- **Ground Evaluation 1 (Steinberg `Sp(2)` over `ℚ`)**: `P_⊥ = 1 - 2 X`, `δ_⊥(T) = -T`. -/
theorem steinberg_monodromyEpsilon_eval :
    let I₀ : Subgroup (Multiplicative ℤ) := ⊥; let Φ : Multiplicative ℤ := Multiplicative.ofAdd 1
    weilDeligneInvLFactor I₀ isMonodromy_steinbergRep Φ = 1 - Polynomial.C (2 : ℚ) * X ∧
      Module.finrank ℚ (monodromyQuotient I₀ steinbergRep steinbergMonodromy) = 1 ∧
      (monodromyEpsilonFactor I₀ isMonodromy_steinbergRep Φ : LaurentPolynomial ℚ) = -(T 1) ∧
      monodromyEpsilonFactor I₀ isMonodromy_steinbergRep Φ *
        Units.map (laurentDualEval (steinbergScaleChar Φ)).toMonoidHom
          (monodromyEpsilonFactor I₀ isMonodromy_steinbergRep.dual Φ) = 1 := by
  intro I₀ Φ
  have hrank : Module.finrank ℚ (monodromyQuotient I₀ steinbergRep steinbergMonodromy) = 1 := by
    rw [steinbergMonodromyQuotEquiv.finrank_eq, Module.finrank_self]
  have hFQ : frobeniusMonodromyQuotientEndo I₀ isMonodromy_steinbergRep Φ = LinearMap.id :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ steinbergMonodromyQuotEquiv.injective <| by
      change (steinbergRep Φ v.1) 1 = v.1 1; simp
  exact ⟨Representation.weilDeligneInvLFactor_steinbergRep, hrank,
    by simp [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit, hrank, hFQ,
      LinearMap.det_id], monodromyEpsilonFactor_duality I₀
      (fun σ hσ ↦ by rw [Subgroup.mem_bot.mp hσ]; exact Subgroup.one_mem _)
      isMonodromy_steinbergRep Φ (bot_dualInertia_bijective steinbergRep)⟩

/-- **Ground Evaluation 2 (Degree-$2$ Cyclic-Shift Characteristic Polynomial)**. -/
theorem cyclicShift_f2_induction_eval : LinearMap.projectiveCharpolyRev
      (cyclicShiftEndo 2 ((3 : ℚ) • (LinearMap.id : Module.End ℚ ℚ))) =
      1 - Polynomial.C (3 : ℚ) * X ^ 2 := by
  rw [projectiveCharpolyRev_cyclicShiftEndo]; let b := Module.Basis.singleton Unit ℚ
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b, show LinearMap.toMatrix b b
      ((3 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) = Matrix.diagonal (fun _ : Unit ↦ (3 : ℚ)) by
    ext ⟨⟩ ⟨⟩; simp [b, LinearMap.toMatrix_apply], Matrix.charpolyRev_diagonal]; simp

/-- Concrete degree-$2$ unramified Frobenius tower `2ℤ ≤ ℤ` with trivial inertia. -/
theorem isUnramifiedFrobeniusTower_z2 :
    IsUnramifiedFrobeniusTower (⊥ : Subgroup (Multiplicative ℤ))
      (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) (Multiplicative.ofAdd (1 : ℤ)) 2
      ⟨Multiplicative.ofAdd (2 : ℤ), Subgroup.mem_zpowers _⟩ := by
  refine ⟨by omega, ⟨1, Subgroup.one_mem _, by apply Multiplicative.toAdd.injective; simp⟩,
    fun w ↦ ?_, fun j₁ j₂ h σ hrel ↦ ?_⟩
  · let q := w.toAdd / 2; let r := w.toAdd % 2
    have : 0 ≤ r := Int.emod_nonneg w.toAdd (by norm_num)
    have : r < 2 := Int.emod_lt_of_pos w.toAdd (by norm_num)
    refine ⟨⟨Multiplicative.ofAdd (2 * q), ⟨q, by apply Multiplicative.toAdd.injective; simp
      [mul_comm]⟩⟩, ⟨r.toNat, by omega⟩, 1, by apply Multiplicative.toAdd.injective; simp only
        [toAdd_mul, toAdd_pow, toAdd_ofAdd, Subgroup.coe_one, nsmul_eq_mul, mul_one]; omega⟩
  · obtain ⟨q, hq⟩ := h.2; have hσ : (σ : Multiplicative ℤ) = 1 := Subgroup.mem_bot.mp σ.2
    have hadd := congrArg Multiplicative.toAdd hrel; rw [← hq, hσ, mul_one] at hadd
    simp only [toAdd_mul, toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul,
      mul_one] at hadd; exact Fin.ext (by omega)

/-- Ground evaluation 3: concrete degree-$2$ unramified tower `2ℤ ≤ ℤ` coinduction and ratio. -/
theorem unramifiedTower_f2_coind_eval :
    let I₀ : Subgroup (Multiplicative ℤ) := ⊥; let Φ_F := Multiplicative.ofAdd (1 : ℤ)
    let H := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let Φ_H : H := ⟨Multiplicative.ofAdd (2 : ℤ), Subgroup.mem_zpowers _⟩
    let τ := Representation.trivial ℚ H ℚ; let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let hN := isMonodromy_zero ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) τ
    let D₁ : WeilDeligneLocalFactorDatum ℚ H ℚ (I₀.subgroupOf H)
        ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) Φ_H := ⟨τ, 0, laurentUnit u2 0⟩
    let D₂ : WeilDeligneLocalFactorDatum ℚ H ℚ (I₀.subgroupOf H)
        ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) Φ_H := ⟨τ, 0, 1⟩
    let lam : (LaurentPolynomial ℚ)ˣ := laurentUnit (-1 : ℚˣ) 0
    have : Module.Finite ℚ (unramifiedMonodromySubmodule I₀ (Representation.coind H.subtype τ)
        (coindMonodromyEndo 1 H hN)) :=
      moduleFinite_coindUnramified I₀ H 1 Φ_F 2 Φ_H isUnramifiedFrobeniusTower_z2 hN
    have : Module.Projective ℚ (unramifiedMonodromySubmodule I₀ (Representation.coind H.subtype τ)
        (coindMonodromyEndo 1 H hN)) :=
      have := Module.Free.of_divisionRing ℚ (unramifiedMonodromySubmodule I₀
        (Representation.coind H.subtype τ) (coindMonodromyEndo 1 H hN)); .of_free
    IsUnramifiedFrobeniusTower I₀ H Φ_F 2 Φ_H ∧
      weilDeligneInvLFactor I₀ (isMonodromy_coind 1 H hN) Φ_F = 1 - X ^ 2 ∧
      monodromyEpsilonFactor I₀ (isMonodromy_coind 1 H hN) Φ_F = 1 ∧
      (D₁.coind (I := I₀) (χ := 1) (Φ := Φ_F) hN (lam ^ Module.finrank ℚ ℚ *
          Units.map (laurentPower 2).toMonoidHom D₁.weilEpsilon)).epsilonFactor
          (isMonodromy_coind 1 H hN) * ((D₂.coind (I := I₀) (χ := 1) (Φ := Φ_F) hN
          (lam ^ Module.finrank ℚ ℚ * Units.map (laurentPower 2).toMonoidHom
            D₂.weilEpsilon)).epsilonFactor (isMonodromy_coind 1 H hN))⁻¹ = laurentUnit u2 0 := by
  intro I₀ Φ_F H Φ_H τ u2 hN D₁ D₂ lam _ _; have hT := isUnramifiedFrobeniusTower_z2
  have hco := coind_lFactor_and_monodromyEpsilon I₀ H 1 Φ_F 2 Φ_H hT hN
  have hind := weilDeligne_epsilon_induction_invariance H 2 hT D₁ D₂ hN hN lam _ _ rfl rfl rfl
  have hLH : weilDeligneInvLFactor (I₀.subgroupOf H) hN Φ_H = 1 - X := by
    let eU : unramifiedMonodromySubmodule (I₀.subgroupOf H) τ 0 ≃ₗ[ℚ] ℚ :=
      ⟨⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun q ↦ ⟨q,
        Representation.mem_unramifiedMonodromySubmodule_iff.mpr ⟨fun _ _ ↦ rfl, rfl⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩; let b := (Module.Basis.singleton Unit ℚ).map eU.symm
    rw [Representation.weilDeligneInvLFactor_def, LinearMap.projectiveCharpolyRev_eq_charpolyRev b,
      show LinearMap.toMatrix b b (frobeniusUnramifiedEndo (I₀.subgroupOf H) hN Φ_H) =
        Matrix.diagonal (fun _ : Unit ↦ (1 : ℚ)) by ext ⟨⟩ ⟨⟩; simp [b, LinearMap.toMatrix_apply,
          Module.Basis.map_repr, eU, τ, Representation.coe_frobeniusUnramifiedEndo_apply],
      Matrix.charpolyRev_diagonal]; simp
  refine ⟨hT, by rw [hco.1, hLH]; simp [sub_comp], by rw [hco.2, monodromyEpsilonFactor_zero,
    map_one], ?_⟩; rw [hind]; simp only [WeilDeligneLocalFactor.epsilonFactor, D₁, D₂,
    monodromyEpsilonFactor_zero, mul_one, inv_one]
  simpa [laurentPower] using laurentSubst_laurentUnit (1 : ℚˣ) u2 2 0

/-- Drop-one counterexample 1: non-split `Sp(2)` extension breaks `δ_⊥` multiplicativity. -/
theorem steinberg_nonSplit_exactSequence_counterexample :
    let I₀ : Subgroup (Multiplicative ℤ) := ⊥; let Φ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let ρ₁ := Representation.ofLinearCharacter (zpowersHom ℚˣ u2)
    let ρ₃ := Representation.ofLinearCharacter (zpowersHom ℚˣ (1 : ℚˣ))
    let f : IntertwiningMap ρ₁ steinbergRep :=
      ⟨⟨⟨fun c i ↦ if i = 0 then c else 0, fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
        fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
       fun w ↦ LinearMap.ext fun c ↦ funext fun i ↦ by
        fin_cases i <;> simp [ρ₁, u2, zpowersHom_apply]⟩
    let g : IntertwiningMap steinbergRep ρ₃ := ⟨⟨⟨fun x ↦ x 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
       fun w ↦ LinearMap.ext fun x ↦ by simp [ρ₃, zpowersHom_apply]⟩
    Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap ∧
      f.IsWeilDeligneHom 0 steinbergMonodromy ∧ g.IsWeilDeligneHom steinbergMonodromy 0 ∧
      monodromyEpsilonFactor I₀ isMonodromy_steinbergRep Φ ≠
        monodromyEpsilonFactor I₀ (isMonodromy_zero steinbergScaleChar ρ₁) Φ *
          monodromyEpsilonFactor I₀ (isMonodromy_zero steinbergScaleChar ρ₃) Φ := by
  intro I₀ Φ u2 ρ₁ ρ₃ f g; refine ⟨fun _ _ h ↦ by simpa [f] using congrFun h 0,
    fun c ↦ ⟨fun i ↦ if i = 1 then c else 0, by simp [g]⟩, ?_,
    by rw [IntertwiningMap.isWeilDeligneHom_iff]
       exact LinearMap.ext fun c ↦ funext fun i ↦ by fin_cases i <;> simp [f],
    by rw [IntertwiningMap.isWeilDeligneHom_iff]; ext x; simp [g], fun heq ↦ ?_⟩
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨c, hc⟩ ↦ by simpa [f, g] using congrFun hc.symm 1,
      fun hx ↦ ⟨x 0, funext fun i ↦ by dsimp only [f, g] at hx ⊢; fin_cases i <;> simp [hx.symm]⟩⟩
  · rw [monodromyEpsilonFactor_zero, monodromyEpsilonFactor_zero, mul_one] at heq
    have hval := congrArg Units.val heq; rw [steinberg_monodromyEpsilon_eval.2.2.1,
      Units.val_one] at hval; have hc := congrArg (fun p : LaurentPolynomial ℚ ↦ p.coeff 0) hval
    norm_num at hc

/-- Drop-one counterexample 2: on `2ℤ ≤ ℤ`, dropping `hdim` breaks induction invariance. -/
theorem induction_nonzeroVirtualDeg_counterexample :
    let I₀ : Subgroup (Multiplicative ℤ) := ⊥; let Φ_F := Multiplicative.ofAdd (1 : ℤ)
    let H := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let Φ_H : H := ⟨Multiplicative.ofAdd (2 : ℤ), Subgroup.mem_zpowers _⟩
    let D₁ : WeilDeligneLocalFactorDatum ℚ H (Fin 1 → ℚ) (I₀.subgroupOf H)
        ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) Φ_H := ⟨Representation.trivial ℚ H _, 0, 1⟩
    let D₂ : WeilDeligneLocalFactorDatum ℚ H (Fin 0 → ℚ) (I₀.subgroupOf H)
        ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) Φ_H := ⟨Representation.trivial ℚ H _, 0, 1⟩
    let hN₁ := isMonodromy_zero ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) D₁.rep
    let hN₂ := isMonodromy_zero ((1 : Multiplicative ℤ →* ℚˣ).comp H.subtype) D₂.rep
    let lam : (LaurentPolynomial ℚ)ˣ := laurentUnit (-1 : ℚˣ) 0
    IsUnramifiedFrobeniusTower I₀ H Φ_F 2 Φ_H ∧
      Module.finrank ℚ (Fin 1 → ℚ) ≠ Module.finrank ℚ (Fin 0 → ℚ) ∧
      (D₁.coind (I := I₀) (χ := 1) (Φ := Φ_F) hN₁ (lam ^ Module.finrank ℚ (Fin 1 → ℚ) *
          Units.map (laurentPower 2).toMonoidHom D₁.weilEpsilon)).epsilonFactor
          (isMonodromy_coind 1 H hN₁) * ((D₂.coind (I := I₀) (χ := 1) (Φ := Φ_F) hN₂
          (lam ^ Module.finrank ℚ (Fin 0 → ℚ) * Units.map (laurentPower 2).toMonoidHom
            D₂.weilEpsilon)).epsilonFactor (isMonodromy_coind 1 H hN₂))⁻¹ ≠
        Units.map (laurentPower 2).toMonoidHom
          (D₁.epsilonFactor hN₁ * (D₂.epsilonFactor hN₂)⁻¹) := by
  intro I₀ Φ_F H Φ_H D₁ D₂ hN₁ hN₂ lam; have hT := isUnramifiedFrobeniusTower_z2
  refine ⟨hT, by simp, fun heq ↦ ?_⟩
  have h1 := (coind_lFactor_and_monodromyEpsilon I₀ H 1 Φ_F 2 Φ_H hT hN₁).2
  have h2 := (coind_lFactor_and_monodromyEpsilon I₀ H 1 Φ_F 2 Φ_H hT hN₂).2
  simp only [WeilDeligneLocalFactor.epsilonFactor, WeilDeligneLocalFactor.coind, h1, h2, D₁, D₂,
    monodromyEpsilonFactor_zero, Module.finrank_fin_fun, pow_one, pow_zero, map_one, mul_one,
    inv_one] at heq
  have hc := congrArg (fun u : (LaurentPolynomial ℚ)ˣ ↦ (u : LaurentPolynomial ℚ).coeff 0) heq
  simp [lam] at hc; norm_num at hc

/-- Drop-one counterexample 3: mismatched scale character `χ(Φ) = 2` breaks duality (`≠ 1`). -/
theorem nonMonodromy_duality_counterexample :
    let I₀ : Subgroup (Multiplicative ℤ) := ⊥; let Φ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let triv2 := Representation.trivial ℚ (Multiplicative ℤ) (Fin 2 → ℚ)
    have hN1 : triv2.IsMonodromy 1 steinbergMonodromy := by
      rw [Representation.isMonodromy_iff]; intro w; ext x i; fin_cases i <;> simp [triv2]
    monodromyEpsilonFactor I₀ hN1 Φ * Units.map (laurentDualEval (steinbergScaleChar Φ)).toMonoidHom
        (monodromyEpsilonFactor I₀ hN1.dual Φ) ≠ 1 := by
  intro I₀ Φ triv2 hN1 heq
  have h1 : monodromyEpsilonFactor I₀ hN1 Φ = laurentUnit (-1 : ℚˣ) 1 := by
    have hr : Module.finrank ℚ (monodromyQuotient I₀ triv2 steinbergMonodromy) = 1 := by
      rw [steinbergMonodromyQuotEquiv.finrank_eq, Module.finrank_self]
    have hFQ : frobeniusMonodromyQuotientEndo I₀ hN1 Φ = LinearMap.id :=
      Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl)
    exact Units.ext (by simp [monodromyEpsilonFactor, frobeniusMonodromyQuotientDetUnit, hr, hFQ,
      LinearMap.det_id])
  have h1dual : monodromyEpsilonFactor I₀ hN1.dual Φ = laurentUnit (-1 : ℚˣ) 1 := by
    have hd := monodromyEpsilonFactor_duality I₀ (fun _ _ ↦ by simp) hN1 Φ
      (bot_dualInertia_bijective triv2); rw [h1, MonoidHom.one_apply] at hd
    have hinv : Units.map (laurentDualEval (1 : ℚˣ)).toMonoidHom
        (monodromyEpsilonFactor I₀ hN1.dual Φ) = laurentUnit (-1 : ℚˣ) (-1) :=
      mul_left_cancel (a := laurentUnit (-1 : ℚˣ) 1) <| by rw [hd, laurentUnit_mul]; simp
    exact Units.ext <| by
      rw [← laurentDualEval_involutive (1 : ℚˣ)
        (monodromyEpsilonFactor I₀ hN1.dual Φ : LaurentPolynomial ℚ)]
      exact (congrArg (fun u : (LaurentPolynomial ℚ)ˣ ↦ laurentDualEval (1 : ℚˣ) (u : _))
        hinv).trans (by simp [laurentDualEval])
  rw [h1, h1dual, laurentSubst_laurentUnit, laurentUnit_mul] at heq
  have hc := congrArg (fun u : (LaurentPolynomial ℚ)ˣ ↦ (u : LaurentPolynomial ℚ).coeff 0) heq
  simp [Φ] at hc
end GroundEvaluationsAndCounterexamples
end PaperLib.RepresentationTheory.SmoothAdmissible
