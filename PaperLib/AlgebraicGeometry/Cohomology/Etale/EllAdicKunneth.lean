/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Linear-Algebra Lemmas for Traces, Tensor-Power Weight Descent, and Eigenvalues

Linear-algebraic results supporting weight calculations on finite products and iterated tensor
powers of endomorphisms:

- Additivity of the trace and eigenvalue characterization for finite product endomorphisms
  (`LinearMap.piMap`).
- Iterated positive tensor powers `V^{⊗ (d + 1)}` (`tensorPowSucc`, `tensorPowSuccMap`) and
  Deligne's Weil-I tensor-power weight descent for `IsIotaPunctuallyPure`, `HasIotaWeightsLE`,
  and `HasIotaWeightsGE`.
- A real counterexample (`realQuarterTurn`) showing that over a non-algebraically-closed field,
  `F ⊗ F` can have eigenvalues (`1` and `-1`) even when `F` has no eigenvalues.

## Main declarations

- `trace_piMap`: the trace of `LinearMap.piMap f` equals the sum of traces of `f i`.
- `hasEigenvalue_piMap_iff`: eigenvalues of `LinearMap.piMap f` are those of some factor `f i`.
- `tensorPowSucc`, `tensorPowSuccMap`: iterated positive tensor powers of a module and
  endomorphism.
- `hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue`: an eigenvalue `α` of `F` yields `α ^ (d + 1)`
  as an eigenvalue of `F^{⊗ (d + 1)}`.
- `isIotaPunctuallyPure_of_tensorPowSuccMap`, `hasIotaWeightsLE_of_tensorPowSuccMap`,
  `hasIotaWeightsGE_of_tensorPowSuccMap`: tensor-power weight descent.
- `realQuarterTurn`, `not_hasEigenvalue_realQuarterTurn`,
  `hasEigenvalue_tensorProduct_map_realQuarterTurn`: real quarter-turn counterexample.

## References
- P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307, §§1, 3
  (MR0340258, Zbl 0287.14001).
-/

public noncomputable section
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory Limits _root_.AlgebraicGeometry CommRingCat TensorProduct Function
open scoped BigOperators DirectSum

private lemma tensor_subsingleton_right {R₀ : Type*} [CommRing R₀] {A : Type*} [AddCommGroup A]
    [Module R₀ A] {B : Type*} [AddCommGroup B] [Module R₀ B] [Subsingleton B] :
    Subsingleton (A ⊗[R₀] B) :=
  have h0 (z : A ⊗[R₀] B) : z = 0 := TensorProduct.inductionOn z
    (fun _ b ↦ by rw [Subsingleton.elim b 0, tmul_zero]) fun _ _ ha hb ↦ by rw [ha, hb, add_zero]
  ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

private lemma tensor_subsingleton_left {R₀ : Type*} [CommRing R₀] {A : Type*} [AddCommGroup A]
    [Module R₀ A] [Subsingleton A] {B : Type*} [AddCommGroup B] [Module R₀ B] :
    Subsingleton (A ⊗[R₀] B) :=
  have h0 (z : A ⊗[R₀] B) : z = 0 := TensorProduct.inductionOn z
    (fun a _ ↦ by rw [Subsingleton.elim a 0, zero_tmul]) fun _ _ ha hb ↦ by rw [ha, hb, add_zero]
  ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

/-! ## Trace of Product Endomorphisms -/

section TraceAndLefschetz

/-- The trace of a finite product of endomorphisms is the sum of their traces. -/
lemma trace_piMap {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] (f : ∀ i, V i →ₗ[K] V i) :
    LinearMap.trace K (∀ i, V i) (LinearMap.piMap f) =
      ∑ i : ι, LinearMap.trace K (V i) (f i) := by
  classical
  have hsum : LinearMap.piMap f =
      ∑ i : ι, (LinearMap.single K V i).comp ((f i).comp (LinearMap.proj i)) := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, Finset.sum_apply]
    change f j (x j) = ∑ i : ι, Pi.single i (f i (x i)) j
    rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne (Ne.symm hij) _)
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_comp_comm' ((f i).comp (LinearMap.proj i)) (LinearMap.single K V i),
    LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.comp_id]

private lemma trace_eq_of_linearEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) {f : V →ₗ[K] V} {g : W →ₗ[K] W}
    (h : ∀ v, g (e v) = e (f v)) : LinearMap.trace K W g = LinearMap.trace K V f := by
  have hg : g = e.conj f := LinearMap.ext fun w ↦ by
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, ← h, e.apply_symm_apply]
  rw [hg, LinearMap.trace_conj']

private lemma trace_eq_zero_of_subsingleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Subsingleton V] (f : V →ₗ[K] V) : LinearMap.trace K V f = 0 := by
  have hf : f = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  rw [hf, map_zero]

end TraceAndLefschetz

/-! ## Eigenvalues of Product Maps and Tensor-Power Weight Descent -/

section WeightStability

universe u
open Module.End

private lemma hasEigenvalue_iff_ex {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (F : V →ₗ[E] V) (α : E) : HasEigenvalue F α ↔ ∃ v : V, v ≠ 0 ∧ F v = α • v := by
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, mem_eigenspace_iff.mp hv⟩,
    fun ⟨v, hne, hv⟩ ↦ ⟨v, mem_eigenspace_iff.mpr hv, hne⟩⟩

private lemma tmul_ne_zero_of_field {E V₁ V₂ : Type*} [Field E] [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup V₂] [Module E V₂] {v : V₁} {w : V₂} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[E] w ≠ 0 := by
  let b₁ := Module.Free.chooseBasis E V₁; let b₂ := Module.Free.chooseBasis E V₂
  obtain ⟨i, hi⟩ : ∃ i, b₁.repr v i ≠ 0 := by
    by_contra! hall; exact hv (b₁.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  obtain ⟨j, hj⟩ : ∃ j, b₂.repr w j ≠ 0 := by
    by_contra! hall; exact hw (b₂.repr.injective (Finsupp.ext fun j ↦ by simpa using hall j))
  let φ : (V₁ ⊗[E] V₂) →ₗ[E] E := TensorProduct.lift (LinearMap.mk₂ E
    (fun x y ↦ b₁.repr x i * b₂.repr y j) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm]))
  intro h0; exact mul_ne_zero hi hj (show φ (v ⊗ₜ[E] w) = 0 by rw [h0, map_zero])

/-- Eigenvalues of a product endomorphism `LinearMap.piMap f` are the union of eigenvalues of the
factors `f i`. -/
lemma hasEigenvalue_piMap_iff {E ι : Type*} [Field E] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)] (f : ∀ i, V i →ₗ[E] V i) (α : E) :
    HasEigenvalue (LinearMap.piMap f) α ↔ ∃ i : ι, HasEigenvalue (f i) α := by
  classical
  rw [hasEigenvalue_iff_ex]
  refine ⟨fun ⟨v, hv, hfv⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hall; exact hv (funext hall)
    exact ⟨i, (hasEigenvalue_iff_ex (f i) α).mpr ⟨v i, hi, congrFun hfv i⟩⟩
  · obtain ⟨v, hv, hfv⟩ := (hasEigenvalue_iff_ex (f i) α).mp hi
    refine ⟨Pi.single i v, fun h0 ↦ hv (by simpa using congrFun h0 i), funext fun j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; simp [hfv]
    · simp [Pi.single_eq_of_ne hij]

/-- Iterated positive tensor power `V^{⊗ (d + 1)}` of an `E`-module `V`. -/
@[expose] def tensorPowSucc (E : Type*) {V : Type u} [CommRing E] [AddCommGroup V] [Module E V]
    (d : ℕ) : Type u :=
  (Nat.rec (motive := fun _ ↦ Σ (T : Type u) (_ : AddCommGroup T), Module E T)
    ⟨V, inferInstance, inferInstance⟩
    (fun _ prev ↦ let _ := prev.2.1; let _ := prev.2.2
      ⟨V ⊗[E] prev.1, inferInstance, inferInstance⟩) d).1

/-- `AddCommGroup` instance on `tensorPowSucc E (V := V) d`. -/
instance instAddCommGroupTensorPowSucc {E : Type*} {V : Type u} [CommRing E] [AddCommGroup V]
    [Module E V] (d : ℕ) : AddCommGroup (tensorPowSucc E (V := V) d) :=
  (Nat.rec (motive := fun _ ↦ Σ (T : Type u) (_ : AddCommGroup T), Module E T)
    ⟨V, inferInstance, inferInstance⟩
    (fun _ prev ↦ let _ := prev.2.1; let _ := prev.2.2
      ⟨V ⊗[E] prev.1, inferInstance, inferInstance⟩) d).2.1

/-- `Module E` instance on `tensorPowSucc E (V := V) d`. -/
instance instModuleTensorPowSucc {E : Type*} {V : Type u} [CommRing E] [AddCommGroup V]
    [Module E V] (d : ℕ) : Module E (tensorPowSucc E (V := V) d) :=
  (Nat.rec (motive := fun _ ↦ Σ (T : Type u) (_ : AddCommGroup T), Module E T)
    ⟨V, inferInstance, inferInstance⟩
    (fun _ prev ↦ let _ := prev.2.1; let _ := prev.2.2
      ⟨V ⊗[E] prev.1, inferInstance, inferInstance⟩) d).2.2

/-- Iterated positive tensor power endomorphism `F^{⊗ (d + 1)}` on `V^{⊗ (d + 1)}`. -/
@[expose] def tensorPowSuccMap {E : Type*} {V : Type u} [CommRing E] [AddCommGroup V] [Module E V]
    (F : V →ₗ[E] V) : ∀ d : ℕ, tensorPowSucc E (V := V) d →ₗ[E] tensorPowSucc E (V := V) d
  | 0 => F
  | d + 1 => TensorProduct.map (N := tensorPowSucc E (V := V) d)
      (N₂ := tensorPowSucc E (V := V) d) F (tensorPowSuccMap F d)

/-- Every eigenvalue `α` of `F` yields the eigenvalue `α ^ (d + 1)` of `F^{⊗ (d + 1)}`. -/
lemma hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue {E : Type*} {V : Type u} [Field E]
    [AddCommGroup V] [Module E V] (F : V →ₗ[E] V) {α : E} (hα : HasEigenvalue F α) :
    ∀ d : ℕ, HasEigenvalue (tensorPowSuccMap F d) (α ^ (d + 1))
  | 0 => by change HasEigenvalue F (α ^ 1); rwa [pow_one]
  | d + 1 => by
    obtain ⟨v, hv, hFv⟩ := (hasEigenvalue_iff_ex F α).mp hα
    obtain ⟨w, hw, hFw⟩ := (hasEigenvalue_iff_ex _ _).mp
      (hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue F hα d)
    let vw : V ⊗[E] tensorPowSucc E (V := V) d := v ⊗ₜ[E] w
    refine (hasEigenvalue_iff_ex _ _).mpr ⟨vw, tmul_ne_zero_of_field hv hw, ?_⟩
    change TensorProduct.map (N := tensorPowSucc E (V := V) d)
      (N₂ := tensorPowSucc E (V := V) d) F (tensorPowSuccMap F d) vw = _
    calc TensorProduct.map F (tensorPowSuccMap F d) (v ⊗ₜ[E] w) =
          (α • v) ⊗ₜ[E] (α ^ (d + 1) • w) := by rw [TensorProduct.map_tmul, hFv, hFw]
      _ = α • (v ⊗ₜ[E] (α ^ (d + 1) • w)) := TensorProduct.smul_tmul' ..
      _ = α • (α ^ (d + 1) • (v ⊗ₜ[E] w)) := congrArg (α • ·) (TensorProduct.tmul_smul ..)
      _ = α ^ (d + 2) • (v ⊗ₜ[E] w) := by rw [smul_smul, ← pow_succ']

private lemma rpow_mul_succ_eq (q m d : ℕ) (w : ℤ) :
    (q : ℝ) ^ ((m : ℝ) * ((((d + 1 : ℕ) : ℤ) * w : ℤ) : ℝ) / 2) =
      ((q : ℝ) ^ ((m : ℝ) * (w : ℝ) / 2)) ^ (d + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; push_cast; ring

/-- **Tensor-power purity descent (Deligne's Weil-I trick)**: if `F^{⊗ (d + 1)}` is pure of weight
`(d + 1) * w`, then `F` is pure of weight `w`. -/
lemma isIotaPunctuallyPure_of_tensorPowSuccMap {E : Type*} {V : Type u} [Field E] [AddCommGroup V]
    [Module E V] {ι : E →+* ℂ} {q m d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (h : IsIotaPunctuallyPure ι q m (((d + 1 : ℕ) : ℤ) * w) (tensorPowSuccMap F d)) :
    IsIotaPunctuallyPure ι q m w F := fun α hα ↦ by
  have hpow := h (α ^ (d + 1)) (hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue F hα d)
  rw [map_pow, norm_pow, rpow_mul_succ_eq] at hpow
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Nat.succ_ne_zero d)).mp hpow

/-- **Tensor-power upper-weight descent**: if `F^{⊗ (d + 1)}` has weights `≤ (d + 1) * w`, then
`F` has weights `≤ w`. -/
lemma hasIotaWeightsLE_of_tensorPowSuccMap {E : Type*} {V : Type u} [Field E] [AddCommGroup V]
    [Module E V] {ι : E →+* ℂ} {q m d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (h : HasIotaWeightsLE ι q m (((d + 1 : ℕ) : ℤ) * w) (tensorPowSuccMap F d)) :
    HasIotaWeightsLE ι q m w F := fun α hα ↦ by
  have hpow := h (α ^ (d + 1)) (hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue F hα d)
  rw [map_pow, norm_pow, rpow_mul_succ_eq] at hpow
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (Real.rpow_nonneg (Nat.cast_nonneg q) _) hpow

/-- **Tensor-power lower-weight descent**: if `F^{⊗ (d + 1)}` has weights `≥ (d + 1) * w`, then
`F` has weights `≥ w`. -/
lemma hasIotaWeightsGE_of_tensorPowSuccMap {E : Type*} {V : Type u} [Field E] [AddCommGroup V]
    [Module E V] {ι : E →+* ℂ} {q m d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (h : HasIotaWeightsGE ι q m (((d + 1 : ℕ) : ℤ) * w) (tensorPowSuccMap F d)) :
    HasIotaWeightsGE ι q m w F := fun α hα ↦ by
  have hpow := h (α ^ (d + 1)) (hasEigenvalue_tensorPowSuccMap_of_hasEigenvalue F hα d)
  rw [map_pow, norm_pow, rpow_mul_succ_eq] at hpow
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (norm_nonneg _) hpow

end WeightStability

/-! ## Non-Algebraically-Closed Counterexample for Tensor-Product Eigenvalues -/

section ConcreteRealizations

open Module.End

/-- Quarter-turn rotation `(x, y) ↦ (-y, x)` on `ℝ × ℝ`. -/
@[expose] def realQuarterTurn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, p.1)
  map_add' _ _ := Prod.ext (neg_add _ _) rfl
  map_smul' _ _ := by ext <;> simp

/-- `realQuarterTurn` has no real eigenvalues; together with
`hasEigenvalue_tensorProduct_map_realQuarterTurn`, this shows that over a non-algebraically-closed
field `E`, a tensor product `F ⊗ F` can have eigenvalues even when `F` has none. -/
lemma not_hasEigenvalue_realQuarterTurn (α : ℝ) : ¬ HasEigenvalue realQuarterTurn α := by
  intro hα; obtain ⟨⟨x, y⟩, hne, hxy⟩ := (hasEigenvalue_iff_ex realQuarterTurn α).mp hα
  have h1 : -y = α * x := congrArg Prod.fst hxy
  have h2 : x = α * y := congrArg Prod.snd hxy
  have hsq : (1 + α ^ 2) * y = 0 := by linear_combination -h1 - α * h2
  have hy0 : y = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
  exact hne (Prod.ext (by rw [h2, hy0, mul_zero]; rfl) hy0)

/-- Although `realQuarterTurn` has no real eigenvalues, `realQuarterTurn ⊗ realQuarterTurn` on
`(ℝ × ℝ) ⊗_ℝ (ℝ × ℝ)` has both `1` and `-1` as real eigenvalues. -/
lemma hasEigenvalue_tensorProduct_map_realQuarterTurn :
    HasEigenvalue (TensorProduct.map realQuarterTurn realQuarterTurn) 1 ∧
      HasEigenvalue (TensorProduct.map realQuarterTurn realQuarterTurn) (-1) := by
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have hT1 : realQuarterTurn e₁ = e₂ := Prod.ext (neg_zero) rfl
  have hT2 : realQuarterTurn e₂ = -e₁ := Prod.ext rfl (neg_zero.symm)
  let φ : ((ℝ × ℝ) ⊗[ℝ] (ℝ × ℝ)) →ₗ[ℝ] ℝ := TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun p q ↦ p.1 * q.1) (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
  have hne_pos : e₁ ⊗ₜ[ℝ] e₁ + e₂ ⊗ₜ[ℝ] e₂ ≠ 0 := fun h0 ↦ one_ne_zero <|
    (show φ (e₁ ⊗ₜ[ℝ] e₁ + e₂ ⊗ₜ[ℝ] e₂) = 1 by simp [φ, e₁, e₂]).symm.trans (by rw [h0, map_zero])
  have hne_neg : e₁ ⊗ₜ[ℝ] e₁ - e₂ ⊗ₜ[ℝ] e₂ ≠ 0 := fun h0 ↦ one_ne_zero <|
    (show φ (e₁ ⊗ₜ[ℝ] e₁ - e₂ ⊗ₜ[ℝ] e₂) = 1 by simp [φ, e₁, e₂]).symm.trans (by rw [h0, map_zero])
  refine ⟨(hasEigenvalue_iff_ex _ 1).mpr ⟨e₁ ⊗ₜ[ℝ] e₁ + e₂ ⊗ₜ[ℝ] e₂, hne_pos, ?_⟩,
    (hasEigenvalue_iff_ex _ (-1)).mpr ⟨e₁ ⊗ₜ[ℝ] e₁ - e₂ ⊗ₜ[ℝ] e₂, hne_neg, ?_⟩⟩
  · rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hT1, hT2,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, one_smul, add_comm]
  · rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, hT1, hT2,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, neg_one_smul, neg_sub]

end ConcreteRealizations

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
