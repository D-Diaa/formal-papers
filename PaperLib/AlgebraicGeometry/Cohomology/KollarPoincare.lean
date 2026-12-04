module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Complex.Wirtinger.Polydisc
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.LocalExactness
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Dolbeault–Grothendieck Local Exactness for `(p, q + 1)`-Forms

This module proves the Dolbeault–Grothendieck Poincaré lemma in arbitrary bidegree `(p, q + 1)`
on finite-dimensional complex manifolds, both for scalar smooth `(p, q + 1)`-forms and for smooth
`L`-valued `(p, q + 1)`-forms of a holomorphic line bundle `L`.

## Main declarations

* `AlgebraicGeometry.Kollar.localExactness_typeForms`: local `∂̄`-exactness for closed smooth
  `(p, q + 1)`-forms on an open subset of a finite-dimensional complex manifold.
* `AlgebraicGeometry.Kollar.localExactness_bundleDolbeaultForm`: local `∂̄_L`-exactness for
  closed smooth `L`-valued `(p, q + 1)`-forms on an open subset of a finite-dimensional complex
  manifold.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

/-! ### 3. Dolbeault–Grothendieck local exactness for `(p, q + 1)`-forms -/

section LocalExactness

open Finset Set Filter TauCeti
open scoped ComplexConjugate

private abbrev Cn (n : ℕ) : Type := Fin n → ℂ

private def coordMap {n : ℕ} (b : Bool) (k : Fin n) : Cn n →L[ℝ] ℂ :=
  if b then (ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ
  else (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ)

private lemma coordMap_apply {n : ℕ} (b : Bool) (k : Fin n) (v : Cn n) :
    coordMap b k v = if b then v k else conj (v k) := by cases b <;> rfl

private lemma coordMap_I_smul {n : ℕ} (b : Bool) (k : Fin n) (v : Cn n) :
    coordMap b k (Complex.I • v) = (if b then Complex.I else -Complex.I) * coordMap b k v := by
  cases b <;> simp [coordMap_apply]

private def prodCLM {n m : ℕ} (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Cn n) ℂ :=
  ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compLinearMap
    (fun r ↦ (coordMap (ε r) (σ r)).toLinearMap)).mkContinuous 1 fun v ↦ by
    rw [one_mul, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, norm_prod]
    have hstep : ∀ r : Fin m, ‖(coordMap (ε r) (σ r)).toLinearMap (v r)‖ ≤ ‖v r‖ := fun r ↦ by
      rw [ContinuousLinearMap.coe_coe, coordMap_apply]
      cases h : ε r <;> simpa using norm_le_pi_norm (v r) (σ r)
    have hprod : ∀ s : Finset (Fin m),
        ∏ r ∈ s, ‖(coordMap (ε r) (σ r)).toLinearMap (v r)‖ ≤ ∏ r ∈ s, ‖v r‖ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hstep a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    exact hprod Finset.univ

private def altBasis {n m : ℕ} (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    Cn n [⋀^Fin m]→L[ℝ] ℂ :=
  (prodCLM ε σ).alternatization

private lemma altBasis_apply {n m : ℕ} (ε : Fin m → Bool) (σ : Fin m → Fin n)
    (v : Fin m → Cn n) :
    altBasis ε σ v = ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) •
      ∏ r : Fin m, coordMap (ε r) (σ r) (v (π r)) := by
  rw [altBasis, ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Units.smul_def]
  rfl

private lemma eq_zero_of_perm_sign {n m : ℕ} {A : Type*} [AddCommGroup A] [Module ℂ A]
    (F : (Fin m → Bool) → (Fin m → Fin n) → A)
    (hperm : ∀ ε σ (π : Equiv.Perm (Fin m)), F (ε ∘ π) (σ ∘ π) = (Equiv.Perm.sign π : ℤ) • F ε σ)
    {ε : Fin m → Bool} {σ : Fin m → Fin n} {r₁ r₂ : Fin m}
    (hne : r₁ ≠ r₂) (hε : ε r₁ = ε r₂) (hσ : σ r₁ = σ r₂) : F ε σ = 0 := by
  have h1 : ε ∘ Equiv.swap r₁ r₂ = ε := funext fun r ↦ by
    by_cases h1 : r = r₁
    · subst h1; simp [hε]
    · by_cases h2 : r = r₂
      · subst h2; simp [hε]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h2 : σ ∘ Equiv.swap r₁ r₂ = σ := funext fun r ↦ by
    by_cases h1 : r = r₁
    · subst h1; simp [hσ]
    · by_cases h2 : r = r₂
      · subst h2; simp [hσ]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hp := hperm ε σ (Equiv.swap r₁ r₂)
  rw [h1, h2, Equiv.Perm.sign_swap hne] at hp
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hp
  have h2F : (2 : ℂ) • F ε σ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hp
  exact (smul_eq_zero.mp h2F).resolve_left two_ne_zero

private lemma altBasis_perm {n m : ℕ} (ε : Fin m → Bool) (σ : Fin m → Fin n)
    (τ : Equiv.Perm (Fin m)) :
    altBasis (ε ∘ τ) (σ ∘ τ) = (Equiv.Perm.sign τ : ℤ) • altBasis ε σ := by
  ext v
  simp only [altBasis_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun π ↦ ?_
  have hprod : ∏ r : Fin m, coordMap (ε (τ r)) (σ (τ r)) (v (π r)) =
      ∏ r : Fin m, coordMap (ε r) (σ r) (v ((π * τ⁻¹) r)) :=
    Fintype.prod_equiv τ _ _ fun r ↦ by simp [Equiv.Perm.mul_apply]
  have hsign : (Equiv.Perm.sign π : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (π * τ⁻¹) : ℤ) := by
    rw [map_mul, map_inv, Units.val_mul, Int.units_inv_eq_self, mul_left_comm, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, mul_one]
  simp only [Function.comp_apply, Equiv.coe_mulRight, hprod, hsign]

private lemma altBasis_alternatingDerivation {n m : ℕ} (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)).alternatingDerivation (altBasis ε σ) =
      (∑ r : Fin m, if ε r then Complex.I else -Complex.I) • altBasis ε σ := by
  ext v
  rw [ContinuousLinearMap.alternatingDerivation_apply]
  simp only [ContinuousAlternatingMap.smul_apply, altBasis_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hstep : ∑ s : Fin m,
      ∏ r : Fin m, coordMap (ε r) (σ r) (Function.update v s (Complex.I • v s) (π r)) =
      (∑ r : Fin m, if ε r then Complex.I else -Complex.I) *
        ∏ r : Fin m, coordMap (ε r) (σ r) (v (π r)) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv π.symm _ _ fun s ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π.symm s)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (π.symm s)), ← mul_assoc]
    congr 1
    · simp [Function.update_self, coordMap_I_smul]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : π r ≠ s := fun h ↦ (Finset.mem_erase.mp hr).1 (by rw [← h, π.symm_apply_apply])
      simp [Function.update_of_ne hne]
  have hsmul : ∀ s : Fin m,
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) (v s) = Complex.I • v s := fun _ ↦ rfl
  simp_rw [hsmul, zsmul_eq_mul]
  rw [← Finset.mul_sum, hstep]; ring

private def pqSign (p q : ℕ) : Fin (p + q) → Bool :=
  Fin.addCases (fun _ ↦ true) (fun _ ↦ false)

private def pqIdx {n p q : ℕ} {I J : Finset (Fin n)} (hI : #I = p) (hJ : #J = q) :
    Fin (p + q) → Fin n :=
  Fin.addCases (fun a ↦ I.orderEmbOfFin hI a) (fun b ↦ J.orderEmbOfFin hJ b)

private def basisAlt {n p q : ℕ} {I J : Finset (Fin n)} (hI : #I = p) (hJ : #J = q) :
    Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  altBasis (pqSign p q) (pqIdx hI hJ)

private lemma basisAlt_isOfType {n p q : ℕ} {I J : Finset (Fin n)} (hI : #I = p) (hJ : #J = q) :
    (basisAlt hI hJ).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q := by
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨rfl, ?_⟩
  rw [basisAlt, altBasis_alternatingDerivation]
  congr 1
  rw [Fin.sum_univ_add]
  have h1 : ∀ a : Fin p, pqSign p q (Fin.castAdd q a) = true := fun a ↦ Fin.addCases_left a
  have h2 : ∀ b : Fin q, pqSign p q (Fin.natAdd p b) = false := fun b ↦ Fin.addCases_right b
  simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private def bVec {n m : ℕ} (σ : Fin m → Fin n) (τ : Fin m → Bool) : Fin m → Cn n :=
  fun r ↦ if τ r then Complex.I • Pi.single (σ r) 1 else Pi.single (σ r) 1

private def bWt {m : ℕ} (ε τ : Fin m → Bool) : ℂ :=
  ∏ r : Fin m, if τ r then (if ε r then -Complex.I else Complex.I) else 1

private def evalSign {n m : ℕ} (α : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) : ℂ :=
  (2 : ℂ)⁻¹ ^ m * ∑ τ : Fin m → Bool, bWt ε τ * α (bVec σ τ)

private lemma evalSign_add {n m : ℕ} (α β : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    evalSign (α + β) ε σ = evalSign α ε σ + evalSign β ε σ := by
  simp [evalSign, mul_add, Finset.sum_add_distrib]

private lemma evalSign_smul {n m : ℕ} (c : ℂ) (α : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    evalSign (c • α) ε σ = c * evalSign α ε σ := by
  simp only [evalSign, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma evalSign_sub {n m : ℕ} (α β : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    evalSign (α - β) ε σ = evalSign α ε σ - evalSign β ε σ := by
  rw [sub_eq_add_neg, evalSign_add, ← neg_one_smul ℂ β, evalSign_smul]; ring

private lemma evalSign_sum {n m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Cn n [⋀^Fin m]→L[ℝ] ℂ) (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    evalSign (∑ i ∈ s, f i) ε σ = ∑ i ∈ s, evalSign (f i) ε σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalSign]
  | insert a s ha ih => rw [Finset.sum_insert ha, evalSign_add, ih, Finset.sum_insert ha]

private lemma evalSign_perm {n m : ℕ} (α : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) (π : Equiv.Perm (Fin m)) :
    evalSign α (ε ∘ π) (σ ∘ π) = (Equiv.Perm.sign π : ℤ) • evalSign α ε σ := by
  rw [evalSign, evalSign, zsmul_eq_mul, mul_left_comm ((Equiv.Perm.sign π : ℤ) : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl Bool)) _ _ fun τ ↦ ?_
  have hwt : bWt (ε ∘ π) τ = bWt ε (τ ∘ π.symm) :=
    Fintype.prod_equiv π _ _ fun r ↦ by simp
  have hvec : bVec (σ ∘ π) τ = bVec σ (τ ∘ π.symm) ∘ π := funext fun r ↦ by simp [bVec]
  have hmp : α (bVec σ (τ ∘ π.symm) ∘ π) = (Equiv.Perm.sign π : ℤ) • α (bVec σ (τ ∘ π.symm)) := by
    have h := α.map_perm (bVec σ (τ ∘ π.symm)) π
    rwa [Units.smul_def] at h
  rw [hwt, hvec, hmp, zsmul_eq_mul]
  change bWt ε (τ ∘ π.symm) * (((Equiv.Perm.sign π : ℤ) : ℂ) * α (bVec σ (τ ∘ π.symm))) =
    ((Equiv.Perm.sign π : ℤ) : ℂ) * (bWt ε (τ ∘ π.symm) * α (bVec σ (τ ∘ π.symm)))
  ring

private lemma evalSign_alternatingDerivation {n m : ℕ} (α : Cn n [⋀^Fin m]→L[ℝ] ℂ)
    (ε : Fin m → Bool) (σ : Fin m → Fin n) :
    evalSign (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)).alternatingDerivation α) ε σ =
      (∑ s : Fin m, if ε s then Complex.I else -Complex.I) * evalSign α ε σ := by
  have hsmul : ∀ (τ : Fin m → Bool) (s : Fin m),
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) (bVec σ τ s) =
        Complex.I • bVec σ τ s := fun _ _ ↦ rfl
  simp only [evalSign, ContinuousLinearMap.alternatingDerivation_apply, hsmul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs : ∑ x : Fin m → Bool,
      (∑ s : Fin m, if ε s then Complex.I else -Complex.I) *
        (2⁻¹ ^ m * (bWt ε x * α (bVec σ x))) =
      ∑ s : Fin m, ∑ x : Fin m → Bool,
        (if ε s then Complex.I else -Complex.I) * (2⁻¹ ^ m * (bWt ε x * α (bVec σ x))) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let bnot : Bool ≃ Bool := ⟨(! ·), (! ·), Bool.not_not, Bool.not_not⟩
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Equiv.piCongrRight fun r ↦ if r = s then bnot else Equiv.refl Bool
  refine Fintype.sum_equiv flip _ _ fun τ ↦ ?_
  have hfs : flip τ s = !τ s := by simp [flip, bnot]
  have hfne : ∀ r, r ≠ s → flip τ r = τ r := fun r hr ↦ by simp [flip, hr]
  have hwt : bWt ε τ = (if τ s then (if ε s then -Complex.I else Complex.I) else 1) *
      ∏ r ∈ Finset.univ.erase s,
        (if flip τ r then (if ε r then -Complex.I else Complex.I) else 1) := by
    rw [bWt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    congr 1; exact Finset.prod_congr rfl fun r hr ↦ by rw [hfne r (Finset.mem_erase.mp hr).1]
  have hwt' : bWt ε (flip τ) = (if !τ s then (if ε s then -Complex.I else Complex.I) else 1) *
      ∏ r ∈ Finset.univ.erase s,
        (if flip τ r then (if ε r then -Complex.I else Complex.I) else 1) := by
    rw [bWt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), hfs]
  cases hτs : τ s
  · have hupd : Function.update (bVec σ τ) s (Complex.I • bVec σ τ s) = bVec σ (flip τ) :=
      funext fun r ↦ by
        by_cases hr : r = s
        · subst hr; simp [bVec, hτs, hfs]
        · simp [bVec, hr, hfne r hr]
    rw [hupd, hwt, hwt', hτs]
    cases ε s <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · have hneg : Complex.I • (Complex.I • Pi.single (σ s) (1 : ℂ)) =
        (-1 : ℝ) • Pi.single (σ s) (1 : ℂ) := by
      rw [smul_smul, Complex.I_mul_I]; ext j; simp [Pi.single_apply]
    have hupd : Function.update (bVec σ τ) s (Complex.I • bVec σ τ s) =
        Function.update (bVec σ (flip τ)) s ((-1 : ℝ) • Pi.single (σ s) (1 : ℂ)) := by
      funext r; by_cases hr : r = s
      · subst hr; simp [bVec, hτs, hneg]
      · simp [bVec, hr, hfne r hr]
    have hself : Function.update (bVec σ (flip τ)) s (Pi.single (σ s) (1 : ℂ)) =
        bVec σ (flip τ) := funext fun r ↦ by
      by_cases hr : r = s
      · subst hr; simp [bVec, hfs, hτs]
      · simp [hr]
    rw [hupd, α.map_update_smul, hself, hwt, hwt', hτs]; cases ε s <;> simp <;> ring

private lemma evalSign_eq_zero_of_isOfType {n p q : ℕ} {α : Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q)
    {ε : Fin (p + q) → Bool} (hcard : #(Finset.univ.filter fun r ↦ ε r = true) ≠ p)
    (σ : Fin (p + q) → Fin n) : evalSign α ε σ = 0 := by
  have h1 := congrArg (fun β ↦ evalSign β ε σ) hα.alternatingDerivation_eq
  rw [evalSign_alternatingDerivation, evalSign_smul] at h1
  set a := #(Finset.univ.filter fun r ↦ ε r = true)
  set b := #(Finset.univ.filter fun r ↦ ε r = false)
  have hab : a + b = p + q := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun r _ ht hf ↦ by
      rw [ht] at hf; cases hf)]
    have hu : (Finset.univ.filter fun r : Fin (p + q) ↦ ε r = true) ∪
        (Finset.univ.filter fun r : Fin (p + q) ↦ ε r = false) = Finset.univ := by
      ext r; cases ε r <;> simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ s : Fin (p + q), if ε s then Complex.I else -Complex.I) =
      ((a : ℂ) - b) * Complex.I := by
    have hs : ∀ s : Fin (p + q), (if ε s then Complex.I else -Complex.I) =
        (if ε s = true then Complex.I else 0) + (if ε s = false then -Complex.I else 0) :=
      fun s ↦ by cases ε s <;> simp
    simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum] at h1
  have hne : ((a : ℂ) - b) * Complex.I ≠ ((p : ℂ) - q) * Complex.I := fun heq ↦ by
    have h2 : (a : ℂ) - b = (p : ℂ) - q := mul_right_cancel₀ Complex.I_ne_zero heq
    have h3 : (a : ℂ) + b = (p : ℂ) + q := by exact_mod_cast hab
    exact hcard (Nat.cast_injective (mul_left_cancel₀ (two_ne_zero (α := ℂ))
      (by linear_combination h2 + h3)))
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (by rw [mul_zero]; linear_combination h1)

private lemma apply_eq_sum_evalSign {n m : ℕ} (α : Cn n [⋀^Fin m]→L[ℝ] ℂ) (v : Fin m → Cn n) :
    α v = ∑ ε : Fin m → Bool, ∑ σ : Fin m → Fin n,
      evalSign α ε σ * ∏ r : Fin m, coordMap (ε r) (σ r) (v r) := by
  have hv : v = fun r ↦ ∑ x : Fin n × Bool,
      (if x.2 then (v r x.1).im else (v r x.1).re) •
        (if x.2 then Complex.I • Pi.single x.1 (1 : ℂ) else Pi.single x.1 1) := by
    funext r k
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Bool.false_eq_true,
      ite_true, ite_false, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Complex.real_smul,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [add_comm]
    exact (Complex.re_add_im (v r k)).symm
  have hα : α v = ∑ f : Fin m → Fin n × Bool,
      (∏ r : Fin m, (if (f r).2 then (v r (f r).1).im else (v r (f r).1).re)) •
        α (fun r ↦ if (f r).2 then Complex.I • Pi.single (f r).1 (1 : ℂ)
          else Pi.single (f r).1 1) := by
    change α.toContinuousMultilinearMap v = _
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin n × Bool))) =
        Finset.univ := by ext f; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact α.toContinuousMultilinearMap.map_smul_univ
      (fun r ↦ if (f r).2 then (v r (f r).1).im else (v r (f r).1).re)
      (fun r ↦ if (f r).2 then Complex.I • Pi.single (f r).1 (1 : ℂ) else Pi.single (f r).1 1)
  rw [hα]
  have hrhs : ∑ ε : Fin m → Bool, ∑ σ : Fin m → Fin n,
      evalSign α ε σ * ∏ r : Fin m, coordMap (ε r) (σ r) (v r) =
      ∑ σ : Fin m → Fin n, ∑ τ : Fin m → Bool,
        (∏ r : Fin m, if τ r then (v r (σ r)).im else (v r (σ r)).re) • α (bVec σ τ) := by
    simp only [evalSign, bWt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hfac : ∑ ε : Fin m → Bool, (2 : ℂ)⁻¹ ^ m *
        ((∏ r : Fin m, if τ r then (if ε r then -Complex.I else Complex.I) else 1) *
          α (bVec σ τ)) * ∏ r : Fin m, coordMap (ε r) (σ r) (v r) =
        (∏ r : Fin m, ∑ b : Bool, (2 : ℂ)⁻¹ *
          (if τ r then (if b then -Complex.I else Complex.I) else 1) * coordMap b (σ r) (v r)) *
          α (bVec σ τ) := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hfac, Complex.real_smul]; congr 1; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, coordMap_apply, coordMap_apply]
    cases τ r
    · simp only [Bool.false_eq_true, ite_true, ite_false, mul_one]
      have hre := Complex.add_conj (v r (σ r))
      push_cast at hre
      linear_combination (2 : ℂ)⁻¹ * hre
    · simp only [Bool.false_eq_true, ite_true, ite_false]
      have him := Complex.sub_conj (v r (σ r))
      push_cast at him
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (2 : ℂ)⁻¹ * (-Complex.I) * him - (v r (σ r)).im * hI
  rw [hrhs, ← Fintype.sum_prod_type']
  let e : (Fin m → Fin n × Bool) ≃ (Fin m → Fin n) × (Fin m → Bool) :=
    ⟨fun f ↦ (fun r ↦ (f r).1, fun r ↦ (f r).2), fun p r ↦ (p.1 r, p.2 r),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  rfl

private lemma evalSign_altBasis {n m : ℕ} (ε ε' : Fin m → Bool) (σ σ' : Fin m → Fin n) :
    evalSign (altBasis ε σ) ε' σ' =
      ∑ π : Equiv.Perm (Fin m),
        if ∀ r : Fin m, ε r = ε' (π r) ∧ σ r = σ' (π r) then (Equiv.Perm.sign π : ℂ) else 0 := by
  simp only [evalSign, altBasis_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hfac : ∑ τ : Fin m → Bool, (2 : ℂ)⁻¹ ^ m * (bWt ε' τ *
      ((Equiv.Perm.sign π : ℤ) • ∏ r : Fin m, coordMap (ε r) (σ r) (bVec σ' τ (π r)))) =
      (Equiv.Perm.sign π : ℂ) * ∏ r : Fin m, ∑ b : Bool, (2 : ℂ)⁻¹ *
        (if b then (if ε' (π r) then -Complex.I else Complex.I) else 1) *
          coordMap (ε r) (σ r) (if b then Complex.I • Pi.single (σ' (π r)) 1
            else Pi.single (σ' (π r)) 1) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl Bool)) _ _ fun τ ↦ ?_
    have hwt : bWt ε' τ = ∏ r : Fin m,
        (if τ (π r) then (if ε' (π r) then -Complex.I else Complex.I) else 1) :=
      (Fintype.prod_equiv π _ _ fun _ ↦ rfl).symm
    simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply,
      hwt, bVec, zsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [hfac]
  have hterm : ∀ r : Fin m, (∑ b : Bool, (2 : ℂ)⁻¹ *
      (if b then (if ε' (π r) then -Complex.I else Complex.I) else 1) *
        coordMap (ε r) (σ r) (if b then Complex.I • Pi.single (σ' (π r)) 1
          else Pi.single (σ' (π r)) 1)) =
      if ε r = ε' (π r) ∧ σ r = σ' (π r) then (1 : ℂ) else 0 := fun r ↦ by
    rw [Fintype.sum_bool]
    by_cases hσ : σ r = σ' (π r)
    · rw [hσ]; cases ε r <;> cases ε' (π r) <;>
        simp [coordMap_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
    · cases ε r <;> simp [coordMap_apply, hσ]
  simp_rw [hterm]
  by_cases h : ∀ r : Fin m, ε r = ε' (π r) ∧ σ r = σ' (π r)
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨r₀, hr₀⟩ := h
    have hr0' : ¬(ε r₀ = ε' (π r₀) ∧ σ r₀ = σ' (π r₀)) := fun hc ↦ hr₀ hc.1 hc.2
    have hzero : ∏ r : Fin m, (if ε r = ε' (π r) ∧ σ r = σ' (π r) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr0'])
    rw [hzero, mul_zero]

private lemma evalSign_basisAlt {n p q : ℕ} {I I' J J' : Finset (Fin n)}
    (hI : #I = p) (hJ : #J = q) (hI' : #I' = p) (hJ' : #J' = q) :
    evalSign (basisAlt hI hJ) (pqSign p q) (pqIdx hI' hJ') = if I = I' ∧ J = J' then 1 else 0 := by
  rw [basisAlt, evalSign_altBasis]
  have hcond : ∀ π : Equiv.Perm (Fin (p + q)),
      (∀ r, pqSign p q r = pqSign p q (π r) ∧ pqIdx hI hJ r = pqIdx hI' hJ' (π r)) ↔
      (I = I' ∧ J = J') ∧ π = 1 := fun π ↦ by
    constructor
    · intro h
      have hIsub : I ⊆ I' := fun x hx ↦ by
        obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin I hI).symm ▸ (Finset.mem_coe.mpr hx)
        have h1 := h (Fin.castAdd q a)
        simp only [pqSign, Fin.addCases_left] at h1
        refine Fin.addCases (motive := fun r ↦ true = pqSign p q r →
            pqIdx hI hJ (Fin.castAdd q a) = pqIdx hI' hJ' r → _ ∈ I')
          (fun a' _ heq ↦ by
            simp only [pqIdx, Fin.addCases_left] at heq
            rw [heq]; exact Finset.orderEmbOfFin_mem I' hI' a')
          (fun b' hb _ ↦ by simp [pqSign] at hb) (π (Fin.castAdd q a)) h1.1 h1.2
      have hJsub : J ⊆ J' := fun x hx ↦ by
        obtain ⟨b, rfl⟩ := (Finset.range_orderEmbOfFin J hJ).symm ▸ (Finset.mem_coe.mpr hx)
        have h1 := h (Fin.natAdd p b)
        simp only [pqSign, Fin.addCases_right] at h1
        refine Fin.addCases (motive := fun r ↦ false = pqSign p q r →
            pqIdx hI hJ (Fin.natAdd p b) = pqIdx hI' hJ' r → _ ∈ J')
          (fun a' ha _ ↦ by simp [pqSign] at ha)
          (fun b' _ heq ↦ by
            simp only [pqIdx, Fin.addCases_right] at heq
            rw [heq]; exact Finset.orderEmbOfFin_mem J' hJ' b')
          (π (Fin.natAdd p b)) h1.1 h1.2
      have hIe : I = I' := Finset.eq_of_subset_of_card_le hIsub (by rw [hI, hI'])
      have hJe : J = J' := Finset.eq_of_subset_of_card_le hJsub (by rw [hJ, hJ'])
      subst hIe; subst hJe
      refine ⟨⟨rfl, rfl⟩, Equiv.ext fun r ↦ ?_⟩
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
      · have h1 := h (Fin.castAdd q a); simp only [pqSign, Fin.addCases_left] at h1
        refine Fin.addCases (motive := fun s ↦ true = pqSign p q s →
            pqIdx hI hJ (Fin.castAdd q a) = pqIdx hI hJ s → s = Fin.castAdd q a)
          (fun a' _ heq ↦ by
            simp only [pqIdx, Fin.addCases_left] at heq
            exact congrArg (Fin.castAdd q) ((I.orderEmbOfFin hI).injective heq).symm)
          (fun b' hb _ ↦ by simp [pqSign] at hb) (π (Fin.castAdd q a)) h1.1 h1.2
      · have h1 := h (Fin.natAdd p b); simp only [pqSign, Fin.addCases_right] at h1
        refine Fin.addCases (motive := fun s ↦ false = pqSign p q s →
            pqIdx hI hJ (Fin.natAdd p b) = pqIdx hI hJ s → s = Fin.natAdd p b)
          (fun a' ha _ ↦ by simp [pqSign] at ha)
          (fun b' _ heq ↦ by
            simp only [pqIdx, Fin.addCases_right] at heq
            exact congrArg (Fin.natAdd p) ((J.orderEmbOfFin hJ).injective heq).symm)
          (π (Fin.natAdd p b)) h1.1 h1.2
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩ r; exact ⟨rfl, rfl⟩
  simp_rw [hcond]
  by_cases hIJ : I = I' ∧ J = J'
  · simp [hIJ]
  · simp [hIJ]

private lemma eq_zero_of_evalSign_pq_eq_zero {n p q : ℕ} {α : Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q)
    (hz : ∀ (I : {I : Finset (Fin n) // #I = p}) (J : {J : Finset (Fin n) // #J = q}),
      evalSign α (pqSign p q) (pqIdx I.2 J.2) = 0) : α = 0 := by
  classical
  ext v
  rw [apply_eq_sum_evalSign]
  change _ = (0 : ℂ)
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 : evalSign α ε σ = 0 by rw [h0, zero_mul]
  by_cases hc : #(Finset.univ.filter fun r : Fin (p + q) ↦ ε r = true) = p
  · set T := Finset.univ.filter fun r : Fin (p + q) ↦ ε r = true
    set F := Finset.univ.filter fun r : Fin (p + q) ↦ ε r = false
    have hFc : #F = q := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (p + q))))
        (fun r ↦ ε r = true)
      have hF : Finset.univ.filter (fun r : Fin (p + q) ↦ ¬ε r = true) = F := by ext r; simp [F]
      rw [hF, Finset.card_univ, Fintype.card_fin] at h
      have hT : #(Finset.univ.filter fun r : Fin (p + q) ↦ ε r = true) = p := hc
      omega
    let fτ : Fin (p + q) → Fin (p + q) :=
      Fin.addCases (fun a ↦ T.orderEmbOfFin hc a) (fun b ↦ F.orderEmbOfFin hFc b)
    have hfτ_inj : Function.Injective fτ := fun r₁ r₂ h ↦ by
      refine Fin.addCases (motive := fun r₁ ↦ fτ r₁ = fτ r₂ → r₁ = r₂) (fun a₁ h ↦ ?_)
        (fun b₁ h ↦ ?_) r₁ h
      · refine Fin.addCases (motive := fun r₂ ↦ fτ (Fin.castAdd q a₁) = fτ r₂ →
            Fin.castAdd q a₁ = r₂) (fun a₂ h ↦ ?_) (fun b₂ h ↦ ?_) r₂ h
        · simp only [fτ, Fin.addCases_left] at h
          exact congrArg (Fin.castAdd q) ((T.orderEmbOfFin hc).injective h)
        · exfalso
          simp only [fτ, Fin.addCases_left, Fin.addCases_right] at h
          have hm1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T hc a₁)).2
          have hm2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F hFc b₂)).2
          rw [h] at hm1
          exact (by decide : true ≠ false) (hm1.symm.trans hm2)
      · refine Fin.addCases (motive := fun r₂ ↦ fτ (Fin.natAdd p b₁) = fτ r₂ →
            Fin.natAdd p b₁ = r₂) (fun a₂ h ↦ ?_) (fun b₂ h ↦ ?_) r₂ h
        · exfalso
          simp only [fτ, Fin.addCases_left, Fin.addCases_right] at h
          have hm1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F hFc b₁)).2
          have hm2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T hc a₂)).2
          rw [h] at hm1
          exact (by decide : false ≠ true) (hm1.symm.trans hm2)
        · simp only [fτ, Fin.addCases_right] at h
          exact congrArg (Fin.natAdd p) ((F.orderEmbOfFin hFc).injective h)
    let τ : Equiv.Perm (Fin (p + q)) :=
      Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
    have hετ : ε ∘ τ = pqSign p q := funext fun r ↦ by
      change ε (fτ r) = pqSign p q r
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
      · simp only [fτ, pqSign, Fin.addCases_left]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T hc a)).2
      · simp only [fτ, pqSign, Fin.addCases_right]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F hFc b)).2
    have h1 := evalSign_perm α ε σ τ; rw [hετ] at h1
    suffices h2 : evalSign α (pqSign p q) (σ ∘ τ) = 0 by
      rw [h2, zsmul_eq_mul] at h1
      have hne : ((Equiv.Perm.sign τ : ℤ) : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign τ))
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
    set σ' := σ ∘ τ
    by_cases hIinj : Function.Injective (fun i : Fin p ↦ σ' (Fin.castAdd q i))
    · by_cases hJinj : Function.Injective (fun j : Fin q ↦ σ' (Fin.natAdd p j))
      · set I := Finset.univ.image (fun i : Fin p ↦ σ' (Fin.castAdd q i))
        set J := Finset.univ.image (fun j : Fin q ↦ σ' (Fin.natAdd p j))
        have hIc : #I = p := by rw [Finset.card_image_of_injective _ hIinj, Finset.card_fin]
        have hJc : #J = q := by rw [Finset.card_image_of_injective _ hJinj, Finset.card_fin]
        have hIemb (i : Fin p) : ∃ i' : Fin p, σ' (Fin.castAdd q i') = I.orderEmbOfFin hIc i := by
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem I hIc i)
          exact ⟨i', hi'⟩
        have hJemb (j : Fin q) : ∃ j' : Fin q, σ' (Fin.natAdd p j') = J.orderEmbOfFin hJc j := by
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem J hJc j)
          exact ⟨j', hj'⟩
        let fπ : Fin (p + q) → Fin (p + q) :=
          Fin.addCases (fun a ↦ Fin.castAdd q (hIemb a).choose)
            (fun b ↦ Fin.natAdd p (hJemb b).choose)
        have hfπ_inj : Function.Injective fπ := fun r₁ r₂ h ↦ by
          refine Fin.addCases (motive := fun r₁ ↦ fπ r₁ = fπ r₂ → r₁ = r₂) (fun a₁ h ↦ ?_)
            (fun b₁ h ↦ ?_) r₁ h
          · refine Fin.addCases (motive := fun r₂ ↦ fπ (Fin.castAdd q a₁) = fπ r₂ →
                Fin.castAdd q a₁ = r₂) (fun a₂ h ↦ ?_) (fun b₂ h ↦ ?_) r₂ h
            · simp only [fπ, Fin.addCases_left] at h
              have hc1 := Fin.castAdd_injective p q h
              have hval : I.orderEmbOfFin hIc a₁ = I.orderEmbOfFin hIc a₂ := by
                rw [← (hIemb a₁).choose_spec, ← (hIemb a₂).choose_spec, hc1]
              exact congrArg (Fin.castAdd q) ((I.orderEmbOfFin hIc).injective hval)
            · exfalso; simp only [fπ, Fin.addCases_left, Fin.addCases_right] at h
              have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
          · refine Fin.addCases (motive := fun r₂ ↦ fπ (Fin.natAdd p b₁) = fπ r₂ →
                Fin.natAdd p b₁ = r₂) (fun a₂ h ↦ ?_) (fun b₂ h ↦ ?_) r₂ h
            · exfalso; simp only [fπ, Fin.addCases_left, Fin.addCases_right] at h
              have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            · simp only [fπ, Fin.addCases_right] at h
              have hc1 := Fin.natAdd_injective q p h
              have hval : J.orderEmbOfFin hJc b₁ = J.orderEmbOfFin hJc b₂ := by
                rw [← (hJemb b₁).choose_spec, ← (hJemb b₂).choose_spec, hc1]
              exact congrArg (Fin.natAdd p) ((J.orderEmbOfFin hJc).injective hval)
        let π : Equiv.Perm (Fin (p + q)) :=
          Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
        have hπ1 : pqSign p q ∘ π = pqSign p q := funext fun r ↦ by
          change pqSign p q (fπ r) = pqSign p q r
          refine Fin.addCases (fun a ↦ by simp [fπ, pqSign]) (fun b ↦ by simp [fπ, pqSign]) r
        have hπ2 : σ' ∘ π = pqIdx hIc hJc := funext fun r ↦ by
          change σ' (fπ r) = pqIdx hIc hJc r
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
          · simp only [fπ, pqIdx, Fin.addCases_left]; exact (hIemb a).choose_spec
          · simp only [fπ, pqIdx, Fin.addCases_right]; exact (hJemb b).choose_spec
        have h2 := evalSign_perm α (pqSign p q) σ' π
        rw [hπ1, hπ2, hz ⟨I, hIc⟩ ⟨J, hJc⟩, zsmul_eq_mul] at h2
        have hne : ((Equiv.Perm.sign π : ℤ) : ℂ) ≠ 0 :=
          Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign π))
        exact (mul_eq_zero.mp h2.symm).resolve_left hne
      · simp only [Function.Injective, not_forall] at hJinj
        obtain ⟨j₁, j₂, heq, hne⟩ := hJinj
        exact eq_zero_of_perm_sign (evalSign α) (evalSign_perm α)
          (fun h ↦ hne (Fin.natAdd_injective q p h)) (by simp [pqSign]) heq
    · simp only [Function.Injective, not_forall] at hIinj
      obtain ⟨i₁, i₂, heq, hne⟩ := hIinj
      exact eq_zero_of_perm_sign (evalSign α) (evalSign_perm α)
        (fun h ↦ hne (Fin.castAdd_injective p q h)) (by simp [pqSign]) heq
  · exact evalSign_eq_zero_of_isOfType hα hc σ

private def atPt {n k : ℕ} (φ : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ k) (z : Cn n) :
    Cn n [⋀^Fin k]→L[ℝ] ℂ :=
  φ.1 z

private lemma isOfType_atPt {n k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Cn n) (Cn n)) p q) (z : Cn n) :
    (atPt φ z).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q := by
  have h := hφ.apply z
  rw [toEndomorphism_ofComplexManifold] at h
  exact h

private lemma card_filter_pqSign (p q : ℕ) :
    #(Finset.univ.filter fun r : Fin (p + q) ↦ pqSign p q r = true) = p := by
  have h : Finset.univ.filter (fun r : Fin (p + q) ↦ pqSign p q r = true) =
      Finset.univ.image (Fin.castAdd q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine Fin.addCases (fun a ↦ by simp [pqSign]) (fun b ↦ ?_) r
    simp only [pqSign, Fin.addCases_right, Bool.false_eq_true, false_iff, not_exists]
    intro a h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  rw [h, Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_fin]

private lemma evalSign_eq_zero_of_isOfType_eq {n m p' q' : ℕ} (hm : p' + q' = m)
    {α : Cn n [⋀^Fin m]→L[ℝ] ℂ}
    (hα : α.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p' q')
    {ε : Fin m → Bool} {σ : Fin m → Fin n}
    (hc : #(Finset.univ.filter fun r : Fin m ↦ ε r = true) ≠ p') :
    evalSign α ε σ = 0 := by
  subst hm
  exact evalSign_eq_zero_of_isOfType hα hc σ

private lemma evalSign_typeProjection_self {n p q : ℕ} (β : Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ)
    (σ : Fin (p + q) → Fin n) :
    evalSign (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)).typeProjection p q β)
      (pqSign p q) σ = evalSign β (pqSign p q) σ := by
  let J : Cn n →L[ℝ] Cn n := (Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)
  have hJ2 : ∀ v : Cn n, J (J v) = -v := fun v ↦ by simp [J, smul_smul]
  conv_rhs => rw [← ContinuousLinearMap.sum_typeProjection J β]
  rw [evalSign_sum, Finset.sum_eq_single (p, q)]
  · intro pq hpq hne
    have hpq' : pq.1 + pq.2 = p + q := Finset.mem_antidiagonal.mp hpq
    have hp1 : pq.1 ≠ p := fun h ↦ hne (Prod.ext h (by omega))
    exact evalSign_eq_zero_of_isOfType_eq hpq'
      (ContinuousLinearMap.isOfType_typeProjection hJ2 hpq' β)
      (by rw [card_filter_pqSign]; exact hp1.symm)
  · intro hpq
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : p + q = p + q)) hpq

private lemma evalSign_extDeriv {n m : ℕ} {Θ : Cn n → Cn n [⋀^Fin m]→L[ℝ] ℂ} {z : Cn n}
    (hΘ : DifferentiableAt ℝ Θ z) (ε : Fin (m + 1) → Bool) (σ : Fin (m + 1) → Fin n) :
    evalSign (extDeriv Θ z) ε σ =
      ∑ r : Fin (m + 1), (-1 : ℂ) ^ (r : ℕ) * ((2⁻¹ : ℂ) *
        (fderiv ℝ (fun y ↦ evalSign (Θ y) (r.removeNth ε) (r.removeNth σ)) z (Pi.single (σ r) 1) +
          (if ε r then -Complex.I else Complex.I) *
            fderiv ℝ (fun y ↦ evalSign (Θ y) (r.removeNth ε) (r.removeNth σ)) z
              (Complex.I • Pi.single (σ r) 1))) := by
  have hfd_es (r : Fin (m + 1)) (w : Cn n) :
      fderiv ℝ (fun y ↦ evalSign (Θ y) (r.removeNth ε) (r.removeNth σ)) z w =
        (2⁻¹ : ℂ) ^ m * ∑ τ' : Fin m → Bool, bWt (r.removeNth ε) τ' *
          fderiv ℝ (fun y ↦ Θ y (bVec (r.removeNth σ) τ')) z w := by
    have hdiff (τ' : Fin m → Bool) : DifferentiableAt ℝ (fun y ↦ Θ y (bVec (r.removeNth σ) τ')) z :=
      (ContinuousAlternatingMap.apply ℝ (Cn n) ℂ (bVec (r.removeNth σ) τ')).differentiableAt.comp
        z hΘ
    have hhas : HasFDerivAt (fun y ↦ evalSign (Θ y) (r.removeNth ε) (r.removeNth σ))
        (((2⁻¹ : ℂ) ^ m) • ∑ τ' : Fin m → Bool, bWt (r.removeNth ε) τ' •
          fderiv ℝ (fun y ↦ Θ y (bVec (r.removeNth σ) τ')) z) z :=
      (HasFDerivAt.fun_sum fun τ' _ ↦
        ((hdiff τ').hasFDerivAt).fun_const_smul (bWt (r.removeNth ε) τ')).fun_const_smul
        ((2⁻¹ : ℂ) ^ m)
    rw [hhas.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  conv_lhs => simp only [evalSign]
  simp_rw [extDeriv_apply hΘ]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hfd_es r, hfd_es r]
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ Bool) r
  rw [← Fintype.sum_equiv e (fun p ↦ (2⁻¹ : ℂ) ^ (m + 1) *
    (bWt ε (e p) * ((-1 : ℂ) ^ (r : ℕ) *
      fderiv ℝ (fun y ↦ Θ y (r.removeNth (bVec σ (e p)))) z (bVec σ (e p) r)))) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm (b : Bool) (τ' : Fin m → Bool) :
      (2⁻¹ : ℂ) ^ (m + 1) * (bWt ε (e (b, τ')) * ((-1 : ℂ) ^ (r : ℕ) *
        fderiv ℝ (fun y ↦ Θ y (r.removeNth (bVec σ (e (b, τ'))))) z (bVec σ (e (b, τ')) r))) =
      (-1 : ℂ) ^ (r : ℕ) *
        ((2⁻¹ : ℂ) * ((if b then (if ε r then -Complex.I else Complex.I) else 1) *
        ((2⁻¹ : ℂ) ^ m * (bWt (r.removeNth ε) τ' *
          fderiv ℝ (fun y ↦ Θ y (bVec (r.removeNth σ) τ')) z
            (if b then Complex.I • Pi.single (σ r) 1 else Pi.single (σ r) 1))))) := by
    have hbwt : bWt ε (e (b, τ')) =
        (if b then (if ε r then -Complex.I else Complex.I) else 1) * bWt (r.removeNth ε) τ' := by
      simp only [bWt, e, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succAbove _ r, Fin.insertNth_apply_same]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.removeNth, Fin.insertNth_apply_succAbove]
      by_cases h1 : τ' j = true <;> by_cases h2 : ε (r.succAbove j) = true <;> simp [h1, h2]
    have hbv : bVec σ (e (b, τ')) r =
        if b then Complex.I • Pi.single (σ r) 1 else Pi.single (σ r) 1 := by
      simp [bVec, e, Fin.insertNthEquiv]
    have hrem : r.removeNth (bVec σ (e (b, τ'))) = bVec (r.removeNth σ) τ' := funext fun j ↦ by
      simp [bVec, Fin.removeNth, e, Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
    rw [hbwt, hbv, hrem, pow_succ']; ring
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul]
  ring

private lemma conjWirtingerDeriv_pi_apply {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] {g : V → ι → ℂ} {x : V} (hg : DifferentiableAt ℝ g x) (i : ι) (v : V) :
    (conjWirtingerDeriv g x v) i = conjWirtingerDeriv (fun y ↦ g y i) x v := by
  have hfd (w : V) : (fderiv ℝ g x w) i = fderiv ℝ (fun y ↦ g y i) x w := by
    have hcomp :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt.comp x
        hg.hasFDerivAt).fderiv
    exact congrArg (fun L : V →L[ℝ] ℂ ↦ L w) hcomp.symm
  simp only [conjWirtingerDeriv_apply, Pi.smul_apply, Pi.add_apply, hfd]

private lemma conjWirtingerDeriv_congr {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f g : V → W} {x : V} (h : f =ᶠ[𝓝 x] g) :
    conjWirtingerDeriv f x = conjWirtingerDeriv g x := by
  ext v; simp only [conjWirtingerDeriv_apply, h.fderiv_eq]

private lemma evalSign_delBar_eq_delBarCoeff {n p q : ℕ}
    (η : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + q))
    (hη : η.IsOfType (ofComplexManifold (Cn n) (Cn n)) p q)
    {I K : Finset (Fin n)} (hI : #I = p) (hK : #K = q + 1) (z : Cn n) :
    evalSign (atPt ((ofComplexManifold (Cn n) (Cn n)).delBar η) z)
      (pqSign p (q + 1)) (pqIdx (p := p) (q := q + 1) hI hK) =
      (-1 : ℂ) ^ p * TauCeti.delBarCoeff
        (fun J y ↦ if hJ : #J = q then evalSign (atPt η y) (pqSign p q) (pqIdx hI hJ) else 0)
          K z := by
  have hd : ContDiff ℝ ∞ (fun y : Cn n ↦ atPt η y) := isSmoothForm_modelSpace_iff.1 η.isSmoothForm
  have hδ : atPt ((ofComplexManifold (Cn n) (Cn n)).delBar η) z =
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)).typeProjection p (q + 1)
        (extDeriv (fun y : Cn n ↦ atPt η y) z) := by
    have h1 := congrFun (congrArg Subtype.val hη.delBar_eq) z
    have h2 : atPt ((ofComplexManifold (Cn n) (Cn n)).typeProjection p (q + 1)
        (mextDerivₗ 𝓘(ℝ, Cn n) (p + q) η)) z =
        ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)).typeProjection p (q + 1)
          (atPt (mextDerivₗ 𝓘(ℝ, Cn n) (p + q) η) z) := by
      have htp := congrFun (SmoothAlmostComplexStructure.coe_typeProjection
        (ofComplexManifold (Cn n) (Cn n)) p (q + 1) (mextDerivₗ 𝓘(ℝ, Cn n) (p + q) η)) z
      exact htp.trans (congrArg (fun A : Cn n →L[ℝ] Cn n ↦ A.typeProjection p (q + 1) _)
        (toEndomorphism_ofComplexManifold z))
    have hflat : atPt (mextDerivₗ 𝓘(ℝ, Cn n) (p + q) η) z =
        extDeriv (fun y : Cn n ↦ atPt η y) z := by
      have h := mextDeriv_eq_extDeriv η.1 z; rw [← mextDerivₗ_apply] at h; exact h
    exact h1.trans (h2.trans (congrArg _ hflat))
  rw [hδ, evalSign_typeProjection_self, evalSign_extDeriv (hd.differentiable (by simp) z)]
  change (∑ r : Fin (p + (q + 1)), _) = _
  rw [Fin.sum_univ_add]
  have hzero : ∑ i : Fin p, (-1 : ℂ) ^ ((Fin.castAdd (q + 1) i : Fin (p + (q + 1))) : ℕ) *
      ((2⁻¹ : ℂ) * (fderiv ℝ (fun y ↦ evalSign (atPt η y)
          ((Fin.castAdd (q + 1) i).removeNth (pqSign p (q + 1)))
          ((Fin.castAdd (q + 1) i).removeNth (pqIdx (p := p) (q := q + 1) hI hK))) z
            (Pi.single (pqIdx (p := p) (q := q + 1) hI hK (Fin.castAdd (q + 1) i)) 1) +
        (if pqSign p (q + 1) (Fin.castAdd (q + 1) i) then -Complex.I else Complex.I) *
          fderiv ℝ (fun y ↦ evalSign (atPt η y)
            ((Fin.castAdd (q + 1) i).removeNth (pqSign p (q + 1)))
            ((Fin.castAdd (q + 1) i).removeNth (pqIdx (p := p) (q := q + 1) hI hK))) z
              (Complex.I • Pi.single (pqIdx (p := p) (q := q + 1) hI hK
                (Fin.castAdd (q + 1) i)) 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfn : (fun y ↦ evalSign (atPt η y)
        ((Fin.castAdd (q + 1) i).removeNth (pqSign p (q + 1)))
        ((Fin.castAdd (q + 1) i).removeNth (pqIdx (p := p) (q := q + 1) hI hK))) = 0 :=
      funext fun y ↦ by
      have hpqs_dec (r : Fin (p + (q + 1))) : pqSign p (q + 1) r = decide (r.1 < p) :=
        Fin.addCases (fun a ↦ by simp [pqSign, a.2]) (fun b ↦ by simp [pqSign]) r
      refine evalSign_eq_zero_of_isOfType (isOfType_atPt hη y) ?_ _
      have hfilt : (Finset.univ.filter fun j : Fin (p + q) ↦
            (Fin.castAdd (q + 1) i).removeNth (pqSign p (q + 1)) j = true) =
          Finset.univ.filter fun j : Fin (p + q) ↦ j.1 < p - 1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.removeNth, hpqs_dec,
          decide_eq_true_eq, Fin.succAbove]
        split_ifs with hlt <;> simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_castSucc,
          Fin.val_succ] at hlt ⊢ <;> omega
      rw [hfilt]
      have hcard : #(Finset.univ.filter fun j : Fin (p + q) ↦ j.1 < p - 1) = p - 1 := by
        let emb : Fin (p - 1) → Fin (p + q) := fun m ↦ ⟨m.1, by omega⟩
        have hemb : Function.Injective emb := fun _ _ h ↦
          Fin.ext (congrArg (Fin.val (n := p + q)) h)
        have h : (Finset.univ.filter fun j : Fin (p + q) ↦ j.1 < p - 1) =
            Finset.univ.image emb := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ by subst hm; exact m.2⟩
        rw [h, Finset.card_image_of_injective _ hemb, Finset.card_fin]
      have hp : 0 < p := Fin.pos i
      rw [hcard]; omega
    rw [hfn, show (0 : Cn n → ℂ) = Function.const _ 0 from rfl, fderiv_const]; simp
  rw [hzero, zero_add, TauCeti.delBarCoeff_def, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ ↦ K.orderEmbOfFin hK a) (fun a _ ↦ Finset.orderEmbOfFin_mem K hK a)
    (fun _ _ _ _ h ↦ (K.orderEmbOfFin hK).injective h)
    (fun k hk ↦ by
      have : k ∈ Set.range (K.orderEmbOfFin hK) := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨a, ha⟩ := this; exact ⟨a, Finset.mem_univ _, ha⟩)
    fun a _ ↦ ?_
  set k := K.orderEmbOfFin hK a
  have hkK : k ∈ K := Finset.orderEmbOfFin_mem K hK a
  have hKe : #(K.erase k) = q := by rw [Finset.card_erase_of_mem hkK, hK]; rfl
  have hlt_card : #{i ∈ K | i < k} = a.1 := by
    let gemb : Fin a.1 → Fin n := fun b ↦ K.orderEmbOfFin hK ⟨b.1, by omega⟩
    have hg_inj : Function.Injective gemb := fun b₁ b₂ h ↦
      Fin.ext (congrArg (Fin.val (n := q + 1)) ((K.orderEmbOfFin hK).injective h))
    have hfilt : {i ∈ K | i < k} = Finset.univ.image gemb := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, gemb]
      constructor
      · rintro ⟨hxK, hxk⟩
        have : x ∈ Set.range (K.orderEmbOfFin hK) := by rw [Finset.range_orderEmbOfFin]; exact hxK
        obtain ⟨b, rfl⟩ := this
        exact ⟨⟨b.1, (K.orderEmbOfFin hK).lt_iff_lt.mp hxk⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem K hK _, (K.orderEmbOfFin hK).strictMono (by exact b.2)⟩
    rw [hfilt, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hsucc_left (b : Fin p) :
      (Fin.natAdd p a).succAbove (Fin.castAdd q b) = Fin.castAdd (q + 1) b := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    exact Fin.ext rfl
  have hsucc_right (b : Fin q) :
      (Fin.natAdd p a).succAbove (Fin.natAdd p b) = Fin.natAdd p (a.succAbove b) := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd]
    split_ifs with h1 h2 h2 <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd]
      at h1 h2 ⊢ <;> omega
  have hrem_sign : (Fin.natAdd p a).removeNth (pqSign p (q + 1)) = pqSign p q := funext fun j ↦ by
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j
    · simp only [Fin.removeNth, hsucc_left, pqSign, Fin.addCases_left]
    · simp only [Fin.removeNth, hsucc_right, pqSign, Fin.addCases_right]
  have hrem_idx : (Fin.natAdd p a).removeNth (pqIdx (p := p) (q := q + 1) hI hK) =
      pqIdx hI hKe := funext fun j ↦ by
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j
    · simp only [Fin.removeNth, hsucc_left, pqIdx, Fin.addCases_left]
    · simp only [Fin.removeNth, hsucc_right, pqIdx, Fin.addCases_right]
      have huniq : (fun c : Fin q ↦ K.orderEmbOfFin hK (a.succAbove c)) =
          (K.erase k).orderEmbOfFin hKe :=
        Finset.orderEmbOfFin_unique hKe
          (fun c ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne a c
            ((K.orderEmbOfFin hK).injective h), Finset.orderEmbOfFin_mem K hK _⟩)
          ((K.orderEmbOfFin hK).strictMono.comp (Fin.strictMono_succAbove a))
      exact congrFun huniq b
  have hpqs : pqSign p (q + 1) (Fin.natAdd p a) = false := by simp [pqSign]
  have hpqi : pqIdx (p := p) (q := q + 1) hI hK (Fin.natAdd p a) = k := by simp [pqIdx, k]
  rw [hrem_sign, hrem_idx, hpqs, hpqi, hlt_card]
  have hcoeff_eq : (fun y ↦ if hJ : #(K.erase k) = q then
        evalSign (atPt η y) (pqSign p q) (pqIdx hI hJ) else 0) =
      fun y ↦ evalSign (atPt η y) (pqSign p q) (pqIdx hI hKe) := funext fun y ↦ by simp [hKe]
  rw [hcoeff_eq, conjWirtingerDeriv_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_natAdd, pow_add, smul_eq_mul]; ring

private lemma exists_delBar_eventually_eq_of_pi_fin {n p q : ℕ}
    {η : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + (q + 1))}
    (hη : η.IsOfType (ofComplexManifold (Cn n) (Cn n)) p (q + 1))
    {U K : Fin n → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ U i)
    (hclosed : ∀ z ∈ Set.univ.pi U, ((ofComplexManifold (Cn n) (Cn n)).delBar η).1 z = 0) :
    ∃ θ : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + q),
      θ.IsOfType (ofComplexManifold (Cn n) (Cn n)) p q ∧
      ∀ᶠ z in 𝓝ˢ (Set.univ.pi K),
        ((ofComplexManifold (Cn n) (Cn n)).delBar θ).1 z = η.1 z := by
  classical
  have hd : ContDiff ℝ ∞ (fun y : Cn n ↦ atPt η y) := isSmoothForm_modelSpace_iff.1 η.isSmoothForm
  let PIdx := {I : Finset (Fin n) // #I = p}
  let f : Finset (Fin n) → Cn n → (PIdx → ℂ) := fun L y I ↦
    if hL : #L = q + 1 then (-1 : ℂ) ^ p * evalSign (atPt η y) (pqSign p (q + 1)) (pqIdx I.2 hL)
    else 0
  have hf_smooth (L : Finset (Fin n)) : ContDiffOn ℝ ∞ (f L) (Set.univ.pi U) := by
    refine (contDiff_pi.mpr fun I ↦ ?_).contDiffOn
    by_cases hL : #L = q + 1
    · simp only [f, hL, ↓reduceDIte]
      exact ((ContDiff.sum fun τ _ ↦ ((ContinuousAlternatingMap.apply ℝ (Cn n) ℂ
        (bVec (pqIdx I.2 hL) τ)).contDiff.comp hd).const_smul (bWt (pqSign p (q + 1)) τ)).const_smul
        ((2⁻¹ : ℂ) ^ (p + (q + 1)))).const_smul ((-1 : ℂ) ^ p)
    · simp only [f, hL, ↓reduceDIte]; exact contDiff_const
  have hf_closed : ∀ z ∈ Set.univ.pi U, ∀ M : Finset (Fin n), #M = q + 2 →
      TauCeti.delBarCoeff f M z = 0 := fun z hz M hM ↦ funext fun I ↦ by
    have h0' : evalSign (atPt ((ofComplexManifold (Cn n) (Cn n)).delBar η) z)
        (pqSign p (q + 2)) (pqIdx (p := p) (q := q + 2) I.2 hM) = 0 := by
      change evalSign (((ofComplexManifold (Cn n) (Cn n)).delBar η).1 z) _ _ = 0
      rw [hclosed z hz]
      simp only [evalSign]
      rw [Finset.sum_eq_zero fun τ _ ↦ by
        change bWt _ τ * (0 : ℂ) = 0; exact mul_zero _]
      exact mul_zero _
    rw [evalSign_delBar_eq_delBarCoeff η hη I.2 hM z] at h0'
    have h1 : TauCeti.delBarCoeff (fun L y ↦ if hL : #L = q + 1 then
        evalSign (atPt η y) (pqSign p (q + 1)) (pqIdx I.2 hL) else 0) M z = 0 :=
      (mul_eq_zero.mp h0').resolve_left (pow_ne_zero p (by norm_num))
    rw [TauCeti.delBarCoeff_def, Finset.sum_apply]
    have hcongr : ∀ j ∈ M, ((-1 : ℂ) ^ #{i ∈ M | i < j} •
        conjWirtingerDeriv (f (M.erase j)) z (Pi.single j 1)) I =
        (-1 : ℂ) ^ p * ((-1 : ℂ) ^ #{i ∈ M | i < j} • conjWirtingerDeriv
          (fun y ↦ if hL : #(M.erase j) = q + 1 then
            evalSign (atPt η y) (pqSign p (q + 1)) (pqIdx I.2 hL) else 0) z (Pi.single j 1)) := by
      intro j _
      have hdiff : DifferentiableAt ℝ (f (M.erase j)) z :=
        ((hf_smooth (M.erase j)).contDiffAt
          ((isOpen_set_pi Set.finite_univ fun i _ ↦ hU i).mem_nhds hz)).differentiableAt (by simp)
      rw [Pi.smul_apply, conjWirtingerDeriv_pi_apply hdiff I]
      have hfI : (fun y ↦ f (M.erase j) y I) = ((-1 : ℂ) ^ p) •
          fun y ↦ (if hL : #(M.erase j) = q + 1 then
            evalSign (atPt η y) (pqSign p (q + 1)) (pqIdx I.2 hL) else 0) :=
        funext fun y ↦ by simp only [f, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      rw [hfI, conjWirtingerDeriv_const_smul]; simp only [smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    rw [TauCeti.delBarCoeff_def] at h1
    rw [h1, mul_zero]; rfl
  obtain ⟨u, hu⟩ := TauCeti.exists_contDiffAt_delBarCoeff_eventually_eq_of_pi (q := q)
    hU (fun L _ ↦ hf_smooth L) hf_closed hK hKU
  obtain ⟨V, hV, hKV, hVu⟩ := eventually_nhdsSet_iff_exists.1 hu
  have huV (J : Finset (Fin n)) : ContDiffOn ℝ ∞ (u J) V :=
    fun z hz ↦ (hVu z hz).1 J |>.contDiffWithinAt
  have hex (J : Finset (Fin n)) : ∃ g : Cn n → (PIdx → ℂ),
      ContDiff ℝ ∞ g ∧ ∀ x ∈ Set.univ.pi K, g =ᶠ[𝓝 x] u J := by
    obtain ⟨g, hg, -, -, -, hgu⟩ := (huV J).exists_contDiff_eventuallyEq_on_isCompact
      (isCompact_univ_pi hK) hV hKV
    exact ⟨g, hg, hgu⟩
  choose g hg hgu using hex
  have hgI (J : Finset (Fin n)) (I : PIdx) : ContDiff ℝ ∞ (fun y ↦ g J y I) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PIdx ↦ ℂ) I).contDiff.comp (hg J)
  let θfun : Cn n → Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ := fun y ↦
    ∑ I : PIdx, ∑ J : {J : Finset (Fin n) // #J = q}, g J.1 y I • basisAlt I.2 J.2
  have hθ_smooth : ContDiff ℝ ∞ θfun :=
    ContDiff.sum fun I _ ↦ ContDiff.sum fun J _ ↦ (hgI J.1 I).smul contDiff_const
  let θ : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + q) :=
    ⟨θfun, (show IsSmoothForm 𝓘(ℝ, Cn n) ∞ (θfun : RoughForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + q))
      from isSmoothForm_modelSpace_iff.mpr hθ_smooth).mem_smoothBundleForms⟩
  have hθT : θ.IsOfType (ofComplexManifold (Cn n) (Cn n)) p q :=
    SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun y ↦ by
      rw [toEndomorphism_ofComplexManifold]
      have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ),
          (∀ i ∈ s, (F i).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q) →
          (∑ i ∈ s, F i).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p q := by
        intro ι s F hF; induction s using Finset.induction_on with
        | empty => exact ContinuousAlternatingMap.isOfType_zero_iff.mpr rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]; exact (hF a (Finset.mem_insert_self _ _)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      exact hsum (Finset.univ : Finset PIdx) _ fun I _ ↦
        hsum (Finset.univ : Finset {J : Finset (Fin n) // #J = q}) _ fun J _ ↦
          (basisAlt_isOfType I.2 J.2).smul _⟩
  refine ⟨θ, hθT, eventually_nhdsSet_iff_forall.2 fun z hz ↦ ?_⟩
  have hev_all : ∀ᶠ y in 𝓝 z, y ∈ V ∧ ∀ J : Finset (Fin n), g J =ᶠ[𝓝 y] u J :=
    Filter.Eventually.and (hV.mem_nhds (hKV hz))
      (Filter.eventually_all.mpr fun J ↦ (hgu J z hz).eventuallyEq_nhds)
  filter_upwards [hev_all] with y ⟨hyV, hgy⟩
  have hθcoeff {I : PIdx} {J : Finset (Fin n)} (hJ : #J = q) (w : Cn n) :
      evalSign (atPt θ w) (pqSign p q) (pqIdx I.2 hJ) = g J w I := by
    change evalSign (θfun w) (pqSign p q) (pqIdx I.2 hJ) = g J w I
    simp only [θfun, evalSign_sum, evalSign_smul, evalSign_basisAlt]
    rw [Finset.sum_eq_single I (fun I' _ hI' ↦ Finset.sum_eq_zero fun J' _ ↦ by
      simp [show I'.1 ≠ I.1 from fun h ↦ hI' (Subtype.ext h)]) (by simp),
      Finset.sum_eq_single ⟨J, hJ⟩ (fun J' _ hJ' ↦ by
        simp [show J'.1 ≠ J from fun h ↦ hJ' (Subtype.ext h)]) (by simp)]
    simp
  have hdT : (atPt ((ofComplexManifold (Cn n) (Cn n)).delBar θ) y :
      Cn n [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ).IsOfType
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p (q + 1) := isOfType_atPt hθT.delBar y
  have hηTy : (atPt η y : Cn n [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ).IsOfType
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n)) p (q + 1) := isOfType_atPt hη y
  change atPt ((ofComplexManifold (Cn n) (Cn n)).delBar θ) y = atPt η y
  apply sub_eq_zero.mp
  refine eq_zero_of_evalSign_pq_eq_zero (p := p) (q := q + 1) (hdT.sub hηTy) fun I L ↦ ?_
  rw [evalSign_sub, sub_eq_zero, evalSign_delBar_eq_delBarCoeff θ hθT I.2 L.2 y,
    TauCeti.delBarCoeff_def]
  have hcongr : ∑ j ∈ L.1, (-1 : ℂ) ^ #{i ∈ L.1 | i < j} • conjWirtingerDeriv
      (fun w ↦ if hJ : #(L.1.erase j) = q then
        evalSign (atPt θ w) (pqSign p q) (pqIdx I.2 hJ) else 0) y (Pi.single j 1) =
      (TauCeti.delBarCoeff u L.1 y) I := by
    rw [TauCeti.delBarCoeff_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcard : #(L.1.erase j) = q := by rw [Finset.card_erase_of_mem hj, L.2]; rfl
    have hdiff : DifferentiableAt ℝ (u (L.1.erase j)) y :=
      ((hVu y hyV).1 (L.1.erase j)).differentiableAt (by simp)
    have hger : (fun w ↦ if hJ : #(L.1.erase j) = q then
        evalSign (atPt θ w) (pqSign p q) (pqIdx I.2 hJ) else 0) =ᶠ[𝓝 y]
        fun w ↦ u (L.1.erase j) w I := by
      filter_upwards [hgy (L.1.erase j)] with w hw
      simp only [hcard, ↓reduceDIte, hθcoeff hcard w, hw]
    rw [Pi.smul_apply, conjWirtingerDeriv_congr hger, conjWirtingerDeriv_pi_apply hdiff I]
  rw [hcongr, (hVu y hyV).2 L.1 L.2]
  simp only [f, L.2, ↓reduceDIte, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- **Dolbeault–Grothendieck local exactness on complex manifolds.** Every `∂̄`-closed smooth
`(p, q + 1)`-form on an open subset `W` of a finite-dimensional complex manifold is `∂̄`-exact on an
open neighborhood `V ≤ W` of any point `x ∈ W`. -/
theorem localExactness_typeForms {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {W : Opens M} {p q : ℕ} (η : (ofComplexManifold E W).typeForms (F := ℂ) p (q + 1))
    (hclosed : (ofComplexManifold E W).delBarType p (q + 1) η = 0) {x : M} (hx : x ∈ W) :
    ∃ (V : Opens M) (hVW : V ≤ W), x ∈ V ∧
      ∃ θ : (ofComplexManifold E V).typeForms (F := ℂ) p q,
        (ofComplexManifold E V).delBarType p q θ = restrictTypeForm hVW η := by
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] Cn n := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let ch := chartAt E x
  let O : Opens M := W ⊓ ⟨ch.source, ch.open_source⟩
  have hxO : x ∈ O := ⟨hx, mem_chart_source E x⟩
  let ψ : O → Cn n := fun y ↦ eE (ch y.1)
  have hψC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Cn n) ∞ ψ := by
    have hch : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ch ch.source :=
      contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)
    have hsub : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun y : O ↦ ch y.1) := fun y ↦
      (hch (y.1) y.2.2).contMDiffAt (ch.open_source.mem_nhds y.2.2) |>.comp y
        (contMDiff_subtype_val y)
    exact eE.contDiff.contMDiff.comp hsub
  have hψR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ∞ ψ := by
    simpa only [modelWithCornersSelf_restrictScalars] using hψC.restrictScalars ℝ
  let Uimg : Set (Cn n) := eE '' (ch.target ∩ ch.symm ⁻¹' (W : Set M))
  have hUimg_open : IsOpen Uimg :=
    eE.toHomeomorph.isOpenMap _
      (ch.continuousOn_symm.isOpen_inter_preimage ch.open_target W.isOpen)
  have hz0 : ψ ⟨x, hxO⟩ ∈ Uimg :=
    ⟨ch x, ⟨mem_chart_target E x, by simpa [ch.left_inv (mem_chart_source E x)] using hx⟩, rfl⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUimg_open (ψ ⟨x, hxO⟩) hz0
  let z0 := ψ ⟨x, hxO⟩
  let P1 : Set (Cn n) := Set.univ.pi fun i ↦ Metric.ball (z0 i) (3 * r / 4)
  let K1 : Set (Cn n) := Set.univ.pi fun i ↦ Metric.closedBall (z0 i) (3 * r / 4)
  let K2 : Set (Cn n) := Set.univ.pi fun i ↦ Metric.closedBall (z0 i) (r / 2)
  let P2 : Set (Cn n) := Set.univ.pi fun i ↦ Metric.ball (z0 i) (r / 2)
  have hK1sub : K1 ⊆ Uimg := fun z hz ↦ hrball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hrpos]
    intro i; exact lt_of_le_of_lt (Metric.mem_closedBall.mp (hz i (Set.mem_univ i))) (by linarith)
  have hinv_mem : ∀ z ∈ Uimg, ch.symm (eE.symm z) ∈ W := fun z ⟨u, ⟨_, huW⟩, huz⟩ ↦ by
    have : eE.symm z = u := by rw [← huz, eE.symm_apply_apply]
    rwa [this]
  have hinv_tgt : ∀ z ∈ Uimg, eE.symm z ∈ ch.target := fun z ⟨u, ⟨hut, _⟩, huz⟩ ↦ by
    have : eE.symm z = u := by rw [← huz, eE.symm_apply_apply]
    rwa [this]
  let Uopen : Opens (Cn n) := ⟨Uimg, hUimg_open⟩
  let φ : Uopen → W := fun z ↦ ⟨ch.symm (eE.symm z.1), hinv_mem z.1 z.2⟩
  have hφC : ContMDiff 𝓘(ℂ, Cn n) 𝓘(ℂ, E) ∞ φ := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    have hs := (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ∞) (x := x) _
      (hinv_tgt z.1 z.2)).contMDiffAt (ch.open_target.mem_nhds (hinv_tgt z.1 z.2))
    have hcomp : ContMDiff 𝓘(ℂ, Cn n) 𝓘(ℂ, E) ∞ (fun y : Uopen ↦ eE.symm y.1) :=
      (eE.symm.contDiff.contMDiff (n := ∞)).comp (contMDiff_subtype_val (n := ∞))
    change ContMDiffAt 𝓘(ℂ, Cn n) 𝓘(ℂ, E) ∞ (ch.symm ∘ fun y : Uopen ↦ eE.symm y.1) z
    exact hs.comp z (hcomp z)
  have hφR : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, E) ∞ φ := by
    simpa only [modelWithCornersSelf_restrictScalars] using hφC.restrictScalars ℝ
  have hφJ : IsPseudoholomorphic (ofComplexManifold (Cn n) Uopen) (ofComplexManifold E W) φ :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hφC.mdifferentiable (by simp))
  let ηU : SmoothForm 𝓘(ℝ, Cn n) Uopen ℂ (p + (q + 1)) := SmoothForm.mpullback φ hφR η.1
  have hηUT : ηU.IsOfType (ofComplexManifold (Cn n) Uopen) p (q + 1) :=
    (((ofComplexManifold E W).mem_typeForms p (q + 1) _).mp η.2).mpullback hφR hφJ
  have hηU_cl : (ofComplexManifold (Cn n) Uopen).delBar ηU = 0 := by
    rw [← (ofComplexManifold (Cn n) Uopen).mpullback_delBar hφR hφJ η.1]
    have h0 : (ofComplexManifold E W).delBar η.1 = 0 := by
      have := congrArg Subtype.val hclosed
      rwa [SmoothAlmostComplexStructure.coe_delBarType] at this
    rw [h0, map_zero]
  let z0U : Uopen := ⟨z0, hz0⟩
  let raw : Cn n → (Cn n [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ) := RoughForm.inChartAt ηU.1 z0U
  have htgt : (extChartAt 𝓘(ℝ, Cn n) z0U).target = Uimg := by
    ext z
    simp [extChartAt, Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr, Uopen]
  have hval_mfderiv : ∀ y : Uopen, mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (Subtype.val : Uopen → Cn n) y =
      ContinuousLinearMap.id ℝ (Cn n) := fun y ↦
    ContinuousLinearMap.ext fun v ↦ by
      rw [Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, Cn n)) y]
      exact Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Cn n)) y v
  have hraw_eq : ∀ z (hz : z ∈ Uimg) (v : Fin (p + (q + 1)) → Cn n),
      raw z v = ηU.1 ⟨z, hz⟩ v := fun z hz v ↦ by
    dsimp only [raw]
    rw [RoughForm.inChartAt_apply]
    have hsymm : (extChartAt 𝓘(ℝ, Cn n) z0U).symm z = ⟨z, hz⟩ := by
      apply Subtype.ext
      have hmem : z ∈ (extChartAt 𝓘(ℝ, Cn n) z0U).target := htgt ▸ hz
      have := (extChartAt 𝓘(ℝ, Cn n) z0U).right_inv hmem
      simpa [extChartAt, Opens.chartAt_eq, chartAt_self_eq] using this
    have hmf : ∀ w : Cn n, mfderivWithin 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm
        (Set.range 𝓘(ℝ, Cn n)) z w = w := fun w ↦ by
      have hcomp : Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm =ᶠ[𝓝 z] _root_.id := by
        filter_upwards [hUimg_open.mem_nhds hz] with u hu
        have hmem : u ∈ (extChartAt 𝓘(ℝ, Cn n) z0U).target := htgt ▸ hu
        have := (extChartAt 𝓘(ℝ, Cn n) z0U).right_inv hmem
        simpa [extChartAt, Opens.chartAt_eq, chartAt_self_eq] using this
      have hmd_symm : MDifferentiableAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm z :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Cn n)) (n := ∞) (x := z0U) _
          (htgt ▸ hz)).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
            (hUimg_open.mem_nhds hz |> fun h ↦ by rwa [← htgt] at h)
      have hmd_val : MDifferentiableAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (Subtype.val : Uopen → Cn n)
          ((extChartAt 𝓘(ℝ, Cn n) z0U).symm z) :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
      have hr : Set.range (𝓘(ℝ, Cn n)) = Set.univ := Set.range_id
      rw [hr, mfderivWithin_univ]
      have hc := mfderiv_comp z hmd_val hmd_symm
      have hcw : tangentSpaceCastModel (I := 𝓘(ℝ, Cn n))
          ((Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z)
          (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n)
            (Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z w) =
          tangentSpaceCastModel (I := 𝓘(ℝ, Cn n))
            ((Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z)
            (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (Subtype.val : Uopen → Cn n)
              ((extChartAt 𝓘(ℝ, Cn n) z0U).symm z)
              (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm z w)) :=
        congrArg (fun L ↦
          tangentSpaceCastModel (I := 𝓘(ℝ, Cn n))
            ((Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z) (L w)) hc
      have hv_id : tangentSpaceCastModel (I := 𝓘(ℝ, Cn n))
          ((Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z)
          (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (Subtype.val : Uopen → Cn n)
            ((extChartAt 𝓘(ℝ, Cn n) z0U).symm z)
            (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm z w)) =
          mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm z w := by
        rw [hval_mfderiv]; rfl
      have hid_w : tangentSpaceCastModel (I := 𝓘(ℝ, Cn n))
          ((Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z)
          (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n)
            (Subtype.val ∘ (extChartAt 𝓘(ℝ, Cn n) z0U).symm) z w) = w := by
        rw [hcomp.mfderiv_eq, mfderiv_id]; rfl
      exact (hv_id.symm.trans hcw.symm).trans hid_w
    have harg : (fun i ↦ mfderivWithin 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (extChartAt 𝓘(ℝ, Cn n) z0U).symm
        (Set.range 𝓘(ℝ, Cn n)) z (v i)) = v := funext fun i ↦ hmf (v i)
    rw [hsymm]
    exact congrArg (ηU.1 ⟨z, hz⟩) harg
  have hrawOn : ContDiffOn ℝ ∞ raw Uimg := by
    have h := ηU.isSmoothForm.contDiffOn_inChartAt_interior_target z0U
    rwa [htgt, hUimg_open.interior_eq] at h
  obtain ⟨g, hg, -, -, -, hgu⟩ :=
    hrawOn.exists_contDiff_eventuallyEq_on_isCompact
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _) hUimg_open hK1sub
  let η0 : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + (q + 1)) :=
    ⟨g, (show IsSmoothForm 𝓘(ℝ, Cn n) ∞ (g : RoughForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + (q + 1)))
      from isSmoothForm_modelSpace_iff.mpr hg).mem_smoothBundleForms⟩
  let ηG : SmoothForm 𝓘(ℝ, Cn n) (Cn n) ℂ (p + (q + 1)) :=
    (ofComplexManifold (Cn n) (Cn n)).typeProjection p (q + 1) η0
  have hηGT : ηG.IsOfType (ofComplexManifold (Cn n) (Cn n)) p (q + 1) :=
    (ofComplexManifold (Cn n) (Cn n)).isOfType_typeProjection (p := p) (q := q + 1) rfl η0
  have hP1sub : P1 ⊆ K1 := Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall
  have hηG_eq : ∀ z (hz : z ∈ K1), (fun w ↦ atPt ηG w) =ᶠ[𝓝 z] raw := fun z hz ↦ by
    filter_upwards [hgu z hz, hUimg_open.mem_nhds (hK1sub hz)] with w hgw hwU
    have htp : atPt ηG w = ((ofComplexManifold (Cn n) (Cn n)).toEndomorphism w).typeProjection
        p (q + 1) (g w) :=
      congrFun (SmoothAlmostComplexStructure.coe_typeProjection _ _ _ _) w
    have hraw_w : raw w = ηU.1 ⟨w, hwU⟩ := ContinuousAlternatingMap.ext (hraw_eq w hwU)
    rw [htp, hgw, hraw_w]
    have hT : (ηU.1 ⟨w, hwU⟩).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Cn n))
        p (q + 1) := by
      simpa only [toEndomorphism_ofComplexManifold] using hηUT.apply ⟨w, hwU⟩
    rw [toEndomorphism_ofComplexManifold]
    exact hT.typeProjection_self
  have hηG_cl : ∀ z ∈ P1, ((ofComplexManifold (Cn n) (Cn n)).delBar ηG).1 z = 0 := fun z hz ↦ by
    have hzU : z ∈ Uimg := hK1sub (hP1sub hz)
    let iU : Uopen → Cn n := Subtype.val
    have hiUR : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ iU := contMDiff_subtype_val
    have hiUJ : IsPseudoholomorphic (ofComplexManifold (Cn n) Uopen)
        (ofComplexManifold (Cn n) (Cn n)) iU :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    have hpb_ev : ∀ᶠ y in 𝓝 (⟨z, hzU⟩ : Uopen),
        (SmoothForm.mpullback iU hiUR ηG).1 y = ηU.1 y := by
      have hnh := (continuous_subtype_val.continuousAt (x := (⟨z, hzU⟩ : Uopen))).preimage_mem_nhds
        ((hηG_eq z (hP1sub hz)).and (hUimg_open.mem_nhds hzU))
      filter_upwards [hnh] with y ⟨hyg, _⟩
      have h1 := congrFun (SmoothForm.coe_mpullback iU hiUR ηG) y
      rw [h1]
      ext v
      rw [mpullback_apply, hval_mfderiv]
      let v' : Fin (p + (q + 1)) → Cn n := v
      exact (congrArg (fun f : Cn n [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ ↦ f v') hyg).trans
        (hraw_eq y.1 y.2 v')
    have hdel_eq : ((ofComplexManifold (Cn n) Uopen).delBar (SmoothForm.mpullback iU hiUR ηG)).1
        ⟨z, hzU⟩ = 0 := by
      have hTpb : (SmoothForm.mpullback iU hiUR ηG).IsOfType (ofComplexManifold (Cn n) Uopen)
          p (q + 1) := hηGT.mpullback hiUR hiUJ
      have h1 := congrArg (fun (α : SmoothForm 𝓘(ℝ, Cn n) Uopen ℂ (p + (q + 1) + 1)) ↦
        α.1 ⟨z, hzU⟩) hTpb.delBar_eq
      have h2 := congrArg (fun (α : SmoothForm 𝓘(ℝ, Cn n) Uopen ℂ (p + (q + 1) + 1)) ↦
        α.1 ⟨z, hzU⟩) (hηUT.delBar_eq.symm.trans hηU_cl)
      have hmext : (mextDerivₗ 𝓘(ℝ, Cn n) (p + (q + 1)) (SmoothForm.mpullback iU hiUR ηG)).1
          ⟨z, hzU⟩ = (mextDerivₗ 𝓘(ℝ, Cn n) (p + (q + 1)) ηU).1 ⟨z, hzU⟩ := by
        rw [mextDerivₗ_apply, mextDerivₗ_apply]
        exact mextDeriv_congr_of_eventuallyEq hpb_ev
      have hc1 := congrFun (SmoothAlmostComplexStructure.coe_typeProjection
        (ofComplexManifold (Cn n) Uopen) p (q + 2)
        (mextDerivₗ 𝓘(ℝ, Cn n) (p + (q + 1)) (SmoothForm.mpullback iU hiUR ηG))) ⟨z, hzU⟩
      have hc2 := congrFun (SmoothAlmostComplexStructure.coe_typeProjection
        (ofComplexManifold (Cn n) Uopen) p (q + 2)
        (mextDerivₗ 𝓘(ℝ, Cn n) (p + (q + 1)) ηU)) ⟨z, hzU⟩
      rw [h1, hc1, hmext, ← hc2]
      exact h2
    have hmp := congrArg (fun (α : SmoothForm 𝓘(ℝ, Cn n) Uopen ℂ (p + (q + 1) + 1)) ↦
      α.1 ⟨z, hzU⟩) ((ofComplexManifold (Cn n) Uopen).mpullback_delBar hiUR hiUJ ηG)
    rw [← hmp] at hdel_eq
    have h1 := congrFun (SmoothForm.coe_mpullback iU hiUR
      ((ofComplexManifold (Cn n) (Cn n)).delBar ηG)) ⟨z, hzU⟩
    rw [h1] at hdel_eq
    ext v
    let v' : Fin (p + (q + 1) + 1) → TangentSpace 𝓘(ℝ, Cn n) (⟨z, hzU⟩ : Uopen) := v
    have h2 := congrArg (fun f ↦ f v') hdel_eq
    rw [mpullback_apply, hval_mfderiv] at h2
    exact h2
  obtain ⟨θG, hθGT, hθG_eq⟩ := exists_delBar_eventually_eq_of_pi_fin hηGT
    (U := fun i ↦ Metric.ball (z0 i) (3 * r / 4))
    (K := fun i ↦ Metric.closedBall (z0 i) (r / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ isCompact_closedBall _ _)
    (fun _ ↦ Metric.closedBall_subset_ball (by linarith)) hηG_cl
  have hP2_open : IsOpen P2 := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hP2sub : P2 ⊆ K2 := Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall
  let Vset : Set M := {y : M | ∃ hy : y ∈ O, ψ ⟨y, hy⟩ ∈ P2}
  have hVopen : IsOpen Vset := by
    have hpre : IsOpen (Subtype.val '' (ψ ⁻¹' P2)) :=
      O.isOpen.isOpenMap_subtype_val _ (hP2_open.preimage hψR.continuous)
    convert hpre using 1; ext y; simp [Vset]
  let V : Opens M := ⟨Vset, hVopen⟩
  have hVW : V ≤ W := fun y ⟨hyO, _⟩ ↦ hyO.1
  have hxV : x ∈ V := ⟨hxO, fun i _ ↦ Metric.mem_ball_self (by linarith)⟩
  let ψV : V → Cn n := fun y ↦ ψ ⟨y.1, y.2.1⟩
  have hψVC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Cn n) ∞ ψV :=
    hψC.comp (contMDiff_inclusion (fun y hy ↦ hy.1 : V ≤ O))
  have hψVR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ∞ ψV := by
    simpa only [modelWithCornersSelf_restrictScalars] using hψVC.restrictScalars ℝ
  have hψVJ : IsPseudoholomorphic (ofComplexManifold E V) (ofComplexManifold (Cn n) (Cn n)) ψV :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hψVC.mdifferentiable (by simp))
  let θ : (ofComplexManifold E V).typeForms (F := ℂ) p q :=
    ⟨SmoothForm.mpullback ψV hψVR θG,
      ((ofComplexManifold E V).mem_typeForms p q _).mpr (hθGT.mpullback hψVR hψVJ)⟩
  refine ⟨V, hVW, hxV, θ, Subtype.ext ?_⟩
  rw [SmoothAlmostComplexStructure.coe_delBarType]
  apply Subtype.ext
  funext y
  change ((ofComplexManifold E V).delBar (SmoothForm.mpullback ψV hψVR θG)).1 y =
    (SmoothForm.mpullback (Opens.inclusion hVW) (contMDiff_inclusion hVW) η.1).1 y
  have hmp := congrArg (fun (α : SmoothForm 𝓘(ℝ, E) V ℂ (p + (q + 1))) ↦ α.1 y)
    ((ofComplexManifold E V).mpullback_delBar hψVR hψVJ θG)
  rw [← hmp]
  have hyP2 : ψV y ∈ P2 := y.2.2
  have hyK2 : ψV y ∈ K2 := hP2sub hyP2
  have hyK1 : ψV y ∈ K1 := fun i _ ↦ Metric.mem_closedBall.mpr
    (le_trans (Metric.mem_closedBall.mp (hyK2 i (Set.mem_univ i))) (by linarith))
  have hyU : ψV y ∈ Uimg := hK1sub hyK1
  have hθy : ((ofComplexManifold (Cn n) (Cn n)).delBar θG).1 (ψV y) = ηG.1 (ψV y) :=
    hθG_eq.self_of_nhdsSet (ψV y) hyK2
  have hηGy : ηG.1 (ψV y) = ηU.1 ⟨ψV y, hyU⟩ :=
    ((hηG_eq (ψV y) hyK1).self_of_nhds).trans (ContinuousAlternatingMap.ext (hraw_eq (ψV y) hyU))
  let ψVU : V → Uopen := fun z ↦ ⟨ψV z, hK1sub (fun i _ ↦ Metric.mem_closedBall.mpr
    (le_trans (le_of_lt (Metric.mem_ball.mp (z.2.2 i (Set.mem_univ i)))) (by linarith)))⟩
  have hψVUR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ∞ ψVU :=
    (ContMDiff.subtypeVal_comp_iff Uopen ψVU).mp hψVR
  have hcomp_eq : φ ∘ ψVU = Opens.inclusion hVW := funext fun z ↦ Subtype.ext <| by
    simp only [Function.comp_apply, φ, ψVU, ψV, ψ, eE.symm_apply_apply]
    exact ch.left_inv z.2.1.2
  have hpb_comp := LinearMap.congr_fun (SmoothForm.mpullback_comp (I := 𝓘(ℝ, E))
    (I' := 𝓘(ℝ, Cn n)) (I'' := 𝓘(ℝ, E)) ψVU φ hψVUR hφR) η.1
  have hpb_id : SmoothForm.mpullback (φ ∘ ψVU) (hφR.comp hψVUR) η.1 =
      SmoothForm.mpullback (Opens.inclusion hVW) (contMDiff_inclusion hVW) η.1 :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hcomp_eq])
  have hrhs := congrArg (fun (α : SmoothForm 𝓘(ℝ, E) V ℂ (p + (q + 1))) ↦ α.1 y)
    (hpb_comp.symm.trans hpb_id)
  rw [← hrhs]
  change (SmoothForm.mpullback ψV hψVR ((ofComplexManifold (Cn n) (Cn n)).delBar θG)).1 y =
    (SmoothForm.mpullback ψVU hψVUR ηU).1 y
  ext v
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_apply, mpullback_apply,
    hθy, hηGy]
  have hmf : ∀ w : TangentSpace 𝓘(ℝ, E) y,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψV y w : Cn n) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψVU y w : Cn n) := fun w ↦ by
    have hc := mfderiv_comp y
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (ψVU y))
      (hψVUR.mdifferentiable (by simp) y)
    have hcw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψV y w : Cn n) =
        (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (Subtype.val : Uopen → Cn n) (ψVU y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψVU y w) : Cn n) :=
      congrArg (fun L ↦ tangentSpaceCastModel (I := 𝓘(ℝ, Cn n)) (ψV y) (L w)) hc
    rw [hval_mfderiv] at hcw
    exact hcw
  have harg : (fun i ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψV y (v i) :
        TangentSpace 𝓘(ℝ, Cn n) (ψVU y))) =
      fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Cn n) ψVU y (v i) := funext fun i ↦ hmf (v i)
  exact congrArg (ηU.1 (ψVU y)) harg

/-- **Dolbeault–Grothendieck local exactness for holomorphic line bundles.** Every `∂̄_L`-closed
smooth `L`-valued `(p, q + 1)`-form on `W` is `∂̄_L`-exact on an open neighborhood `V ≤ W` of any
point `x ∈ W`. -/
theorem localExactness_bundleDolbeaultForm {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (L : HolomorphicLineBundle E M) {W : Opens M} {p q : ℕ}
    (α : BundleDolbeaultForm L W p (q + 1))
    (hclosed : BundleDolbeaultForm.delBarBundle L W p (q + 1) α = 0) {x : M} (hx : x ∈ W) :
    ∃ (V : Opens M) (hVW : V ≤ W), x ∈ V ∧
      ∃ β : BundleDolbeaultForm L V p q,
        BundleDolbeaultForm.delBarBundle L V p q β =
          BundleDolbeaultForm.restrict hVW p (q + 1) α := by
  obtain ⟨i₀, hi₀⟩ := L.exists_mem_cover x
  have hcl₀ : (ofComplexManifold E _).delBarType p (q + 1) (α.localForm i₀) = 0 := by
    have := congrArg (fun γ : BundleDolbeaultForm L W p (q + 2) ↦ γ.localForm i₀) hclosed
    exact this
  obtain ⟨V, hVle, hxV, θ₀, hθ₀⟩ := localExactness_typeForms (α.localForm i₀) hcl₀ ⟨hx, hi₀⟩
  have hVW : V ≤ W := hVle.trans inf_le_left
  have hVi₀ : V ≤ L.cover i₀ := hVle.trans inf_le_right
  refine ⟨V, hVW, hxV, ?_⟩
  let gC : ∀ i : L.ι, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y : (V ⊓ L.cover i : Opens M) ↦ L.cocycle i i₀ y.1) := fun i ↦ by
    have hle : V ⊓ L.cover i ≤ L.cover i ⊓ L.cover i₀ := fun y hy ↦ ⟨hy.2, hVi₀ hy.1⟩
    simpa only [Function.comp_def] using (L.holomorphic_cocycle i i₀).comp (contMDiff_inclusion hle)
  let gR : ∀ i : L.ι, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y : (V ⊓ L.cover i : Opens M) ↦ L.cocycle i i₀ y.1) := fun i ↦ by
    simpa only [modelWithCornersSelf_restrictScalars] using (gC i).restrictScalars ℝ
  let β : BundleDolbeaultForm L V p q :=
    ⟨fun i ↦ smulSmoothTypeForm (fun y : (V ⊓ L.cover i : Opens M) ↦ L.cocycle i i₀ y.1) (gR i)
        (restrictTypeForm inf_le_left θ₀),
      fun i j y hyV hi hj v ↦ by
        rw [smulSmoothTypeForm_apply, restrictTypeForm_apply, smulSmoothTypeForm_apply,
          restrictTypeForm_apply]
        dsimp only [Opens.inclusion]
        rw [← mul_assoc, L.cocycle_mul i j i₀ y hi hj (hVi₀ hyV)]⟩
  refine ⟨β, ?_⟩
  ext i y v
  rw [BundleDolbeaultForm.delBarBundle_localForm, BundleDolbeaultForm.restrict_apply]
  dsimp only [β]
  rw [delBar_smulSmoothTypeForm_holomorphic _ (gC i) (restrictTypeForm inf_le_left θ₀) y v,
    delBar_restrictTypeForm, restrictTypeForm_apply, hθ₀, restrictTypeForm_apply]
  exact (α.compat i i₀ y.1 (hVW y.2.1) y.2.2 (hVi₀ y.2.1) v).symm

end LocalExactness

end AlgebraicGeometry.Kollar

end

end
