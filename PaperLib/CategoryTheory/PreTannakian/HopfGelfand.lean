/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.PreTannakian.HopfGroupPartition
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul

/-!
# Hopf–Gelfand Theorem for Commutative Special Frobenius Algebras

Let `k` be an algebraically closed field and `H` a commutative Hopf `k`-algebra. Any commutative
special Frobenius algebra `A` in `TauCeti.FGComoduleCat k H` splits as a finite-dimensional étale
`k`-algebra `A ≃ₐ[k] (S → k)` for a finite set `S` (the maximal spectrum of `A`), and the right
`H`-coaction on `A` produces an orthogonal Hopf group partition
`P : CategoryTheory.OrthogonalHopfGroupPartition k H (Equiv.Perm S)` such that `P.toFGComoduleCat`
maps the permutation coordinate Frobenius algebra `FDRep.permFrobeniusAlg k S` isomorphically onto
`A`.

## Main declarations

* `CategoryTheory.exists_orthogonalHopfGroupPartition_of_commFrobeniusAlg`: the Hopf–Gelfand theorem
  for commutative special Frobenius algebras in `TauCeti.FGComoduleCat k H` over an algebraically
  closed field `k`, indexed by `Fin (Module.finrank k A)`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory TauCeti
open scoped TensorProduct BigOperators

universe u v

namespace CategoryTheory

section HopfGelfand

variable {k : Type u} [Field k]
variable {H : Type v} [CommRing H] [HopfAlgebra k H]

/-! ### Algebraic structure of a commutative special Frobenius algebra in `FGComoduleCat k H` -/

section AlgFromFrob

variable {A : FGComoduleCat.{u, v, u} k H} (FA : CommFrobeniusAlg A)

private noncomputable def frobMul (x y : A) : A :=
  FA.mul.hom.toLinearMap (x ⊗ₜ[k] y)

private noncomputable def frobOne : A :=
  FA.unit.hom.toLinearMap (1 : k)

private noncomputable def frobComul : A →ₗ[k] A ⊗[k] A :=
  FA.comul.hom.toLinearMap

private noncomputable def frobCounit : A →ₗ[k] k :=
  FA.counit.hom.toLinearMap

private lemma frobMul_assoc (x y z : A) :
    frobMul FA (frobMul FA x y) z = frobMul FA x (frobMul FA y z) := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : (A ⊗ A) ⊗ A ⟶ A ↦ f.hom.toLinearMap) FA.mul_assoc)
    ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  change FA.mul.hom ((FA.mul ▷ A).hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    FA.mul.hom ((A ◁ FA.mul).hom ((α_ A A A).hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) at h
  rw [FGComoduleCat.associator_hom_apply] at h
  exact h

private lemma frobOne_mul (x : A) : frobMul FA (frobOne FA) x = x := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : 𝟙_ (FGComoduleCat.{u, v, u} k H) ⊗ A ⟶ A ↦ f.hom.toLinearMap) FA.one_mul)
    ((1 : k) ⊗ₜ[k] x)
  change FA.mul.hom ((FA.unit ▷ A).hom ((1 : k) ⊗ₜ[k] x)) = (λ_ A).hom ((1 : k) ⊗ₜ[k] x) at h
  rw [FGComoduleCat.leftUnitor_hom_apply, one_smul] at h
  exact h

private lemma frobMul_one (x : A) : frobMul FA x (frobOne FA) = x := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : A ⊗ 𝟙_ (FGComoduleCat.{u, v, u} k H) ⟶ A ↦ f.hom.toLinearMap) FA.mul_one)
    (x ⊗ₜ[k] (1 : k))
  change FA.mul.hom ((A ◁ FA.unit).hom (x ⊗ₜ[k] (1 : k))) = (ρ_ A).hom (x ⊗ₜ[k] (1 : k)) at h
  rw [FGComoduleCat.rightUnitor_hom_apply, one_smul] at h
  exact h

private lemma frobMul_comm (x y : A) : frobMul FA x y = frobMul FA y x := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : A ⊗ A ⟶ A ↦ f.hom.toLinearMap) FA.mul_comm)
    (y ⊗ₜ[k] x)
  change FA.mul.hom ((β_ A A).hom (y ⊗ₜ[k] x)) = FA.mul.hom (y ⊗ₜ[k] x) at h
  rw [FGComoduleCat.braiding_hom_apply] at h
  exact h

private lemma frobMul_add_left (x y z : A) :
    frobMul FA (x + y) z = frobMul FA x z + frobMul FA y z := by
  simp [frobMul, TensorProduct.add_tmul]

private lemma frobMul_add_right (x y z : A) :
    frobMul FA x (y + z) = frobMul FA x y + frobMul FA x z := by
  simp [frobMul, TensorProduct.tmul_add]

private lemma frobMul_zero_left (y : A) : frobMul FA 0 y = 0 := by
  simp [frobMul]

private lemma frobMul_zero_right (x : A) : frobMul FA x 0 = 0 := by
  simp [frobMul]

private lemma frobMul_smul_left (c : k) (x y : A) :
    frobMul FA (c • x) y = c • frobMul FA x y := by
  simp [frobMul, ← TensorProduct.smul_tmul']

private lemma frobMul_smul_right (c : k) (x y : A) :
    frobMul FA x (c • y) = c • frobMul FA x y := by
  simp [frobMul, TensorProduct.tmul_smul]

/-- Commutative `k`-algebra carrier type associated to a `CommFrobeniusAlg A` in
`FGComoduleCat k H`. -/
private abbrev FrobRing (_FA : CommFrobeniusAlg A) : Type u := A

@[instance_reducible]
private noncomputable def instCommRingFrobRing : CommRing (FrobRing FA) where
  toAddCommGroup := (inferInstance : AddCommGroup A)
  mul := frobMul FA
  one := frobOne FA
  mul_assoc := frobMul_assoc FA
  one_mul := frobOne_mul FA
  mul_one := frobMul_one FA
  mul_comm := frobMul_comm FA
  left_distrib := frobMul_add_right FA
  right_distrib := frobMul_add_left FA
  zero_mul := frobMul_zero_left FA
  mul_zero := frobMul_zero_right FA

@[instance_reducible]
private noncomputable def instAlgebraFrobRing :
    @Algebra k (FrobRing FA) _ (instCommRingFrobRing FA).toSemiring :=
  let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
  Algebra.ofModule (frobMul_smul_left FA) (frobMul_smul_right FA)

/-- A commutative special Frobenius algebra over a field is reduced (`IsReduced`). -/
private lemma isReduced_frobRing (hspec : FA.IsSpecial) :
    let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
    IsReduced (FrobRing FA) := by
  classical
  let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
  let _ : Algebra k (FrobRing FA) := instAlgebraFrobRing FA
  have hspecEq : FA.comul ≫ FA.mul = 𝟙 A := FA.isSpecial_iff.mp hspec
  constructor
  intro x ⟨n, hxn⟩
  suffices hsq : ∀ y : FrobRing FA, y ^ 2 = 0 → y = 0 by
    have hpow : ∀ m : ℕ, ∀ y : FrobRing FA, y ^ m = 0 → y = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro y hym
        match m with
        | 0 =>
            simp only [pow_zero] at hym
            have h1 : (1 : FrobRing FA) = 0 := hym
            rw [← mul_one y, h1, mul_zero]
        | 1 => simpa using hym
        | m + 2 =>
            let r := (m + 2 + 1) / 2
            have hr_lt : r < m + 2 := by omega
            have h2r : (y ^ r) ^ 2 = 0 := by
              rw [← pow_mul]
              have hdiff : m + 2 ≤ r * 2 := by omega
              have : y ^ (r * 2) = y ^ (m + 2) * y ^ (r * 2 - (m + 2)) := by
                rw [← pow_add, Nat.add_sub_cancel' hdiff]
              rw [this, hym, zero_mul]
            exact ih r hr_lt y (hsq (y ^ r) h2r)
    exact hpow n x hxn
  intro y hy2
  let I : Ideal (FrobRing FA) := Ideal.span {y}
  let Ik : Submodule k A := I.restrictScalars k
  have hpi := Ik.subtype.exists_leftInverse_of_injective Ik.ker_subtype
  rcases hpi with ⟨π, hπ⟩
  let q : A →ₗ[k] A := Ik.subtype.comp π
  have hq_mem : ∀ a : A, q a ∈ I := fun a ↦ (π a).2
  have hq_id : ∀ a : FrobRing FA, a ∈ I → q a = a := fun a ha ↦ by
    change (Ik.subtype (π (Ik.subtype ⟨a, ha⟩))) = a
    have := LinearMap.congr_fun hπ ⟨a, ha⟩
    exact congrArg Subtype.val this
  let p : A →ₗ[k] A := FA.mul.hom.toLinearMap ∘ₗ TensorProduct.map q LinearMap.id ∘ₗ frobComul FA
  have hp_mem : ∀ a : FrobRing FA, p a ∈ I := by
    intro a
    change FA.mul.hom.toLinearMap ((TensorProduct.map q LinearMap.id) (frobComul FA a)) ∈ I
    generalize frobComul FA a = z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        change q u * v ∈ I
        rw [mul_comm]
        exact I.mul_mem_left v (hq_mem u)
    | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add]
        exact I.add_mem hz₁ hz₂
  have hp_frob : ∀ a b : FrobRing FA,
      frobComul FA (a * b) =
        (TensorProduct.map FA.mul.hom.toLinearMap LinearMap.id)
          ((TensorProduct.assoc k A A A).symm
            ((TensorProduct.map LinearMap.id (frobComul FA)) (a ⊗ₜ[k] b))) := fun a b ↦ by
    have h := LinearMap.congr_fun
      (congrArg (fun f : (A ⊗ A : FGComoduleCat.{u, v, u} k H) ⟶ A ⊗ A ↦ f.hom.toLinearMap)
        FA.frobenius_left) (a ⊗ₜ[k] b)
    change (FA.mul ▷ A).hom ((α_ A A A).inv ((A ◁ FA.comul).hom (a ⊗ₜ[k] b))) =
      frobComul FA (a * b) at h
    have hassoc : ((α_ A A A).inv).hom.toLinearMap =
        (TensorProduct.assoc k A A A).symm.toLinearMap :=
      FGComoduleCat.associator_inv_toLinearMap
    rw [← h]
    change (TensorProduct.map FA.mul.hom.toLinearMap LinearMap.id)
        (((α_ A A A).inv).hom.toLinearMap
          ((TensorProduct.map LinearMap.id (frobComul FA)) (a ⊗ₜ[k] b))) = _
    rw [hassoc]
    rfl
  have hp_id : ∀ a : FrobRing FA, a ∈ I → p a = a := by
    intro a ha
    have h1 : (TensorProduct.map q LinearMap.id) (frobComul FA a) = frobComul FA a := by
      have ha1 : a = a * (1 : FrobRing FA) := (mul_one a).symm
      conv_lhs => rw [ha1, hp_frob a (1 : FrobRing FA)]
      conv_rhs => rw [ha1, hp_frob a (1 : FrobRing FA)]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      generalize frobComul FA (1 : FrobRing FA) = z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
          simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
          change q (a * u) ⊗ₜ[k] v = (a * u) ⊗ₜ[k] v
          rw [hq_id (a * u) (I.mul_mem_right u ha)]
      | add z₁ z₂ hz₁ hz₂ =>
          simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂]
    have hspec_a : FA.mul.hom.toLinearMap (frobComul FA a) = a :=
      LinearMap.congr_fun (congrArg (fun f : A ⟶ A ↦ f.hom.toLinearMap) hspecEq) a
    change FA.mul.hom.toLinearMap ((TensorProduct.map q LinearMap.id) (frobComul FA a)) = a
    rw [h1, hspec_a]
  have hp_mul : ∀ a b : FrobRing FA, p (a * b) = a * p b := by
    intro a b
    have hfrobR : frobComul FA (b * a) =
        (TensorProduct.map LinearMap.id FA.mul.hom.toLinearMap)
          ((TensorProduct.assoc k A A A)
            ((TensorProduct.map (frobComul FA) LinearMap.id) (b ⊗ₜ[k] a))) := by
      have h := LinearMap.congr_fun
        (congrArg (fun f : (A ⊗ A : FGComoduleCat.{u, v, u} k H) ⟶ A ⊗ A ↦ f.hom.toLinearMap)
          FA.frobenius_right) (b ⊗ₜ[k] a)
      change (A ◁ FA.mul).hom ((α_ A A A).hom ((FA.comul ▷ A).hom (b ⊗ₜ[k] a))) =
        frobComul FA (b * a) at h
      have hassoc : ((α_ A A A).hom).hom.toLinearMap =
          (TensorProduct.assoc k A A A).toLinearMap :=
        FGComoduleCat.associator_hom_toLinearMap
      rw [← h]
      change (TensorProduct.map LinearMap.id FA.mul.hom.toLinearMap)
          (((α_ A A A).hom).hom.toLinearMap
            ((TensorProduct.map (frobComul FA) LinearMap.id) (b ⊗ₜ[k] a))) = _
      rw [hassoc]
      rfl
    change FA.mul.hom.toLinearMap ((TensorProduct.map q LinearMap.id) (frobComul FA (a * b))) =
      a * FA.mul.hom.toLinearMap ((TensorProduct.map q LinearMap.id) (frobComul FA b))
    rw [mul_comm a b, hfrobR]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    generalize frobComul FA b = z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
        simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        change q u * (v * a) = a * (q u * v)
        ring
    | add z₁ z₂ hz₁ hz₂ =>
        simp only [TensorProduct.add_tmul, map_add, mul_add, hz₁, hz₂]
  have hy_mem : y ∈ I := Ideal.subset_span (Set.mem_singleton y)
  have he_mem : p (1 : FrobRing FA) ∈ I := hp_mem (1 : FrobRing FA)
  rcases Ideal.mem_span_singleton.mp he_mem with ⟨r, hr⟩
  have hy_eq : y = y * p (1 : FrobRing FA) := by
    have := hp_mul y (1 : FrobRing FA)
    rw [mul_one, hp_id y hy_mem] at this
    exact this
  rw [hy_eq, hr, ← mul_assoc, ← sq, hy2, zero_mul]

/-- The algebra equivalence `FrobRing FA ≃ₐ[k] (MaximalSpectrum (FrobRing FA) → k)` over an
algebraically closed field `k`, for any commutative special Frobenius algebra `FA`. -/
private noncomputable def frobRingEquivPi [IsAlgClosed k] (hspec : FA.IsSpecial) :
    let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
    let _ : Algebra k (FrobRing FA) := instAlgebraFrobRing FA
    FrobRing FA ≃ₐ[k] (MaximalSpectrum (FrobRing FA) → k) := by
  classical
  let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
  let _ : Algebra k (FrobRing FA) := instAlgebraFrobRing FA
  have _ : IsReduced (FrobRing FA) := isReduced_frobRing FA hspec
  have _ : IsArtinianRing (FrobRing FA) := IsArtinianRing.of_finite k (FrobRing FA)
  let e1 : FrobRing FA ≃ₐ[FrobRing FA]
      ∀ I : MaximalSpectrum (FrobRing FA), FrobRing FA ⧸ I.asIdeal :=
    IsArtinianRing.equivPi (FrobRing FA)
  have hbij : ∀ I : MaximalSpectrum (FrobRing FA),
      Function.Bijective (algebraMap k (FrobRing FA ⧸ I.asIdeal)) := fun I ↦ by
    have _ : I.asIdeal.IsMaximal := I.isMaximal
    have _ : Field (FrobRing FA ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : Module.Finite k (FrobRing FA ⧸ I.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    have _ : Algebra.IsIntegral k (FrobRing FA ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite k _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eQuot : ∀ I : MaximalSpectrum (FrobRing FA), (FrobRing FA ⧸ I.asIdeal) ≃ₐ[k] k := fun I ↦
    (AlgEquiv.ofBijective (Algebra.ofId k (FrobRing FA ⧸ I.asIdeal)) (hbij I)).symm
  exact
    { toFun := fun x I ↦ eQuot I (e1 x I)
      invFun := fun f ↦ e1.symm (fun I ↦ (eQuot I).symm (f I))
      left_inv := fun x ↦ by
        apply e1.injective
        ext I
        simp [eQuot]
      right_inv := fun f ↦ by
        ext I
        simp [eQuot]
      map_mul' := fun x y ↦ by ext I; simp [eQuot]
      map_add' := fun x y ↦ by ext I; simp [eQuot]
      commutes' := fun c ↦ by
        ext I
        have hc : e1 (algebraMap k (FrobRing FA) c) I =
            algebraMap k (FrobRing FA ⧸ I.asIdeal) c := rfl
        rw [hc]
        exact (eQuot I).commutes c }

end AlgFromFrob

/-! ### Main Hopf–Gelfand theorem -/

/-- **Hopf–Gelfand theorem for commutative special Frobenius algebras**:
Over an algebraically closed field `k`, for any commutative Hopf `k`-algebra `H` and any
commutative special Frobenius algebra `(A, FA)` in `FGComoduleCat k H`, letting
`n = Module.finrank k A`, there exists an orthogonal Hopf group partition
`P : OrthogonalHopfGroupPartition k H (Equiv.Perm (ULift (Fin n)))` and an isomorphism
`e : P.toFGComoduleCat.obj (FDRep.permRep k (ULift (Fin n))) ≅ A` in `FGComoduleCat k H`
identifying `(FDRep.permFrobeniusAlg k (ULift (Fin n))).map P.toFGComoduleCat` with `FA`. -/
theorem exists_orthogonalHopfGroupPartition_of_commFrobeniusAlg [IsAlgClosed k]
    {A : FGComoduleCat.{u, v, u} k H} (FA : CommFrobeniusAlg A) (hspec : FA.IsSpecial) :
    ∃ (P : OrthogonalHopfGroupPartition k H (Equiv.Perm (ULift.{u} (Fin (Module.finrank k A)))))
      (e : P.toFGComoduleCat.obj (FDRep.permRep k (ULift.{u} (Fin (Module.finrank k A)))) ≅ A),
      ((FDRep.permFrobeniusAlg k (ULift.{u} (Fin (Module.finrank k A)))).map
        P.toFGComoduleCat).IsIso FA e := by
  classical
  let _ : CommRing (FrobRing FA) := instCommRingFrobRing FA
  let _ : Algebra k (FrobRing FA) := instAlgebraFrobRing FA
  have hspecEq : FA.comul ≫ FA.mul = 𝟙 A := FA.isSpecial_iff.mp hspec
  -- Step 1: Identify `FrobRing FA ≃ₐ[k] (S → k)` for `S := ULift.{u} (Fin (Module.finrank k A))`.
  let eMax : FrobRing FA ≃ₐ[k] (MaximalSpectrum (FrobRing FA) → k) := frobRingEquivPi FA hspec
  have _ : IsReduced (FrobRing FA) := isReduced_frobRing FA hspec
  have _ : IsArtinianRing (FrobRing FA) := IsArtinianRing.of_finite k (FrobRing FA)
  have _ : Finite (MaximalSpectrum (FrobRing FA)) :=
    Finite.of_injective
      (fun I : MaximalSpectrum (FrobRing FA) ↦
        (⟨I.asIdeal, I.isMaximal.isPrime⟩ : PrimeSpectrum (FrobRing FA)))
      (fun _ _ h ↦ MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h))
  let _ : Fintype (MaximalSpectrum (FrobRing FA)) := Fintype.ofFinite _
  have hcard : Fintype.card (MaximalSpectrum (FrobRing FA)) = Module.finrank k A := by
    have h1 := LinearEquiv.finrank_eq eMax.toLinearEquiv
    rw [Module.finrank_pi_fintype] at h1
    simpa [FrobRing] using h1.symm
  let S := ULift.{u} (Fin (Module.finrank k A))
  let eIdx : MaximalSpectrum (FrobRing FA) ≃ S :=
    (Fintype.equivFin (MaximalSpectrum (FrobRing FA))).trans
      ((Equiv.cast (congrArg Fin hcard)).trans Equiv.ulift.symm)
  let eAlg : FrobRing FA ≃ₐ[k] (S → k) :=
    eMax.trans (AlgEquiv.piCongrLeft' k (fun _ ↦ k) eIdx)
  let b : Module.Basis S k (FrobRing FA) := (Pi.basisFun k S).map eAlg.symm.toLinearEquiv
  have hb_apply : ∀ s : S, b s = eAlg.symm (Pi.single s (1 : k)) := fun s ↦ by
    simp [b, Pi.basisFun_apply]
  have hb_mul : ∀ s t : S, b s * b t = if s = t then b s else 0 := fun s t ↦ by
    apply eAlg.injective
    rw [map_mul, hb_apply, hb_apply, eAlg.apply_symm_apply, eAlg.apply_symm_apply]
    by_cases hst : s = t
    · subst hst; simp only [ite_true, eAlg.apply_symm_apply]
      ext r; by_cases hr : r = s <;> simp [hr]
    · simp only [hst, ite_false, map_zero]
      ext r; by_cases hr : r = s
      · subst hr; simp [Pi.single_eq_of_ne hst]
      · simp [Pi.single_eq_of_ne hr]
  have hb_sum : ∑ s : S, b s = (1 : FrobRing FA) := by
    apply eAlg.injective
    rw [map_sum, map_one]
    ext r
    simp [hb_apply, Pi.single_apply]
  -- Step 2: Determine `frobComul` and `frobCounit` on the idempotent basis `b s`.
  have hb_comul : ∀ s : S, frobComul FA (b s) = b s ⊗ₜ[k] b s := by
    intro s
    have hexp : ∀ z : (FrobRing FA) ⊗[k] (FrobRing FA),
        z = ∑ i : S, ∑ j : S, (b.tensorProduct b).repr z (i, j) • (b i ⊗ₜ[k] b j) := fun z ↦ by
      have h := (b.tensorProduct b).sum_repr z
      conv_lhs => rw [← h]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Module.Basis.tensorProduct_apply]
    have hL : (TensorProduct.map FA.mul.hom.toLinearMap LinearMap.id)
        ((TensorProduct.assoc k A A A).symm (b s ⊗ₜ[k] frobComul FA (b s))) =
        frobComul FA (b s) := by
      have h := LinearMap.congr_fun
        (congrArg (fun f : (A ⊗ A : FGComoduleCat.{u, v, u} k H) ⟶ A ⊗ A ↦ f.hom.toLinearMap)
          FA.frobenius_left) (b s ⊗ₜ[k] b s)
      change (FA.mul ▷ A).hom ((α_ A A A).inv ((A ◁ FA.comul).hom (b s ⊗ₜ[k] b s))) =
        frobComul FA (b s * b s) at h
      have hss : b s * b s = b s := by rw [hb_mul]; simp
      have hassoc : ((α_ A A A).inv).hom.toLinearMap =
          (TensorProduct.assoc k A A A).symm.toLinearMap :=
        FGComoduleCat.associator_inv_toLinearMap
      rw [hss] at h
      conv_rhs => rw [← h]
      change _ = (TensorProduct.map FA.mul.hom.toLinearMap LinearMap.id)
        (((α_ A A A).inv).hom.toLinearMap
          ((TensorProduct.map LinearMap.id (frobComul FA)) (b s ⊗ₜ[k] b s)))
      rw [hassoc, TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    have hR : (TensorProduct.map LinearMap.id FA.mul.hom.toLinearMap)
        ((TensorProduct.assoc k A A A) (frobComul FA (b s) ⊗ₜ[k] b s)) =
        frobComul FA (b s) := by
      have h := LinearMap.congr_fun
        (congrArg (fun f : (A ⊗ A : FGComoduleCat.{u, v, u} k H) ⟶ A ⊗ A ↦ f.hom.toLinearMap)
          FA.frobenius_right) (b s ⊗ₜ[k] b s)
      change (A ◁ FA.mul).hom ((α_ A A A).hom ((FA.comul ▷ A).hom (b s ⊗ₜ[k] b s))) =
        frobComul FA (b s * b s) at h
      have hss : b s * b s = b s := by rw [hb_mul]; simp
      have hassoc : ((α_ A A A).hom).hom.toLinearMap =
          (TensorProduct.assoc k A A A).toLinearMap :=
        FGComoduleCat.associator_hom_toLinearMap
      rw [hss] at h
      conv_rhs => rw [← h]
      change _ = (TensorProduct.map LinearMap.id FA.mul.hom.toLinearMap)
        (((α_ A A A).hom).hom.toLinearMap
          ((TensorProduct.map (frobComul FA) LinearMap.id) (b s ⊗ₜ[k] b s)))
      rw [hassoc, TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    let c : S × S → k := fun p ↦ (b.tensorProduct b).repr (frobComul FA (b s)) p
    have hΔ : frobComul FA (b s) = ∑ i : S, ∑ j : S, c (i, j) • (b i ⊗ₜ[k] b j) :=
      hexp (frobComul FA (b s))
    have hΔ1 : frobComul FA (b s) = ∑ j : S, c (s, j) • (b s ⊗ₜ[k] b j) := by
      rw [← hL, hΔ]
      simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, map_smul,
        TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hss : FA.mul.hom.toLinearMap (b s ⊗ₜ[k] b s) = b s := by
          change b s * b s = b s; rw [hb_mul]; simp
        rw [hss]
      · intro i _ his
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsi : FA.mul.hom.toLinearMap (b s ⊗ₜ[k] b i) = 0 := by
          change b s * b i = 0; rw [hb_mul]; simp [his.symm]
        rw [hsi, TensorProduct.zero_tmul, smul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hΔ2 : frobComul FA (b s) = c (s, s) • (b s ⊗ₜ[k] b s) := by
      rw [← hR, hΔ1]
      simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.smul_tmul', map_smul,
        TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [Finset.sum_eq_single s]
      · have hss : FA.mul.hom.toLinearMap (b s ⊗ₜ[k] b s) = b s := by
          change b s * b s = b s; rw [hb_mul]; simp
        rw [hss]
      · intro j _ hjs
        have hjs0 : FA.mul.hom.toLinearMap (b j ⊗ₜ[k] b s) = 0 := by
          change b j * b s = 0; rw [hb_mul]; simp [hjs]
        rw [hjs0, TensorProduct.tmul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hspec_s : FA.mul.hom.toLinearMap (frobComul FA (b s)) = b s :=
      LinearMap.congr_fun (congrArg (fun f : A ⟶ A ↦ f.hom.toLinearMap) hspecEq) (b s)
    rw [hΔ2, map_smul] at hspec_s
    have hss : FA.mul.hom.toLinearMap (b s ⊗ₜ[k] b s) = b s := by
      change b s * b s = b s; rw [hb_mul]; simp
    rw [hss] at hspec_s
    have hbs_ne : b s ≠ 0 := b.ne_zero s
    have hcs : c (s, s) = 1 := by
      have h0 : (c (s, s) - 1) • (b s : A) = 0 := by
        rw [sub_smul, one_smul, hspec_s, sub_self]
      rcases smul_eq_zero.mp h0 with h1 | h2
      · exact sub_eq_zero.mp h1
      · exact absurd h2 hbs_ne
    rw [hΔ2, hcs, one_smul]
  have hb_counit : ∀ s : S, frobCounit FA (b s) = 1 := by
    intro s
    have hcu := LinearMap.congr_fun
      (congrArg (fun f : A ⟶ 𝟙_ (FGComoduleCat.{u, v, u} k H) ⊗ A ↦ f.hom.toLinearMap)
        FA.counit_comul) (b s)
    change (FA.counit ▷ A).hom (FA.comul.hom (b s)) = (λ_ A).inv (b s) at hcu
    rw [FGComoduleCat.leftUnitor_inv_apply] at hcu
    change (TensorProduct.map (frobCounit FA) LinearMap.id) (frobComul FA (b s)) =
      (1 : k) ⊗ₜ[k] b s at hcu
    rw [hb_comul s, TensorProduct.map_tmul, LinearMap.id_apply] at hcu
    have hrid := congrArg (TensorProduct.lid k A) hcu
    simp only [TensorProduct.lid_tmul, one_smul] at hrid
    have h0 : (frobCounit FA (b s) - 1) • (b s : A) = 0 := by
      rw [sub_smul, one_smul, hrid, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact absurd h2 (b.ne_zero s)
  -- Step 3: Matrix coefficients `a i j := c(b.coord i, b j) ∈ H` of the right `H`-coaction on `A`.
  let a : S → S → H := fun i j ↦
    Comodule.matrixCoefficient (R := k) (C := H) (M := A) (b.coord i) (b j)
  have hcoact_b : ∀ j : S, Comodule.coact (R := k) (C := H) (b j) =
      ∑ i : S, b i ⊗ₜ[k] a i j := fun j ↦
    Comodule.coact_eq_sum_basis_matrixCoefficient (R := k) (C := H) (M := A) b (b j)
  have hcomul_a : ∀ i j : S, Coalgebra.comul (R := k) (a i j) =
      ∑ l : S, a i l ⊗ₜ[k] a l j := fun i j ↦
    Comodule.comul_matrixCoefficient_eq_sum (R := k) (C := H) (M := A) b (b.coord i) (b j)
  have hcounit_a : ∀ i j : S, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0 := by
    intro i j
    rw [Comodule.counit_matrixCoefficient]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Module.Basis.repr_self]
  -- Row orthogonality from `FA.mul.hom.map_coact`: `a i j * a i l = δ_{j, l} * a i j`.
  have ha_mul_row : ∀ i j l : S, a i j * a i l = if j = l then a i j else 0 := by
    intro i j l
    have hco := LinearMap.congr_fun FA.mul.hom.map_coact (b j ⊗ₜ[k] b l)
    have hlhs : (TensorProduct.map FA.mul.hom.toLinearMap LinearMap.id)
        (Comodule.coact (R := k) (C := H) (M := (A ⊗ A : FGComoduleCat.{u, v, u} k H))
          (b j ⊗ₜ[k] b l)) =
        ∑ r : S, b r ⊗ₜ[k] (a r j * a r l) := by
      have htc : Comodule.coact (R := k) (C := H) (M := (A ⊗ A : FGComoduleCat.{u, v, u} k H))
          (b j ⊗ₜ[k] b l) =
          Comodule.tensorCombine (R := k) (C := H) (M := A) (N := A)
            (Comodule.coact (R := k) (C := H) (b j) ⊗ₜ[k]
              Comodule.coact (R := k) (C := H) (b l)) :=
        Comodule.tensorCoact_tmul (R := k) (C := H) (M := A) (N := A) (b j) (b l)
      rw [htc, hcoact_b j, hcoact_b l, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, map_sum,
        Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · have hrr : FA.mul.hom.toLinearMap (b r ⊗ₜ[k] b r) = b r := by
          change b r * b r = b r; rw [hb_mul]; simp
        rw [hrr]
      · intro r' _ hr'
        have hrr' : FA.mul.hom.toLinearMap (b r ⊗ₜ[k] b r') = 0 := by
          change b r * b r' = 0; rw [hb_mul]; simp [hr'.symm]
        rw [hrr', TensorProduct.zero_tmul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hrhs : Comodule.coact (R := k) (C := H) (FA.mul.hom.toLinearMap (b j ⊗ₜ[k] b l)) =
        if j = l then ∑ r : S, b r ⊗ₜ[k] a r j else 0 := by
      change Comodule.coact (R := k) (C := H) (b j * b l) = _
      rw [hb_mul]
      by_cases hjl : j = l
      · subst hjl; simp [hcoact_b]
      · simp [hjl, map_zero]
    have heq : ∑ r : S, b r ⊗ₜ[k] (a r j * a r l) =
        if j = l then ∑ r : S, b r ⊗ₜ[k] a r j else 0 := by
      rw [← hlhs, ← hrhs]; exact hco
    have hcoord := congrArg
      (fun z : A ⊗[k] H ↦ (TensorProduct.lid k H) (TensorProduct.map (b.coord i) LinearMap.id z))
      heq
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self] at hcoord
      simpa [Finsupp.single_apply] using hcoord
    · simp only [hjl, ite_false, map_sum, map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self] at hcoord
      simpa [hjl, Finsupp.single_apply] using hcoord
  -- Column orthogonality from `FA.comul.hom.map_coact`: `a i j * a r j = δ_{i, r} * a i j`.
  have ha_mul_col : ∀ i r j : S, a i j * a r j = if i = r then a i j else 0 := by
    intro i r j
    have hco := LinearMap.congr_fun FA.comul.hom.map_coact (b j)
    have hlhs : (TensorProduct.map (frobComul FA) LinearMap.id)
        (Comodule.coact (R := k) (C := H) (b j)) =
        ∑ l : S, (b l ⊗ₜ[k] b l) ⊗ₜ[k] a l j := by
      rw [hcoact_b j, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hb_comul l]
    have hrhs : Comodule.coact (R := k) (C := H)
        (M := (A ⊗ A : FGComoduleCat.{u, v, u} k H)) (frobComul FA (b j)) =
        ∑ i₁ : S, ∑ i₂ : S, (b i₁ ⊗ₜ[k] b i₂) ⊗ₜ[k] (a i₁ j * a i₂ j) := by
      rw [hb_comul j]
      have htc : Comodule.coact (R := k) (C := H) (M := (A ⊗ A : FGComoduleCat.{u, v, u} k H))
          (b j ⊗ₜ[k] b j) =
          Comodule.tensorCombine (R := k) (C := H) (M := A) (N := A)
            (Comodule.coact (R := k) (C := H) (b j) ⊗ₜ[k]
              Comodule.coact (R := k) (C := H) (b j)) :=
        Comodule.tensorCoact_tmul (R := k) (C := H) (M := A) (N := A) (b j) (b j)
      rw [htc, hcoact_b j, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, map_sum, Comodule.tensorCombine_tmul_tmul]
    have heq : ∑ l : S, (b l ⊗ₜ[k] b l) ⊗ₜ[k] a l j =
        ∑ i₁ : S, ∑ i₂ : S, (b i₁ ⊗ₜ[k] b i₂) ⊗ₜ[k] (a i₁ j * a i₂ j) := by
      rw [← hlhs, ← hrhs]; exact hco
    let φ : (A ⊗[k] A) →ₗ[k] k :=
      TensorProduct.lift
        { toFun := fun x ↦ b.coord i x • b.coord r
          map_add' := fun x y ↦ by ext z; simp [add_mul]
          map_smul' := fun c x ↦ by ext z; simp [mul_assoc] }
    have hφ : ∀ u v : S, φ (b u ⊗ₜ[k] b v) = if u = i ∧ v = r then 1 else 0 := fun u v ↦ by
      change b.coord i (b u) * b.coord r (b v) = _
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hu : u = i <;> by_cases hv : v = r <;> simp [hu, hv]
    have hcoord := congrArg
      (fun z : (A ⊗[k] A) ⊗[k] H ↦
        (TensorProduct.lid k H) (TensorProduct.map φ LinearMap.id z))
      heq
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, hφ,
      TensorProduct.lid_tmul] at hcoord
    by_cases hir : i = r
    · subst hir
      have hl : ∑ l : S, (if l = i ∧ l = i then (1 : k) else 0) • a l j = a i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hr' : ∑ i₁ : S, ∑ i₂ : S, (if i₁ = i ∧ i₂ = i then (1 : k) else 0) •
          (a i₁ j * a i₂ j) = a i j * a i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro i₂ _ hi₂; simp [hi₂]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro i₁ _ hi₁
          exact Finset.sum_eq_zero fun i₂ _ ↦ by simp [hi₁]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hl, hr'] at hcoord
      simpa using hcoord.symm
    · have hl : ∑ l : S, (if l = i ∧ l = r then (1 : k) else 0) • a l j = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hnot : ¬ (l = i ∧ l = r) := fun ⟨h1, h2⟩ ↦ hir (h1.symm.trans h2)
        simp [hnot]
      have hr' : ∑ i₁ : S, ∑ i₂ : S, (if i₁ = i ∧ i₂ = r then (1 : k) else 0) •
          (a i₁ j * a i₂ j) = a i j * a r j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro i₂ _ hi₂; simp [hi₂]
          · intro hr0; exact absurd (Finset.mem_univ r) hr0
        · intro i₁ _ hi₁
          exact Finset.sum_eq_zero fun i₂ _ ↦ by simp [hi₁]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hl, hr'] at hcoord
      simpa [hir] using hcoord.symm
  -- Row sums equal `1` from `FA.unit.hom.map_coact`: `∑ j, a i j = 1`.
  have ha_sum_row : ∀ i : S, ∑ j : S, a i j = 1 := by
    intro i
    have hco := LinearMap.congr_fun FA.unit.hom.map_coact (1 : k)
    have hlhs : (TensorProduct.map FA.unit.hom.toLinearMap LinearMap.id)
        (Comodule.coact (R := k) (C := H) (M := 𝟙_ (FGComoduleCat.{u, v, u} k H)) (1 : k)) =
        (1 : FrobRing FA) ⊗ₜ[k] (1 : H) := by
      change (TensorProduct.map FA.unit.hom.toLinearMap LinearMap.id)
        ((1 : k) ⊗ₜ[k] (1 : H)) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    have hrhs : Comodule.coact (R := k) (C := H) (FA.unit.hom.toLinearMap (1 : k)) =
        ∑ r : S, b r ⊗ₜ[k] (∑ j : S, a r j) := by
      change Comodule.coact (R := k) (C := H) (1 : FrobRing FA) = _
      rw [← hb_sum, map_sum]
      conv_lhs =>
        arg 2; ext j
        rw [hcoact_b j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← TensorProduct.tmul_sum]
    have heq : (1 : FrobRing FA) ⊗ₜ[k] (1 : H) = ∑ r : S, b r ⊗ₜ[k] (∑ j : S, a r j) := by
      rw [← hlhs, ← hrhs]; exact hco
    have hcoord := congrArg
      (fun z : A ⊗[k] H ↦ (TensorProduct.lid k H) (TensorProduct.map (b.coord i) LinearMap.id z))
      heq
    have h1coord : b.coord i (1 : FrobRing FA) = 1 := by
      rw [← hb_sum, map_sum]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, h1coord, TensorProduct.lid_tmul,
      one_smul, map_sum, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at hcoord
    simpa using hcoord.symm
  -- Column sums equal `1` from `FA.counit.hom.map_coact`: `∑ i, a i j = 1`.
  have ha_sum_col : ∀ j : S, ∑ i : S, a i j = 1 := by
    intro j
    have hco := LinearMap.congr_fun FA.counit.hom.map_coact (b j)
    have hlhs : (TensorProduct.map (frobCounit FA) LinearMap.id)
        (Comodule.coact (R := k) (C := H) (b j)) = (1 : k) ⊗ₜ[k] (∑ i : S, a i j) := by
      rw [hcoact_b j, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, hb_counit, TensorProduct.tmul_sum]
    have hrhs : Comodule.coact (R := k) (C := H) (M := 𝟙_ (FGComoduleCat.{u, v, u} k H))
        (frobCounit FA (b j)) = (1 : k) ⊗ₜ[k] (1 : H) := by
      rw [hb_counit j]
      rfl
    have heq : (1 : k) ⊗ₜ[k] (∑ i : S, a i j) = (1 : k) ⊗ₜ[k] (1 : H) := by
      rw [← hlhs, ← hrhs]; exact hco
    have hrid := congrArg (TensorProduct.lid k H) heq
    simpa using hrid
  -- Antipode formula: `S(a i j) = a j i`.
  have ha_antipode : ∀ i j : S, HopfAlgebra.antipode k (a i j) = a j i := by
    intro i j
    have hant : ∀ r : S, ∑ l : S, HopfAlgebra.antipode k (a i l) * a l r =
        if i = r then 1 else 0 := by
      intro r
      have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (a i r)
      rw [hcomul_a i r, map_sum, map_sum] at h
      simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, hcounit_a] at h
      by_cases hir : i = r
      · subst hir; simpa using h
      · simpa [hir] using h
    have hsum_single : ∑ l : S, HopfAlgebra.antipode k (a i l) * (∑ r : S, a l r * a j r) =
        HopfAlgebra.antipode k (a i j) * ∑ r : S, a j r := by
      rw [Finset.sum_eq_single j]
      · congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ha_mul_col j j r]; simp
      · intro l _ hlj
        have h0 : ∑ r : S, a l r * a j r = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by rw [ha_mul_col l j r]; simp [hlj]
        rw [h0, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc
      HopfAlgebra.antipode k (a i j)
        = HopfAlgebra.antipode k (a i j) * ∑ r : S, a j r := by rw [ha_sum_row j, mul_one]
      _ = ∑ l : S, HopfAlgebra.antipode k (a i l) * (∑ r : S, a l r * a j r) := hsum_single.symm
      _ = ∑ r : S, (∑ l : S, HopfAlgebra.antipode k (a i l) * a l r) * a j r := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
      _ = ∑ r : S, (if i = r then (1 : H) else 0) * a j r := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hant r]
      _ = a j i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro r _ hri; simp [hri.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Step 4: Construct the orthogonal Hopf group partition `p σ := ∏ s : S, a (σ s) s` of `H`.
  let p : Equiv.Perm S → H := fun σ ↦ ∏ s : S, a (σ s) s
  have hprod_noninj : ∀ f : S → S, ¬ Function.Injective f → (∏ s : S, a (f s) s) = 0 := by
    intro f hf
    rw [Function.Injective] at hf
    push Not at hf
    rcases hf with ⟨s₁, s₂, hfeq, hsne⟩
    have hsplit : ∏ s : S, a (f s) s =
        (a (f s₁) s₁ * a (f s₂) s₂) * ∏ s ∈ (Finset.univ.erase s₁).erase s₂, a (f s) s := by
      have hs₁ : s₁ ∈ Finset.univ := Finset.mem_univ s₁
      have hs₂ : s₂ ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ s₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hs₁,
        ← Finset.mul_prod_erase (Finset.univ.erase s₁) _ hs₂, mul_assoc]
    rw [hsplit, hfeq, ha_mul_row (f s₂) s₁ s₂]
    simp [hsne]
  have hp_sum : ∑ σ : Equiv.Perm S, p σ = 1 := by
    have hall : ∑ f : S → S, ∏ s : S, a (f s) s = 1 := by
      have hps := Fintype.prod_sum (fun s i ↦ a i s)
      rw [← hps]
      exact Finset.prod_eq_one fun s _ ↦ ha_sum_col s
    rw [← hall]
    let ι : Equiv.Perm S → (S → S) := fun σ ↦ (σ : S → S)
    have hι : Function.Injective ι := fun σ τ h ↦ Equiv.ext (congrFun h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
    · exact (Finset.sum_image (f := fun f : S → S ↦ ∏ s : S, a (f s) s)
        (fun σ _ τ _ h ↦ hι h)).symm
    · intro f _ hf
      by_cases hinj : Function.Injective f
      · exfalso
        have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
        exact hf (Finset.mem_image.mpr ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩)
      · exact hprod_noninj f hinj
  have ha_eq_sum_p : ∀ i j : S, a i j = ∑ σ : Equiv.Perm S, if σ j = i then p σ else 0 := by
    intro i j
    calc
      a i j = a i j * ∑ σ : Equiv.Perm S, p σ := by rw [hp_sum, mul_one]
      _ = ∑ σ : Equiv.Perm S, a i j * p σ := Finset.mul_sum _ _ _
      _ = ∑ σ : Equiv.Perm S, if σ j = i then p σ else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            have hfactor : p σ = a (σ j) j * ∏ s ∈ Finset.univ.erase j, a (σ s) s :=
              (Finset.mul_prod_erase Finset.univ (fun s ↦ a (σ s) s) (Finset.mem_univ j)).symm
            rw [hfactor, ← mul_assoc, ha_mul_col i (σ j) j]
            by_cases hσ : σ j = i
            · rw [hσ]; simp
            · have hne : i ≠ σ j := Ne.symm hσ
              simp [hσ, hne]
  have hp_mul : ∀ σ τ : Equiv.Perm S, p σ * p τ = if σ = τ then p σ else 0 := by
    intro σ τ
    have hprod : p σ * p τ = ∏ s : S, (a (σ s) s * a (τ s) s) := Finset.prod_mul_distrib.symm
    rw [hprod]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [ite_true]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [ha_mul_col (σ s) (σ s) s]; simp
    · simp only [hστ, ite_false]
      have hex : ∃ s : S, σ s ≠ τ s := by
        by_contra hall
        push Not at hall
        exact hστ (Equiv.ext hall)
      rcases hex with ⟨s₀, hs₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [ha_mul_col]; simp [hs₀])
  have hp_comul : ∀ σ : Equiv.Perm S,
      Coalgebra.comul (R := k) (p σ) = ∑ τ : Equiv.Perm S, p τ ⊗ₜ[k] p (τ⁻¹ * σ) := by
    intro σ
    have hmul : Coalgebra.comul (R := k) (p σ) =
        ∏ s : S, Coalgebra.comul (R := k) (a (σ s) s) := by
      change Bialgebra.comulAlgHom k H (∏ s : S, a (σ s) s) = _
      exact map_prod (Bialgebra.comulAlgHom k H) _ _
    rw [hmul]
    have hstep : (∏ s : S, Coalgebra.comul (R := k) (a (σ s) s)) =
        ∏ s : S, ∑ l : S, a (σ s) l ⊗ₜ[k] a l s :=
      Finset.prod_congr rfl fun s _ ↦ hcomul_a (σ s) s
    rw [hstep, Fintype.prod_sum]
    have hterm : ∀ f : S → S,
        (∏ s : S, a (σ s) (f s) ⊗ₜ[k] a (f s) s) =
          (∏ s : S, a (σ s) (f s)) ⊗ₜ[k] (∏ s : S, a (f s) s) := fun f ↦ by
      refine Finset.induction_on (Finset.univ : Finset S) ?_ ?_
      · rfl
      · intro s t hs ih
        rw [Finset.prod_insert hs, Finset.prod_insert hs, Finset.prod_insert hs, ih,
          Algebra.TensorProduct.tmul_mul_tmul]
    simp_rw [hterm]
    let ι : Equiv.Perm S → (S → S) := fun τ ↦ (τ : S → S)
    have hι : Function.Injective ι := fun τ₁ τ₂ h ↦ Equiv.ext (congrFun h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
    · rw [Finset.sum_image (fun τ₁ _ τ₂ _ h ↦ hι h)]
      have hreidx : ∀ τ : Equiv.Perm S,
          (∏ s : S, a (σ s) (τ s)) = p (σ * τ⁻¹) := fun τ ↦ by
        change (∏ s : S, a (σ s) (τ s)) = ∏ t : S, a ((σ * τ⁻¹) t) t
        rw [← Equiv.prod_comp τ (fun t ↦ a ((σ * τ⁻¹) t) t)]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hst : (σ * τ⁻¹) (τ s) = σ s := by
          rw [Equiv.Perm.mul_apply]
          exact congrArg σ (τ.symm_apply_apply s)
        rw [hst]
      have hsum_reidx :
          (∑ x : Equiv.Perm S, (∏ s : S, a (σ s) (x s)) ⊗ₜ[k] p x) =
            ∑ x : Equiv.Perm S, p (σ * x⁻¹) ⊗ₜ[k] p x :=
        Finset.sum_congr rfl fun τ _ ↦ by rw [hreidx τ]
      change (∑ x : Equiv.Perm S, (∏ s : S, a (σ s) (x s)) ⊗ₜ[k] p x) = _
      rw [hsum_reidx]
      let ePerm : Equiv.Perm S ≃ Equiv.Perm S :=
        { toFun := fun ρ ↦ ρ⁻¹ * σ
          invFun := fun τ ↦ σ * τ⁻¹
          left_inv := fun ρ ↦ by
            change σ * (ρ⁻¹ * σ)⁻¹ = ρ
            rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
          right_inv := fun τ ↦ by
            change (σ * τ⁻¹)⁻¹ * σ = τ
            rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] }
      rw [← Equiv.sum_comp ePerm (fun τ ↦ p (σ * τ⁻¹) ⊗ₜ[k] p τ)]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hρ : σ * (ePerm ρ)⁻¹ = ρ := by
        change σ * (ρ⁻¹ * σ)⁻¹ = ρ
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hρ]
      rfl
    · intro f _ hf
      by_cases hinj : Function.Injective f
      · exfalso
        have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
        exact hf (Finset.mem_image.mpr ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩)
      · rw [hprod_noninj f hinj, TensorProduct.tmul_zero]
  have hp_counit : ∀ σ : Equiv.Perm S,
      Coalgebra.counit (R := k) (p σ) = if σ = 1 then 1 else 0 := by
    intro σ
    have hmul : Coalgebra.counit (R := k) (p σ) =
        ∏ s : S, Coalgebra.counit (R := k) (a (σ s) s) := by
      change Bialgebra.counitAlgHom k H (∏ s : S, a (σ s) s) = _
      exact map_prod (Bialgebra.counitAlgHom k H) _ _
    rw [hmul]
    by_cases hσ : σ = 1
    · subst hσ
      simp only [ite_true]
      exact Finset.prod_eq_one fun s _ ↦ by rw [hcounit_a]; simp
    · simp only [hσ, ite_false]
      have hex : ∃ s : S, σ s ≠ s := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      rcases hex with ⟨s₀, hs₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hcounit_a]; simp [hs₀])
  have hp_antipode : ∀ σ : Equiv.Perm S, HopfAlgebra.antipode k (p σ) = p σ⁻¹ := by
    intro σ
    have hmul : HopfAlgebra.antipode k (p σ) = ∏ s : S, HopfAlgebra.antipode k (a (σ s) s) := by
      change HopfAlgebra.antipodeAlgHom k H (∏ s : S, a (σ s) s) = _
      exact map_prod (HopfAlgebra.antipodeAlgHom k H) _ _
    rw [hmul]
    simp_rw [ha_antipode]
    change (∏ s : S, a s (σ s)) = ∏ t : S, a (σ⁻¹ t) t
    rw [← Equiv.prod_comp σ (fun t ↦ a (σ⁻¹ t) t)]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp
  -- Assemble the `OrthogonalHopfGroupPartition`:
  let P : OrthogonalHopfGroupPartition k H (Equiv.Perm S) :=
    { p := p
      sum_eq_one := hp_sum
      mul_eq := hp_mul
      comul_eq := hp_comul
      counit_eq := hp_counit
      antipode_eq := hp_antipode }
  -- Step 5: Construct the isomorphism `e : P.toFGComoduleCat.obj (FDRep.permRep k S) ≅ A`
  -- given by `eAlg.symm` on the underlying `k`-module, and verify Frobenius compatibility.
  let eLin : (S → k) ≃ₗ[k] (A : Type u) := eAlg.symm.toLinearEquiv
  have heLin_single : ∀ s : S, eLin (Pi.single s (1 : k)) = b s := fun s ↦
    (hb_apply s).symm
  let e : P.toFGComoduleCat.obj (FDRep.permRep k S) ≅ A :=
    FGComoduleCat.isoOfLinearEquiv (R := k) (C := H)
      (M := P.toFGComoduleCat.obj (FDRep.permRep k S)) (N := A) eLin <| by
      have hcoact_eq : TensorProduct.map eLin.toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
            P.repCoact (FDRep.permRep k S) =
          Comodule.coact (R := k) (C := H) (M := A) ∘ₗ eLin.toLinearMap := by
        refine FDRep.pi_single_ext fun j ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [P.repCoact_apply, heLin_single j, hcoact_b j, map_sum]
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
        conv_rhs =>
          arg 2; ext i
          rw [ha_eq_sum_p i j, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_eq_single (σ j)]
        · change eLin (FDRep.permRepresentation k S σ (Pi.single j 1)) ⊗ₜ[k] P.p σ =
            b (σ j) ⊗ₜ[k] (if σ j = σ j then p σ else 0)
          rw [FDRep.permRepresentation_single, heLin_single]
          simp [P]
        · intro i _ hi; simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ (σ j)) h
      exact hcoact_eq
  refine ⟨P, e, ?_⟩
  refine
    { map_mul := ?_
      map_unit := ?_
      map_comul := ?_
      map_counit := ?_ }
  · simp only [CommFrobeniusAlg.map_mul, FDRep.permFrobeniusAlg_mul]
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine TensorProduct.ext' fun (f g : S → k) ↦ ?_
    have hμ : (Functor.LaxMonoidal.μ P.toFGComoduleCat (FDRep.permRep k S)
        (FDRep.permRep k S)).hom.toLinearMap (f ⊗ₜ[k] g) = f ⊗ₜ[k] g :=
      P.μ_toFGComoduleCat_apply (FDRep.permRep k S) (FDRep.permRep k S) (f ⊗ₜ[k] g)
    change FA.mul.hom.toLinearMap (eLin f ⊗ₜ[k] eLin g) =
      eLin ((P.toFGComoduleCat.map (FDRep.permMul k S)).hom.toLinearMap
        ((Functor.LaxMonoidal.μ P.toFGComoduleCat (FDRep.permRep k S)
          (FDRep.permRep k S)).hom.toLinearMap (f ⊗ₜ[k] g)))
    rw [hμ]
    change eAlg.symm f * eAlg.symm g = eAlg.symm (f * g)
    exact (map_mul eAlg.symm f g).symm
  · simp only [CommFrobeniusAlg.map_unit, FDRep.permFrobeniusAlg_unit]
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    ext1
    change eLin ((P.toFGComoduleCat.map (FDRep.permUnit k S)).hom.toLinearMap
        ((Functor.LaxMonoidal.ε P.toFGComoduleCat).hom.toLinearMap (1 : k))) =
      FA.unit.hom.toLinearMap (1 : k)
    rw [P.ε_toFGComoduleCat_apply]
    change eAlg.symm (1 : S → k) = (1 : FrobRing FA)
    exact map_one eAlg.symm
  · simp only [CommFrobeniusAlg.map_comul, FDRep.permFrobeniusAlg_comul]
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine FDRep.pi_single_ext fun s ↦ ?_
    have hδ := P.δ_toFGComoduleCat_apply (FDRep.permRep k S) (FDRep.permRep k S)
      (FDRep.permComulLinear k S (Pi.single s (1 : k)))
    change frobComul FA (eLin (Pi.single s (1 : k))) =
      (TensorProduct.map eLin.toLinearMap eLin.toLinearMap)
        ((Functor.OplaxMonoidal.δ P.toFGComoduleCat (FDRep.permRep k S)
          (FDRep.permRep k S)).hom.toLinearMap
          (FDRep.permComulLinear k S (Pi.single s (1 : k))))
    rw [hδ, heLin_single s, hb_comul s, FDRep.permComulLinear_single, TensorProduct.map_tmul]
    simp [heLin_single]
  · simp only [CommFrobeniusAlg.map_counit, FDRep.permFrobeniusAlg_counit]
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine FDRep.pi_single_ext fun s ↦ ?_
    have hη := P.η_toFGComoduleCat_apply (FDRep.permCounitLinear k S (Pi.single s (1 : k)))
    change frobCounit FA (eLin (Pi.single s (1 : k))) =
      (Functor.OplaxMonoidal.η P.toFGComoduleCat).hom.toLinearMap
        (FDRep.permCounitLinear k S (Pi.single s (1 : k)))
    rw [hη, heLin_single s, hb_counit s]
    exact (FDRep.permCounitLinear_single k S s).symm

end HopfGelfand

end CategoryTheory
