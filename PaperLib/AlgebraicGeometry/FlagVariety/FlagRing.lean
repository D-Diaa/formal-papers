/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import PaperLib.AlgebraicTopology.CharacteristicClass.SplittingPrinciple

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Iterated Flag Intersection Rings, Staircase Basis, and Demazure Trace

This module develops the universal iterated Grothendieck complete-flag algebra
$\mathrm{FlAlg}_R(n, c)$ associated to a formal Chern tuple $c = (c_0, \dots, c_{n-1}) \in R^n$
over an arbitrary commutative ring $R$, together with its free staircase monomial $R$-basis of rank
$n!$, faithfully flat Leray–Hirsch decomposition, complete linear Chern factorization and two-way
Borel–Hirzebruch splitting principle, and top-degree Grothendieck–Demazure trace functional.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.FlagVariety.stepChernPoly`,
  `PaperLib.AlgebraicGeometry.FlagVariety.stepChern`: residual step Chern polynomial and tuple.
* `PaperLib.AlgebraicGeometry.FlagVariety.FlagAlgebra`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagRoots`: iterated Grothendieck complete-flag
  $R$-algebra and tautological line-bundle roots $\xi = (\xi_0, \dots, \xi_{n-1})$.
* `PaperLib.AlgebraicGeometry.FlagVariety.StaircaseIdx`,
  `PaperLib.AlgebraicGeometry.FlagVariety.topStaircaseIdx`,
  `PaperLib.AlgebraicGeometry.FlagVariety.staircaseMonomial`,
  `PaperLib.AlgebraicGeometry.FlagVariety.staircaseBasis`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagLerayHirschEquiv`: staircase exponent index type of
  cardinality $n!$, top staircase exponent of degree $\binom{n}{2}$, staircase monomials, free
  $R$-basis of rank $n!$, and Leray–Hirsch isomorphism.
* `PaperLib.AlgebraicGeometry.FlagVariety.flagTrace`: iterated Grothendieck–Demazure fundamental
  trace functional.

## Main results

* `PaperLib.AlgebraicGeometry.FlagVariety.card_staircaseIdx`,
  `PaperLib.AlgebraicGeometry.FlagVariety.sum_topStaircaseIdx`,
  `PaperLib.AlgebraicGeometry.FlagVariety.rank_flagAlgebra`,
  `PaperLib.AlgebraicGeometry.FlagVariety.algebraMap_flagAlgebra_injective`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagLerayHirschEquiv_apply`: staircase cardinality,
  split injectivity of $R \to \mathrm{FlAlg}_R(n, c)$, free rank $n!$, faithful flatness, and
  Leray–Hirsch basis decomposition.
* `PaperLib.AlgebraicGeometry.FlagVariety.map_grothendieckChernPoly_flagAlgebra`,
  `PaperLib.AlgebraicGeometry.FlagVariety.chernClass_flagRoots`,
  `PaperLib.AlgebraicGeometry.FlagVariety.instIsChernSplittingExtensionFlagAlgebra`,
  `PaperLib.AlgebraicGeometry.FlagVariety.borelHirzebruchEval_eq_iff_aeval_flagRoots_eq`:
  complete linear Chern factorization and two-way Borel–Hirzebruch splitting principle.
* `PaperLib.AlgebraicGeometry.FlagVariety.flagTrace_staircaseMonomial`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTrace_eq_coord_topStaircaseIdx`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTrace_topStaircase`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTrace_algebraMap_of_two_le`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagRoots_zero_pow_eq_zero`: top-staircase duality,
  scalar vanishing in positive fiber dimension ($n \ge 2$), and nilpotency at $c = 0$.

## References

* [W. Fulton, *Intersection Theory*][fulton_1998] (1998), 2nd ed., Springer-Verlag, Berlin,
  Ch. 3, Section 3.2; Ch. 14, ISBN 978-3-540-62046-4.
* Alexander Grothendieck, *La théorie des classes de Chern*, Bulletin de la Société Mathématique
  de France, **86** (1958), 137--154.
* Armand Borel and Friedrich Hirzebruch, *Characteristic classes and homogeneous spaces, I*,
  American Journal of Mathematics, **80** (1958), 458--538.
* Michel Demazure, *Invariants symétriques entiers des groupes de Weyl et torsion*, Inventiones
  Mathematicae, **21** (1973), 287--301.

## Tags

flag variety, Grothendieck ring, Chern polynomial, staircase basis, splitting principle,
Demazure trace, Leray-Hirsch
-/

public section

open Polynomial TensorProduct AlgebraicTopology AlgebraicGeometry.ProjectiveBundle

namespace PaperLib.AlgebraicGeometry.FlagVariety

universe u

section StepChern

variable {R : Type u} [CommRing R] {m : ℕ}

/-- Monic degree-$m$ quotient polynomial
$Q_c(X) = P_c(X) / (X - \xi_c) \in \mathrm{AdjoinRoot}(P_c)[X]$ obtained by dividing the
Grothendieck Chern polynomial $P_c(X)$ of $c : \mathrm{Fin}\,(m + 1) \to R$ by the linear factor of
its tautological root. -/
noncomputable def stepChernPoly (c : Fin (m + 1) → R) :
    (AdjoinRoot (grothendieckChernPoly c))[X] :=
  (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) /ₘ
    (X - C (tautologicalClass c))

/-- Definitional unfolding of `stepChernPoly`. -/
lemma stepChernPoly_def (c : Fin (m + 1) → R) :
    stepChernPoly c =
      (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) /ₘ
        (X - C (tautologicalClass c)) := by rfl

/-- Residual rank-$m$ Chern class tuple $c' : \mathrm{Fin}\,m \to \mathrm{AdjoinRoot}(P_c)$
representing the universal rank-$m$ quotient bundle on the first projective-bundle step, defined by
$c'_k = (-1)^{k+1} [X^{m - 1 - k}] Q_c(X)$. -/
noncomputable def stepChern (c : Fin (m + 1) → R) :
    Fin m → AdjoinRoot (grothendieckChernPoly c) :=
  fun k ↦ (-1 : AdjoinRoot (grothendieckChernPoly c)) ^ (k.val + 1) *
    (stepChernPoly c).coeff (m - 1 - k.val)

/-- Definitional unfolding of `stepChern`. -/
lemma stepChern_def (c : Fin (m + 1) → R) :
    stepChern c = fun k : Fin m ↦
      (-1 : AdjoinRoot (grothendieckChernPoly c)) ^ (k.val + 1) *
        (stepChernPoly c).coeff (m - 1 - k.val) := by rfl

/-- Evaluation of the residual Chern tuple `stepChern c` at index `k`. -/
@[simp, grind =] lemma stepChern_apply (c : Fin (m + 1) → R) (k : Fin m) :
    stepChern c k = (-1 : AdjoinRoot (grothendieckChernPoly c)) ^ (k.val + 1) *
      (stepChernPoly c).coeff (m - 1 - k.val) := by rfl

/-- Exact Euclidean factorization $P_c(X) = (X - \xi_c) Q_c(X)$ in
$\mathrm{AdjoinRoot}(P_c)[X]$. -/
theorem map_grothendieckChernPoly_eq_mul_stepChernPoly (c : Fin (m + 1) → R) :
    (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) =
      (X - C (tautologicalClass c)) * stepChernPoly c := by
  have hdvd : (X - C (tautologicalClass c)) ∣
      (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) := by
    rw [dvd_iff_isRoot, tautologicalClass_def]
    exact AdjoinRoot.isRoot_root (grothendieckChernPoly c)
  have hmod : (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) %ₘ
      (X - C (tautologicalClass c)) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C _)).mpr hdvd
  have hdiv := modByMonic_add_div
    ((grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)))
    (X - C (tautologicalClass c))
  rw [hmod, zero_add, ← stepChernPoly_def] at hdiv
  exact hdiv.symm

/-- The quotient polynomial `stepChernPoly c` is monic over $\mathrm{AdjoinRoot}(P_c)$. -/
theorem monic_stepChernPoly (c : Fin (m + 1) → R) : (stepChernPoly c).Monic := by
  rcases subsingleton_or_nontrivial (AdjoinRoot (grothendieckChernPoly c)) with _ | _
  · exact Subsingleton.elim _ 1
  · have hlc : ((X - C (tautologicalClass c)) * stepChernPoly c).leadingCoeff =
        (stepChernPoly c).leadingCoeff :=
      leadingCoeff_monic_mul (monic_X_sub_C _)
    rw [← map_grothendieckChernPoly_eq_mul_stepChernPoly c,
      ((monic_grothendieckChernPoly c).map _).leadingCoeff] at hlc
    exact hlc.symm

private lemma natDegree_stepChernPoly_aux (c : Fin (m + 1) → R)
    [Nontrivial (AdjoinRoot (grothendieckChernPoly c))] :
    (stepChernPoly c).natDegree = m := by
  have hR : Nontrivial R :=
    @RingHom.domain_nontrivial _ _ _ _ (AdjoinRoot.of (grothendieckChernPoly c)) ‹_›
  rw [stepChernPoly_def, natDegree_divByMonic _ (monic_X_sub_C _),
    (monic_grothendieckChernPoly c).natDegree_map, natDegree_grothendieckChernPoly c,
    natDegree_X_sub_C]
  omega

/-- Over a nontrivial base ring $R$, `stepChernPoly c` has polynomial degree $m$. -/
theorem degree_stepChernPoly [Nontrivial R] (c : Fin (m + 1) → R) :
    (stepChernPoly c).degree = m := by
  rw [degree_eq_natDegree (monic_stepChernPoly c).ne_zero, natDegree_stepChernPoly_aux c]

/-- The Grothendieck Chern polynomial of `stepChern c` recovers `stepChernPoly c`:
$P_{c'}(X) = Q_c(X)$. -/
@[simp, grind =] theorem grothendieckChernPoly_stepChern (c : Fin (m + 1) → R) :
    grothendieckChernPoly (stepChern c) = stepChernPoly c := by
  rcases subsingleton_or_nontrivial (AdjoinRoot (grothendieckChernPoly c)) with _ | _
  · exact Subsingleton.elim _ _
  · ext d
    rcases lt_trichotomy d m with hlt | rfl | hgt
    · rw [coeff_grothendieckChernPoly_lt (stepChern c) hlt, stepChern_apply]
      have hrev : ((⟨d, hlt⟩ : Fin m).rev : ℕ) = m - (d + 1) := Fin.val_rev _
      have hexp1 : m - d = m - (d + 1) + 1 := by omega
      have hexp2 : m - 1 - (m - (d + 1)) = d := by omega
      rw [hrev, hexp1, hexp2, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    · rw [coeff_grothendieckChernPoly_self]
      have hd := natDegree_stepChernPoly_aux c
      have hlc : (stepChernPoly c).coeff (stepChernPoly c).natDegree = 1 :=
        (monic_stepChernPoly c).leadingCoeff
      rw [hd] at hlc
      exact hlc.symm
    · rw [coeff_grothendieckChernPoly_of_gt _ hgt]
      symm
      apply coeff_eq_zero_of_natDegree_lt
      rwa [natDegree_stepChernPoly_aux c]

/-- One-step Whitney–Grothendieck factorization
$P_c(X) = (X - \xi_c) P_{c'}(X)$ in $\mathrm{AdjoinRoot}(P_c)[X]$. -/
theorem map_grothendieckChernPoly_eq_mul_grothendieckChernPoly_stepChern
    (c : Fin (m + 1) → R) :
    (grothendieckChernPoly c).map (AdjoinRoot.of (grothendieckChernPoly c)) =
      (X - C (tautologicalClass c)) * grothendieckChernPoly (stepChern c) := by
  rw [grothendieckChernPoly_stepChern, map_grothendieckChernPoly_eq_mul_stepChernPoly]

end StepChern

section FlagTower

/-- Underlying recursive $n$-step Grothendieck complete-flag tower over $R$. -/
@[expose] def FlagAlgebraAux : ∀ (n : ℕ) (R : Type u) [CommRing R], (Fin n → R) → Type u
  | 0, R, _, _ => R
  | m + 1, _, _, c => FlagAlgebraAux m (AdjoinRoot (grothendieckChernPoly c)) (stepChern c)

/-- Canonical `CommRing` instance on `FlagAlgebraAux n R c`. -/
noncomputable instance instCommRingFlagAlgebraAux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] (c : Fin n → R), CommRing (FlagAlgebraAux n R c)
  | 0, _, inst, _ => inst
  | m + 1, _, _, c =>
    instCommRingFlagAlgebraAux m (AdjoinRoot (grothendieckChernPoly c)) (stepChern c)

/-- Canonical `Algebra S` instance on `FlagAlgebraAux n R c` avoiding `Nat`/`Int` SMul diamonds. -/
noncomputable instance instAlgebraFlagAlgebraAux :
    ∀ (n : ℕ) {S : Type*} [CommSemiring S] (R : Type u) [CommRing R] [Algebra S R]
      (c : Fin n → R), Algebra S (FlagAlgebraAux n R c)
  | 0, _, _, _, _, instA, _ => instA
  | m + 1, _, _, _, _, _, c =>
    instAlgebraFlagAlgebraAux m (AdjoinRoot (grothendieckChernPoly c)) (stepChern c)

private lemma algebraMap_flagAlgebraAux_step_apply :
    ∀ (n : ℕ) {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
      (d : Fin n → B) (a : A),
      algebraMap A (FlagAlgebraAux n B d) a =
        algebraMap B (FlagAlgebraAux n B d) (algebraMap A B a)
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, A, _, B, _, _, d, a =>
    (algebraMap_flagAlgebraAux_step_apply m (A := A) (B := AdjoinRoot (grothendieckChernPoly d))
      (stepChern d) a).trans
      (algebraMap_flagAlgebraAux_step_apply m (A := B) (B := AdjoinRoot (grothendieckChernPoly d))
        (stepChern d) (algebraMap A B a)).symm

private lemma algebraMap_flagAlgebraAux_apply :
    ∀ (n : ℕ) {S : Type*} [CommSemiring S] {R : Type u} [CommRing R] [Algebra S R]
      (c : Fin n → R) (s : S),
      algebraMap S (FlagAlgebraAux n R c) s =
        algebraMap R (FlagAlgebraAux n R c) (algebraMap S R s)
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, S, _, R, _, _, c, s =>
    (algebraMap_flagAlgebraAux_apply m (S := S) (R := AdjoinRoot (grothendieckChernPoly c))
      (stepChern c) s).trans
      (algebraMap_flagAlgebraAux_step_apply m (A := R)
        (B := AdjoinRoot (grothendieckChernPoly c)) (stepChern c) (algebraMap S R s)).symm

/-- Recursive tuple of tautological roots in `FlagAlgebraAux n R c`. -/
noncomputable def flagAlgebraAuxRoots :
    ∀ (n : ℕ) (R : Type u) [CommRing R] (c : Fin n → R), Fin n → FlagAlgebraAux n R c
  | 0, _, _, _ => Fin.elim0
  | m + 1, _, _, c =>
    Fin.cons
      (algebraMap (AdjoinRoot (grothendieckChernPoly c))
        (FlagAlgebraAux m (AdjoinRoot (grothendieckChernPoly c)) (stepChern c))
        (tautologicalClass c))
      (flagAlgebraAuxRoots m (AdjoinRoot (grothendieckChernPoly c)) (stepChern c))

/-- Universal iterated Grothendieck complete-flag $R$-algebra $\mathrm{FlAlg}_R(n, c)$ associated
to a formal Chern tuple $c : \mathrm{Fin}\,n \to R$. -/
@[ext]
structure FlagAlgebra {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) : Type u where
  /-- Underlying element of the recursive $n$-step Grothendieck quotient tower. -/
  raw : FlagAlgebraAux n R c

namespace FlagAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} {c : Fin n → R}

/-- Canonical commutative ring structure on `FlagAlgebra c`. -/
noncomputable instance instCommRing : CommRing (FlagAlgebra c) :=
  @Function.Injective.commRing _ _ raw (fun _ _ ↦ FlagAlgebra.ext)
    ⟨fun a b ↦ ⟨a.raw + b.raw⟩⟩ ⟨fun a b ↦ ⟨a.raw * b.raw⟩⟩ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨fun a ↦ ⟨-a.raw⟩⟩
    ⟨fun a b ↦ ⟨a.raw - b.raw⟩⟩ ⟨fun m a ↦ ⟨m • a.raw⟩⟩ ⟨fun m a ↦ ⟨m • a.raw⟩⟩
    ⟨fun a m ↦ ⟨a.raw ^ m⟩⟩ ⟨fun m ↦ ⟨m⟩⟩ ⟨fun m ↦ ⟨m⟩⟩ _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence between `FlagAlgebra c` and the underlying tower `FlagAlgebraAux n R c`. -/
noncomputable def rawRingEquiv (c : Fin n → R) :
    FlagAlgebra c ≃+* FlagAlgebraAux n R c where
  toFun s := s.raw
  invFun r := ⟨r⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Forward evaluation of `FlagAlgebra.rawRingEquiv`. -/
@[simp, grind =] lemma rawRingEquiv_apply (c : Fin n → R) (s : FlagAlgebra c) :
    rawRingEquiv c s = s.raw := by rfl

/-- Inverse evaluation of `FlagAlgebra.rawRingEquiv`. -/
@[simp, grind =] lemma rawRingEquiv_symm_apply (c : Fin n → R)
    (r : FlagAlgebraAux n R c) :
    (rawRingEquiv c).symm r = ⟨r⟩ := by rfl

/-- Canonical $S$-algebra structure on `FlagAlgebra c` for any `[Algebra S R]`. -/
noncomputable instance instAlgebra {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (FlagAlgebra c) where
  smul s a := ⟨s • a.raw⟩
  algebraMap :=
    { toFun s := ⟨algebraMap S (FlagAlgebraAux n R c) s⟩
      map_one' := FlagAlgebra.ext (map_one _)
      map_mul' _ _ := FlagAlgebra.ext (map_mul _ _ _)
      map_zero' := FlagAlgebra.ext (map_zero _)
      map_add' _ _ := FlagAlgebra.ext (map_add _ _ _) }
  commutes' s a := FlagAlgebra.ext (Algebra.commutes s a.raw)
  smul_def' s a := FlagAlgebra.ext (Algebra.smul_def s a.raw)

/-- Scalar tower compatibility $S \to R \to \mathrm{FlagAlgebra}\,c$. -/
instance instIsScalarTower {S : Type*} [CommSemiring S] [Algebra S R] :
    IsScalarTower S R (FlagAlgebra c) :=
  IsScalarTower.of_algebraMap_eq fun s ↦ FlagAlgebra.ext (algebraMap_flagAlgebraAux_apply n c s)

/-- Base-case $R$-algebra isomorphism $\mathrm{FlAlg}_R(0, c) \simeq_{\mathrm{Alg}} R$. -/
noncomputable def zeroAlgEquiv (c : Fin 0 → R) : FlagAlgebra c ≃ₐ[R] R where
  toFun s := s.raw
  invFun r := ⟨r⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Forward evaluation of `FlagAlgebra.zeroAlgEquiv`. -/
@[simp, grind =] lemma zeroAlgEquiv_apply (c : Fin 0 → R) (s : FlagAlgebra c) :
    zeroAlgEquiv c s = s.raw := by rfl

/-- Inverse evaluation of `FlagAlgebra.zeroAlgEquiv`. -/
@[simp, grind =] lemma zeroAlgEquiv_symm_apply (c : Fin 0 → R) (r : R) :
    (zeroAlgEquiv c).symm r = ⟨r⟩ := by rfl

/-- Inductive step $R$-algebra isomorphism
$\mathrm{FlAlg}_R(m + 1, c) \simeq_{\mathrm{Alg}} \mathrm{FlAlg}_{A_1}(m, c')$ where
$A_1 = \mathrm{AdjoinRoot}(P_c)$ and $c' = \mathrm{stepChern}\,c$. -/
noncomputable def stepAlgEquiv {m : ℕ} (c : Fin (m + 1) → R) :
    FlagAlgebra c ≃ₐ[R] FlagAlgebra (stepChern c) where
  toFun s := ⟨s.raw⟩
  invFun t := ⟨t.raw⟩
  left_inv s := by cases s; rfl
  right_inv t := by cases t; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Forward evaluation of `FlagAlgebra.stepAlgEquiv`. -/
@[grind =] lemma stepAlgEquiv_apply {m : ℕ} (c : Fin (m + 1) → R) (s : FlagAlgebra c) :
    stepAlgEquiv c s = ⟨s.raw⟩ := by rfl

/-- Inverse evaluation of `FlagAlgebra.stepAlgEquiv`. -/
@[grind =] lemma stepAlgEquiv_symm_apply {m : ℕ} (c : Fin (m + 1) → R)
    (t : FlagAlgebra (stepChern c)) :
    (stepAlgEquiv c).symm t = ⟨t.raw⟩ := by rfl

end FlagAlgebra

/-- Tautological line-bundle classes $\xi = (\xi_0, \dots, \xi_{n-1})$ in `FlagAlgebra c`. -/
noncomputable def flagRoots {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Fin n → FlagAlgebra c :=
  fun i ↦ ⟨flagAlgebraAuxRoots n R c i⟩

/-- Definitional unfolding of `flagRoots`. -/
lemma flagRoots_def {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    flagRoots c = fun i : Fin n ↦ ⟨flagAlgebraAuxRoots n R c i⟩ := by rfl

/-- Under `FlagAlgebra.stepAlgEquiv`, the initial tautological root $\xi_0$ maps to the base-changed
tautological class of the first projective-bundle step. -/
@[simp, grind =] lemma stepAlgEquiv_flagRoots_zero {R : Type u} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → R) :
    FlagAlgebra.stepAlgEquiv c (flagRoots c 0) =
      algebraMap (AdjoinRoot (grothendieckChernPoly c)) (FlagAlgebra (stepChern c))
        (tautologicalClass c) := by rfl

/-- Under `FlagAlgebra.stepAlgEquiv`, the shifted tautological root $\xi_{j+1}$ maps to the $j$-th
tautological root of `stepChern c`. -/
@[simp, grind =] lemma stepAlgEquiv_flagRoots_succ {R : Type u} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → R) (j : Fin m) :
    FlagAlgebra.stepAlgEquiv c (flagRoots c j.succ) = flagRoots (stepChern c) j := by rfl

/-- Under `(FlagAlgebra.stepAlgEquiv c).symm`, the base-changed tautological class maps to the
initial tautological root $\xi_0$. -/
@[simp, grind =] lemma stepAlgEquiv_symm_algebraMap_tautologicalClass {R : Type u} [CommRing R]
    {m : ℕ} (c : Fin (m + 1) → R) :
    (FlagAlgebra.stepAlgEquiv c).symm
      (algebraMap (AdjoinRoot (grothendieckChernPoly c)) (FlagAlgebra (stepChern c))
        (tautologicalClass c)) = flagRoots c 0 := by rfl

/-- Under `(FlagAlgebra.stepAlgEquiv c).symm`, the $j$-th tautological root of `stepChern c` maps
to the shifted tautological root $\xi_{j+1}$. -/
@[simp, grind =] lemma stepAlgEquiv_symm_flagRoots {R : Type u} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → R) (j : Fin m) :
    (FlagAlgebra.stepAlgEquiv c).symm (flagRoots (stepChern c) j) = flagRoots c j.succ := by rfl

end FlagTower

section StaircaseBasis

/-- Staircase exponent index set $\mathrm{Stair}(n) = \prod_{i=0}^{n-1} \{0, \dots, n - 1 - i\}$
parametrizing standard monomials in the complete-flag intersection ring of rank $n$. -/
@[expose] def StaircaseIdx (n : ℕ) : Type :=
  ∀ i : Fin n, Fin (n - i.val)

/-- Definitional unfolding of `StaircaseIdx`. -/
lemma staircaseIdx_def (n : ℕ) : StaircaseIdx n = ∀ i : Fin n, Fin (n - i.val) := rfl

/-- Finite-type instance on `StaircaseIdx n`. -/
instance instFintypeStaircaseIdx (n : ℕ) : Fintype (StaircaseIdx n) :=
  inferInstanceAs (Fintype (∀ i : Fin n, Fin (n - i.val)))

/-- Decidable equality on `StaircaseIdx n`. -/
instance instDecidableEqStaircaseIdx (n : ℕ) : DecidableEq (StaircaseIdx n) :=
  inferInstanceAs (DecidableEq (∀ i : Fin n, Fin (n - i.val)))

/-- Unique inhabitant of `StaircaseIdx 0`. -/
instance instUniqueStaircaseIdxZero : Unique (StaircaseIdx 0) where
  default i := i.elim0
  uniq _ := funext fun i ↦ i.elim0

/-- Zero staircase exponent $(0, \dots, 0) \in \mathrm{Stair}(n)$. -/
instance instZeroStaircaseIdx (n : ℕ) : Zero (StaircaseIdx n) where
  zero i := ⟨0, by omega⟩

/-- Componentwise evaluation of the zero staircase exponent `0 : StaircaseIdx n`. -/
@[simp, grind =] lemma staircaseIdx_zero_apply {n : ℕ} (i : Fin n) :
    (0 : StaircaseIdx n) i = ⟨0, by omega⟩ := rfl

/-- Natural-number value of each component of `0 : StaircaseIdx n`. -/
@[simp, grind =] lemma staircaseIdx_zero_val {n : ℕ} (i : Fin n) :
    ((0 : StaircaseIdx n) i).val = 0 := rfl

/-- Nonemptiness of `StaircaseIdx n` via `0`. -/
instance instInhabitedStaircaseIdx (n : ℕ) : Inhabited (StaircaseIdx n) := ⟨0⟩

/-- Top-degree staircase exponent $\delta_n = (n - 1, n - 2, \dots, 1, 0) \in \mathrm{Stair}(n)$. -/
def topStaircaseIdx (n : ℕ) : StaircaseIdx n :=
  fun i ↦ ⟨n - 1 - i.val, by omega⟩

/-- Definitional unfolding of `topStaircaseIdx`. -/
lemma topStaircaseIdx_def (n : ℕ) :
    topStaircaseIdx n = fun i : Fin n ↦ ⟨n - 1 - i.val, by omega⟩ := by rfl

/-- Componentwise evaluation of `topStaircaseIdx n`. -/
@[grind =] lemma topStaircaseIdx_apply {n : ℕ} (i : Fin n) :
    topStaircaseIdx n i = ⟨n - 1 - i.val, by omega⟩ := by rfl

/-- Natural-number value of the $i$-th component of `topStaircaseIdx n`. -/
@[simp, grind =] lemma topStaircaseIdx_val {n : ℕ} (i : Fin n) :
    (topStaircaseIdx n i).val = n - 1 - i.val := by rfl

private lemma zero_eq_topStaircaseIdx_iff {n : ℕ} :
    (0 : StaircaseIdx n) = topStaircaseIdx n ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hgt
    have hpos : 0 < n := by omega
    have h0 := congr_arg (fun e : StaircaseIdx n ↦ (e ⟨0, hpos⟩).val) h
    simp only [staircaseIdx_zero_val, topStaircaseIdx_val] at h0
    omega
  · funext i
    apply Fin.ext
    simp only [staircaseIdx_zero_val, topStaircaseIdx_val]
    omega

/-- Recursive head-tail equivalence $\mathrm{Fin}\,(m + 1) \times \mathrm{Stair}(m) \simeq
\mathrm{Stair}(m + 1)$ prepending an initial exponent $e_0 \in \{0, \dots, m\}$. -/
def staircaseConsEquiv (m : ℕ) : Fin (m + 1) × StaircaseIdx m ≃ StaircaseIdx (m + 1) where
  toFun p i := Fin.cases (motive := fun i : Fin (m + 1) ↦ Fin (m + 1 - i.val)) p.1
    (fun j ↦ ⟨(p.2 j).val, by have h := (p.2 j).isLt; simp only [Fin.val_succ]; omega⟩) i
  invFun e := (e 0, fun j ↦ ⟨(e j.succ).val, by
    have h := (e j.succ).isLt; simp only [Fin.val_succ] at h; omega⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    exact Prod.ext rfl (funext fun _ ↦ Fin.ext rfl)
  right_inv e := by
    funext i
    refine Fin.cases rfl (fun _ ↦ Fin.ext rfl) i

/-- Initial component of `staircaseConsEquiv m p`. -/
@[simp, grind =] lemma staircaseConsEquiv_apply_zero {m : ℕ}
    (p : Fin (m + 1) × StaircaseIdx m) :
    staircaseConsEquiv m p 0 = p.1 := by rfl

/-- Shifted component value of `staircaseConsEquiv m p`. -/
@[simp, grind =] lemma staircaseConsEquiv_apply_succ_val {m : ℕ}
    (p : Fin (m + 1) × StaircaseIdx m) (j : Fin m) :
    (staircaseConsEquiv m p j.succ).val = (p.2 j).val := by rfl

/-- Head component of `(staircaseConsEquiv m).symm e`. -/
@[simp, grind =] lemma staircaseConsEquiv_symm_fst {m : ℕ} (e : StaircaseIdx (m + 1)) :
    ((staircaseConsEquiv m).symm e).1 = e 0 := by rfl

/-- Tail component value of `(staircaseConsEquiv m).symm e`. -/
@[simp, grind =] lemma staircaseConsEquiv_symm_snd_val {m : ℕ} (e : StaircaseIdx (m + 1))
    (j : Fin m) :
    (((staircaseConsEquiv m).symm e).2 j).val = (e j.succ).val := by rfl

private lemma staircaseConsEquiv_top (m : ℕ) :
    staircaseConsEquiv m (Fin.last m, topStaircaseIdx m) = topStaircaseIdx (m + 1) := by
  funext i
  refine Fin.cases (Fin.ext ?_) (fun j ↦ Fin.ext ?_) i
  · simp
  · simp only [staircaseConsEquiv_apply_succ_val, topStaircaseIdx_val, Fin.val_succ]
    omega

/-- The staircase index set $\mathrm{Stair}(n)$ has cardinality $n!$. -/
theorem card_staircaseIdx (n : ℕ) :
    Fintype.card (StaircaseIdx n) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← Fintype.card_congr (staircaseConsEquiv m), Fintype.card_prod, Fintype.card_fin,
      ih, Nat.factorial_succ]

/-- The total degree $\sum_{i=0}^{n-1} (n - 1 - i)$ of the top staircase exponent $\delta_n$ equals
$\binom{n}{2}$. -/
theorem sum_topStaircaseIdx (n : ℕ) :
    (∑ i : Fin n, (topStaircaseIdx n i).val) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, topStaircaseIdx_val, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have htail : (∑ j : Fin m, (topStaircaseIdx (m + 1) j.succ).val) =
        ∑ j : Fin m, (topStaircaseIdx m j).val := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [topStaircaseIdx_val, Fin.val_succ]
      omega
    rw [htail, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Staircase monomial $\xi^e = \prod_{i=0}^{n-1} \xi_i^{e_i} \in \mathrm{FlAlg}_R(n, c)$ attached
to a staircase exponent $e \in \mathrm{Stair}(n)$. -/
noncomputable def staircaseMonomial {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R)
    (e : StaircaseIdx n) : FlagAlgebra c :=
  ∏ i : Fin n, flagRoots c i ^ (e i).val

/-- Definitional unfolding of `staircaseMonomial`. -/
lemma staircaseMonomial_def {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R)
    (e : StaircaseIdx n) :
    staircaseMonomial c e = ∏ i : Fin n, flagRoots c i ^ (e i).val := by rfl

/-- At the zero staircase exponent $0 \in \mathrm{Stair}(n)$, $\xi^0 = 1$. -/
@[simp, grind =] theorem staircaseMonomial_zero {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) :
    staircaseMonomial c 0 = 1 := by
  simp [staircaseMonomial_def]

/-- Inductive decomposition of `staircaseMonomial` under `FlagAlgebra.stepAlgEquiv`. -/
theorem stepAlgEquiv_staircaseMonomial {R : Type u} [CommRing R] {m : ℕ} (c : Fin (m + 1) → R)
    (p : Fin (m + 1) × StaircaseIdx m) :
    FlagAlgebra.stepAlgEquiv c (staircaseMonomial c (staircaseConsEquiv m p)) =
      tautologicalClass c ^ (p.1 : ℕ) • staircaseMonomial (stepChern c) p.2 := by
  rw [staircaseMonomial_def, Fin.prod_univ_succ, map_mul, map_pow, stepAlgEquiv_flagRoots_zero,
    staircaseConsEquiv_apply_zero, Algebra.smul_def, ← map_pow]
  congr 1
  rw [map_prod, staircaseMonomial_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, stepAlgEquiv_flagRoots_succ, staircaseConsEquiv_apply_succ_val]

/-- Free $R$-module basis $\{\xi^e\}_{e \in \mathrm{Stair}(n)}$ of `FlagAlgebra c` constructed
recursively down the $n$-step Grothendieck projective-bundle tower. -/
noncomputable def staircaseBasis :
    ∀ {n : ℕ} {R : Type u} [CommRing R] (c : Fin n → R),
      Module.Basis (StaircaseIdx n) R (FlagAlgebra c)
  | 0, _, _, c =>
    (Module.Basis.singleton (StaircaseIdx 0) _).map (FlagAlgebra.zeroAlgEquiv c).symm.toLinearEquiv
  | m + 1, _, _, c =>
    (((grothendieckBasis c).smulTower (staircaseBasis (stepChern c))).reindex
      (staircaseConsEquiv m)).map (FlagAlgebra.stepAlgEquiv c).symm.toLinearEquiv

/-- Every basis vector of `staircaseBasis c` equals the corresponding `staircaseMonomial c e`. -/
@[simp, grind =] theorem staircaseBasis_apply {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R)
    (e : StaircaseIdx n) :
    staircaseBasis c e = staircaseMonomial c e := by
  induction n generalizing R with
  | zero =>
    simp only [staircaseBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
      Module.Basis.singleton_apply, FlagAlgebra.zeroAlgEquiv_symm_apply, staircaseMonomial_def,
      Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ m ih =>
    obtain ⟨p, rfl⟩ := (staircaseConsEquiv m).surjective e
    apply (FlagAlgebra.stepAlgEquiv c).injective
    rw [stepAlgEquiv_staircaseMonomial]
    simp only [staircaseBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
      AlgEquiv.apply_symm_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.smulTower_apply, grothendieckBasis_apply, ih]

/-- `FlagAlgebra c` is a free $R$-module for every formal Chern tuple $c$. -/
instance instModuleFreeFlagAlgebra {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Module.Free R (FlagAlgebra c) :=
  Module.Free.of_basis (staircaseBasis c)

/-- `FlagAlgebra c` is a finitely generated $R$-module for every formal Chern tuple $c$. -/
instance instModuleFiniteFlagAlgebra {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Module.Finite R (FlagAlgebra c) :=
  Module.Finite.of_basis (staircaseBasis c)

/-- Extracting the $0$-staircase basis coordinate retracts `algebraMap R (FlagAlgebra c)`. -/
@[grind =] theorem staircaseBasis_coord_zero_algebraMap {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) (r : R) :
    (staircaseBasis c).coord 0 (algebraMap R (FlagAlgebra c) r) = r := by
  have heq : algebraMap R (FlagAlgebra c) r = r • staircaseBasis c 0 := by
    rw [staircaseBasis_apply, staircaseMonomial_zero, Algebra.smul_def, mul_one]
  rw [heq, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- Unconditional split injectivity of the structure map $R \to \mathrm{FlagAlgebra}\,c$, proved by
extracting the $0$-staircase basis coordinate. -/
theorem algebraMap_flagAlgebra_injective {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Function.Injective (algebraMap R (FlagAlgebra c)) := by
  intro r₁ r₂ hr
  calc
    r₁ = (staircaseBasis c).coord 0 (algebraMap R (FlagAlgebra c) r₁) :=
      (staircaseBasis_coord_zero_algebraMap c r₁).symm
    _ = (staircaseBasis c).coord 0 (algebraMap R (FlagAlgebra c) r₂) := by rw [hr]
    _ = r₂ := staircaseBasis_coord_zero_algebraMap c r₂

/-- Over a nontrivial base ring $R$, `FlagAlgebra c` is nontrivial. -/
instance instNontrivialFlagAlgebra {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (c : Fin n → R) : Nontrivial (FlagAlgebra c) :=
  (algebraMap_flagAlgebra_injective c).nontrivial

/-- `FlagAlgebra c` is faithfully flat over $R$ for every commutative ring $R$ and formal Chern
tuple $c$. -/
instance instFaithfullyFlatFlagAlgebra {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Module.FaithfullyFlat R (FlagAlgebra c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Module.FaithfullyFlat.iff_flat_and_lTensor_faithful]
    refine ⟨inferInstance, fun N _ _ hN ↦ ?_⟩
    exact False.elim (not_subsingleton N (Module.subsingleton R N))
  · infer_instance

/-- Over a nontrivial commutative ring $R$, the free $R$-module `FlagAlgebra c` has `Module.rank`
equal to $n!$. -/
theorem rank_flagAlgebra {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ} (c : Fin n → R) :
    Module.rank R (FlagAlgebra c) = n.factorial := by
  rw [rank_eq_card_basis (staircaseBasis c), card_staircaseIdx]

/-- Canonical Leray–Hirsch $R$-linear isomorphism
$N^{\mathrm{Stair}(n)} \simeq_R \mathrm{FlagAlgebra}\,c \otimes_R N$ sending
$(\nu_e)_e \mapsto \sum_{e \in \mathrm{Stair}(n)} \xi^e \otimes \nu_e$. -/
noncomputable def flagLerayHirschEquiv {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R)
    (N : Type*) [AddCommGroup N] [Module R N] :
    (StaircaseIdx n → N) ≃ₗ[R] (FlagAlgebra c ⊗[R] N) :=
  (TensorProduct.piScalarRight R R N (StaircaseIdx n)).symm.trans
    ((((staircaseBasis c).equivFun.symm).lTensor N).trans
      (TensorProduct.comm R N (FlagAlgebra c)))

/-- Definitional unfolding of `flagLerayHirschEquiv`. -/
lemma flagLerayHirschEquiv_def {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R)
    (N : Type*) [AddCommGroup N] [Module R N] :
    flagLerayHirschEquiv c N =
      (TensorProduct.piScalarRight R R N (StaircaseIdx n)).symm.trans
        ((((staircaseBasis c).equivFun.symm).lTensor N).trans
          (TensorProduct.comm R N (FlagAlgebra c))) := by rfl

/-- Forward evaluation of `flagLerayHirschEquiv` as a staircase monomial tensor sum. -/
@[simp, grind =] theorem flagLerayHirschEquiv_apply {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) {N : Type*} [AddCommGroup N] [Module R N] (ν : StaircaseIdx n → N) :
    flagLerayHirschEquiv c N ν =
      ∑ e : StaircaseIdx n, staircaseMonomial c e ⊗ₜ[R] ν e := by
  have hν : ν = ∑ e : StaircaseIdx n, Pi.single e (ν e) := by
    ext e'; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hν]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [flagLerayHirschEquiv_def, LinearEquiv.trans_apply,
    TensorProduct.piScalarRight_symm_single, LinearEquiv.lTensor_tmul,
    Module.Basis.equivFun_symm_apply, staircaseBasis_apply, TensorProduct.comm_tmul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; rw [Pi.single_eq_of_ne he', zero_smul]
  · exact fun he ↦ False.elim (he (Finset.mem_univ e))

/-- Evaluation of `(flagLerayHirschEquiv c N).symm` on a pure tensor `z ⊗ₜ[R] x`. -/
@[simp, grind =] theorem flagLerayHirschEquiv_symm_tmul {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) {N : Type*} [AddCommGroup N] [Module R N]
    (z : FlagAlgebra c) (x : N) (e : StaircaseIdx n) :
    (flagLerayHirschEquiv c N).symm (z ⊗ₜ[R] x) e = (staircaseBasis c).repr z e • x := by
  simp [flagLerayHirschEquiv_def]

end StaircaseBasis

section SplittingPrinciple

/-- Complete linear factorization $P_c(X) = \prod_{i=0}^{n-1} (X - \xi_i)$ of the Grothendieck
Chern polynomial in $(\mathrm{FlagAlgebra}\,c)[X]$. -/
theorem map_grothendieckChernPoly_flagAlgebra {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) :
    (grothendieckChernPoly c).map (algebraMap R (FlagAlgebra c)) =
      ∏ i : Fin n, (X - C (flagRoots c i)) := by
  induction n generalizing R with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, grothendieckChernPoly_def]
    simp
  | succ m ih =>
    have hcomp : algebraMap R (FlagAlgebra c) =
        ((FlagAlgebra.stepAlgEquiv c).symm.toRingHom.comp
          (algebraMap (AdjoinRoot (grothendieckChernPoly c)) (FlagAlgebra (stepChern c)))).comp
          (AdjoinRoot.of (grothendieckChernPoly c)) := by
      ext r
      exact algebraMap_flagAlgebraAux_step_apply m
        (A := R) (B := AdjoinRoot (grothendieckChernPoly c)) (stepChern c) r
    rw [hcomp, ← Polynomial.map_map,
      map_grothendieckChernPoly_eq_mul_grothendieckChernPoly_stepChern,
      ← Polynomial.map_map, Polynomial.map_mul, ih (stepChern c), Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
      Fin.prod_univ_succ]
    congr 1
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl

/-- Elementary symmetric Vieta identity $e_{k+1}(\xi_0, \dots, \xi_{n-1}) = c_k$ in
`FlagAlgebra c` for every $k \in \mathrm{Fin}\,n$. -/
@[simp, grind =] theorem chernClass_flagRoots {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) (k : Fin n) :
    chernClass (flagRoots c) (k.val + 1) = algebraMap R (FlagAlgebra c) (c k) := by
  have hle : n - 1 - k.val ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  have hsub : ∀ i : Fin n, (X - C (flagRoots c i)) = X + C ((-flagRoots c) i) := fun i ↦ by
    rw [Pi.neg_apply, sub_eq_add_neg, map_neg]
  have hvieta := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) (-flagRoots c) hle
  simp_rw [← hsub] at hvieta
  have hcard : (Finset.univ : Finset (Fin n)).card - (n - 1 - k.val) = k.val + 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  rw [hcard, ← chernClass_eq_sum_powersetCard, chernClass_neg] at hvieta
  have hcoeff := congr_arg (fun p ↦ p.coeff (n - 1 - k.val))
    (map_grothendieckChernPoly_flagAlgebra c)
  have hlt : n - 1 - k.val < n := by omega
  have hrev : (⟨n - 1 - k.val, hlt⟩ : Fin n).rev = k := by
    ext; simp only [Fin.val_rev]; omega
  have hexp : n - (n - 1 - k.val) = k.val + 1 := by omega
  rw [coeff_map, coeff_grothendieckChernPoly_lt c hlt, hrev, hexp, map_mul, map_pow, map_neg,
    map_one, hvieta] at hcoeff
  have hmul := congr_arg (fun z : FlagAlgebra c ↦ (-1 : FlagAlgebra c) ^ (k.val + 1) * z) hcoeff
  simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using hmul.symm

/-- Universal Chern splitting extension instance on `(FlagAlgebra c, flagRoots c)`. -/
instance instIsChernSplittingExtensionFlagAlgebra {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) :
    IsChernSplittingExtension c (FlagAlgebra c) (flagRoots c) where
  algebraMap_injective := algebraMap_flagAlgebra_injective c
  totalChernPoly_eq := by
    ext d
    cases d with
    | zero =>
      rw [← chernClass_def, chernClass_zero, coeff_map, formalChernPoly_coeff_zero, map_one]
    | succ j =>
      by_cases hj : j < n
      · rw [← chernClass_def, chernClass_flagRoots c ⟨j, hj⟩, coeff_map,
          formalChernPoly_coeff_succ c ⟨j, hj⟩]
      · have hgt : n < j + 1 := by omega
        rw [← chernClass_def, chernClass_eq_zero_of_card_lt (flagRoots c) (by simpa using hgt),
          coeff_map, formalChernPoly_coeff_of_gt c hgt, map_zero]

/-- **Two-Way Borel–Hirzebruch Splitting Principle**: two symmetric polynomials in $n$ variables
evaluate equally on the Chern tuple $c$ in $R$ if and only if they evaluate equally on the
tautological roots `flagRoots c` in `FlagAlgebra c`. -/
theorem borelHirzebruchEval_eq_iff_aeval_flagRoots_eq {S : Type*} {R : Type u}
    [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (c : Fin n → R)
    (Φ Ψ : MvPolynomial.symmetricSubalgebra (Fin n) S) :
    borelHirzebruchEval (R := S) c Φ = borelHirzebruchEval (R := S) c Ψ ↔
      MvPolynomial.aeval (flagRoots c) Φ.val = MvPolynomial.aeval (flagRoots c) Ψ.val := by
  refine ⟨fun h ↦ ?_, fun h ↦
    IsChernSplittingExtension.borelHirzebruchEval_eq_of_aeval_eq
      (c := c) (S := FlagAlgebra c) (x := flagRoots c) h⟩
  rw [← IsChernSplittingExtension.algebraMap_borelHirzebruchEval (c := c) (x := flagRoots c) Φ,
    ← IsChernSplittingExtension.algebraMap_borelHirzebruchEval (c := c) (x := flagRoots c) Ψ, h]

end SplittingPrinciple

section DemazureTrace

/-- Fundamental Grothendieck–Demazure trace functional $\int_{\mathrm{Fl}} :
\mathrm{FlagAlgebra}\,c \to_R R$ obtained by iterating the top-degree projective-bundle pushforward
across the $n$-step flag tower. -/
noncomputable def flagTrace :
    ∀ {n : ℕ} {R : Type u} [CommRing R] (c : Fin n → R), FlagAlgebra c →ₗ[R] R
  | 0, _, _, c => (FlagAlgebra.zeroAlgEquiv c).toLinearMap
  | _ + 1, R, _, c =>
    (relPushforward c).comp
      (((flagTrace (stepChern c)).restrictScalars R).comp (FlagAlgebra.stepAlgEquiv c).toLinearMap)

/-- Base-step evaluation of `flagTrace` for `n = 0`. -/
@[simp, grind =] lemma flagTrace_zero_apply {R : Type u} [CommRing R] (c : Fin 0 → R)
    (z : FlagAlgebra c) :
    flagTrace c z = FlagAlgebra.zeroAlgEquiv c z := by rfl

/-- Recursive step evaluation of `flagTrace` along the projective-bundle tower. -/
lemma flagTrace_succ_apply {R : Type u} [CommRing R] {m : ℕ} (c : Fin (m + 1) → R)
    (z : FlagAlgebra c) :
    flagTrace c z =
      relPushforward c (flagTrace (stepChern c) (FlagAlgebra.stepAlgEquiv c z)) := by rfl

/-- Fundamental staircase trace formula: $\int_{\mathrm{Fl}} \xi^e$ equals $1$ at the top staircase
exponent $e = \delta_n$ and $0$ for every other staircase exponent $e \neq \delta_n$. -/
@[simp, grind =] theorem flagTrace_staircaseMonomial {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) (e : StaircaseIdx n) :
    flagTrace c (staircaseMonomial c e) = if e = topStaircaseIdx n then 1 else 0 := by
  induction n generalizing R with
  | zero =>
    have he : e = topStaircaseIdx 0 := Subsingleton.elim _ _
    rw [ite_eq_left he, staircaseMonomial_def, Finset.univ_eq_empty, Finset.prod_empty,
      flagTrace_zero_apply, map_one]
  | succ m ih =>
    obtain ⟨⟨e₀, e'⟩, rfl⟩ := (staircaseConsEquiv m).surjective e
    rw [flagTrace_succ_apply, stepAlgEquiv_staircaseMonomial, map_smul, ih (stepChern c) e']
    have hiff : staircaseConsEquiv m (e₀, e') = topStaircaseIdx (m + 1) ↔
        e₀ = Fin.last m ∧ e' = topStaircaseIdx m := by
      rw [← staircaseConsEquiv_top m, (staircaseConsEquiv m).apply_eq_iff_eq, Prod.mk.injEq]
    by_cases he' : e' = topStaircaseIdx m
    · subst he'
      dsimp only
      rw [ite_eq_left rfl, smul_eq_mul, mul_one]
      by_cases he₀ : e₀ = Fin.last m
      · subst he₀
        have hp : ((Fin.last m : Fin (m + 1)) : ℕ) = m + 1 - 1 := rfl
        rw [ite_eq_left (hiff.mpr ⟨rfl, rfl⟩), hp, relPushforward_tautologicalClass_pow_pred]
      · have hlt : (e₀ : ℕ) < m + 1 - 1 := by
          have h1 := e₀.isLt
          have h2 : (e₀ : ℕ) ≠ m := fun hval ↦ he₀ (Fin.ext hval)
          omega
        rw [ite_eq_right (fun h ↦ he₀ (hiff.mp h).1),
          relPushforward_tautologicalClass_pow_of_lt c hlt]
    · rw [ite_eq_right he', smul_zero, map_zero, ite_eq_right (fun h ↦ he' (hiff.mp h).2)]

/-- The fundamental flag trace `flagTrace c` coincides with the coordinate functional of the top
staircase basis element `topStaircaseIdx n`. -/
theorem flagTrace_eq_coord_topStaircaseIdx {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    flagTrace c = (staircaseBasis c).coord (topStaircaseIdx n) := by
  apply (staircaseBasis c).ext
  intro e
  rw [staircaseBasis_apply, flagTrace_staircaseMonomial, Module.Basis.coord_apply,
    ← staircaseBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Top staircase normalization $\int_{\mathrm{Fl}} \xi^{\delta_n} = 1$. -/
theorem flagTrace_topStaircase {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) :
    flagTrace c (staircaseMonomial c (topStaircaseIdx n)) = 1 := by
  rw [flagTrace_staircaseMonomial, ite_eq_left rfl]

/-- Retraction formula $\int_{\mathrm{Fl}} (r \cdot \xi^{\delta_n}) = r$ for scalar multiples of
the fundamental top staircase class. -/
@[grind =] theorem flagTrace_smul_topStaircase {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) (r : R) :
    flagTrace c (r • staircaseMonomial c (topStaircaseIdx n)) = r := by
  rw [map_smul, flagTrace_topStaircase, smul_eq_mul, mul_one]

/-- Exact evaluation of `flagTrace c` on base-ring scalars: equal to $r$ when $n \le 1$ (fiber
dimension $0$) and $0$ when $n \ge 2$ (positive fiber dimension $\binom{n}{2} \ge 1$). -/
theorem flagTrace_algebraMap {R : Type u} [CommRing R] {n : ℕ} (c : Fin n → R) (r : R) :
    flagTrace c (algebraMap R (FlagAlgebra c) r) = if n ≤ 1 then r else 0 := by
  have heq : algebraMap R (FlagAlgebra c) r = r • staircaseMonomial c 0 := by
    rw [staircaseMonomial_zero, Algebra.smul_def, mul_one]
  rw [heq, map_smul, flagTrace_staircaseMonomial, smul_eq_mul]
  by_cases hn : n ≤ 1
  · rw [ite_eq_left (zero_eq_topStaircaseIdx_iff.mpr hn), ite_eq_left hn, mul_one]
  · rw [ite_eq_right (mt zero_eq_topStaircaseIdx_iff.mp hn), ite_eq_right hn, mul_zero]

/-- Vanishing of `flagTrace c` on scalars from $R$ whenever $n \ge 2$ (positive flag fiber
dimension $\binom{n}{2} \ge 1$). -/
theorem flagTrace_algebraMap_of_two_le {R : Type u} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → R) (r : R) :
    flagTrace c (algebraMap R (FlagAlgebra c) r) = 0 := by
  rw [flagTrace_algebraMap, ite_eq_right (by omega)]

/-- At $c = 0$ (the trivial rank-$n$ bundle over $\mathrm{Spec}\,R$), the Grothendieck Chern
polynomial is $X^n$ and every tautological root satisfies $\xi_i^n = 0$. -/
@[simp, grind =] theorem flagRoots_zero_pow_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    (i : Fin n) :
    flagRoots (0 : Fin n → R) i ^ n = 0 := by
  have hpoly : grothendieckChernPoly (0 : Fin n → R) = X ^ n := by
    simp [grothendieckChernPoly_def]
  have hmap := map_grothendieckChernPoly_flagAlgebra (0 : Fin n → R)
  rw [hpoly, Polynomial.map_pow, Polynomial.map_X] at hmap
  have heval := congr_arg (Polynomial.eval (flagRoots (0 : Fin n → R) i)) hmap
  rw [eval_pow, eval_X, eval_prod] at heval
  exact heval.trans (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

end DemazureTrace

section IntegralSpecializations

-- Non-vacuity sanity check for the rank-3 integer Chern tuple `![1, 2, 3]`.
example :
    let c : Fin 3 → ℤ := ![1, 2, 3]
    Nontrivial (FlagAlgebra c) ∧
      Module.rank ℤ (FlagAlgebra c) = 6 ∧
      IsChernSplittingExtension c (FlagAlgebra c) (flagRoots c) ∧
      flagTrace c (staircaseMonomial c (topStaircaseIdx 3)) = 1 ∧
      flagTrace c (staircaseMonomial c 0) = 0 ∧
      flagTrace c (algebraMap ℤ (FlagAlgebra c) 1) = 0 := by
  refine ⟨inferInstance, ?_, inferInstance, flagTrace_topStaircase _, ?_, ?_⟩
  · rw [rank_flagAlgebra]; rfl
  · rw [flagTrace_staircaseMonomial,
      ite_eq_right (mt zero_eq_topStaircaseIdx_iff.mp (by decide))]
  · exact flagTrace_algebraMap_of_two_le (by decide) _ 1

/-- Over $\mathbb{Z}$ at $c = 0$ with $n = 3$, the top staircase monomial $\xi_0^2 \xi_1$ is
nonzero ($\int_{\mathrm{Fl}} \xi_0^2 \xi_1 = 1 \neq 0$), whereas every single root power
$\xi_i^3$ vanishes. -/
theorem staircaseMonomial_top_ne_zero_and_nilpotent_int :
    let c : Fin 3 → ℤ := 0
    staircaseMonomial c (topStaircaseIdx 3) ≠ 0 ∧
      ∀ i : Fin 3, flagRoots c i ^ 3 = 0 := by
  refine ⟨fun h ↦ ?_, fun i ↦ flagRoots_zero_pow_eq_zero i⟩
  have htr : flagTrace (0 : Fin 3 → ℤ) (staircaseMonomial (0 : Fin 3 → ℤ) (topStaircaseIdx 3)) =
      0 := by rw [h, map_zero]
  rw [flagTrace_topStaircase] at htr
  exact one_ne_zero htr

end IntegralSpecializations

end PaperLib.AlgebraicGeometry.FlagVariety
