module

public import PaperLib.Algebra.CentralSimple.SeveriBrauerSplitting
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex

import PaperLib.Algebra.Algebra.CrossedProduct.Basic
import PaperLib.RingTheory.GradedAlgebra.HilbertFiniteDifference
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.CrossedProduct.TensorProduct
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Schur Index Reduction over Generic Severi–Brauer Splitting Fields

This module proves the core divisibility half of the Schofield–Van den Bergh index reduction
formula over the Galois-invariant Severi–Brauer function field
`L = TwistedMvPolynomial.invariantField (SeveriBrauerSplitting.normalizedSplittingConjugator φ)`
constructed in `PaperLib.Algebra.CentralSimple.SeveriBrauerSplitting`:

* For any central simple `K`-algebra `B` of degree `n ≥ 2` split by a finite Galois
  extension `E / K` (`φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E`), any central simple
  `K`-algebra `A`, and any `m : ℕ`, a natural graded `E`-subspace
  `N_m ⊆ Frac(E[X_0, ..., X_{n-1}])^r` carries a commuting module action of
  `A ⊗[K] CrossedProduct (c ^ (-m : ℤ))`, yielding the divisibility
  `deg K A * index (a * b ^ (-m : ℤ)) ∣ Module.finrank E N_m`.
* Comparing `N_m` with the `(m + d)`-th graded piece of an equi-homogeneous graded `S`-submodule
  `N' ≤ (Fin r → E[X_0, ..., X_{n-1}])` whose filtration ideals contain a nonzero homogeneous
  denominator `Q`, iterated `(n - 1)`-st forward differences
  (`PaperLib.RingTheory.GradedAlgebra.HilbertFiniteDifference`) extract the Schofield–Van den
  Bergh divisibility `d_div ∣ index (baseChange K L a)` whenever `d_div ∣ index (a * b ^ i)` for
  all `i : ℤ`.

## Main declarations

* `GenericSplittingIndex.crossedProductClass_pow`,
  `GenericSplittingIndex.crossedProductClass_zpow`: multiplicative compatibility of
  `BrauerGroup.crossedProductClass` with integer powers of 2-cocycles.
* `GenericSplittingIndex.dvd_index_baseChange_invariantField`: Schofield–Van den Bergh gcd lower
  bound over `invariantField (normalizedSplittingConjugator φ)` for `2 ≤ n`.
* `GenericSplittingIndex.index_baseChange_invariantField_dvd`: universal divisibility
  `index (baseChange K L a) ∣ index (a * b ^ i)` over any splitting field `invariantField`.
* `GenericSplittingIndex.index_reduction_invariantField`: full Schofield–Van den Bergh index
  reduction formula over `invariantField (normalizedSplittingConjugator φ)`.
* `GenericSplittingIndex.index_reduction_real_quaternion_invariantField`: concrete non-vacuous
  real-quaternion (`ℝ`, `ℍ[ℝ]`, `ℂ`, `n = 2`) witness.
-/

public section

open scoped TensorProduct _root_.Quaternion

namespace GenericSplittingIndex

universe u

/-! ### 1. Powers of 2-cocycles and Brauer classes -/

section CrossedProductZPow

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Brauer class compatibility with natural-number powers of a 2-cocycle:
`crossedProductClass (c ^ n) = (crossedProductClass c) ^ n`. -/
theorem crossedProductClass_pow (c : TauCeti.TwoCocycle K L) (n : ℕ) :
    TauCeti.BrauerGroup.crossedProductClass (c ^ n) =
      (TauCeti.BrauerGroup.crossedProductClass c) ^ n := by
  induction n with
  | zero => simp [TauCeti.BrauerGroup.crossedProductClass_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, TauCeti.BrauerGroup.crossedProductClass_mul, ih]

/-- Brauer class compatibility with integer powers of a 2-cocycle:
`crossedProductClass (c ^ i) = (crossedProductClass c) ^ i`. -/
theorem crossedProductClass_zpow (c : TauCeti.TwoCocycle K L) (i : ℤ) :
    TauCeti.BrauerGroup.crossedProductClass (c ^ i) =
      (TauCeti.BrauerGroup.crossedProductClass c) ^ i := by
  cases i with
  | ofNat n => simp [crossedProductClass_pow]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, PaperLib.BrauerGroup.crossedProductClass_inv,
      crossedProductClass_pow]

end CrossedProductZPow

/-! ### 2. Commuting `A ⊗ CrossedProduct (c ^ (-m))` action on homogeneous fraction subspaces -/

section Construction

private noncomputable def embedInv {K E : Type u} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) :
    TwistedMvPolynomial.invariantField g →+* FractionRing (MvPolynomial (Fin n) E) :=
  (TwistedMvPolynomial.degZeroSubfield (Fin n) E).subtype.comp
    (TwistedMvPolynomial.invariantField g).subtype

private lemma embedInv_algebraMap {K E : Type u} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (k : K) :
    let _ : Algebra K (TwistedMvPolynomial.invariantField g) :=
      (TwistedMvPolynomial.invariantBaseHom g).toAlgebra
    embedInv g (algebraMap K (TwistedMvPolynomial.invariantField g) k) =
      algebraMap K (FractionRing (MvPolynomial (Fin n) E)) k := by
  let _ : Algebra K (TwistedMvPolynomial.invariantField g) :=
    (TwistedMvPolynomial.invariantBaseHom g).toAlgebra
  change ((TwistedMvPolynomial.invariantBaseHom g k :
      TwistedMvPolynomial.degZeroSubfield (Fin n) E) :
    FractionRing (MvPolynomial (Fin n) E)) = _
  rw [TwistedMvPolynomial.coe_invariantBaseHom_apply, TwistedMvPolynomial.coe_degZeroBaseHom_apply]
  rfl

private lemma twistedFrac_embedInv {K E : Type u} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (σ : E ≃ₐ[K] E) (l : TwistedMvPolynomial.invariantField g) :
    TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (embedInv g l) =
      embedInv g l := by
  have h : TwistedMvPolynomial.twistedDegZeroEquiv σ.toRingEquiv (g σ)
      (l : TwistedMvPolynomial.degZeroSubfield (Fin n) E) = l :=
    (TwistedMvPolynomial.mem_invariantField_iff g l.1).mp l.2 σ
  simpa only [embedInv, RingHom.comp_apply, Subfield.coe_subtype,
    ← TwistedMvPolynomial.coe_twistedDegZeroEquiv_apply] using congrArg Subtype.val h

private noncomputable def matrixAlgHomA (K : Type u) {L A : Type u} [Field K] [Field L]
    [Algebra K L] [Ring A] [Algebra K A] {r : ℕ} {M : Type u} [AddCommGroup M]
    [Module (L ⊗[K] A) M] [Module L M] [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) : A →ₐ[K] Matrix (Fin r) (Fin r) L :=
  let fLA : (L ⊗[K] A) →ₐ[L] Matrix (Fin r) (Fin r) L :=
    (LinearMap.toMatrixAlgEquiv bM).toAlgHom.comp (Algebra.lsmul L L M (A := L ⊗[K] A))
  (fLA.restrictScalars K).comp (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A))

private noncomputable def embVec {L E : Type u} [Field L] [Field E] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module L M] (bM : Module.Basis (Fin r) L M) (m : M) :
    Fin r → FractionRing (MvPolynomial (Fin n) E) :=
  fun k ↦ ι (bM.repr m k)

private lemma embVec_add {L E : Type u} [Field L] [Field E] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module L M] (bM : Module.Basis (Fin r) L M) (m₁ m₂ : M) :
    embVec ι bM (m₁ + m₂) = embVec ι bM m₁ + embVec ι bM m₂ := by
  ext k
  simp [embVec, map_add]

private lemma embVec_smul_base (K : Type u) {L E : Type u} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_K : ∀ k : K, ι (algebraMap K L k) = algebraMap K (FractionRing (MvPolynomial (Fin n) E)) k)
    {M : Type u} [AddCommGroup M] [Module L M]
    (bM : Module.Basis (Fin r) L M) (c : K) (m : M) :
    embVec ι bM ((algebraMap K L c) • m) = (algebraMap K E c) • embVec ι bM m := by
  ext k
  simp only [embVec, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Algebra.smul_def, map_mul, hι_K c]
  rw [← IsScalarTower.algebraMap_apply K E (FractionRing (MvPolynomial (Fin n) E))]

private lemma embVec_basis {L E : Type u} [Field L] [Field E] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module L M] (bM : Module.Basis (Fin r) L M) (k : Fin r) :
    embVec ι bM (bM k) = Pi.single k (1 : FractionRing (MvPolynomial (Fin n) E)) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [embVec]
  · simp [embVec, hj, Pi.single_eq_of_ne]

private noncomputable def actMatR (K : Type u) {L E A : Type u} [Field K] [Field L] [Algebra K L]
    [Field E] [Ring A] [Algebra K A] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) (a : A) :
    (Fin r → FractionRing (MvPolynomial (Fin n) E)) →ₗ[FractionRing (MvPolynomial (Fin n) E)]
      (Fin r → FractionRing (MvPolynomial (Fin n) E)) :=
  Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM a))

private lemma actMatR_embVec (K : Type u) {L E A : Type u} [Field K] [Field L] [Algebra K L]
    [Field E] [Ring A] [Algebra K A] {n r : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) (a : A) (m : M) :
    actMatR K ι bM a (embVec ι bM m) = embVec ι bM (((1 : L) ⊗ₜ[K] a : L ⊗[K] A) • m) := by
  have hmv : (matrixAlgHomA K bM a).mulVec (bM.repr m) =
      bM.repr (((1 : L) ⊗ₜ[K] a : L ⊗[K] A) • m) := by
    have h := LinearMap.toMatrix_mulVec_repr bM bM
      ((Algebra.lsmul L L M (A := L ⊗[K] A)) ((1 : L) ⊗ₜ[K] a)) m
    change (LinearMap.toMatrix bM bM
        ((Algebra.lsmul L L M (A := L ⊗[K] A)) ((1 : L) ⊗ₜ[K] a))).mulVec (bM.repr m) =
      bM.repr (((1 : L) ⊗ₜ[K] a : L ⊗[K] A) • m)
    exact h
  ext k
  have hk := congrArg (fun v ↦ ι (v k)) hmv
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at hk
  change (∑ l : Fin r, ι (matrixAlgHomA K bM a k l) * embVec ι bM m l) =
    embVec ι bM (((1 : L) ⊗ₜ[K] a : L ⊗[K] A) • m) k
  simpa [embVec] using hk

private noncomputable def spanGenSubmodule (K : Type u) {L E A : Type u} [Field K] [Field L]
    [Algebra K L] [Field E] [Ring A] [Algebra K A] {n r dA : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    (bM : Module.Basis (Fin r) L M) (bA : Module.Basis (Fin dA) K A) (m : ℕ) :
    Submodule E (Fin r → FractionRing (MvPolynomial (Fin n) E)) :=
  Submodule.span E {v | ∃ (p : MvPolynomial (Fin n) E) (_ : p.IsHomogeneous m)
    (s : Fin dA × Fin r),
    v = (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) p) •
      embVec ι bM (((1 : L) ⊗ₜ[K] bA s.1 : L ⊗[K] A) • bM s.2)}

private lemma spanGenSubmodule_actMatR_mem (K : Type u) {L E A : Type u} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Ring A] [Algebra K A] {n r dA : ℕ}
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_K : ∀ k : K, ι (algebraMap K L k) = algebraMap K (FractionRing (MvPolynomial (Fin n) E)) k)
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) (bA : Module.Basis (Fin dA) K A) (m : ℕ) (a : A)
    {v : Fin r → FractionRing (MvPolynomial (Fin n) E)}
    (hv : v ∈ spanGenSubmodule K ι bM bA m) :
    actMatR K ι bM a v ∈ spanGenSubmodule K ι bM bA m := by
  let S := MvPolynomial (Fin n) E
  let R := FractionRing S
  dsimp only [spanGenSubmodule] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, hp, ⟨i, j⟩, rfl⟩ := hw
    rw [map_smul, actMatR_embVec K]
    have hsm : ((1 : L) ⊗ₜ[K] a : L ⊗[K] A) • (((1 : L) ⊗ₜ[K] bA i : L ⊗[K] A) • bM j) =
        ((1 : L) ⊗ₜ[K] (a * bA i) : L ⊗[K] A) • bM j := by
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hexp : a * bA i = ∑ i' : Fin dA, bA.repr (a * bA i) i' • bA i' :=
      (bA.sum_repr (a * bA i)).symm
    have hten : ((1 : L) ⊗ₜ[K] (a * bA i) : L ⊗[K] A) =
        ∑ i' : Fin dA, (algebraMap K L (bA.repr (a * bA i) i')) •
          ((1 : L) ⊗ₜ[K] bA i' : L ⊗[K] A) := by
      conv_lhs => rw [hexp]
      rw [_root_.TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [_root_.TensorProduct.tmul_smul, algebraMap_smul L]
    have hvec : embVec ι bM (((1 : L) ⊗ₜ[K] a : L ⊗[K] A) •
          (((1 : L) ⊗ₜ[K] bA i : L ⊗[K] A) • bM j)) =
        ∑ i' : Fin dA, (algebraMap K E (bA.repr (a * bA i) i')) •
          embVec ι bM (((1 : L) ⊗ₜ[K] bA i' : L ⊗[K] A) • bM j) := by
      rw [hsm, hten, Finset.sum_smul]
      clear hsm hexp hten
      have hfin : ∀ t : Finset (Fin dA),
          embVec ι bM (∑ i' ∈ t, ((algebraMap K L (bA.repr (a * bA i) i')) •
            ((1 : L) ⊗ₜ[K] bA i' : L ⊗[K] A)) • bM j) =
          ∑ i' ∈ t, (algebraMap K E (bA.repr (a * bA i) i')) •
            embVec ι bM (((1 : L) ⊗ₜ[K] bA i' : L ⊗[K] A) • bM j) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => ext k; simp [embVec]
        | insert i' t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, embVec_add, ih, smul_assoc,
            embVec_smul_base K ι hι_K]
      exact hfin Finset.univ
    rw [hvec, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i' _ ↦ ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, (i', j), rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul e x _ hx =>
    have hE : (actMatR K ι bM a) (e • x) = e • (actMatR K ι bM a x) := by
      have hsm : e • x = algebraMap E R e • x := by
        ext k
        exact Algebra.smul_def e (x k)
      rw [hsm, map_smul, algebraMap_smul R e _]
    rw [hE]
    exact Submodule.smul_mem _ _ hx

private noncomputable def twistVec {K E : Type u} [Field K] [Field E] [Algebra K E] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (σ : E ≃ₐ[K] E)
    (v : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    Fin r → FractionRing (MvPolynomial (Fin n) E) :=
  fun k ↦ TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (v k)

private lemma twistVec_add {K E : Type u} [Field K] [Field E] [Algebra K E] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (σ : E ≃ₐ[K] E)
    (v₁ v₂ : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    twistVec g σ (v₁ + v₂) = twistVec g σ v₁ + twistVec g σ v₂ := by
  ext k
  exact map_add _ (v₁ k) (v₂ k)

private lemma twistVec_smul_E {K E : Type u} [Field K] [Field E] [Algebra K E] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (σ : E ≃ₐ[K] E) (e : E)
    (v : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    twistVec g σ (e • v) = (σ e) • twistVec g σ v := by
  ext k
  simp only [twistVec, Pi.smul_apply, Algebra.smul_def]
  have hE : algebraMap E (FractionRing (MvPolynomial (Fin n) E)) e =
      algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
        (MvPolynomial.C e) := by
    rw [IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E)), MvPolynomial.algebraMap_eq]
  have hE' : algebraMap E (FractionRing (MvPolynomial (Fin n) E)) (σ e) =
      algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
        (MvPolynomial.C (σ e)) := by
    rw [IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E)), MvPolynomial.algebraMap_eq]
  rw [hE, map_mul, TwistedMvPolynomial.twistedFracRingEquiv_algebraMap,
    TwistedMvPolynomial.twistedPolyEquiv_C, hE']
  rfl

private lemma twistVec_smul_K {K E : Type u} [Field K] [Field E] [Algebra K E] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (σ : E ≃ₐ[K] E) (c : K)
    (v : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    twistVec g σ (c • v) = c • twistVec g σ v := by
  have h1 : c • v = algebraMap K E c • v := (algebraMap_smul E c v).symm
  have h2 : c • twistVec g σ v = algebraMap K E c • twistVec g σ v :=
    (algebraMap_smul E c (twistVec g σ v)).symm
  rw [h1, h2, twistVec_smul_E, σ.commutes]

private lemma twistVec_one {K E : Type u} [Field K] [Field E] [Algebra K E] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (hg1 : g 1 = 1)
    (v : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    twistVec g 1 v = v := by
  have h1 : (1 : E ≃ₐ[K] E).toRingEquiv = RingEquiv.refl E := by ext x; rfl
  have hfrac : TwistedMvPolynomial.twistedFracRingEquiv (RingEquiv.refl E)
      (1 : Matrix.GeneralLinearGroup (Fin n) E) =
      RingEquiv.refl (FractionRing (MvPolynomial (Fin n) E)) := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin n) E)
    intro p
    simp
  ext k
  change TwistedMvPolynomial.twistedFracRingEquiv (1 : E ≃ₐ[K] E).toRingEquiv (g 1) (v k) = v k
  rw [hg1, h1, hfrac, RingEquiv.refl_apply]

private lemma twistVec_actMatR (K : Type u) {L E A : Type u} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Ring A] [Algebra K A] {n r : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_fix : ∀ (σ : E ≃ₐ[K] E) (l : L),
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (ι l) = ι l)
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) (σ : E ≃ₐ[K] E) (a : A)
    (v : Fin r → FractionRing (MvPolynomial (Fin n) E)) :
    twistVec g σ (actMatR K ι bM a v) = actMatR K ι bM a (twistVec g σ v) := by
  ext k
  change TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ)
      (∑ l : Fin r, ι (matrixAlgHomA K bM a k l) * v l) =
    ∑ l : Fin r, ι (matrixAlgHomA K bM a k l) *
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (v l)
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, hι_fix]

private lemma spanGenSubmodule_twistVec_mem (K : Type u) {L E A : Type u} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Ring A] [Algebra K A] {n r dA : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_fix : ∀ (σ : E ≃ₐ[K] E) (l : L),
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (ι l) = ι l)
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    (bM : Module.Basis (Fin r) L M) (bA : Module.Basis (Fin dA) K A) (m : ℕ) (σ : E ≃ₐ[K] E)
    {v : Fin r → FractionRing (MvPolynomial (Fin n) E)}
    (hv : v ∈ spanGenSubmodule K ι bM bA m) :
    twistVec g σ v ∈ spanGenSubmodule K ι bM bA m := by
  dsimp only [spanGenSubmodule] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, hp, s, rfl⟩ := hw
    have heq : twistVec g σ
        ((algebraMap (MvPolynomial (Fin n) E)
          (FractionRing (MvPolynomial (Fin n) E)) p) •
          embVec ι bM (((1 : L) ⊗ₜ[K] bA s.1 : L ⊗[K] A) • bM s.2)) =
        (algebraMap (MvPolynomial (Fin n) E)
          (FractionRing (MvPolynomial (Fin n) E))
          (TwistedMvPolynomial.twistedPolyEquiv σ.toRingEquiv (g σ) p)) •
          embVec ι bM (((1 : L) ⊗ₜ[K] bA s.1 : L ⊗[K] A) • bM s.2) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, twistVec, embVec]
      rw [map_mul, TwistedMvPolynomial.twistedFracRingEquiv_algebraMap, hι_fix]
    rw [heq]
    exact Submodule.subset_span ⟨TwistedMvPolynomial.twistedPolyEquiv σ.toRingEquiv (g σ) p,
      TwistedMvPolynomial.isHomogeneous_twistedPolyEquiv σ.toRingEquiv (g σ) hp, s, rfl⟩
  | zero =>
    have h0 : twistVec g σ (0 : Fin r → FractionRing (MvPolynomial (Fin n) E)) = 0 := by
      ext k; simp [twistVec]
    rw [h0]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [twistVec_add]
    exact Submodule.add_mem _ hx hy
  | smul e x _ hx =>
    rw [twistVec_smul_E]
    exact Submodule.smul_mem _ _ hx

private lemma twistVec_comp_of_cocycle (K : Type u) {L E A : Type u} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Ring A] [Algebra K A] {n r dA : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (c : TauCeti.TwoCocycle K E)
    (hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ))
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_fix : ∀ (σ : E ≃ₐ[K] E) (l : L),
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv (g σ) (ι l) = ι l)
    {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    (bM : Module.Basis (Fin r) L M) (bA : Module.Basis (Fin dA) K A) (m : ℕ) (σ τ : E ≃ₐ[K] E)
    {v : Fin r → FractionRing (MvPolynomial (Fin n) E)}
    (hv : v ∈ spanGenSubmodule K ι bM bA m) :
    twistVec g σ (twistVec g τ v) =
      (((c ^ (-m : ℤ)).toFun σ τ : Eˣ) : E) • twistVec g (σ * τ) v := by
  dsimp only [spanGenSubmodule] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, hp, s, rfl⟩ := hw
    have htrans : (τ.toRingEquiv.trans σ.toRingEquiv) = (σ * τ).toRingEquiv := by ext x; rfl
    have hcov : Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ.toRingEquiv : E →+* E) (g τ)) = g (σ * τ) :=
      hc σ τ
    have hpoly := TwistedMvPolynomial.twistedPolyEquiv_mul_of_cocycle
      (σ := σ.toRingEquiv) (τ := τ.toRingEquiv) hcov hp
    rw [htrans] at hpoly
    have hpow : (((((c.toFun σ τ)⁻¹ : Eˣ) : E) ^ m)) =
        (((c ^ (-m : ℤ)).toFun σ τ : Eˣ) : E) := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, TauCeti.TwoCocycle.toFun_zpow, zpow_neg,
        zpow_natCast]
    ext k
    simp only [Pi.smul_apply]
    dsimp only [twistVec]
    simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, embVec]
    rw [map_mul, map_mul, map_mul,
      TwistedMvPolynomial.twistedFracRingEquiv_algebraMap,
      TwistedMvPolynomial.twistedFracRingEquiv_algebraMap,
      TwistedMvPolynomial.twistedFracRingEquiv_algebraMap,
      hι_fix, hι_fix, hι_fix, hpoly, map_mul, hpow]
    have hC : algebraMap E (FractionRing (MvPolynomial (Fin n) E))
        (((c ^ (-m : ℤ)).toFun σ τ : Eˣ) : E) =
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
          (MvPolynomial.C (((c ^ (-m : ℤ)).toFun σ τ : Eˣ) : E)) := by
      rw [IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E)
        (FractionRing (MvPolynomial (Fin n) E)), MvPolynomial.algebraMap_eq]
    rw [hC, mul_assoc]
  | zero =>
    have h0 : ∀ ρ : E ≃ₐ[K] E,
        twistVec g ρ (0 : Fin r → FractionRing (MvPolynomial (Fin n) E)) = 0 :=
      fun ρ ↦ by ext k; simp [twistVec]
    rw [h0 τ, h0 σ, h0 (σ * τ), smul_zero]
  | add x y _ _ hx hy =>
    rw [twistVec_add, twistVec_add, twistVec_add, hx, hy, smul_add]
  | smul e x _ hx =>
    rw [twistVec_smul_E, twistVec_smul_E, twistVec_smul_E, hx, smul_comm]
    congr 1

private theorem deg_mul_index_dvd_finrank_spanGen {K B E A L : Type u}
    [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_K : ∀ k : K, ι (algebraMap K L k) = algebraMap K (FractionRing (MvPolynomial (Fin n) E)) k)
    (hι_fix : ∀ (σ : E ≃ₐ[K] E) (l : L),
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ σ) (ι l) = ι l)
    {r dA : ℕ} {M : Type u} [AddCommGroup M] [Module (L ⊗[K] A) M] [Module L M]
    [IsScalarTower L (L ⊗[K] A) M]
    (bM : Module.Basis (Fin r) L M) (bA : Module.Basis (Fin dA) K A) (m : ℕ) :
    TauCeti.Algebra.deg K A *
        PaperLib.BrauerGroup.index
          (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) *
            (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ (-m : ℤ)) ∣
      Module.finrank E ↥(spanGenSubmodule K ι bM bA m) := by
  let g := SeveriBrauerSplitting.normalizedSplittingConjugator φ
  let c := SeveriBrauerSplitting.normalizedSplittingCocycle φ
  let c' := c ^ (-m : ℤ)
  let N_m := spanGenSubmodule K ι bM bA m
  let fE : E →ₐ[K] Module.End K ↥N_m := Algebra.lsmul K K ↥N_m (A := E)
  let uσ : (E ≃ₐ[K] E) → Module.End K ↥N_m := fun σ ↦
    { toFun := fun v ↦
        ⟨twistVec g σ v.1, spanGenSubmodule_twistVec_mem K g ι hι_fix bM bA m σ v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (twistVec_add g σ v₁.1 v₂.1)
      map_smul' := fun k v ↦ Subtype.ext (twistVec_smul_K g σ k v.1) }
  have huσ_fE : ∀ (σ : E ≃ₐ[K] E) (e : E), uσ σ * fE e = fE (σ e) * uσ σ := by
    intro σ e
    ext v k
    exact congrFun (twistVec_smul_E g σ e v.1) k
  have huσ_mul : ∀ σ τ : E ≃ₐ[K] E,
      uσ σ * uσ τ = fE ((c'.toFun σ τ : Eˣ) : E) * uσ (σ * τ) := by
    intro σ τ
    ext v k
    exact congrFun (twistVec_comp_of_cocycle K g c
      (SeveriBrauerSplitting.scalar_normalizedSplittingCocycle_mul φ)
      ι hι_fix bM bA m σ τ v.2) k
  have huσ_one : uσ 1 = fE ((c'.toFun 1 1 : Eˣ) : E) := by
    have h1 : (c'.toFun 1 1 : Eˣ) = 1 := by
      dsimp only [c']
      rw [TauCeti.TwoCocycle.toFun_zpow,
        SeveriBrauerSplitting.normalizedSplittingCocycle_toFun_one_one, one_zpow]
    rw [h1, Units.val_one, map_one]
    ext v k
    exact congrFun
      (twistVec_one g (SeveriBrauerSplitting.normalizedSplittingConjugator_one φ) v.1) k
  let ρC : TauCeti.CrossedProduct c' →ₐ[K] Module.End K ↥N_m :=
    TauCeti.CrossedProduct.lift fE uσ huσ_fE huσ_mul huσ_one
  let ρA : A →ₐ[K] Module.End K ↥N_m :=
    { toFun := fun a ↦
        { toFun := fun v ↦
            ⟨actMatR K ι bM a v.1, spanGenSubmodule_actMatR_mem K ι hι_K bM bA m a v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add _ v₁.1 v₂.1)
          map_smul' := fun k v ↦
            Subtype.ext ((actMatR K ι bM a).restrictScalars K |>.map_smul k v.1) }
      map_one' := by
        ext v k
        change (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM 1)) v.1) k = v.1 k
        simp
      map_mul' := fun a b ↦ by
        ext v k
        change (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM (a * b))) v.1) k =
          (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM a))
            (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM b)) v.1)) k
        rw [map_mul, map_mul, map_mul]
        rfl
      map_zero' := by
        ext v k
        change (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM 0)) v.1) k = 0
        simp
      map_add' := fun a b ↦ by
        ext v k
        change (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM (a + b))) v.1) k =
          (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM a)) v.1) k +
            (Matrix.toLinAlgEquiv' (ι.mapMatrix (matrixAlgHomA K bM b)) v.1) k
        rw [map_add, map_add, map_add]
        rfl
      commutes' := fun k ↦ by
        ext v j
        change (Matrix.toLinAlgEquiv'
            (ι.mapMatrix (matrixAlgHomA K bM (algebraMap K A k))) v.1) j =
          ((algebraMap K (Module.End K ↥N_m) k v) :
            Fin r → FractionRing (MvPolynomial (Fin n) E)) j
        rw [AlgHom.commutes]
        have hmat : ι.mapMatrix (algebraMap K (Matrix (Fin r) (Fin r) L) k) =
            Matrix.diagonal (fun _ : Fin r ↦ ι (algebraMap K L k)) := by
          rw [Matrix.algebraMap_eq_diagonal]
          ext i l
          by_cases hil : i = l <;> simp [hil]
        rw [hmat]
        change (Matrix.mulVec (Matrix.diagonal fun _ ↦ ι (algebraMap K L k)) v.1) j =
          (k • v.1) j
        rw [Matrix.mulVec_diagonal, hι_K k, Pi.smul_apply, Algebra.smul_def] }
  have hcomm : ∀ (a : A) (x : TauCeti.CrossedProduct c'), Commute (ρA a) (ρC x) := by
    intro a x
    induction x using TauCeti.CrossedProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Commute.zero_right _
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add]
      exact hx₁.add_right hx₂
    | smul_basis σ e =>
      rw [TauCeti.CrossedProduct.lift_smul_basis]
      have hC1 : Commute (ρA a) (fE e) := by
        refine LinearMap.ext fun v ↦ Subtype.ext ?_
        change actMatR K ι bM a (e • v.1) = e • actMatR K ι bM a v.1
        have hsm : e • v.1 = algebraMap E (FractionRing (MvPolynomial (Fin n) E)) e • v.1 := by
          ext k
          exact Algebra.smul_def e (v.1 k)
        rw [hsm, map_smul, algebraMap_smul (FractionRing (MvPolynomial (Fin n) E)) e _]
      have hC2 : Commute (ρA a) (uσ σ) := by
        refine LinearMap.ext fun v ↦ Subtype.ext ?_
        exact (twistVec_actMatR K g ι hι_fix bM σ a v.1).symm
      exact hC1.mul_right hC2
  let ρ : (A ⊗[K] TauCeti.CrossedProduct c') →ₐ[K] Module.End K ↥N_m :=
    Algebra.TensorProduct.lift ρA ρC hcomm
  let _ : Module (A ⊗[K] TauCeti.CrossedProduct c') ↥N_m := Module.compHom ↥N_m ρ.toRingHom
  have _ : IsScalarTower K (A ⊗[K] TauCeti.CrossedProduct c') ↥N_m :=
    IsScalarTower.of_algebraMap_smul fun k v ↦ by
      change (ρ (algebraMap K (A ⊗[K] TauCeti.CrossedProduct c') k)) v = k • v
      rw [AlgHom.commutes]
      rfl
  have hdvd_full := PaperLib.Algebra.deg_mul_index_dvd_finrank K
    (A ⊗[K] TauCeti.CrossedProduct c') ↥N_m
  have hdegC : TauCeti.Algebra.deg K (TauCeti.CrossedProduct c') = Module.finrank K E :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq (TauCeti.CrossedProduct.finrank_eq_finrank_sq c')
  have hdeg_prod : TauCeti.Algebra.deg K (A ⊗[K] TauCeti.CrossedProduct c') =
      TauCeti.Algebra.deg K A * Module.finrank K E := by
    rw [TauCeti.Algebra.deg_tensorProduct, hdegC]
  have hidx_prod : TauCeti.Algebra.index K (A ⊗[K] TauCeti.CrossedProduct c') =
      PaperLib.BrauerGroup.index
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) *
          (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ (-m : ℤ)) := by
    have hcsa : TauCeti.CSA.of K (A ⊗[K] TauCeti.CrossedProduct c') =
        TauCeti.CSA.tensorProduct (TauCeti.CSA.of K A)
          (TauCeti.CSA.of K (TauCeti.CrossedProduct c')) :=
      rfl
    have hmk : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (A ⊗[K] TauCeti.CrossedProduct c')) =
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) *
          (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ (-m : ℤ) := by
      rw [hcsa, TauCeti.BrauerGroup.mk_tensorProduct,
        ← TauCeti.BrauerGroup.crossedProductClass_def c', crossedProductClass_zpow,
        SeveriBrauerSplitting.crossedProductClass_normalizedSplittingCocycle φ]
    rw [← hmk, PaperLib.BrauerGroup.index_mk]
  have hfin_prod : Module.finrank K ↥N_m = Module.finrank K E * Module.finrank E ↥N_m :=
    (Module.finrank_mul_finrank K E ↥N_m).symm
  rw [hdeg_prod, hidx_prod, hfin_prod,
    mul_comm (TauCeti.Algebra.deg K A) (Module.finrank K E), mul_assoc] at hdvd_full
  exact (Nat.mul_dvd_mul_iff_left (Module.finrank_pos (R := K) (M := E))).mp hdvd_full

end Construction

/-! ### 3. Graded polynomial model and Schofield–Van den Bergh divisibility -/

section GradedModel

private lemma dvd_index_baseChange_csa_of_field {K B E A L : Type u}
    [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (ι : L →+* FractionRing (MvPolynomial (Fin n) E))
    (hι_deg0 : ∀ l : L, ι l ∈ TwistedMvPolynomial.degZeroSubfield (Fin n) E)
    (hι_K : ∀ k : K, ι (algebraMap K L k) = algebraMap K (FractionRing (MvPolynomial (Fin n) E)) k)
    (hι_fix : ∀ (σ : E ≃ₐ[K] E) (l : L),
      TwistedMvPolynomial.twistedFracRingEquiv σ.toRingEquiv
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ σ) (ι l) = ι l)
    {dDiv : ℕ}
    (hdvd : ∀ i : ℤ, dDiv ∣
      PaperLib.BrauerGroup.index
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) *
          (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i)) :
    dDiv ∣ PaperLib.BrauerGroup.index
      (TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A))) := by
  classical
  have _ : IsArtinianRing (L ⊗[K] A) := IsArtinianRing.of_finite L (L ⊗[K] A)
  obtain ⟨M, hM⟩ := IsSemisimpleModule.exists_simple_submodule (L ⊗[K] A) (L ⊗[K] A)
  let r : ℕ := Module.finrank L ↥M
  let bM : Module.Basis (Fin r) L ↥M := Module.finBasis L ↥M
  let dA : ℕ := Module.finrank K A
  let bA : Module.Basis (Fin dA) K A := Module.finBasis K A
  let S := MvPolynomial (Fin n) E
  let R := FractionRing S
  let u : Fin dA × Fin r → ↥M := fun s ↦ ((1 : L) ⊗ₜ[K] bA s.1 : L ⊗[K] A) • bM s.2
  have hmem : ∀ s : Fin dA × Fin r, ∀ j : Fin r,
      embVec ι bM (u s) j ∈ TwistedMvPolynomial.degZeroSubfield (Fin n) E := fun s j ↦
    hι_deg0 (bM.repr (u s) j)
  have hex : ∀ x : (Fin dA × Fin r) × Fin r,
      ∃ (d : ℕ) (p q : S), p.IsHomogeneous d ∧ q.IsHomogeneous d ∧ q ≠ 0 ∧
        embVec ι bM (u x.1) x.2 = algebraMap S R p / algebraMap S R q := fun x ↦
    (TwistedMvPolynomial.mem_degZeroSubfield_iff _).mp (hmem x.1 x.2)
  choose d_x p_x q_x hp_x hq_x hq0_x heq_x using hex
  let Q : S := ∏ x : (Fin dA × Fin r) × Fin r, q_x x
  let d : ℕ := ∑ x : (Fin dA × Fin r) × Fin r, d_x x
  have hQ_hom : Q.IsHomogeneous d :=
    MvPolynomial.IsHomogeneous.prod Finset.univ q_x d_x fun x _ ↦ hq_x x
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hq0_x x
  have hQ_R_ne : algebraMap S R Q ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hQ_ne
  let P' : (Fin dA × Fin r) → (Fin r → S) := fun s j ↦
    p_x (s, j) * ∏ x ∈ Finset.univ.erase (s, j), q_x x
  have hP'_hom : ∀ s : Fin dA × Fin r, ∀ j : Fin r, (P' s j).IsHomogeneous d := by
    intro s j
    have hprod_hom : (∏ x ∈ Finset.univ.erase (s, j), q_x x).IsHomogeneous
        (∑ x ∈ Finset.univ.erase (s, j), d_x x) :=
      MvPolynomial.IsHomogeneous.prod _ q_x d_x fun x _ ↦ hq_x x
    have hdeg : d_x (s, j) + ∑ x ∈ Finset.univ.erase (s, j), d_x x = d :=
      Finset.add_sum_erase Finset.univ d_x (Finset.mem_univ (s, j))
    rw [← hdeg]
    exact (hp_x (s, j)).mul hprod_hom
  have hP'_eq : ∀ s : Fin dA × Fin r, ∀ j : Fin r,
      algebraMap S R (P' s j) = algebraMap S R Q * embVec ι bM (u s) j := by
    intro s j
    have hq_prod : Q = q_x (s, j) * ∏ x ∈ Finset.univ.erase (s, j), q_x x :=
      (Finset.mul_prod_erase Finset.univ q_x (Finset.mem_univ (s, j))).symm
    have hq_neR : algebraMap S R (q_x (s, j)) ≠ 0 :=
      mt IsFractionRing.to_map_eq_zero_iff.mp (hq0_x (s, j))
    rw [heq_x (s, j), hq_prod]
    simp only [P', map_mul]
    field_simp [hq_neR]
  let N' : Submodule S (Fin r → S) := Submodule.span S (Set.range P')
  have hN'_graded : MvPolynomial.IsGradedPiSubmodule N' := by
    refine MvPolynomial.isGradedPiSubmodule_span ?_
    rintro f ⟨s, rfl⟩
    exact ⟨d, fun j ↦ hP'_hom s j⟩
  have hN'_nonempty : ∀ k : Fin r,
      ∃ H ∈ MvPolynomial.filtrationIdeal N' k, H ≠ 0 ∧ ∃ d₀ : ℕ, H.IsHomogeneous d₀ := by
    intro k
    refine ⟨Q, (MvPolynomial.mem_filtrationIdeal_iff N' k Q).mpr
      ⟨(Pi.single k Q : Fin r → S), ?_, ?_, ?_⟩, hQ_ne, d, hQ_hom⟩
    · have hone : (1 : A) = ∑ i : Fin dA, bA.repr 1 i • bA i := (bA.sum_repr 1).symm
      have hten : ((1 : L) ⊗ₜ[K] (1 : A) : L ⊗[K] A) =
          ∑ i : Fin dA, (algebraMap K L (bA.repr 1 i)) •
            ((1 : L) ⊗ₜ[K] bA i : L ⊗[K] A) := by
        conv_lhs => rw [hone]
        rw [_root_.TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.TensorProduct.tmul_smul, algebraMap_smul L]
      have hbk : bM k = ∑ i : Fin dA, (algebraMap K L (bA.repr 1 i)) • u (i, k) := by
        have h1m : bM k = ((1 : L) ⊗ₜ[K] (1 : A) : L ⊗[K] A) • bM k := by
          rw [← Algebra.TensorProduct.one_def, one_smul]
        conv_lhs => rw [h1m, hten]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_assoc]
      have hemb_bk : Pi.single k (1 : R) =
          ∑ i : Fin dA, (algebraMap K E (bA.repr 1 i)) • embVec ι bM (u (i, k)) := by
        rw [← embVec_basis ι bM k, hbk]
        have hfin : ∀ t : Finset (Fin dA),
            embVec ι bM (∑ i ∈ t, (algebraMap K L (bA.repr 1 i)) • u (i, k)) =
              ∑ i ∈ t, (algebraMap K E (bA.repr 1 i)) • embVec ι bM (u (i, k)) := by
          intro t
          induction t using Finset.induction_on with
          | empty => ext j; simp [embVec]
          | insert i t hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, embVec_add, ih,
              embVec_smul_base K ι hι_K]
        exact hfin Finset.univ
      have hS_eq : Pi.single k Q =
          ∑ i : Fin dA,
            MvPolynomial.C (σ := Fin n) (algebraMap K E (bA.repr 1 i)) • P' (i, k) := by
        funext j
        apply IsFractionRing.injective S R
        have hj := congrFun hemb_bk j
        have hjQ := congrArg (algebraMap S R Q * ·) hj
        rw [Finset.sum_apply, Finset.mul_sum] at hjQ
        have hLHS : algebraMap S R Q * (Pi.single k (1 : R) : Fin r → R) j =
            algebraMap S R ((Pi.single k Q : Fin r → S) j) := by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        have hRHS : (∑ i : Fin dA, algebraMap S R Q *
            ((algebraMap K E (bA.repr 1 i)) • embVec ι bM (u (i, k)) j)) =
            algebraMap S R
              ((∑ i : Fin dA, MvPolynomial.C (σ := Fin n)
                (algebraMap K E (bA.repr 1 i)) • P' (i, k)) j) := by
          rw [Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, map_mul, hP'_eq (i, k) j]
          have hsc : ((algebraMap K E (bA.repr 1 i)) • embVec ι bM (u (i, k)) j) =
              algebraMap S R (MvPolynomial.C (σ := Fin n) (algebraMap K E (bA.repr 1 i))) *
                embVec ι bM (u (i, k)) j := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E S R, MvPolynomial.algebraMap_eq]
          rw [hsc]
          ring
        exact hLHS.symm.trans (hjQ.trans hRHS)
      rw [hS_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)
    · intro j hj
      simp [Fin.ne_of_lt (show j < k from hj)]
    · simp
  have hiso_graded : ∀ m : ℕ,
      Nonempty (↥(spanGenSubmodule K ι bM bA m) ≃ₗ[E]
        ↥(MvPolynomial.gradedPiece N' (m + d))) := by
    intro m
    have hfwd : ∀ v ∈ spanGenSubmodule K ι bM bA m,
        ∃ f : Fin r → S, f ∈ MvPolynomial.gradedPiece N' (m + d) ∧
          ∀ j : Fin r, algebraMap S R (f j) = algebraMap S R Q * v j := by
      intro v hv
      dsimp only [spanGenSubmodule] at hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨p, hp, s, rfl⟩ := hw
        refine ⟨p • P' s, (MvPolynomial.mem_gradedPiece_iff N' (m + d) _).mpr
          ⟨Submodule.smul_mem _ p (Submodule.subset_span ⟨s, rfl⟩), fun j ↦ ?_⟩, fun j ↦ ?_⟩
        · exact hp.mul (hP'_hom s j)
        · simp only [Pi.smul_apply, smul_eq_mul, map_mul, hP'_eq s j]
          ring
      | zero =>
        refine ⟨0, (MvPolynomial.mem_gradedPiece_iff N' (m + d) 0).mpr
          ⟨Submodule.zero_mem _, fun _ ↦ MvPolynomial.isHomogeneous_zero (Fin n) E (m + d)⟩,
          fun _ ↦ by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨fx, hfx, hfx_eq⟩ := hx
        obtain ⟨fy, hfy, hfy_eq⟩ := hy
        refine ⟨fx + fy, Submodule.add_mem _ hfx hfy, fun j ↦ ?_⟩
        simp only [Pi.add_apply, map_add, hfx_eq j, hfy_eq j]
        ring
      | smul e x _ hx =>
        obtain ⟨fx, hfx, hfx_eq⟩ := hx
        refine ⟨e • fx, Submodule.smul_mem _ e hfx, fun j ↦ ?_⟩
        have he1 : algebraMap S R ((e • fx) j) = algebraMap E R e * algebraMap S R (fx j) := by
          rw [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply E S R]
        have he2 : (e • x) j = algebraMap E R e * x j := by
          rw [Pi.smul_apply, Algebra.smul_def]
        rw [he1, he2, hfx_eq j]
        ring
    have hbwd : ∀ f ∈ MvPolynomial.gradedPiece N' (m + d),
        (fun j ↦ algebraMap S R (f j) / algebraMap S R Q) ∈ spanGenSubmodule K ι bM bA m := by
      intro f hf
      rw [MvPolynomial.mem_gradedPiece_iff] at hf
      obtain ⟨hfN', hf_hom⟩ := hf
      obtain ⟨c_s, hc_s⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hfN'
      have hdecomp : ∀ j : Fin r,
          f j = ∑ s : Fin dA × Fin r, MvPolynomial.homogeneousComponent m (c_s s) * P' s j := by
        intro j
        have hfj : f j = ∑ s : Fin dA × Fin r, c_s s * P' s j := by
          simpa [Finset.sum_apply] using (congrFun hc_s j).symm
        have hhom_fj := MvPolynomial.homogeneousComponent_eq_self (hf_hom j)
        rw [← hhom_fj, hfj, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hmul := (hP'_hom s j).homogeneousComponent_mul_right (c_s s) (m + d)
        simpa [Nat.le_add_left, Nat.add_sub_cancel] using hmul
      have hvec_eq : (fun j ↦ algebraMap S R (f j) / algebraMap S R Q) =
          ∑ s : Fin dA × Fin r,
            (algebraMap S R (MvPolynomial.homogeneousComponent m (c_s s))) •
              embVec ι bM (u s) := by
        funext j
        rw [hdecomp j, map_sum, Finset.sum_div, Finset.sum_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, hP'_eq s j, Pi.smul_apply, smul_eq_mul]
        field_simp [hQ_R_ne]
      rw [hvec_eq]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span
        ⟨MvPolynomial.homogeneousComponent m (c_s s),
          MvPolynomial.homogeneousComponent_isHomogeneous m (c_s s), s, rfl⟩
    refine ⟨{
      toFun := fun v ↦ ⟨Classical.choose (hfwd v.1 v.2),
        (Classical.choose_spec (hfwd v.1 v.2)).1⟩
      invFun := fun f ↦ ⟨fun j ↦ algebraMap S R (f.1 j) / algebraMap S R Q, hbwd f.1 f.2⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        funext j
        have h := (Classical.choose_spec (hfwd v.1 v.2)).2 j
        change algebraMap S R ((Classical.choose (hfwd v.1 v.2)) j) / algebraMap S R Q = v.1 j
        rw [h, mul_div_cancel_left₀ _ hQ_R_ne]
      right_inv := fun f ↦ by
        apply Subtype.ext
        funext j
        apply IsFractionRing.injective S R
        have h := (Classical.choose_spec (hfwd
          (fun j ↦ algebraMap S R (f.1 j) / algebraMap S R Q) (hbwd f.1 f.2))).2 j
        change algebraMap S R ((Classical.choose (hfwd
            (fun j ↦ algebraMap S R (f.1 j) / algebraMap S R Q) (hbwd f.1 f.2))) j) =
          algebraMap S R (f.1 j)
        rw [h, mul_div_cancel₀ _ hQ_R_ne]
      map_add' := fun v₁ v₂ ↦ by
        apply Subtype.ext
        funext j
        apply IsFractionRing.injective S R
        have h12 := (Classical.choose_spec (hfwd (v₁ + v₂).1 (v₁ + v₂).2)).2 j
        have h1 := (Classical.choose_spec (hfwd v₁.1 v₁.2)).2 j
        have h2 := (Classical.choose_spec (hfwd v₂.1 v₂.2)).2 j
        change algebraMap S R (Classical.choose (hfwd (v₁ + v₂).1 (v₁ + v₂).2) j) =
          algebraMap S R ((Classical.choose (hfwd v₁.1 v₁.2) +
            Classical.choose (hfwd v₂.1 v₂.2)) j)
        rw [Pi.add_apply, map_add, h12, h1, h2]
        simp only [Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun e v ↦ by
        apply Subtype.ext
        funext j
        apply IsFractionRing.injective S R
        have hev := (Classical.choose_spec (hfwd (e • v).1 (e • v).2)).2 j
        have hv := (Classical.choose_spec (hfwd v.1 v.2)).2 j
        change algebraMap S R (Classical.choose (hfwd (e • v).1 (e • v).2) j) =
          algebraMap S R ((e • Classical.choose (hfwd v.1 v.2)) j)
        have hsm : algebraMap S R ((e • Classical.choose (hfwd v.1 v.2)) j) =
            algebraMap E R e * algebraMap S R (Classical.choose (hfwd v.1 v.2) j) := by
          rw [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply E S R]
        rw [hsm, hev, hv]
        have hev' : (e • v).1 j = algebraMap E R e * v.1 j := by
          change (e • v.1) j = _
          rw [Pi.smul_apply, Algebra.smul_def]
        rw [hev']
        ring
    }⟩
  have hdvd_N' : ∀ t : ℕ, d ≤ t →
      (dDiv * TauCeti.Algebra.deg K A) ∣
        Module.finrank E (MvPolynomial.gradedPiece N' t) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    obtain ⟨e⟩ := hiso_graded m
    rw [← e.finrank_eq]
    have hd_mul : (dDiv * TauCeti.Algebra.deg K A) ∣
        (TauCeti.Algebra.deg K A *
          PaperLib.BrauerGroup.index
            (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) *
              (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ (-m : ℤ))) := by
      rw [mul_comm dDiv]
      exact mul_dvd_mul_left (TauCeti.Algebra.deg K A) (hdvd (-m : ℤ))
    exact hd_mul.trans (deg_mul_index_dvd_finrank_spanGen φ ι hι_K hι_fix bM bA m)
  have hdvd_r : dDiv * TauCeti.Algebra.deg K A ∣ r :=
    MvPolynomial.dvd_rank_of_dvd_finrank_gradedPiece hn hN'_graded hN'_nonempty hdvd_N'
  have hr_eq : r = TauCeti.Algebra.deg K A *
      PaperLib.BrauerGroup.index
        (TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A))) := by
    have hsimp := PaperLib.Algebra.finrank_eq_deg_mul_index_of_isSimpleModule L (L ⊗[K] A) ↥M
    have hdegL : TauCeti.Algebra.deg L (L ⊗[K] A) = TauCeti.Algebra.deg K A :=
      TauCeti.Algebra.deg_baseChange K L A
    have hidxL : TauCeti.Algebra.index L (L ⊗[K] A) =
        PaperLib.BrauerGroup.index
          (TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A))) := by
      rw [TauCeti.BrauerGroup.baseChange_mk, PaperLib.BrauerGroup.index_mk]
    change Module.finrank L ↥M = _
    rw [hsimp, hdegL, hidxL]
  rw [hr_eq, mul_comm dDiv (TauCeti.Algebra.deg K A)] at hdvd_r
  exact (Nat.mul_dvd_mul_iff_left (TauCeti.Algebra.deg_pos K A)).mp hdvd_r

end GradedModel

/-! ### 4. Schofield–Van den Bergh divisibility and index reduction over `invariantField` -/

section PublicAPI

variable {K B E : Type u} [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B]
  [IsSimpleRing B] [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Universal upper divisibility over `invariantField`: since scalar extension to
`L = TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)` splits `[B]`,
`index (baseChange K L a)` divides `index (a * [B] ^ i)` for every `a : BrauerGroup K` and
`i : ℤ`. -/
theorem index_baseChange_invariantField_dvd {n : ℕ} [NeZero n]
    (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (a : _root_.BrauerGroup.{u, u} K) (i : ℤ) :
    let _ : Algebra K (TwistedMvPolynomial.invariantField
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) :=
      (TwistedMvPolynomial.invariantBaseHom
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
    PaperLib.BrauerGroup.index
        (TauCeti.BrauerGroup.baseChange K
          (TwistedMvPolynomial.invariantField
            (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) a) ∣
      PaperLib.BrauerGroup.index (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i) := by
  let L := TwistedMvPolynomial.invariantField
    (SeveriBrauerSplitting.normalizedSplittingConjugator φ)
  let _ : Algebra K L :=
    (TwistedMvPolynomial.invariantBaseHom
      (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
  have hsplit : TauCeti.BrauerGroup.baseChange K L
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) = 1 :=
    SeveriBrauerSplitting.baseChange_invariantField_eq_one φ
  have hbc : TauCeti.BrauerGroup.baseChange K L
      (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i) =
      TauCeti.BrauerGroup.baseChange K L a := by
    rw [map_mul, map_zpow, hsplit, one_zpow, mul_one]
  simpa only [hbc] using PaperLib.BrauerGroup.index_baseChange_dvd K L
    (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i)

/-- **Schofield–Van den Bergh gcd lower bound over `invariantField`**: when `2 ≤ n` and `E / K` is
finite Galois splitting `B` via `φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E`, any `d : ℕ`
dividing `index (a * [B] ^ i)` for all `i : ℤ` divides `index (baseChange K L a)` over
`L = TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)`. -/
theorem dvd_index_baseChange_invariantField [IsGalois K E] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (a : _root_.BrauerGroup.{u, u} K) (d : ℕ)
    (hdvd : ∀ i : ℤ, d ∣
      PaperLib.BrauerGroup.index (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i)) :
    let _ : Algebra K (TwistedMvPolynomial.invariantField
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) :=
      (TwistedMvPolynomial.invariantBaseHom
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
    d ∣ PaperLib.BrauerGroup.index
      (TauCeti.BrauerGroup.baseChange K
        (TwistedMvPolynomial.invariantField
          (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) a) := by
  let g := SeveriBrauerSplitting.normalizedSplittingConjugator φ
  let _ : Algebra K (TwistedMvPolynomial.invariantField g) :=
    (TwistedMvPolynomial.invariantBaseHom g).toAlgebra
  obtain ⟨A, _, _, _, _, rfl⟩ := TauCeti.BrauerGroup.exists_eq_mk_centralDivisionRing K a
  exact dvd_index_baseChange_csa_of_field hn φ (embedInv g) (fun l ↦ l.1.2)
    (embedInv_algebraMap g) (twistedFrac_embedInv g) hdvd

/-- **Schofield–Van den Bergh index reduction over `invariantField`**: for any finite-dimensional
central simple `K`-algebra `B` of degree `n ≥ 2` split by a finite Galois extension `E / K` via
`φ`, the function field `L = TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)`
splits `[B]` and satisfies `index (baseChange K L a) = gcd_{i ∈ ℤ} index (a * [B] ^ i)` for every
`a : BrauerGroup K`. -/
theorem index_reduction_invariantField [IsGalois K E] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    let _ : Algebra K (TwistedMvPolynomial.invariantField
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) :=
      (TwistedMvPolynomial.invariantBaseHom
        (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
    TauCeti.BrauerGroup.baseChange K
        (TwistedMvPolynomial.invariantField
          (SeveriBrauerSplitting.normalizedSplittingConjugator φ))
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) = 1 ∧
      ∀ a : _root_.BrauerGroup.{u, u} K,
        (∀ i : ℤ, PaperLib.BrauerGroup.index
            (TauCeti.BrauerGroup.baseChange K
              (TwistedMvPolynomial.invariantField
                (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) a) ∣
          PaperLib.BrauerGroup.index (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i)) ∧
        (∀ d : ℕ, (∀ i : ℤ, d ∣
            PaperLib.BrauerGroup.index (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) ^ i)) →
          d ∣ PaperLib.BrauerGroup.index
            (TauCeti.BrauerGroup.baseChange K
              (TwistedMvPolynomial.invariantField
                (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) a)) := by
  let _ : Algebra K (TwistedMvPolynomial.invariantField
      (SeveriBrauerSplitting.normalizedSplittingConjugator φ)) :=
    (TwistedMvPolynomial.invariantBaseHom
      (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
  exact ⟨SeveriBrauerSplitting.baseChange_invariantField_eq_one φ, fun a ↦
    ⟨index_baseChange_invariantField_dvd φ a, dvd_index_baseChange_invariantField hn φ a⟩⟩

end PublicAPI

/-! ### 5. Non-vacuous real-quaternion witness -/

section Witness

private lemma isGalois_real_complex : IsGalois ℝ ℂ :=
  isGalois_iff.mpr ⟨inferInstance, normal_iff.mpr fun x ↦
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩⟩

/-- Non-vacuous witness instantiating `GenericSplittingIndex.index_reduction_invariantField` on
Hamilton's quaternions `B = ℍ[ℝ]` split by `E = ℂ` (`n = 2`): the invariant function field `L`
splits `[ℍ[ℝ]]` and satisfies the index-reduction gcd identity. -/
theorem index_reduction_real_quaternion_invariantField :
    let L := TwistedMvPolynomial.invariantField
      (SeveriBrauerSplitting.normalizedSplittingConjugator
        TauCeti.Quaternion.complexTensorAlgEquivMatrix)
    let _ : Algebra ℝ L :=
      (TwistedMvPolynomial.invariantBaseHom
        (SeveriBrauerSplitting.normalizedSplittingConjugator
          TauCeti.Quaternion.complexTensorAlgEquivMatrix)).toAlgebra
    TauCeti.BrauerGroup.baseChange ℝ L (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ])) = 1 ∧
      ∀ a : _root_.BrauerGroup.{0, 0} ℝ,
        (∀ i : ℤ, PaperLib.BrauerGroup.index (TauCeti.BrauerGroup.baseChange ℝ L a) ∣
          PaperLib.BrauerGroup.index
            (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ])) ^ i)) ∧
        (∀ d : ℕ, (∀ i : ℤ, d ∣
            PaperLib.BrauerGroup.index
              (a * (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ])) ^ i)) →
          d ∣ PaperLib.BrauerGroup.index (TauCeti.BrauerGroup.baseChange ℝ L a)) := by
  let _ : IsGalois ℝ ℂ := isGalois_real_complex
  exact index_reduction_invariantField (n := 2) (by decide)
    TauCeti.Quaternion.complexTensorAlgEquivMatrix

end Witness

end GenericSplittingIndex
