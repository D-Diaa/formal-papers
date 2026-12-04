/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddPivotal
public import PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid
public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
import TauCeti.CategoryTheory.Simple.Endomorphism

/-!
# Additive, Numerical Quotient, and Karoubi Envelope of `SoOddCat`

This module constructs the abelian finite semisimple spherical ribbon category
`SoOddModCat r k hr hk :=`
`PaperLib.CategoryTheory.PseudoAbelianNumericalQuotient (Mat_ (SoOddCat r k hr hk))`
from the rigid braided pivotal spherical category `SoOddCat r k hr hk` of specialized spinor
tensor powers of $U_q(\mathfrak{so}_{2r+1})$, using the generic monoidal-linear, braided,
pivotal, and spherical envelope structures from `EnvelopeRibbon`.

Main results:
1. Explicit unit endomorphism algebra equivalence `soOddMatUnitEndAlgEquiv`, diagonal trace
   formula `soOddMat_trace_eq`, and covariant weighted trace realization over the weight-dot
   grading (`soOddMat_forall_realization`) satisfying Jannsen's theorem.
2. Rebuilt `Abelian (SoOddModCat r k hr hk)` whose `toPreadditive` projection is definitionally
   `Karoubi.preadditive`, together with `TauCeti.IsFiniteSemisimpleCategory`, finite-dimensional
   morphism spaces, simple monoidal unit `Simple (𝟙_ (SoOddModCat r k hr hk))`,
   `BalancedCategory`, and `RibbonCategory`.
3. Canonical embedding `soOddToModCat`, idempotent objects `soOddObjOfIdem`, scalar evaluations
   for `quantumDim`, `twist`, and `hopfLink`, negligible-morphism vanishing, and morphism lifting.
-/

public section

namespace PaperLib.CategoryTheory.ModularTensorExtension

open _root_.CategoryTheory MonoidalCategory BraidedCategory ExactPairing Idempotents TauCeti Limits
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient


section JannsenRealization

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Canonical `ℂ`-algebra isomorphism
`End (𝟙_ (Mat_ (SoOddCat r k hr hk))) ≃ₐ[ℂ] ℂ`. -/
@[expose] noncomputable def soOddMatUnitEndAlgEquiv :
    End (𝟙_ (Mat_ (SoOddCat r k hr hk))) ≃ₐ[ℂ] ℂ where
  toFun f := soOddUnitEndAlgEquiv (End.of (f.asHom PUnit.unit PUnit.unit))
  invFun z := End.of (z • 𝟙 (𝟙_ (Mat_ (SoOddCat r k hr hk))))
  left_inv f := by
    apply End.ext; ext u v
    rcases u with ⟨⟩; rcases v with ⟨⟩
    simp only [Mat_.smul_apply, Mat_.id_apply_self]
    have h := (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).symm_apply_apply
      (End.of (f.asHom PUnit.unit PUnit.unit))
    exact congrArg End.asHom h
  right_inv z := by
    dsimp only
    rw [Mat_.smul_apply, Mat_.id_apply_self]
    exact (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).apply_symm_apply z
  map_mul' f g := by
    have h : (f * g).asHom PUnit.unit PUnit.unit =
        g.asHom PUnit.unit PUnit.unit ≫ f.asHom PUnit.unit PUnit.unit := by
      change (g.asHom ≫ f.asHom) PUnit.unit PUnit.unit = _
      rw [Mat_.comp_apply, Fintype.sum_unique]
      rfl
    rw [h]
    change soOddUnitEndAlgEquiv
      (End.of (f.asHom PUnit.unit PUnit.unit) * End.of (g.asHom PUnit.unit PUnit.unit)) = _
    exact map_mul soOddUnitEndAlgEquiv _ _
  map_add' f g := by
    change soOddUnitEndAlgEquiv
      (End.of (f.asHom PUnit.unit PUnit.unit) + End.of (g.asHom PUnit.unit PUnit.unit)) = _
    exact map_add soOddUnitEndAlgEquiv _ _
  commutes' z := by
    rw [End.algebraMap_asHom, Algebra.algebraMap_self, RingHom.id_apply,
      Mat_.smul_apply, Mat_.id_apply_self]
    exact (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).apply_symm_apply z

@[simp]
lemma soOddMatUnitEndAlgEquiv_apply (f : End (𝟙_ (Mat_ (SoOddCat r k hr hk)))) :
    soOddMatUnitEndAlgEquiv f = soOddUnitEndAlgEquiv (End.of (f.asHom PUnit.unit PUnit.unit)) :=
  rfl

@[simp]
lemma soOddMatUnitEndAlgEquiv_symm_apply (z : ℂ) :
    (soOddMatUnitEndAlgEquiv (hr := hr) (hk := hk)).symm z =
      End.of (z • 𝟙 (𝟙_ (Mat_ (SoOddCat r k hr hk)))) := rfl

/-- The categorical trace on `Mat_ (SoOddCat r k hr hk)` equals the sum of diagonal
`spinorPowPivotalTrace`s. -/
theorem soOddMat_trace_eq {M : Mat_ (SoOddCat r k hr hk)} (f : M ⟶ M) :
    soOddMatUnitEndAlgEquiv (End.of (trace f)) =
      ∑ i : M.ι, spinorPowPivotalTrace (f i i).hom := by
  rw [soOddMatUnitEndAlgEquiv_apply]
  change soOddUnitEndAlgEquiv (End.of ((trace f) PUnit.unit PUnit.unit)) = _
  rw [trace_eq_rightTrace, Mat_.rightTrace_apply]
  simp_rw [← trace_eq_rightTrace]
  have hsum : End.of (∑ i : M.ι, trace (f i i)) = ∑ i : M.ι, End.of (trace (f i i)) := by
    let φ : (𝟙_ (SoOddCat r k hr hk) ⟶ 𝟙_ (SoOddCat r k hr hk)) →+
        End (𝟙_ (SoOddCat r k hr hk)) :=
      { toFun := End.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact map_sum φ (fun i ↦ trace (f i i)) Finset.univ
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ soOddCat_trace_eq (f i i)

private abbrev SoOddMatIdx {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}
    (M : Mat_ (SoOddCat r k hr hk)) : Type :=
  Σ i : M.ι, Fin (M.X i).len → Fin r → Bool

private noncomputable def soOddMatWtDot {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}
    (M : Mat_ (SoOddCat r k hr hk)) (p : SoOddMatIdx M) : ℤ :=
  soOddWeightDot r (soOddTwoRho r)
    ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (M.X p.1).len).wt p.2)

private lemma soOddMat_forall_realization (M : Mat_ (SoOddCat r k hr hk)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (ι : Type) (_ : Fintype ι)
      (V : ι → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module K (V i))
      (_ : ∀ i, Module ℂ (V i)) (_ : ∀ i, IsScalarTower ℂ K (V i))
      (_ : ∀ i, FiniteDimensional K (V i))
      (σ : ∀ i, End M →ₐ[ℂ] Module.End K (V i)) (w : ι → K),
      ∀ f : End M,
        algebraMap ℂ K (soOddMatUnitEndAlgEquiv (End.of (trace f.asHom))) =
          ∑ i, w i * LinearMap.trace K (V i) (σ i f) := by
  classical
  let ι : Type := {d : ℤ // d ∈ Finset.image (soOddMatWtDot M) Finset.univ}
  let Fiber : ι → Type := fun d ↦ {p : SoOddMatIdx M // soOddMatWtDot M p = d.1}
  let V : ι → Type := fun d ↦ Fiber d → ℂ
  let matOf : ∀ (d : ι), End M → Matrix (Fiber d) (Fiber d) ℂ :=
    fun _ f q p ↦ (f.asHom p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2
  have hmat_one : ∀ d : ι, matOf d 1 = 1 := fun d ↦ by
    ext q p
    simp only [matOf, End.one_asHom, Matrix.one_apply]
    by_cases hi : p.1.1 = q.1.1
    · rcases p with ⟨⟨pi, px⟩, hp⟩
      rcases q with ⟨⟨qi, qx⟩, hq⟩
      dsimp only at hi
      subst hi
      simp only [Mat_.id_apply_self, SoOddCat.id_hom, SoOddQHom.id_toMatrix, Matrix.one_apply]
      by_cases hx : qx = px
      · subst hx; simp
      · have hne : (⟨⟨pi, qx⟩, hq⟩ : Fiber d) ≠ ⟨⟨pi, px⟩, hp⟩ := fun h ↦
          hx (by cases h; rfl)
        simp [hx, hne]
    · have hne : q ≠ p := fun h ↦ hi (by subst h; rfl)
      simp [Mat_.id_apply_of_ne _ _ _ hi, hne]
  have hmat_mul : ∀ (d : ι) (f g : End M), matOf d (f * g) = matOf d f * matOf d g :=
    fun d f g ↦ by
      ext q p
      simp only [matOf, End.mul_asHom, Mat_.comp_apply]
      have hsum : (∑ m : M.ι, g.asHom p.1.1 m ≫ f.asHom m q.1.1).hom.toMatrix q.1.2 p.1.2 =
          ∑ m : M.ι, ((f.asHom m q.1.1).hom.toMatrix * (g.asHom p.1.1 m).hom.toMatrix)
            q.1.2 p.1.2 := by
        induction (Finset.univ : Finset M.ι) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, SoOddMor.add_hom, SoOddQHom.add_toMatrix,
            Matrix.add_apply, ih, SoOddCat.comp_hom, SoOddQHom.comp_toMatrix]
      rw [hsum]
      simp_rw [Matrix.mul_apply]
      rw [← Fintype.sum_sigma']
      let gTerm : SoOddMatIdx M → ℂ := fun x ↦
        (f.asHom x.1 q.1.1).hom.toMatrix q.1.2 x.2 *
          (g.asHom p.1.1 x.1).hom.toMatrix x.2 p.1.2
      have hsplit : (∑ x : SoOddMatIdx M, gTerm x) =
          ∑ x : SoOddMatIdx M, if soOddMatWtDot M x = d.1 then gTerm x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · rfl
        · by_cases hg : (g.asHom p.1.1 x.1).hom.toMatrix x.2 p.1.2 = 0
          · simp [gTerm, hg]
          · exfalso; apply hx
            have hwt := (g.asHom p.1.1 x.1).hom.wt_eq x.2 p.1.2 hg
            have hdot : soOddMatWtDot M x = soOddMatWtDot M p.1 := by
              unfold soOddMatWtDot; rw [hwt]
            exact hdot.trans p.2
      change ∑ x : SoOddMatIdx M, gTerm x = ∑ r : Fiber d, gTerm r.1
      rw [hsplit, ← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun x : SoOddMatIdx M ↦ soOddMatWtDot M x = d.1)
        (Finset.univ.filter fun x : SoOddMatIdx M ↦ soOddMatWtDot M x = d.1)
        (fun x ↦ by simp) gTerm
  let σ : ∀ d : ι, End M →ₐ[ℂ] Module.End ℂ (V d) := fun d ↦
    { toFun := fun f ↦ Matrix.toLin' (matOf d f)
      map_one' := by rw [hmat_one, Matrix.toLin'_one]; rfl
      map_mul' := fun f g ↦ by rw [hmat_mul, Matrix.toLin'_mul]; rfl
      map_zero' := by
        have h0 : matOf d 0 = 0 := by ext q p; simp [matOf]
        rw [h0, map_zero]
      map_add' := fun f g ↦ by
        have ha : matOf d (f + g) = matOf d f + matOf d g := by
          ext q p
          change (f.asHom p.1.1 q.1.1 + g.asHom p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2 =
            (f.asHom p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2 +
              (g.asHom p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2
          rw [SoOddMor.add_hom, SoOddQHom.add_toMatrix, Matrix.add_apply]
        rw [ha, map_add]
      commutes' := fun c ↦ by
        have hc : matOf d (algebraMap ℂ (End M) c) =
            c • (1 : Matrix (Fiber d) (Fiber d) ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one]
          have hs : matOf d (c • (1 : End M)) = c • matOf d 1 := by
            ext q p
            change (c • (𝟙 M : M ⟶ M) p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2 =
              c * ((𝟙 M : M ⟶ M) p.1.1 q.1.1).hom.toMatrix q.1.2 p.1.2
            rw [SoOddMor.smul_hom, SoOddQHom.smul_toMatrix, Matrix.smul_apply, smul_eq_mul]
          rw [hs, hmat_one]
        rw [hc, map_smul, Matrix.toLin'_one]
        rfl }
  let w : ι → ℂ := fun d ↦ (((soOddRootUnit r k ^ 2) ^ d.1 : ℂˣ) : ℂ)
  refine ⟨ℂ, inferInstance, inferInstance, ι, inferInstance, V, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, σ, w, fun f ↦ ?_⟩
  rw [Algebra.algebraMap_self, RingHom.id_apply, soOddMat_trace_eq]
  have htr : ∀ d : ι, LinearMap.trace ℂ (V d) (σ d f) =
      ∑ p : Fiber d, (f.asHom p.1.1 p.1.1).hom.toMatrix p.1.2 p.1.2 := fun d ↦ by
    change LinearMap.trace ℂ (Fiber d → ℂ) (Matrix.toLin' (matOf d f)) = _
    rw [Matrix.trace_toLin'_eq]
    rfl
  simp_rw [htr, Finset.mul_sum]
  calc ∑ i : M.ι, spinorPowPivotalTrace (f.asHom i i).hom
      = ∑ i : M.ι, ∑ x : Fin (M.X i).len → Fin r → Bool,
          (((soOddRootUnit r k ^ 2) ^ soOddMatWtDot M ⟨i, x⟩ : ℂˣ) : ℂ) *
            (f.asHom i i).hom.toMatrix x x := by
        exact Finset.sum_congr rfl fun i _ ↦ spinorPowPivotalTrace_eq_sum (f.asHom i i).hom
    _ = ∑ p : SoOddMatIdx M,
          (((soOddRootUnit r k ^ 2) ^ soOddMatWtDot M p : ℂˣ) : ℂ) *
            (f.asHom p.1 p.1).hom.toMatrix p.2 p.2 := (Fintype.sum_sigma' _).symm
    _ = ∑ d : ι, ∑ p : Fiber d,
          w d * (f.asHom p.1.1 p.1.1).hom.toMatrix p.1.2 p.1.2 := by
        let e : (Σ d : ι, Fiber d) ≃ SoOddMatIdx M :=
          { toFun := fun ⟨_, p⟩ ↦ p.1
            invFun := fun p ↦
              ⟨⟨soOddMatWtDot M p,
                Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩, ⟨p, rfl⟩⟩
            left_inv := fun ⟨⟨d, hd⟩, ⟨p, hp⟩⟩ ↦ by
              have hEq : d = soOddMatWtDot M p := hp.symm
              subst hEq; rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.sum_sigma']
        refine (Fintype.sum_equiv e _ _ fun ⟨d, p⟩ ↦ ?_).symm
        simp only [e, Equiv.coe_fn_mk, w, p.2]

end JannsenRealization

/-! ### 3. The Semisimple Ribbon Category `SoOddModCat` -/

section ModCat

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- The pseudo-abelian numerical quotient of the additive envelope of `SoOddCat r k hr hk`. -/
abbrev SoOddModCat (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) : Type 1 :=
  PaperLib.CategoryTheory.PseudoAbelianNumericalQuotient (Mat_ (SoOddCat r k hr hk))

private lemma soOddModCat_jannsen :
    (∀ P Q : PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)),
        FiniteDimensional ℂ (P ⟶ Q)) ∧
      (∀ P Q : SoOddModCat r k hr hk, FiniteDimensional ℂ (P ⟶ Q)) ∧
      (∃ instA : Abelian (SoOddModCat r k hr hk),
        instA.toPreadditive = (inferInstance : Preadditive (SoOddModCat r k hr hk)) ∧
          @TauCeti.IsFiniteSemisimpleCategory (SoOddModCat r k hr hk) _ instA) := by
  have h := PaperLib.CategoryTheory.jannsen_semisimplicity_of_algEquiv
    (C := Mat_ (SoOddCat r k hr hk)) (F := ℂ)
    (soOddMatUnitEndAlgEquiv (hr := hr) (hk := hk))
    (soOddMat_forall_realization (hr := hr) (hk := hk))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every morphism space in `SoOddModCat r k hr hk` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalHomSoOddModCat (P Q : SoOddModCat r k hr hk) :
    FiniteDimensional ℂ (P ⟶ Q) :=
  (soOddModCat_jannsen (hr := hr) (hk := hk)).2.1 P Q

/-- Abelian category structure on `SoOddModCat r k hr hk` whose `toPreadditive` projection is
definitionally `Karoubi.preadditive`. -/
noncomputable instance instAbelianSoOddModCat : Abelian (SoOddModCat r k hr hk) where
  toPreadditive := inferInstance
  toIsNormalMonoCategory := by
    obtain ⟨A, hP, _⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
    cases A; subst hP; assumption
  toIsNormalEpiCategory := by
    obtain ⟨A, hP, _⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
    cases A; subst hP; assumption
  has_finite_products := by
    obtain ⟨A, hP, _⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
    cases A; subst hP; assumption
  has_kernels := by
    obtain ⟨A, hP, _⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
    cases A; subst hP; assumption
  has_cokernels := by
    obtain ⟨A, hP, _⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
    cases A; subst hP; assumption

/-- `SoOddModCat r k hr hk` is a finite semisimple abelian category. -/
instance instIsFiniteSemisimpleSoOddModCat :
    TauCeti.IsFiniteSemisimpleCategory (SoOddModCat r k hr hk) := by
  obtain ⟨A, hP, hss⟩ := (soOddModCat_jannsen (hr := hr) (hk := hk)).2.2
  have hEq : A = instAbelianSoOddModCat (hr := hr) (hk := hk) := by
    cases A; subst hP; rfl
  exact hEq ▸ hss

/-- Balanced category structure on `SoOddModCat r k hr hk` induced by its braiding and pivotal
structure. -/
noncomputable instance instBalancedSoOddModCat :
    TauCeti.BalancedCategory (SoOddModCat r k hr hk) :=
  TauCeti.balancedOfBraidedPivotal (SoOddModCat r k hr hk)

/-- `ℂ`-algebra isomorphism identifying endomorphisms of `𝟙_ (SoOddModCat r k hr hk)`
with `ℂ`. -/
noncomputable def soOddModCatUnitEndAlgEquiv :
    End (𝟙_ (SoOddModCat r k hr hk)) ≃ₐ[ℂ] ℂ := by
  let Q := PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))
  let e1 : End (𝟙_ (Mat_ (SoOddCat r k hr hk))) ≃ₐ[ℂ]
      End (𝟙_ (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))) :=
    AlgEquiv.ofBijective (Q.mapEndAlgHom ℂ (𝟙_ (Mat_ (SoOddCat r k hr hk))))
      ⟨fun f g hfg ↦ by
        apply End.ext
        have hdiff : Q.map (f.asHom - g.asHom) = 0 := by
          rw [Functor.map_sub, sub_eq_zero]
          have h1 := congrArg End.asHom hfg
          rw [Functor.mapEndAlgHom_asHom, Functor.mapEndAlgHom_asHom] at h1
          exact h1
        rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff,
          PaperLib.CategoryTheory.negligibleIdeal_hom_unit, AddSubgroup.mem_bot] at hdiff
        exact sub_eq_zero.mp hdiff,
       fun y ↦ by
        obtain ⟨x, hx⟩ := Q.map_surjective y.asHom
        exact ⟨End.of x, End.ext (by rw [Functor.mapEndAlgHom_asHom]; exact hx)⟩⟩
  let e2 : End (𝟙_ (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))) ≃ₐ[ℂ]
      End (𝟙_ (SoOddModCat r k hr hk)) :=
    { toFun := fun f ↦ End.of ⟨f.asHom, by simp⟩
      invFun := fun g ↦ End.of g.asHom.f
      left_inv := fun f ↦ End.ext rfl
      right_inv := fun g ↦ End.ext (Karoubi.hom_ext_iff.mpr rfl)
      map_mul' := fun f g ↦ End.ext (Karoubi.hom_ext_iff.mpr rfl)
      map_add' := fun f g ↦ End.ext (Karoubi.hom_ext_iff.mpr rfl)
      commutes' := fun c ↦ End.ext (Karoubi.hom_ext_iff.mpr (by
        change c • 𝟙 (𝟙_ (PaperLib.CategoryTheory.NumericalQuotient
            (Mat_ (SoOddCat r k hr hk)))) =
          (c • (1 : End (𝟙_ (SoOddModCat r k hr hk)))).asHom.f
        rfl)) }
  exact (e1.trans e2).symm.trans (soOddMatUnitEndAlgEquiv (hr := hr) (hk := hk))

/-- The monoidal unit of `SoOddModCat r k hr hk` is simple. -/
instance instSimpleUnitSoOddModCat : Simple (𝟙_ (SoOddModCat r k hr hk)) :=
  simple_of_ringEquiv_end (𝟙_ (SoOddModCat r k hr hk))
    (soOddModCatUnitEndAlgEquiv (hr := hr) (hk := hk)).symm.toRingEquiv

/-- `SoOddModCat r k hr hk` is a ribbon category. -/
noncomputable instance instRibbonSoOddModCat :
    TauCeti.RibbonCategory (SoOddModCat r k hr hk) :=
  TauCeti.ribbonCategory_of_sphericalCategory (C := SoOddModCat r k hr hk) ℂ

end ModCat

/-! ### 4. Canonical Embedding, Idempotent Objects, and Invariant Transport -/

section EmbeddingAndTransport

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- The composite functor `SoOddCat r k hr hk ⥤ SoOddModCat r k hr hk`. -/
@[expose] noncomputable def soOddToModCat (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    SoOddCat r k hr hk ⥤ SoOddModCat r k hr hk :=
  Mat_.embedding (SoOddCat r k hr hk) ⋙
    PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk)) ⋙
    Idempotents.toKaroubi
      (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))

/-- Formal direct factor in `SoOddModCat r k hr hk` cut out by an idempotent `p : a ⟶ a`
in `SoOddCat r k hr hk`. -/
@[expose] noncomputable def soOddObjOfIdem {a : SoOddCat r k hr hk} (p : a ⟶ a) (hp : p ≫ p = p) :
    SoOddModCat r k hr hk :=
  ⟨(PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).obj
      ((Mat_.embedding (SoOddCat r k hr hk)).obj a),
    (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
      ((Mat_.embedding (SoOddCat r k hr hk)).map p),
    by rw [← Functor.map_comp, ← Functor.map_comp, hp]⟩

@[simp]
lemma soOddObjOfIdem_X {a : SoOddCat r k hr hk} (p : a ⟶ a) (hp : p ≫ p = p) :
    (soOddObjOfIdem p hp).X =
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).obj
        ((Mat_.embedding (SoOddCat r k hr hk)).obj a) := rfl

@[simp]
lemma soOddObjOfIdem_p {a : SoOddCat r k hr hk} (p : a ⟶ a) (hp : p ≫ p = p) :
    (soOddObjOfIdem p hp).p =
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map p) := rfl

/-- Quantum dimension of `soOddObjOfIdem p hp` equals `spinorPowPivotalTrace p.hom`. -/
theorem endAlgEquivOfSimple_quantumDim_objOfIdem {a : SoOddCat r k hr hk}
    (p : a ⟶ a) (hp : p ≫ p = p) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
      (End.of (TauCeti.quantumDim (soOddObjOfIdem p hp))) =
      spinorPowPivotalTrace p.hom := by
  rw [TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  apply Karoubi.hom_ext_iff.mpr
  rw [← TauCeti.trace_id, TauCeti.trace_eq_leftTrace, Karoubi.leftTrace_f, Karoubi.id_f,
    ← TauCeti.trace_eq_leftTrace]
  change TauCeti.trace
      ((PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map p)) = _
  rw [PaperLib.CategoryTheory.MonoidalQuotient.trace_toMonoidalQuotient_map]
  have htr : TauCeti.trace ((Mat_.embedding (SoOddCat r k hr hk)).map p) =
      spinorPowPivotalTrace p.hom • 𝟙 (𝟙_ (Mat_ (SoOddCat r k hr hk))) := by
    ext u v
    rw [trace_eq_rightTrace, Mat_.rightTrace_apply, Mat_.smul_apply]
    rcases u with ⟨⟩; rcases v with ⟨⟩
    rw [Fintype.sum_unique, Mat_.embedding_map_apply, Mat_.id_apply_self]
    change TauCeti.rightTrace p = _
    rw [← trace_eq_rightTrace]
    exact soOddCat_trace_eq_smul p
  rw [htr, Functor.map_smul, _root_.CategoryTheory.Functor.map_id]
  rfl

/-- Ribbon twist on `soOddObjOfIdem p hp` induced by an eigenvector identity for
`spinorPowTwist`. -/
theorem twist_hom_app_objOfIdem {a : SoOddCat r k hr hk}
    (p : a ⟶ a) (hp : p ≫ p = p) (c : ℂ)
    (h : (spinorPowTwist r ℂ (soOddRootUnit r k) a.len).comp p.hom = SoOddQHom.smul c p.hom) :
    TauCeti.BalancedCategory.twist.hom.app (soOddObjOfIdem p hp) =
      c • 𝟙 (soOddObjOfIdem p hp) := by
  apply Karoubi.hom_ext_iff.mpr
  let P := soOddObjOfIdem p hp
  have hkar : (TauCeti.BalancedCategory.twist.hom.app P).f =
      P.p ≫ (TauCeti.balancedOfBraidedPivotal
        (PaperLib.CategoryTheory.NumericalQuotient
          (Mat_ (SoOddCat r k hr hk)))).twist.hom.app P.X :=
    Karoubi.balancedOfBraidedPivotal_twist_hom_app_f P
  have hq : (TauCeti.balancedOfBraidedPivotal
      (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))).twist.hom.app P.X =
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((TauCeti.balancedOfBraidedPivotal (Mat_ (SoOddCat r k hr hk))).twist.hom.app
          ((Mat_.embedding (SoOddCat r k hr hk)).obj a)) := by
    have hbal := (Functor.isBalanced_iff_isPivotal
      (F := PaperLib.CategoryTheory.toNumericalQuotient
        (Mat_ (SoOddCat r k hr hk)))).mpr inferInstance
    exact (hbal.map_twist_hom_app ((Mat_.embedding (SoOddCat r k hr hk)).obj a)).symm
  have hm : (TauCeti.balancedOfBraidedPivotal (Mat_ (SoOddCat r k hr hk))).twist.hom.app
      ((Mat_.embedding (SoOddCat r k hr hk)).obj a) =
      (Mat_.embedding (SoOddCat r k hr hk)).map
        ((TauCeti.balancedOfBraidedPivotal (SoOddCat r k hr hk)).twist.hom.app a) := by
    have hbal := (Functor.isBalanced_iff_isPivotal
      (F := Mat_.embedding (SoOddCat r k hr hk))).mpr inferInstance
    exact (hbal.map_twist_hom_app a).symm
  have hp_eq : p ≫ (TauCeti.balancedOfBraidedPivotal (SoOddCat r k hr hk)).twist.hom.app a =
      c • p := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, soOddCat_twist_hom, SoOddMor.smul_hom]
    exact h
  have hstep : (TauCeti.BalancedCategory.twist.hom.app P).f =
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map p) ≫
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map
          ((TauCeti.balancedOfBraidedPivotal (SoOddCat r k hr hk)).twist.hom.app a)) := by
    rw [hkar, hq, hm]; rfl
  refine hstep.trans ?_
  rw [← Functor.map_comp, ← Functor.map_comp, hp_eq,
    Functor.map_smul, Functor.map_smul]
  rfl

/-- Hopf link evaluation on `soOddObjOfIdem p hp` and `soOddObjOfIdem q hq`. -/
theorem endAlgEquivOfSimple_hopfLink_objOfIdem {a b : SoOddCat r k hr hk}
    (p : a ⟶ a) (hp : p ≫ p = p) (q : b ⟶ b) (hq : q ≫ q = q) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
      (End.of (hopfLink (soOddObjOfIdem p hp) (soOddObjOfIdem q hq))) =
      Matrix.trace
        (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
          (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).kTwoRhoOp *
          ((SoOddQHom.tensorHom p.hom q.hom).comp
            ((spinorPowBraid r ℂ (soOddRootUnit r k) b.len a.len).comp
              (spinorPowBraid r ℂ (soOddRootUnit r k) a.len b.len))).toMatrix) := by
  rw [TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  apply Karoubi.hom_ext_iff.mpr
  let P := soOddObjOfIdem p hp
  let Q := soOddObjOfIdem q hq
  let Qfun := PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))
  have hbb : ((β_ P Q).hom ≫ (β_ Q P).hom).f =
      (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom ≫ (P.p ⊗ₘ Q.p) := by
    rw [Karoubi.comp_f, Karoubi.braiding_hom_f, Karoubi.braiding_hom_f, Category.assoc,
      braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, P.idem, Q.idem,
      braiding_naturality]
  rw [hopfLink_def, TauCeti.trace_eq_leftTrace, Karoubi.leftTrace_f,
    ← TauCeti.trace_eq_leftTrace, hbb]
  let eA := (Mat_.embedding (SoOddCat r k hr hk)).obj a
  let eB := (Mat_.embedding (SoOddCat r k hr hk)).obj b
  let fM : eA ⊗ eB ⟶ eA ⊗ eB :=
    (β_ eA eB).hom ≫ (β_ eB eA).hom ≫
      ((Mat_.embedding (SoOddCat r k hr hk)).map p ⊗ₘ
        (Mat_.embedding (SoOddCat r k hr hk)).map q)
  have hmap : (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom ≫ (P.p ⊗ₘ Q.p) = Qfun.map fM := by
    have h1 : (β_ (Qfun.obj eA) (Qfun.obj eB)).hom = Qfun.map (β_ eA eB).hom := rfl
    have h2 : (β_ (Qfun.obj eB) (Qfun.obj eA)).hom = Qfun.map (β_ eB eA).hom := rfl
    have h3 : Qfun.map ((Mat_.embedding (SoOddCat r k hr hk)).map p) ⊗ₘ
        Qfun.map ((Mat_.embedding (SoOddCat r k hr hk)).map q) =
        Qfun.map ((Mat_.embedding (SoOddCat r k hr hk)).map p ⊗ₘ
          (Mat_.embedding (SoOddCat r k hr hk)).map q) :=
      _root_.CategoryTheory.Quotient.map_tensorHom_map _ _
    change (β_ (Qfun.obj eA) (Qfun.obj eB)).hom ≫ (β_ (Qfun.obj eB) (Qfun.obj eA)).hom ≫
        (Qfun.map ((Mat_.embedding (SoOddCat r k hr hk)).map p) ⊗ₘ
          Qfun.map ((Mat_.embedding (SoOddCat r k hr hk)).map q)) =
      Qfun.map fM
    rw [h1, h2, h3, ← Functor.map_comp, ← Functor.map_comp]
  rw [hmap]
  change TauCeti.trace (Qfun.map fM) = _
  rw [PaperLib.CategoryTheory.MonoidalQuotient.trace_toMonoidalQuotient_map]
  let s : ℂ := Matrix.trace
    (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).kTwoRhoOp *
      ((SoOddQHom.tensorHom p.hom q.hom).comp
        ((spinorPowBraid r ℂ (soOddRootUnit r k) b.len a.len).comp
          (spinorPowBraid r ℂ (soOddRootUnit r k) a.len b.len))).toMatrix)
  have htr : TauCeti.trace fM = s • 𝟙 (𝟙_ (Mat_ (SoOddCat r k hr hk))) := by
    ext u v
    rw [trace_eq_rightTrace, Mat_.rightTrace_apply, Mat_.smul_apply]
    rcases u with ⟨⟩; rcases v with ⟨⟩
    have hsum : (∑ x : (eA ⊗ eB).ι, TauCeti.rightTrace (fM x x)) =
        TauCeti.rightTrace (fM (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) :=
      Finset.sum_eq_single_of_mem (PUnit.unit, PUnit.unit) (Finset.mem_univ _)
        (fun x _ hx ↦ by rcases x with ⟨⟨⟩, ⟨⟩⟩; exact (hx rfl).elim)
    refine hsum.trans ?_
    have hid : (𝟙 (𝟙_ (Mat_ (SoOddCat r k hr hk))) :
        𝟙_ (Mat_ (SoOddCat r k hr hk)) ⟶ 𝟙_ (Mat_ (SoOddCat r k hr hk)))
          PUnit.unit PUnit.unit = 𝟙 (𝟙_ (SoOddCat r k hr hk)) :=
      Mat_.id_apply_self (𝟙_ (Mat_ (SoOddCat r k hr hk))) PUnit.unit
    refine Eq.trans ?_ (congrArg (s • ·) hid.symm)
    have hdiag : fM (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
        (β_ a b).hom ≫ (β_ b a).hom ≫ (p ⊗ₘ q) := by
      simp only [fM, Mat_.braiding_hom_comp_apply, Mat_.tensorHom_apply]
      rfl
    rw [hdiag]
    change TauCeti.rightTrace ((β_ a b).hom ≫ (β_ b a).hom ≫ (p ⊗ₘ q)) = _
    rw [← trace_eq_rightTrace]
    have hval := soOddCat_trace_doubleBraid_comp_tensorHom p q
    have hsmul := congrArg (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).symm hval
    rw [AlgEquiv.symm_apply_apply, soOddUnitEndAlgEquiv_symm_apply] at hsmul
    exact congrArg End.asHom hsmul
  rw [htr, Functor.map_smul, _root_.CategoryTheory.Functor.map_id]
  rfl

/-- Any endomorphism `R : a ⟶ a` in `SoOddCat r k hr hk` with vanishing pivotal trace against
all endomorphisms maps to zero in `SoOddModCat r k hr hk`. -/
theorem soOddToModCat_map_eq_zero_of_trace_zero {a : SoOddCat r k hr hk} (R : a ⟶ a)
    (h : ∀ g : a ⟶ a, spinorPowPivotalTrace (R.hom.comp g.hom) = 0) :
    (soOddToModCat r k hr hk).map R = 0 := by
  apply Karoubi.hom_ext_iff.mpr
  change (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
    ((Mat_.embedding (SoOddCat r k hr hk)).map R) = 0
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff,
    PaperLib.CategoryTheory.mem_negligibleIdeal_iff_comp_left]
  intro g
  let g₀ : a ⟶ a := g PUnit.unit PUnit.unit
  have hg : g = (Mat_.embedding (SoOddCat r k hr hk)).map g₀ := by
    ext u v
    rcases u with ⟨⟩; rcases v with ⟨⟩
    rfl
  rw [hg, ← Functor.map_comp]
  ext u v
  rw [trace_eq_rightTrace, Mat_.rightTrace_apply]
  rcases u with ⟨⟩; rcases v with ⟨⟩
  rw [Fintype.sum_unique, Mat_.embedding_map_apply]
  change TauCeti.rightTrace (g₀ ≫ R) = 0
  rw [← trace_eq_rightTrace, soOddCat_trace_eq_smul, SoOddCat.comp_hom, h g₀, zero_smul]

/-- Every morphism between idempotent objects `soOddObjOfIdem p hp` and `soOddObjOfIdem q hq`
lifts to `p ≫ g ≫ q` for some `g : a ⟶ b` in `SoOddCat r k hr hk`. -/
theorem soOddObjOfIdem_hom_lift {a b : SoOddCat r k hr hk}
    {p : a ⟶ a} {hp : p ≫ p = p} {q : b ⟶ b} {hq : q ≫ q = q}
    (f : soOddObjOfIdem p hp ⟶ soOddObjOfIdem q hq) :
    ∃ g : a ⟶ b,
      f.f = (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map (p ≫ g ≫ q)) := by
  obtain ⟨g', hg'⟩ :=
    (PaperLib.CategoryTheory.toNumericalQuotient
      (Mat_ (SoOddCat r k hr hk))).map_surjective f.f
  let g : a ⟶ b := g' PUnit.unit PUnit.unit
  have hgm : g' = (Mat_.embedding (SoOddCat r k hr hk)).map g := by
    ext u v
    rcases u with ⟨⟩; rcases v with ⟨⟩
    rfl
  refine ⟨g, ?_⟩
  have hcut : f.f = (soOddObjOfIdem p hp).p ≫ f.f ≫ (soOddObjOfIdem q hq).p := by
    rw [Karoubi.comp_p f, Karoubi.p_comp f]
  have hstep : f.f =
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map p) ≫
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map g) ≫
      (PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))).map
        ((Mat_.embedding (SoOddCat r k hr hk)).map q) := by
    rw [hcut, ← hg', hgm]; rfl
  refine hstep.trans ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]

end EmbeddingAndTransport

end PaperLib.CategoryTheory.ModularTensorExtension
