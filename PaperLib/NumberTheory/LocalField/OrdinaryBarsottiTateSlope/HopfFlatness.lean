module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.HopfAlgebra.Antipode
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# Flatness and Translation Equivalences for Finite Commutative Hopf Algebras

This module establishes paper-independent commutative-algebra and Hopf-algebra flatness criteria
used in Cartier duality and connected-étale decompositions of finite locally free commutative
group schemes.

## Main definitions

- `PaperLib.BarsottiTate.hopfLeftTrans`, `PaperLib.BarsottiTate.hopfLeftTransEquiv`: left
  translation automorphisms `τ_y : A ≃ₐ[L] A` associated to an `L`-point `y : A →ₐ[L] L` of a
  commutative Hopf algebra.
- `PaperLib.BarsottiTate.quotientMapKerEquivKernelHopfIdeal`: isomorphism `A / 𝔪 A ≃ₐ[L] A / B⁺ A`
  for a bialgebra homomorphism `f : B →ₐc[L] A` and an `L`-point `y : A →ₐ[L] L` over
  `𝔪 = ker(y ∘ f)`.

## Main results

- `PaperLib.BarsottiTate.surjective_of_surjective_quotient_maximal`: Nakayama surjectivity
  criterion over arbitrary commutative rings from surjectivity modulo every maximal ideal.
- `PaperLib.BarsottiTate.injective_of_flat_of_surjective_comap`: injectivity of faithfully flat
  ring maps.
- `PaperLib.BarsottiTate.flat_of_hopf_inj_algClosed`: over an algebraically closed field `L`, an
  injective homomorphism `f : B →ₐc[L] A` of finite-dimensional commutative Hopf algebras
  satisfying `dim_L A = dim_L B · dim_L (A / B⁺ A)` makes `A` free (hence flat) over `B`.

## References

- W. C. Waterhouse (1979), *Introduction to Affine Group Schemes*, Graduate Texts in Math. 66,
  Springer.
- M. Demazure and P. Gabriel (1970), *Groupes Algébriques*, Tome I, North-Holland.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

section NakayamaAndFaithfullyFlat

/-- A linear map `f : M →ₗ[R] N` with finitely generated codomain `N` is surjective whenever its
base change to every residue field `R ⧸ 𝔪` (for maximal ideals `𝔪`) is surjective. -/
theorem surjective_of_surjective_quotient_maximal {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Finite R N] (f : M →ₗ[R] N)
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Function.Surjective (f.baseChange (R ⧸ 𝔪))) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  let ann : Ideal R := (LinearMap.range f).colon ⊤
  have hann : ann = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal ann hne
    have hsup : (⊤ : Submodule R N) ≤ LinearMap.range f ⊔ 𝔪 • (⊤ : Submodule R N) := by
      intro n _
      obtain ⟨t, ht⟩ := h 𝔪 (1 ⊗ₜ[R] n)
      have ht_form : ∃ m : M, 1 ⊗ₜ[R] m = t := by
        refine TensorProduct.inductionOn t ?_ ?_
        · intro r m
          obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
          refine ⟨r' • m, ?_⟩
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]; rfl
        · rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
          exact ⟨m₁ + m₂, by rw [TensorProduct.tmul_add]⟩
      obtain ⟨m, rfl⟩ := ht_form
      have hzero : (1 : R ⧸ 𝔪) ⊗ₜ[R] (n - f m) = 0 := by
        rw [TensorProduct.tmul_sub, ← ht, LinearMap.baseChange_tmul, sub_self]
      have hmem : n - f m ∈ 𝔪 • (⊤ : Submodule R N) := by
        have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul N 𝔪) hzero
        rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at hq
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hsplit : n = f m + (n - f m) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup ⟨m, rfl⟩ hmem
    obtain ⟨r, hr1, hrle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl hsup
    have hr_ann : r ∈ ann := Submodule.mem_colon.mpr fun x hx ↦
      hrle (Submodule.smul_mem_pointwise_smul x r ⊤ hx)
    have hr_mem : r ∈ 𝔪 := hle hr_ann
    have h1 : (1 : R) ∈ 𝔪 := by
      have : r - (r - 1) ∈ 𝔪 := 𝔪.sub_mem hr_mem hr1
      simpa using this
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  have h1 : (1 : R) ∈ ann := hann ▸ Submodule.mem_top
  exact top_unique fun n _ ↦ by
    have hmem : (1 : R) • n ∈ LinearMap.range f :=
      Submodule.mem_colon.mp h1 n (Submodule.mem_top : n ∈ (⊤ : Submodule R N))
    rwa [one_smul] at hmem

/-- A flat ring homomorphism `φ : A →+* B` inducing a surjection on prime spectra is injective. -/
theorem injective_of_flat_of_surjective_comap {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (hflat : φ.Flat)
    (hsurj : Function.Surjective (PrimeSpectrum.comap φ)) :
    Function.Injective φ := by
  let : Algebra A B := φ.toAlgebra
  have : Module.Flat A B := hflat
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_comap_surjective hsurj
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : (⊥ : Ideal A).map (algebraMap A B) = ⊥ := Ideal.map_bot
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := B) (⊥ : Ideal A)
  rw [h1] at h2
  have ha' : a ∈ (⊥ : Ideal B).comap (algebraMap A B) :=
    Ideal.mem_comap.mpr (Ideal.mem_bot.mpr ha)
  rw [h2] at ha'
  exact Ideal.mem_bot.mp ha'

end NakayamaAndFaithfullyFlat

section HopfLeftTranslation

/-- Left translation `τ_y : A →ₐ[L] A` on a commutative Hopf algebra `A` associated to an `L`-point
`y : A →ₐ[L] L`, given by `a ↦ (y ⊗ id)(Δ a)`. -/
noncomputable def hopfLeftTrans {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) : A →ₐ[L] A :=
  (Algebra.TensorProduct.lid L A).toAlgHom.comp
    ((Algebra.TensorProduct.map y (AlgHom.id L A)).comp (Bialgebra.comulAlgHom L A))

@[simp] theorem hopfLeftTrans_counit {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] : hopfLeftTrans (Bialgebra.counitAlgHom L A) = AlgHom.id L A := by
  ext a
  have h := congrArg (TensorProduct.lid L A)
    (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := L) (A := A)) a)
  change (TensorProduct.lid L A)
    ((LinearMap.rTensor A (Coalgebra.counit (R := L) (A := A))) (Coalgebra.comul a)) = a
  simpa only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
    one_smul] using h

theorem hopfLeftTrans_comp {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y₁ y₂ : A →ₐ[L] L) :
    (hopfLeftTrans y₁).comp (hopfLeftTrans y₂) =
      hopfLeftTrans
        ((Algebra.TensorProduct.lid L L).toAlgHom.comp
          ((Algebra.TensorProduct.map y₂ y₁).comp (Bialgebra.comulAlgHom L A))) := by
  ext a
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := L) (A := A)) a
  have hco' : LinearMap.rTensor A (Coalgebra.comul (R := L) (A := A))
        (Coalgebra.comul (R := L) (A := A) a) =
      (TensorProduct.assoc L A A A).symm
        (LinearMap.lTensor A (Coalgebra.comul (R := L) (A := A))
          (Coalgebra.comul (R := L) (A := A) a)) := by
    have := congrArg (TensorProduct.assoc L A A A).symm hco
    exact (LinearEquiv.symm_apply_apply (TensorProduct.assoc L A A A) _).symm.trans this
  have hlhs : ∀ t : A ⊗[L] A,
      (Algebra.TensorProduct.lid L A).toLinearMap
        ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
          (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
            ((TensorProduct.assoc L A A A).symm
              (LinearMap.lTensor A (Coalgebra.comul (R := L) (A := A)) t)))) =
      hopfLeftTrans y₁ ((Algebra.TensorProduct.lid L A)
        ((Algebra.TensorProduct.map y₂ (AlgHom.id L A)) t)) := fun t ↦ by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x z
      change (Algebra.TensorProduct.lid L A).toLinearMap
          ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
            (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
              ((TensorProduct.assoc L A A A).symm
                (x ⊗ₜ[L] Coalgebra.comul (R := L) (A := A) z)))) =
        (Algebra.TensorProduct.lid L A)
          ((Algebra.TensorProduct.map y₁ (AlgHom.id L A))
            (Coalgebra.comul (R := L) (A := A) (y₂ x • z)))
      rw [map_smul, map_smul, map_smul]
      have hinner : ∀ u : A ⊗[L] A,
          (Algebra.TensorProduct.lid L A).toLinearMap
            ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
              (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
                ((TensorProduct.assoc L A A A).symm (x ⊗ₜ[L] u)))) =
          y₂ x • (Algebra.TensorProduct.lid L A)
            ((Algebra.TensorProduct.map y₁ (AlgHom.id L A)) u) := fun u ↦ by
        refine TensorProduct.inductionOn u ?_ ?_
        · intro z₁ z₂; simp [Algebra.TensorProduct.lid_tmul, mul_smul]
        · intro u₁ u₂ hu₁ hu₂
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add, map_add,
            smul_add, hu₁, hu₂]
      exact hinner (Coalgebra.comul (R := L) (A := A) z)
    · intro t₁ t₂ ht₁ ht₂
      rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add, ht₁, ht₂]
  have hrhs : ∀ t : A ⊗[L] A,
      (Algebra.TensorProduct.lid L A).toLinearMap
        ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
          (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
            (LinearMap.rTensor A (Coalgebra.comul (R := L) (A := A)) t))) =
      (Algebra.TensorProduct.lid L A)
        ((Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lid L L).toAlgHom.comp
            ((Algebra.TensorProduct.map y₂ y₁).comp (Bialgebra.comulAlgHom L A)))
          (AlgHom.id L A)) t) := fun t ↦ by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x z
      change (Algebra.TensorProduct.lid L A).toLinearMap
          ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
            (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
              (Coalgebra.comul (R := L) (A := A) x ⊗ₜ[L] z))) =
        ((Algebra.TensorProduct.lid L L)
          ((Algebra.TensorProduct.map y₂ y₁) (Coalgebra.comul (R := L) (A := A) x))) • z
      have hinner : ∀ u : A ⊗[L] A,
          (Algebra.TensorProduct.lid L A).toLinearMap
            ((LinearMap.rTensor A (Algebra.TensorProduct.lid L L).toLinearMap)
              (TensorProduct.map (TensorProduct.map y₂.toLinearMap y₁.toLinearMap) LinearMap.id
                (u ⊗ₜ[L] z))) =
          ((Algebra.TensorProduct.lid L L) ((Algebra.TensorProduct.map y₂ y₁) u)) • z := fun u ↦ by
        refine TensorProduct.inductionOn u ?_ ?_
        · intro x₁ x₂; simp [Algebra.TensorProduct.lid_tmul]
        · intro u₁ u₂ hu₁ hu₂
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, add_smul,
            hu₁, hu₂]
      exact hinner (Coalgebra.comul (R := L) (A := A) x)
    · intro t₁ t₂ ht₁ ht₂
      rw [map_add, map_add, map_add, map_add, map_add, map_add, ht₁, ht₂]
  change hopfLeftTrans y₁ (hopfLeftTrans y₂ a) = _
  rw [show hopfLeftTrans y₁ (hopfLeftTrans y₂ a) =
        hopfLeftTrans y₁ ((Algebra.TensorProduct.lid L A)
          ((Algebra.TensorProduct.map y₂ (AlgHom.id L A)) (Coalgebra.comul (R := L) (A := A) a)))
        from rfl, ← hlhs, ← hco', hrhs]
  rfl

private lemma hopfLeftTrans_antipode_mul_left {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) :
    (Algebra.TensorProduct.lid L L).toAlgHom.comp
      ((Algebra.TensorProduct.map (y.comp (HopfAlgebra.antipodeAlgHom L A)) y).comp
        (Bialgebra.comulAlgHom L A)) =
      Bialgebra.counitAlgHom L A := by
  ext a
  have h := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := L) (A := A)) a
  have hy := congrArg y h
  have h1 : ∀ t : A ⊗[L] A,
      y (LinearMap.mul' L A (LinearMap.rTensor A (HopfAlgebra.antipode L) t)) =
      (Algebra.TensorProduct.lid L L)
        ((Algebra.TensorProduct.map (y.comp (HopfAlgebra.antipodeAlgHom L A)) y) t) := fun t ↦ by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x z; simp [AlgHom.comp_apply]
    · intro t₁ t₂ ht₁ ht₂; simp [map_add, ht₁, ht₂]
  change (Algebra.TensorProduct.lid L L)
      ((Algebra.TensorProduct.map (y.comp (HopfAlgebra.antipodeAlgHom L A)) y)
        (Coalgebra.comul (R := L) (A := A) a)) = _
  rw [← h1]
  exact hy.trans (by simp [Bialgebra.counitAlgHom_apply])

private lemma hopfLeftTrans_antipode_mul_right {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) :
    (Algebra.TensorProduct.lid L L).toAlgHom.comp
      ((Algebra.TensorProduct.map y (y.comp (HopfAlgebra.antipodeAlgHom L A))).comp
        (Bialgebra.comulAlgHom L A)) =
      Bialgebra.counitAlgHom L A := by
  ext a
  have h := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := L) (A := A)) a
  have hy := congrArg y h
  have h1 : ∀ t : A ⊗[L] A,
      y (LinearMap.mul' L A (LinearMap.lTensor A (HopfAlgebra.antipode L) t)) =
      (Algebra.TensorProduct.lid L L)
        ((Algebra.TensorProduct.map y (y.comp (HopfAlgebra.antipodeAlgHom L A))) t) := fun t ↦ by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x z; simp [AlgHom.comp_apply]
    · intro t₁ t₂ ht₁ ht₂; simp [map_add, ht₁, ht₂]
  change (Algebra.TensorProduct.lid L L)
      ((Algebra.TensorProduct.map y (y.comp (HopfAlgebra.antipodeAlgHom L A)))
        (Coalgebra.comul (R := L) (A := A) a)) = _
  rw [← h1]
  exact hy.trans (by simp [Bialgebra.counitAlgHom_apply])

/-- Left translation `τ_y : A ≃ₐ[L] A` is an `L`-algebra automorphism with inverse `τ_{y ∘ S}`. -/
noncomputable def hopfLeftTransEquiv {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) : A ≃ₐ[L] A :=
  AlgEquiv.ofAlgHom
    (hopfLeftTrans y)
    (hopfLeftTrans (y.comp (HopfAlgebra.antipodeAlgHom L A)))
    (by rw [hopfLeftTrans_comp, hopfLeftTrans_antipode_mul_left, hopfLeftTrans_counit])
    (by rw [hopfLeftTrans_comp, hopfLeftTrans_antipode_mul_right, hopfLeftTrans_counit])

@[simp] theorem hopfLeftTransEquiv_apply {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) (a : A) :
    hopfLeftTransEquiv y a = hopfLeftTrans y a := by rfl

@[simp] theorem hopfLeftTransEquiv_symm_apply {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) (a : A) :
    (hopfLeftTransEquiv y).symm a =
      hopfLeftTrans (y.comp (HopfAlgebra.antipodeAlgHom L A)) a := by rfl

theorem hopfLeftTrans_bialgHom {L B A : Type u} [CommRing L] [CommRing B] [CommRing A]
    [HopfAlgebra L B] [HopfAlgebra L A] (f : B →ₐc[L] A) (y : A →ₐ[L] L) (b : B) :
    hopfLeftTrans y (f b) = f (hopfLeftTrans (y.comp f.toAlgHom) b) := by
  dsimp only [hopfLeftTrans, AlgHom.comp_apply]
  change (Algebra.TensorProduct.lid L A)
      ((Algebra.TensorProduct.map y (AlgHom.id L A)) (Coalgebra.comul (R := L) (f b))) =
    f ((Algebra.TensorProduct.lid L B)
      ((Algebra.TensorProduct.map (y.comp f.toAlgHom) (AlgHom.id L B))
        (Coalgebra.comul (R := L) b)))
  have hcomul : Coalgebra.comul (R := L) (f b) =
      TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := L) b) :=
    (LinearMap.congr_fun (CoalgHom.map_comp_comul f.toCoalgHom) b).symm
  rw [hcomul]
  generalize Coalgebra.comul (R := L) b = t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro x z
    simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul]; rfl
  · intro t₁ t₂ ht₁ ht₂
    rw [map_add, map_add, map_add, map_add, map_add, map_add, ht₁, ht₂]

@[simp] theorem counit_hopfLeftTrans {L B : Type u} [CommRing L] [CommRing B]
    [HopfAlgebra L B] (χ : B →ₐ[L] L) (b : B) :
    Coalgebra.counit (R := L) (hopfLeftTrans χ b) = χ b := by
  have h := congrArg (fun x ↦ χ (TensorProduct.rid L B x))
    (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := L) (A := B)) b)
  have h1 : ∀ t : B ⊗[L] B,
      χ ((TensorProduct.rid L B) (LinearMap.lTensor B (Coalgebra.counit (R := L) (A := B)) t)) =
      Coalgebra.counit (R := L) ((Algebra.TensorProduct.lid L B)
        ((Algebra.TensorProduct.map χ (AlgHom.id L B)) t)) := fun t ↦ by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x z
      simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul, mul_comm]
    · intro t₁ t₂ ht₁ ht₂
      simp [map_add, ht₁, ht₂]
  change Coalgebra.counit (R := L) ((Algebra.TensorProduct.lid L B)
      ((Algebra.TensorProduct.map χ (AlgHom.id L B)) (Coalgebra.comul (R := L) (A := B) b))) = _
  rw [← h1]
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    TensorProduct.rid_tmul, one_smul] using h

/-- Left translation identifies the fiber `A / 𝔪 A` over any `L`-point `y ∘ f` with the
identity fiber `A / B⁺ A`. -/
noncomputable def quotientMapKerEquivKernelHopfIdeal {L B A : Type u} [CommRing L]
    [CommRing B] [CommRing A] [HopfAlgebra L B] [HopfAlgebra L A]
    (f : B →ₐc[L] A) (y : A →ₐ[L] L) :
    (A ⧸ Ideal.map f.toAlgHom.toRingHom (RingHom.ker (y.comp f.toAlgHom).toRingHom)) ≃ₐ[L]
      (A ⧸ Ideal.map f.toAlgHom.toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom)) := by
  let χ : B →ₐ[L] L := y.comp f.toAlgHom
  let e := hopfLeftTransEquiv y
  have hmap : Ideal.map e.toRingHom (Ideal.map f.toAlgHom.toRingHom (RingHom.ker χ.toRingHom)) =
      Ideal.map f.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom) := by
    apply le_antisymm
    · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.comp_apply]
      change hopfLeftTrans y (f b) ∈ _
      rw [hopfLeftTrans_bialgHom f y b]
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Bialgebra.counitAlgHom_apply, counit_hopfLeftTrans χ b]
      exact hb
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap]
      let b' := (hopfLeftTransEquiv χ).symm b
      have hb' : hopfLeftTrans χ b' = b := (hopfLeftTransEquiv χ).apply_symm_apply b
      have hb'_ker : b' ∈ RingHom.ker χ.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← counit_hopfLeftTrans χ b',
          hb']
        simpa [RingHom.mem_ker, Bialgebra.counitAlgHom_apply] using hb
      have heq : f.toAlgHom.toRingHom b = e (f.toAlgHom.toRingHom b') := by
        change f b = hopfLeftTrans y (f b')
        rw [hopfLeftTrans_bialgHom f y b', hb']
      rw [heq]
      exact Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem f.toAlgHom.toRingHom hb'_ker)
  exact Ideal.quotientEquivAlg _ _ e hmap.symm

theorem quotientMapKerEquivKernelHopfIdeal_mk {L B A : Type u} [CommRing L]
    [CommRing B] [CommRing A] [HopfAlgebra L B] [HopfAlgebra L A]
    (f : B →ₐc[L] A) (y : A →ₐ[L] L) (a : A) :
    quotientMapKerEquivKernelHopfIdeal f y
        (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (hopfLeftTrans y a) := by rfl

/-- Over an algebraically closed field `L`, an injective homomorphism `f : B →ₐc[L] A` of
finite-dimensional commutative Hopf algebras with `dim_L A = dim_L B · dim_L (A / B⁺ A)` makes `A`
free (hence flat) over `B`. -/
theorem flat_of_hopf_inj_algClosed {L B A : Type u} [Field L] [IsAlgClosed L]
    [CommRing B] [CommRing A] [HopfAlgebra L B] [HopfAlgebra L A]
    [Module.Finite L B] [Module.Finite L A]
    (f : B →ₐc[L] A) (hinj : Function.Injective f)
    (hdim : Module.finrank L A = Module.finrank L B *
      Module.finrank L (A ⧸ Ideal.map f.toAlgHom.toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom))) :
    f.toAlgHom.toRingHom.Flat := by
  classical
  let : Algebra B A := f.toAlgHom.toRingHom.toAlgebra
  have hB_art : IsArtinianRing B := IsArtinianRing.of_finite L B
  have hfin_max : Finite (MaximalSpectrum B) := by
    have : Finite {I : Ideal B | I.IsMaximal} :=
      Set.finite_coe_iff.mpr (IsArtinianRing.setOfPred_isMaximal_finite B)
    exact Finite.of_injective (fun I : MaximalSpectrum B ↦ (⟨I.asIdeal, I.isMaximal⟩ :
      {J : Ideal B | J.IsMaximal})) (fun _ _ h ↦ MaximalSpectrum.ext (congrArg Subtype.val h))
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical B
  have hnil : nilradical B ^ n = ⊥ := hn
  let eB : B ≃+* ∀ I : MaximalSpectrum B, B ⧸ I.asIdeal ^ n :=
    ((RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq hnil.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi (R := B) n).toRingEquiv
  have heB_apply : ∀ (b : B) (I : MaximalSpectrum B),
      eB b I = Ideal.Quotient.mk (I.asIdeal ^ n) b := fun b I ↦ rfl
  let idem : MaximalSpectrum B → B := fun I ↦ eB.symm (Pi.single I 1)
  have hidem_mul : ∀ I J, idem I * idem J = if I = J then idem I else 0 := by
    intro I J
    apply eB.injective
    rw [map_mul, eB.apply_symm_apply, eB.apply_symm_apply]
    ext K
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte, Pi.mul_apply, idem, eB.apply_symm_apply]
      by_cases hKI : K = I
      · subst hKI; simp
      · simp [Pi.single_eq_of_ne hKI]
    · simp only [hIJ, ↓reduceIte, map_zero, Pi.zero_apply, Pi.mul_apply]
      by_cases hKI : K = I <;> by_cases hKJ : K = J <;> simp_all
  have hidem_self : ∀ I, idem I * idem I = idem I := fun I ↦ by simp [hidem_mul]
  have hidem_ne : ∀ {I J}, I ≠ J → idem I * idem J = 0 := fun h ↦ by simp [hidem_mul, h]
  have hidem_sum : ∑ I : MaximalSpectrum B, idem I = 1 := by
    apply eB.injective
    rw [map_sum, map_one]
    ext K
    simp only [Finset.sum_apply, Pi.one_apply, idem, eB.apply_symm_apply]
    rw [Finset.sum_eq_single K]
    · simp
    · intro J _ hJK; simp [Pi.single_eq_of_ne (Ne.symm hJK)]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hidem_ann : ∀ (I : MaximalSpectrum B) (b : B), b ∈ I.asIdeal ^ n → idem I * b = 0 := by
    intro I b hb
    apply eB.injective
    rw [map_mul, map_zero, eB.apply_symm_apply]
    ext K
    by_cases hKI : K = I
    · subst hKI
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply, heB_apply]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hb
    · simp [Pi.single_eq_of_ne hKI]
  let BSub : MaximalSpectrum B → Submodule B B := fun I ↦
    { carrier := {b : B | idem I * b = b}
      add_mem' := fun ha hb ↦ by
        change idem I * (_ + _) = _ + _
        rw [mul_add]; exact congrArg₂ (· + ·) ha hb
      zero_mem' := by simp
      smul_mem' := fun r b hb ↦ by
        change idem I * (r * b) = r * b
        rw [← mul_assoc, mul_comm (idem I) r, mul_assoc, hb] }
  let ASub : MaximalSpectrum B → Submodule B A := fun I ↦
    { carrier := {a : A | f (idem I) * a = a}
      add_mem' := fun ha hb ↦ by
        change f (idem I) * (_ + _) = _ + _
        rw [mul_add]; exact congrArg₂ (· + ·) ha hb
      zero_mem' := by simp
      smul_mem' := fun r a ha ↦ by
        change f (idem I) * (f r * a) = f r * a
        rw [← mul_assoc, mul_comm (f (idem I)) (f r), mul_assoc, ha] }
  let eB_mod : B ≃ₗ[B] ∀ I, BSub I :=
    { toFun := fun b I ↦ ⟨idem I * b, by
        change idem I * (idem I * b) = idem I * b
        rw [← mul_assoc, hidem_self I]⟩
      invFun := fun v ↦ ∑ I, (v I).1
      map_add' := fun x y ↦ by ext I; simp [mul_add]
      map_smul' := fun r x ↦ by ext I; change idem I * (r * x) = r * (idem I * x); ring
      left_inv := fun b ↦ by
        change (∑ I, idem I * b) = b
        rw [← Finset.sum_mul, hidem_sum, one_mul]
      right_inv := fun v ↦ by
        ext I
        change idem I * (∑ J, (v J).1) = (v I).1
        rw [Finset.mul_sum, Finset.sum_eq_single I]
        · exact (v I).2
        · intro J _ hJI
          have hJ := (v J).2
          change idem J * (v J).1 = (v J).1 at hJ
          rw [← hJ, ← mul_assoc, hidem_ne hJI.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ I) h }
  let eA_mod : A ≃ₗ[B] ∀ I, ASub I :=
    { toFun := fun a I ↦ ⟨f (idem I) * a, by
        change f (idem I) * (f (idem I) * a) = f (idem I) * a
        rw [← mul_assoc, ← map_mul, hidem_self I]⟩
      invFun := fun v ↦ ∑ I, (v I).1
      map_add' := fun x y ↦ by ext I; simp [mul_add]
      map_smul' := fun r x ↦ by
        ext I; change f (idem I) * (f r * x) = f r * (f (idem I) * x); ring
      left_inv := fun a ↦ by
        change (∑ I, f (idem I) * a) = a
        rw [← Finset.sum_mul, ← map_sum, hidem_sum, map_one, one_mul]
      right_inv := fun v ↦ by
        ext I
        change f (idem I) * (∑ J, (v J).1) = (v I).1
        rw [Finset.mul_sum, Finset.sum_eq_single I]
        · exact (v I).2
        · intro J _ hJI
          have hJ := (v J).2
          change f (idem J) * (v J).1 = (v J).1 at hJ
          rw [← hJ, ← mul_assoc, ← map_mul, hidem_ne hJI.symm, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ I) h }
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap f.toAlgHom.toRingHom) := by
    have hfin : Module.Finite B A := Module.Finite.of_restrictScalars_finite L B A
    have hint : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
    intro P
    have hbot : (⊥ : Ideal A).under B ≤ P.asIdeal := by
      intro b hb
      have : f b = 0 := Ideal.mem_bot.mp hb
      rw [hinj (this.trans (map_zero f).symm)]
      exact P.asIdeal.zero_mem
    obtain ⟨Q, _, hQprime, hQunder⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal A) hbot
    exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext hQunder⟩
  let d := Module.finrank L (A ⧸ Ideal.map f.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom))
  have hgen : ∀ I : MaximalSpectrum B,
      ∃ g : (Fin d → BSub I) →ₗ[B] ASub I, Function.Surjective g := by
    intro I
    have hImax : I.asIdeal.IsMaximal := I.isMaximal
    have : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have hfinQ : Module.Finite L (B ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ L I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have hintQ : Algebra.IsIntegral L (B ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite L _
    have hbijQ : Function.Bijective (algebraMap L (B ⧸ I.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := B ⧸ I.asIdeal)
    let eQ : L ≃ₐ[L] B ⧸ I.asIdeal := AlgEquiv.ofBijective (Algebra.ofId L (B ⧸ I.asIdeal)) hbijQ
    let χ : B →ₐ[L] L := eQ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ L I.asIdeal)
    have hkerχ : RingHom.ker χ.toRingHom = I.asIdeal := by
      ext b
      change eQ.symm (Ideal.Quotient.mk I.asIdeal b) = 0 ↔ b ∈ I.asIdeal
      constructor
      · intro hb
        have := congrArg eQ hb
        rw [eQ.apply_symm_apply, map_zero] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      · intro hb
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    have hft : f.toAlgHom.FiniteType := by
      have hfin : Module.Finite B A := Module.Finite.of_restrictScalars_finite L B A
      have hrf : f.toAlgHom.toRingHom.Finite := hfin
      exact hrf.finiteType
    obtain ⟨y, hy⟩ :=
      AlgHom.surjective_comp_right_of_comap_surjective (K := L) f.toAlgHom hft hcomap_surj χ
    let eTrans := quotientMapKerEquivKernelHopfIdeal f y
    have hdimI : Module.finrank L (A ⧸ Ideal.map f.toAlgHom.toRingHom I.asIdeal) = d := by
      rw [← hkerχ, ← hy]
      exact eTrans.toLinearEquiv.finrank_eq
    let bQ := Module.finBasisOfFinrankEq L (A ⧸ Ideal.map f.toAlgHom.toRingHom I.asIdeal) hdimI
    let v : Fin d → A := fun j ↦ Quotient.out (bQ j)
    have hv : ∀ j, Ideal.Quotient.mk (Ideal.map f.toAlgHom.toRingHom I.asIdeal) (v j) = bQ j :=
      fun j ↦ Quotient.out_eq (bQ j)
    let w : Fin d → ASub I := fun j ↦ ⟨f (idem I) * v j, by
      change f (idem I) * (f (idem I) * v j) = f (idem I) * v j
      rw [← mul_assoc, ← map_mul, hidem_self I]⟩
    let g : (Fin d → BSub I) →ₗ[B] ASub I :=
      { toFun := fun u ↦ ∑ j : Fin d, (u j).1 • w j
        map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
            Finset.smul_sum, mul_smul] }
    refine ⟨g, ?_⟩
    rw [← LinearMap.range_eq_top]
    have hstep : (⊤ : Submodule B (ASub I)) ≤
        LinearMap.range g ⊔ I.asIdeal • (⊤ : Submodule B (ASub I)) := by
      intro a _
      let q := Ideal.Quotient.mk (Ideal.map f.toAlgHom.toRingHom I.asIdeal) a.1
      have hq : q = ∑ j : Fin d, bQ.repr q j • bQ j := (bQ.sum_repr q).symm
      have hsub : a.1 - ∑ j : Fin d, bQ.repr q j • v j ∈
          Ideal.map f.toAlgHom.toRingHom I.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
        have hsum : ∑ j : Fin d, (Ideal.Quotient.mk (Ideal.map f.toAlgHom.toRingHom I.asIdeal))
            (bQ.repr q j • v j) = ∑ j : Fin d, bQ.repr q j • bQ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hv j]
          exact map_smul (Ideal.Quotient.mkₐ L (Ideal.map f.toAlgHom.toRingHom I.asIdeal)) _ _
        rw [hsum, ← hq, sub_self]
      have hsub_smul : a.1 - ∑ j : Fin d, bQ.repr q j • v j ∈
          I.asIdeal • (⊤ : Submodule B A) := by
        rw [Ideal.smul_top_eq_map]; exact hsub
      let u : Fin d → BSub I := fun j ↦ ⟨algebraMap L B (bQ.repr q j) * idem I, by
        change idem I * (algebraMap L B (bQ.repr q j) * idem I) =
          algebraMap L B (bQ.repr q j) * idem I
        rw [mul_comm (algebraMap L B _), ← mul_assoc, hidem_self I, mul_comm]⟩
      have hgu : (g u).1 = f (idem I) * ∑ j : Fin d, bQ.repr q j • v j := by
        have h1 : (g u).1 = ∑ j : Fin d, ((u j).1 • w j).1 :=
          map_sum (ASub I).subtype _ _
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change f (algebraMap L B (bQ.repr q j) * idem I) * (f (idem I) * v j) =
          f (idem I) * (bQ.repr q j • v j)
        rw [map_mul, mul_assoc, ← mul_assoc (f (idem I)), ← map_mul, hidem_self I]
        have hcomm : f (algebraMap L B (bQ.repr q j)) = algebraMap L A (bQ.repr q j) :=
          f.toAlgHom.commutes (bQ.repr q j)
        rw [hcomm, Algebra.smul_def]
        ring
      have hdiff_mem : a - g u ∈ I.asIdeal • (⊤ : Submodule B (ASub I)) := by
        let projA : A →ₗ[B] ASub I := (LinearMap.proj I).comp eA_mod.toLinearMap
        have hproj : projA (a.1 - ∑ j : Fin d, bQ.repr q j • v j) = a - g u := by
          ext
          change f (idem I) * (a.1 - ∑ j, bQ.repr q j • v j) = a.1 - (g u).1
          rw [mul_sub, a.2, hgu]
        rw [← hproj]
        have hmap_le : Submodule.map projA (I.asIdeal • (⊤ : Submodule B A)) ≤
            I.asIdeal • (⊤ : Submodule B (ASub I)) := by
          rw [Submodule.map_smul'']
          exact Submodule.smul_mono le_rfl le_top
        exact hmap_le ⟨_, hsub_smul, rfl⟩
      have hsplit : a = g u + (a - g u) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup ⟨u, rfl⟩ hdiff_mem
    have hpow : ∀ k : ℕ, (⊤ : Submodule B (ASub I)) ≤
        LinearMap.range g ⊔ (I.asIdeal ^ k) • (⊤ : Submodule B (ASub I)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (⊤ : Submodule B (ASub I))
            ≤ LinearMap.range g ⊔ (I.asIdeal ^ k) • (⊤ : Submodule B (ASub I)) := ih
          _ ≤ LinearMap.range g ⊔
                (I.asIdeal ^ k) • (LinearMap.range g ⊔ I.asIdeal • (⊤ : Submodule B (ASub I))) :=
              sup_le_sup_left (Submodule.smul_mono le_rfl hstep) _
          _ ≤ LinearMap.range g ⊔ (I.asIdeal ^ (k + 1)) • (⊤ : Submodule B (ASub I)) := by
              rw [Submodule.smul_sup, ← sup_assoc, pow_succ, mul_smul]
              exact sup_le_sup_right (sup_le le_rfl Submodule.smul_le_right) _
    have hnilA : (I.asIdeal ^ n) • (⊤ : Submodule B (ASub I)) = ⊥ := by
      rw [eq_bot_iff]
      refine Submodule.smul_le.mpr fun b hb a _ ↦ ?_
      rw [Submodule.mem_bot]
      ext
      change f b * a.1 = 0
      have ha := a.2
      change f (idem I) * a.1 = a.1 at ha
      rw [← ha, ← mul_assoc, ← map_mul, mul_comm b (idem I), hidem_ann I b hb, map_zero, zero_mul]
    have htop := hpow n
    rw [hnilA, sup_bot_eq] at htop
    exact top_unique htop
  choose g hg_surj using hgen
  have hfin_ASub : ∀ I : MaximalSpectrum B, Module.Finite L (ASub I) := fun I ↦
    Module.Finite.of_injective ((ASub I).subtype.restrictScalars L) Subtype.val_injective
  have hfin_BSub : ∀ I : MaximalSpectrum B, Module.Finite L (BSub I) := fun I ↦
    Module.Finite.of_injective ((BSub I).subtype.restrictScalars L) Subtype.val_injective
  have hle_dim : ∀ I : MaximalSpectrum B,
      Module.finrank L (ASub I) ≤ d * Module.finrank L (BSub I) := by
    intro I
    let gL : (Fin d → BSub I) →ₗ[L] ASub I := (g I).restrictScalars L
    have h1 := LinearMap.finrank_range_le gL
    have hrg : LinearMap.range gL = ⊤ := LinearMap.range_eq_top.mpr (hg_surj I)
    rw [hrg, finrank_top] at h1
    simpa [Module.finrank_pi_fintype, Finset.sum_const, Fintype.card_fin] using h1
  have hsumA : ∑ I : MaximalSpectrum B, Module.finrank L (ASub I) = Module.finrank L A := by
    rw [← Module.finrank_pi_fintype L]
    exact (eA_mod.restrictScalars L).symm.finrank_eq
  have hsumB : ∑ I : MaximalSpectrum B, Module.finrank L (BSub I) = Module.finrank L B := by
    rw [← Module.finrank_pi_fintype L]
    exact (eB_mod.restrictScalars L).symm.finrank_eq
  have heq_dim : ∀ I : MaximalSpectrum B,
      Module.finrank L (ASub I) = d * Module.finrank L (BSub I) := by
    have hsum_eq : ∑ I : MaximalSpectrum B, Module.finrank L (ASub I) =
        ∑ I : MaximalSpectrum B, d * Module.finrank L (BSub I) := by
      rw [hsumA, ← Finset.mul_sum, hsumB, mul_comm, hdim]
    intro I
    by_contra hne
    have hlt : Module.finrank L (ASub I) < d * Module.finrank L (BSub I) :=
      lt_of_le_of_ne (hle_dim I) hne
    have hsum_lt : ∑ J : MaximalSpectrum B, Module.finrank L (ASub J) <
        ∑ J : MaximalSpectrum B, d * Module.finrank L (BSub J) :=
      Finset.sum_lt_sum (fun J _ ↦ hle_dim J) ⟨I, Finset.mem_univ I, hlt⟩
    exact (ne_of_lt hsum_lt) hsum_eq
  have hg_bij : ∀ I : MaximalSpectrum B, Function.Bijective (g I) := by
    intro I
    have : Module.Finite L (ASub I) := hfin_ASub I
    have : Module.Finite L (BSub I) := hfin_BSub I
    let gL : (Fin d → BSub I) →ₗ[L] ASub I := (g I).restrictScalars L
    have hfin_eq : Module.finrank L (Fin d → BSub I) = Module.finrank L (ASub I) := by
      rw [heq_dim I, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hinjI : Function.Injective gL :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr (hg_surj I)
    exact ⟨hinjI, hg_surj I⟩
  let eI : ∀ I : MaximalSpectrum B, (Fin d → BSub I) ≃ₗ[B] ASub I :=
    fun I ↦ LinearEquiv.ofBijective (g I) (hg_bij I)
  let eSwap : (Fin d → ∀ I : MaximalSpectrum B, BSub I) ≃ₗ[B]
      (∀ I : MaximalSpectrum B, Fin d → BSub I) :=
    { toFun := fun u I j ↦ u j I
      invFun := fun v j I ↦ v I j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eFree : (Fin d → B) ≃ₗ[B] A :=
    ((LinearEquiv.piCongrRight fun (_ : Fin d) ↦ eB_mod).trans eSwap).trans
      ((LinearEquiv.piCongrRight eI).trans eA_mod.symm)
  have : Module.Free B A := Module.Free.of_equiv eFree
  exact Module.Flat.of_free

end HopfLeftTranslation

end PaperLib.BarsottiTate
