module

public import PaperLib.RingTheory.Jacobson.PerfectClosure
public import Mathlib.RingTheory.Etale.Basic

import PaperLib.RingTheory.Frobenius.Perfect.Etale
import PaperLib.RingTheory.Frobenius.Perfect.Permanence
import Mathlib.Algebra.Field.ZMod

/-!
# Base-Change Stability of $p$-Radical Maps and Étale Perfection Isomorphism

This module establishes the base-change permanence of $p$-radical ring homomorphisms (`IsPRadical`)
and proves Bhatt and Scholze's base-change perfection theorem (`etaleBaseChangeEquiv`):

1. **Base-change stability of `IsPRadical`**:
   - Bijective ring homomorphisms are `p`-radical for every exponent `p : ℕ`
     (`IsPRadical.of_bijective`).
   - Tensoring a `p`-radical algebra map `A →+* A'` with any `A`-algebra `B` over `(p : A) = 0`
     (`p` prime) yields `p`-radical inclusions `B →+* A' ⊗[A] B` (`IsPRadical.includeRight`) and
     `B →+* B ⊗[A] A'` (`IsPRadical.includeLeft`), and tensor products of `p`-radical `A`-algebra
     homomorphisms remain `p`-radical (`IsPRadical.tensorProductMap`).
2. **Bhatt–Scholze étale base-change perfection isomorphism**:
   - Combining étale permanence of perfection (`Algebra.Etale.perfectRing`) with base-change
     stability of `IsPRadical` yields the canonical `B`-algebra isomorphism
     `B ⊗[A] A^{perf} ≃ₐ[B] B^{perf}` along any étale `A`-algebra `B`, both for
     `TauCeti.ColimitPerfection` under `(p : A) = 0`
     (`ColimitPerfection.etaleBaseChangeEquiv`) and for `PerfectClosure` in prime
     characteristic `p` (`PerfectClosure.etaleBaseChangeEquiv`).
3. **Nontrivial example**:
   - `Localization.Away Polynomial.X` over `Polynomial (ZMod 2)` is a nontrivial étale extension of
     imperfect characteristic-`2` rings satisfying the base-change colimit perfection isomorphism.

## Main declarations

* `IsPRadical.of_bijective`, `IsPRadical.includeRight`, `IsPRadical.includeLeft`,
  `IsPRadical.tensorProductMap`: invariance and base-change stability of `IsPRadical`.
* `ColimitPerfection.instPerfectRingTensorLeft`,
  `ColimitPerfection.etaleBaseChangeEquiv`,
  `ColimitPerfection.etaleBaseChangeEquiv_def`,
  `ColimitPerfection.etaleBaseChangeEquiv_tmul`,
  `ColimitPerfection.etaleBaseChangeEquiv_tmul_mk`,
  `ColimitPerfection.etaleBaseChangeEquiv_symm_of`,
  `ColimitPerfection.etaleBaseChangeEquiv_symm_mk_algebraMap`,
  `ColimitPerfection.etaleBaseChangeEquiv_symm_mk_pow_pow`: base-change `B`-algebra
  isomorphism for `TauCeti.ColimitPerfection` along étale `A → B`.
* `PerfectClosure.instPerfectRingTensorLeft`, `PerfectClosure.etaleBaseChangeEquiv`,
  `PerfectClosure.etaleBaseChangeEquiv_def`,
  `PerfectClosure.etaleBaseChangeEquiv_tmul`, `PerfectClosure.etaleBaseChangeEquiv_tmul_mk`,
  `PerfectClosure.etaleBaseChangeEquiv_symm_of`,
  `PerfectClosure.etaleBaseChangeEquiv_symm_mk_algebraMap`: base-change `B`-algebra isomorphism for
  `PerfectClosure` along étale `A → B` in prime characteristic `p`.

## References

* Bhargav Bhatt and Peter Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Inventiones mathematicae (2016), `doi:10.1007/s00222-016-0710-4`.
* Bhargav Bhatt and Peter Scholze, *The pro-étale topology for schemes*, Astérisque 369, Société
  Mathématique de France (2015), 99–201, `ISBN 978-2-85629-805-3`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  `doi:10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib

open scoped TensorProduct

/-! ### 1. Base-Change Stability of `IsPRadical` and Étale Perfection Isomorphism -/

section PRadicalBaseChange

namespace IsPRadical

/-- Every bijective ring homomorphism is `p`-radical for every exponent `p : ℕ`. -/
theorem of_bijective {K L : Type*} [CommSemiring K] [CommSemiring L] {f : K →+* L} (p : ℕ)
    (hf : Function.Bijective f) :
    IsPRadical f p where
  pow_mem' y := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨0, x, by rw [pow_zero, pow_one]⟩
  ker_le' x hx := by
    rw [RingHom.mem_ker, ← map_zero f] at hx
    rw [hf.injective hx]
    exact zero_mem _

/-- **Right base-change stability of `IsPRadical`**: if `A →+* A'` is `p`-radical for a prime `p`
with `(p : A) = 0`, then for every `A`-algebra `B`, the right tensor inclusion
`B →+* A' ⊗[A] B` (`b ↦ 1 ⊗ₜ b`) is `p`-radical. -/
theorem includeRight {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B] (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0)
    [IsPRadical (algebraMap A A') p] :
    IsPRadical (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom p where
  pow_mem' z := by
    have hT : (p : A' ⊗[A] B) = 0 := by rw [← map_natCast (algebraMap A (A' ⊗[A] B)), hA, map_zero]
    induction z using TensorProduct.inductionOn with
    | tmul a' b =>
      obtain ⟨n, a, ha⟩ := IsPRadical.pow_mem (algebraMap A A') p a'
      refine ⟨n, a • b ^ p ^ n, ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_pow, ← ha, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨n₁, b₁, hb₁⟩ := ih₁
      obtain ⟨n₂, b₂, hb₂⟩ := ih₂
      refine ⟨n₁ + n₂, b₁ ^ p ^ n₂ + b₂ ^ p ^ n₁, ?_⟩
      have hadd : (z₁ + z₂) ^ p ^ (n₁ + n₂) = z₁ ^ p ^ (n₁ + n₂) + z₂ ^ p ^ (n₁ + n₂) := by
        have htr := TauCeti.ColimitPerfection.transition_apply (A' ⊗[A] B) p hT
          (Nat.zero_le (n₁ + n₂))
        simp only [Nat.sub_zero] at htr
        rw [← htr, map_add, htr, htr]
      have hz₁ : z₁ ^ p ^ (n₁ + n₂) =
          (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom (b₁ ^ p ^ n₂) := by
        rw [pow_add, pow_mul, ← hb₁, map_pow]
      have hz₂ : z₂ ^ p ^ (n₁ + n₂) =
          (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom (b₂ ^ p ^ n₁) := by
        rw [add_comm n₁ n₂, pow_add, pow_mul, ← hb₂, map_pow]
      rw [hadd, hz₁, hz₂, map_add]
  ker_le' b hb := by
    rw [pNilradical_prime hp.out, nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨-, hQ⟩
    let P : Ideal A := Q.comap (algebraMap A B)
    have hP : P.IsPrime := Q.comap_isPrime (algebraMap A B)
    have hne : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨P', hP'spec⟩ :=
      (IsPRadical.isHomeomorph_comap (algebraMap A A') p).surjective ⟨P, hP⟩
    have hP' : P = P'.asIdeal.comap (algebraMap A A') :=
      (congrArg PrimeSpectrum.asIdeal hP'spec).symm
    let instL₁ : Algebra P.ResidueField P'.asIdeal.ResidueField :=
      (Ideal.ResidueField.map P P'.asIdeal (algebraMap A A') hP').toAlgebra
    let instL₂ : Algebra P.ResidueField Q.ResidueField :=
      (Ideal.ResidueField.map P Q (algebraMap A B) rfl).toAlgebra
    have hS : (algebraMap A' P'.asIdeal.ResidueField).comp (algebraMap A A') =
        (algebraMap P.ResidueField P'.asIdeal.ResidueField).comp (algebraMap A P.ResidueField) := by
      ext a
      exact (Ideal.ResidueField.map_algebraMap P P'.asIdeal (algebraMap A A') hP' a).symm
    have hT : (algebraMap B Q.ResidueField).comp (algebraMap A B) =
        (algebraMap P.ResidueField Q.ResidueField).comp (algebraMap A P.ResidueField) := by
      ext a
      exact (Ideal.ResidueField.map_algebraMap P Q (algebraMap A B) rfl a).symm
    let Φ : A' ⊗[A] B →+* P'.asIdeal.ResidueField ⊗[P.ResidueField] Q.ResidueField :=
      Algebra.TensorProduct.mapRingHom (algebraMap A P.ResidueField)
        (algebraMap A' P'.asIdeal.ResidueField) (algebraMap B Q.ResidueField) hS hT
    have hb0 : (1 : A') ⊗ₜ[A] b = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply] using hb
    have hΦ0 :
        (1 : P'.asIdeal.ResidueField) ⊗ₜ[P.ResidueField] algebraMap B Q.ResidueField b = 0 := by
      calc
        (1 : P'.asIdeal.ResidueField) ⊗ₜ[P.ResidueField] algebraMap B Q.ResidueField b
            = algebraMap A' P'.asIdeal.ResidueField 1 ⊗ₜ[P.ResidueField]
                algebraMap B Q.ResidueField b := by
              rw [map_one (algebraMap A' P'.asIdeal.ResidueField)]
        _ = Φ ((1 : A') ⊗ₜ[A] b) :=
            (Algebra.TensorProduct.mapRingHom_tmul (algebraMap A P.ResidueField)
              (algebraMap A' P'.asIdeal.ResidueField) (algebraMap B Q.ResidueField) hS hT 1 b).symm
        _ = 0 := by rw [hb0, map_zero]
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeRight : Q.ResidueField →ₐ[P.ResidueField]
          P'.asIdeal.ResidueField ⊗[P.ResidueField] Q.ResidueField) :=
      Algebra.TensorProduct.includeRight_injective
        (RingHom.injective (algebraMap P.ResidueField P'.asIdeal.ResidueField))
    exact Ideal.algebraMap_residueField_eq_zero.mp (hinj (hΦ0.trans (map_zero _).symm))

/-- **Left base-change stability of `IsPRadical`**: if `A →+* A'` is `p`-radical for a prime `p`
with `(p : A) = 0`, then for every `A`-algebra `B`, the left tensor inclusion
`B →+* B ⊗[A] A'` (`b ↦ b ⊗ₜ 1`) is `p`-radical. -/
theorem includeLeft {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [IsPRadical (algebraMap A A') p] :
    IsPRadical (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] A').toRingHom p := by
  have h1 : IsPRadical (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom p :=
    includeRight p hA
  have h2 : IsPRadical (Algebra.TensorProduct.comm A A' B).toRingHom p :=
    of_bijective p (Algebra.TensorProduct.comm A A' B).bijective
  exact IsPRadical.trans (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom
    (Algebra.TensorProduct.comm A A' B).toRingHom p

private def HomAlgTarget {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (f : S →ₐ[R] T) : Type _ :=
  Function.const (S →ₐ[R] T) T f

private instance instCommRingHomAlgTarget {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) :
    CommRing (HomAlgTarget f) :=
  inferInstanceAs (CommRing T)

private instance instAlgebraBaseHomAlgTarget {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) :
    Algebra R (HomAlgTarget f) :=
  inferInstanceAs (Algebra R T)

private def toHomAlgTarget {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (f : S →ₐ[R] T) : T ≃ₐ[R] HomAlgTarget f :=
  AlgEquiv.refl

private instance instAlgebraHomAlgTarget {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) :
    Algebra S (HomAlgTarget f) :=
  ((toHomAlgTarget f).toAlgHom.toRingHom.comp f.toRingHom).toAlgebra

private instance instIsScalarTowerHomAlgTarget {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) :
    IsScalarTower R S (HomAlgTarget f) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm

private theorem isPRadical_map_right {A B C C' : Type*} [CommRing A] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra A B] [Algebra A C] [Algebra A C'] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) (g : C →ₐ[A] C') [IsPRadical g.toRingHom p] :
    IsPRadical (Algebra.TensorProduct.map (AlgHom.id A B) g).toRingHom p := by
  have hC : (p : C) = 0 := by rw [← map_natCast (algebraMap A C), hA, map_zero]
  have hgTarget : IsPRadical (algebraMap C (HomAlgTarget g)) p := by
    change IsPRadical ((toHomAlgTarget g).toRingHom.comp g.toRingHom) p
    have he : IsPRadical (toHomAlgTarget g).toRingHom p :=
      of_bijective p (toHomAlgTarget g).bijective
    exact IsPRadical.trans g.toRingHom (toHomAlgTarget g).toRingHom p
  have hinc : IsPRadical
      (Algebra.TensorProduct.includeRight :
        C ⊗[A] B →ₐ[C] HomAlgTarget g ⊗[C] (C ⊗[A] B)).toRingHom p :=
    includeRight p hC
  let e₁ : B ⊗[A] C ≃+* C ⊗[A] B := (Algebra.TensorProduct.comm A B C).toRingEquiv
  let eCancel : HomAlgTarget g ⊗[C] (C ⊗[A] B) ≃+* HomAlgTarget g ⊗[A] B :=
    (Algebra.TensorProduct.cancelBaseChange A C C (HomAlgTarget g) B).toRingEquiv
  let eCongr : HomAlgTarget g ⊗[A] B ≃+* B ⊗[A] C' :=
    ((Algebra.TensorProduct.congr (toHomAlgTarget g).symm (AlgEquiv.refl : B ≃ₐ[A] B)).trans
      (Algebra.TensorProduct.comm A C' B)).toRingEquiv
  let e₂ : HomAlgTarget g ⊗[C] (C ⊗[A] B) ≃+* B ⊗[A] C' := eCancel.trans eCongr
  have he₁ : IsPRadical e₁.toRingHom p := of_bijective p e₁.bijective
  have he₂ : IsPRadical e₂.toRingHom p := of_bijective p e₂.bijective
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id A B) g).toRingHom =
      e₂.toRingHom.comp
        ((Algebra.TensorProduct.includeRight :
          C ⊗[A] B →ₐ[C] HomAlgTarget g ⊗[C] (C ⊗[A] B)).toRingHom.comp e₁.toRingHom) := by
    apply Algebra.TensorProduct.ringHom_ext <;> ext x
    · simp [e₁, e₂, eCancel, eCongr]
    · change (1 : B) ⊗ₜ[A] g x = eCongr (eCancel (1 ⊗ₜ[C] e₁ (1 ⊗ₜ[A] x)))
      have step1 : e₁ (1 ⊗ₜ[A] x) = x ⊗ₜ[A] (1 : B) := rfl
      have step2 : eCancel (1 ⊗ₜ[C] (x ⊗ₜ[A] (1 : B))) =
          (x • (1 : HomAlgTarget g)) ⊗ₜ[A] (1 : B) :=
        Algebra.TensorProduct.cancelBaseChange_tmul A C C (HomAlgTarget g) B 1 x 1
      rw [step1, step2]
      change (1 : B) ⊗ₜ[A] g x =
        (1 : B) ⊗ₜ[A] (toHomAlgTarget g).symm (x • (1 : HomAlgTarget g))
      rw [Algebra.smul_def, mul_one]
      rfl
  rw [hcomp]
  have hmid := IsPRadical.trans e₁.toRingHom
    (Algebra.TensorProduct.includeRight :
      C ⊗[A] B →ₐ[C] HomAlgTarget g ⊗[C] (C ⊗[A] B)).toRingHom p
  exact IsPRadical.trans _ e₂.toRingHom p

/-- **Tensor product stability of `IsPRadical`**: if `f : B →ₐ[A] B'` and `g : C →ₐ[A] C'` are
`p`-radical `A`-algebra homomorphisms for a prime `p` with `(p : A) = 0`, then
`Algebra.TensorProduct.map f g : B ⊗[A] C →ₐ[A] B' ⊗[A] C'` is `p`-radical. -/
theorem tensorProductMap {A B B' C C' : Type*} [CommRing A] [CommRing B] [CommRing B']
    [CommRing C] [CommRing C'] [Algebra A B] [Algebra A B'] [Algebra A C] [Algebra A C']
    (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) (f : B →ₐ[A] B') (g : C →ₐ[A] C')
    [IsPRadical f.toRingHom p] [IsPRadical g.toRingHom p] :
    IsPRadical (Algebra.TensorProduct.map f g).toRingHom p := by
  have hfg : (Algebra.TensorProduct.map f g).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id A B') g).toRingHom.comp
        (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext <;> ext x <;> rfl
  have hright : IsPRadical (Algebra.TensorProduct.map (AlgHom.id A B') g).toRingHom p :=
    isPRadical_map_right p hA g
  have hleft : IsPRadical (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom p := by
    have hcomm : (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom =
        (Algebra.TensorProduct.comm A C B').toRingHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id A C) f).toRingHom.comp
            (Algebra.TensorProduct.comm A B C).toRingHom) := by
      apply Algebra.TensorProduct.ringHom_ext <;> ext x <;> rfl
    rw [hcomm]
    have hc1 : IsPRadical (Algebra.TensorProduct.comm A B C).toRingHom p :=
      of_bijective p (Algebra.TensorProduct.comm A B C).bijective
    have hc2 : IsPRadical (Algebra.TensorProduct.comm A C B').toRingHom p :=
      of_bijective p (Algebra.TensorProduct.comm A C B').bijective
    have hm : IsPRadical (Algebra.TensorProduct.map (AlgHom.id A C) f).toRingHom p :=
      isPRadical_map_right p hA f
    have hmid := IsPRadical.trans (Algebra.TensorProduct.comm A B C).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id A C) f).toRingHom p
    exact IsPRadical.trans _ (Algebra.TensorProduct.comm A C B').toRingHom p
  rw [hfg]
  exact IsPRadical.trans (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom
    (Algebra.TensorProduct.map (AlgHom.id A B') g).toRingHom p

end IsPRadical

namespace ColimitPerfection

section EtaleBaseChange

open TauCeti.ColimitPerfection (of mk map map_of map_mk lift lift_comp_of hom_ext
  natCast_eq_zero algebraMap_eq_of mk_pow_pow)

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {p : ℕ} [Fact p.Prime]

private noncomputable def etaleBaseChangeAlgHom (hA : (p : A) = 0) (hB : (p : B) = 0) :
    B ⊗[A] TauCeti.ColimitPerfection A p hA →ₐ[B] TauCeti.ColimitPerfection B p hB :=
  let _ : Algebra A (TauCeti.ColimitPerfection B p hB) :=
    ((algebraMap B (TauCeti.ColimitPerfection B p hB)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (TauCeti.ColimitPerfection B p hB) :=
    IsScalarTower.of_algebraMap_eq' rfl
  Algebra.TensorProduct.lift
    (Algebra.ofId B (TauCeti.ColimitPerfection B p hB))
    { toRingHom := map hA hB (algebraMap A B)
      commutes' a := by
        change map hA hB (algebraMap A B) (of A p hA a) = of B p hB (algebraMap A B a)
        exact map_of hB (algebraMap A B) a }
    fun _ _ ↦ Commute.all _ _

private theorem etaleBaseChangeAlgHom_tmul (hA : (p : A) = 0) (hB : (p : B) = 0) (b : B)
    (z : TauCeti.ColimitPerfection A p hA) :
    etaleBaseChangeAlgHom hA hB (b ⊗ₜ[A] z) = of B p hB b * map hA hB (algebraMap A B) z :=
  rfl

/-- For any étale algebra `B` over `A` with `(p : A) = 0` (`p` prime), the base change
`B ⊗[A] TauCeti.ColimitPerfection A p hA` is a perfect ring. -/
scoped instance instPerfectRingTensorLeft (hA : (p : A) = 0) [Algebra.Etale A B] :
    PerfectRing (B ⊗[A] TauCeti.ColimitPerfection A p hA) p :=
  have : PerfectRing (TauCeti.ColimitPerfection A p hA ⊗[A] B) p :=
    Algebra.Etale.perfectRing (A := TauCeti.ColimitPerfection A p hA) p
      (natCast_eq_zero (A := A) (p := p) (hA := hA))
  RingEquiv.perfectRing
    (Algebra.TensorProduct.comm A B (TauCeti.ColimitPerfection A p hA)).symm.toRingEquiv p

/-- **Bhatt–Scholze étale base-change perfection isomorphism**: for any étale algebra `B` over a
commutative ring `A` with `(p : A) = 0` and `(p : B) = 0` (`p` prime), the base change
`B ⊗[A] TauCeti.ColimitPerfection A p hA` is canonically isomorphic as a `B`-algebra to
`TauCeti.ColimitPerfection B p hB`. -/
noncomputable def etaleBaseChangeEquiv (hA : (p : A) = 0) (hB : (p : B) = 0)
    [Algebra.Etale A B] :
    B ⊗[A] TauCeti.ColimitPerfection A p hA ≃ₐ[B] TauCeti.ColimitPerfection B p hB :=
  have hPRadOf : IsPRadical (algebraMap A (TauCeti.ColimitPerfection A p hA)) p := by
    rw [algebraMap_eq_of]
    infer_instance
  let i₁ : B →+* B ⊗[A] TauCeti.ColimitPerfection A p hA :=
    algebraMap B (B ⊗[A] TauCeti.ColimitPerfection A p hA)
  have hPRadInc : IsPRadical i₁ p :=
    IsPRadical.includeLeft (A' := TauCeti.ColimitPerfection A p hA) (B := B) p hA
  let φ : B ⊗[A] TauCeti.ColimitPerfection A p hA →ₐ[B] TauCeti.ColimitPerfection B p hB :=
    etaleBaseChangeAlgHom hA hB
  let ψ : TauCeti.ColimitPerfection B p hB →+* B ⊗[A] TauCeti.ColimitPerfection A p hA :=
    lift hB i₁
  have hcomp₁ : φ.toRingHom.comp ψ = RingHom.id (TauCeti.ColimitPerfection B p hB) := by
    refine hom_ext ?_
    rw [RingHom.comp_assoc, lift_comp_of, RingHom.id_comp]
    ext b
    exact (φ.commutes b).trans (RingHom.congr_fun (algebraMap_eq_of B p hB) b)
  have hcomp₂ : ψ.comp φ.toRingHom = RingHom.id (B ⊗[A] TauCeti.ColimitPerfection A p hA) := by
    refine (IsPRadical.bijective_comp i₁ p hB
      (M := B ⊗[A] TauCeti.ColimitPerfection A p hA)).1 ?_
    dsimp only
    rw [RingHom.comp_assoc, RingHom.id_comp]
    have hφi₁ : φ.toRingHom.comp i₁ = of B p hB :=
      RingHom.ext fun b ↦ (φ.commutes b).trans (RingHom.congr_fun (algebraMap_eq_of B p hB) b)
    rw [hφi₁, lift_comp_of]
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom φ.toRingHom ψ hcomp₁ hcomp₂)
    fun b ↦ φ.commutes b

/-- Explicit characterization of the inverse of `ColimitPerfection.etaleBaseChangeEquiv` as
`TauCeti.ColimitPerfection.lift` of `algebraMap B (B ⊗[A] TauCeti.ColimitPerfection A p hA)`. -/
theorem etaleBaseChangeEquiv_def (hA : (p : A) = 0) (hB : (p : B) = 0) [Algebra.Etale A B] :
    ((etaleBaseChangeEquiv hA hB).symm :
        TauCeti.ColimitPerfection B p hB →+* B ⊗[A] TauCeti.ColimitPerfection A p hA) =
      lift hB (algebraMap B (B ⊗[A] TauCeti.ColimitPerfection A p hA)) := by
  rfl

/-- On a pure tensor `b ⊗ₜ[A] z`, `ColimitPerfection.etaleBaseChangeEquiv` evaluates to
`of B p hB b * map hA hB (algebraMap A B) z`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_tmul (hA : (p : A) = 0) (hB : (p : B) = 0) [Algebra.Etale A B]
    (b : B) (z : TauCeti.ColimitPerfection A p hA) :
    etaleBaseChangeEquiv hA hB (b ⊗ₜ[A] z) = of B p hB b * map hA hB (algebraMap A B) z :=
  etaleBaseChangeAlgHom_tmul hA hB b z

/-- On an `n`-th stage generator `mk A p hA n a`, `ColimitPerfection.etaleBaseChangeEquiv`
evaluates `b ⊗ₜ mk A p hA n a` to `of B p hB b * mk B p hB n (algebraMap A B a)`. -/
theorem etaleBaseChangeEquiv_tmul_mk (hA : (p : A) = 0) (hB : (p : B) = 0) [Algebra.Etale A B]
    (b : B) (n : ℕ) (a : A) :
    etaleBaseChangeEquiv hA hB (b ⊗ₜ[A] mk A p hA n a) =
      of B p hB b * mk B p hB n (algebraMap A B a) := by
  rw [etaleBaseChangeEquiv_tmul, map_mk]

/-- The inverse of `ColimitPerfection.etaleBaseChangeEquiv` sends `of B p hB b` to the
pure tensor `b ⊗ₜ[A] 1`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_symm_of (hA : (p : A) = 0) (hB : (p : B) = 0) [Algebra.Etale A B]
    (b : B) :
    (etaleBaseChangeEquiv hA hB).symm (of B p hB b) = b ⊗ₜ[A] 1 := by
  apply (etaleBaseChangeEquiv hA hB).injective
  rw [AlgEquiv.apply_symm_apply, etaleBaseChangeEquiv_tmul, map_one, mul_one]

/-- The inverse of `ColimitPerfection.etaleBaseChangeEquiv` sends the `n`-th stage image
`mk B p hB n (algebraMap A B a)` of a base element `a : A` to `1 ⊗ₜ[A] mk A p hA n a`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_symm_mk_algebraMap (hA : (p : A) = 0) (hB : (p : B) = 0)
    [Algebra.Etale A B] (n : ℕ) (a : A) :
    (etaleBaseChangeEquiv hA hB).symm (mk B p hB n (algebraMap A B a)) =
      1 ⊗ₜ[A] mk A p hA n a := by
  apply (etaleBaseChangeEquiv hA hB).injective
  rw [AlgEquiv.apply_symm_apply, etaleBaseChangeEquiv_tmul_mk, map_one, one_mul]

/-- The `p ^ n`-th power of `(etaleBaseChangeEquiv hA hB).symm (mk B p hB n b)` in
`B ⊗[A] TauCeti.ColimitPerfection A p hA` equals `b ⊗ₜ[A] 1`. -/
theorem etaleBaseChangeEquiv_symm_mk_pow_pow (hA : (p : A) = 0) (hB : (p : B) = 0)
    [Algebra.Etale A B] (n : ℕ) (b : B) :
    (etaleBaseChangeEquiv hA hB).symm (mk B p hB n b) ^ p ^ n = b ⊗ₜ[A] 1 := by
  rw [← map_pow, mk_pow_pow, etaleBaseChangeEquiv_symm_of]

end EtaleBaseChange

end ColimitPerfection

namespace PerfectClosure

section EtaleBaseChange

/-- For any étale algebra `B` over a commutative ring `A` of prime characteristic `p`, the base
change `B ⊗[A] PerfectClosure A p` is a perfect ring. -/
scoped instance instPerfectRingTensorLeft {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) [Fact p.Prime] [CharP A p] [Algebra.Etale A B] :
    PerfectRing (B ⊗[A] PerfectClosure A p) p :=
  have : PerfectRing (PerfectClosure A p ⊗[A] B) p :=
    Algebra.Etale.perfectRing (A := PerfectClosure A p) p
      (CharP.cast_eq_zero (PerfectClosure A p) p)
  RingEquiv.perfectRing
    (Algebra.TensorProduct.comm A B (PerfectClosure A p)).symm.toRingEquiv p

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime]
  [CharP A p] [CharP B p]

/-- **Bhatt–Scholze étale base-change perfection isomorphism for `PerfectClosure`**: for any étale
algebra `B` over a commutative ring `A` of prime characteristic `p` (`[CharP B p]`), the base
change `B ⊗[A] PerfectClosure A p` is canonically isomorphic as a `B`-algebra to
`PerfectClosure B p`. -/
noncomputable def etaleBaseChangeEquiv [Algebra.Etale A B] :
    B ⊗[A] PerfectClosure A p ≃ₐ[B] PerfectClosure B p :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
      (TauCeti.ColimitPerfection.algEquivPerfectClosure A p (CharP.cast_eq_zero A p)).symm).trans
    ((ColimitPerfection.etaleBaseChangeEquiv
        (CharP.cast_eq_zero A p) (CharP.cast_eq_zero B p)).trans
      (TauCeti.ColimitPerfection.algEquivPerfectClosure B p (CharP.cast_eq_zero B p)))

/-- Explicit unfolding equation for `PerfectClosure.etaleBaseChangeEquiv` via
`ColimitPerfection.etaleBaseChangeEquiv` and
`TauCeti.ColimitPerfection.algEquivPerfectClosure`. -/
theorem etaleBaseChangeEquiv_def [Algebra.Etale A B] :
    etaleBaseChangeEquiv A B p =
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
          (TauCeti.ColimitPerfection.algEquivPerfectClosure A p
            (CharP.cast_eq_zero A p)).symm).trans
        ((ColimitPerfection.etaleBaseChangeEquiv
            (CharP.cast_eq_zero A p) (CharP.cast_eq_zero B p)).trans
          (TauCeti.ColimitPerfection.algEquivPerfectClosure B p (CharP.cast_eq_zero B p))) := by
  rfl

/-- On a pure tensor `b ⊗ₜ[A] z`, `PerfectClosure.etaleBaseChangeEquiv` evaluates to the product
of `PerfectClosure.of B p b` and the functorial image of `z` along `algebraMap A B`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_tmul [Algebra.Etale A B] (b : B) (z : PerfectClosure A p) :
    etaleBaseChangeEquiv A B p (b ⊗ₜ[A] z) =
      PerfectClosure.of B p b *
        PerfectClosure.lift A p (PerfectClosure B p) ((PerfectClosure.of B p).comp (algebraMap A B))
          z := by
  induction z using PerfectClosure.induction_on with
  | h nz =>
    rcases nz with ⟨n, a⟩
    have hmap : PerfectClosure.lift A p (PerfectClosure B p)
        ((PerfectClosure.of B p).comp (algebraMap A B)) (PerfectClosure.mk A p (n, a)) =
          PerfectClosure.mk B p (n, algebraMap A B a) := by
      apply (injective_frobenius (PerfectClosure B p) p).iterate n
      rw [← RingHom.map_iterate_frobenius, PerfectClosure.iterate_frobenius_mk,
        PerfectClosure.iterate_frobenius_mk]
      exact RingHom.congr_fun
        ((PerfectClosure.lift A p (PerfectClosure B p)).left_inv
          ((PerfectClosure.of B p).comp (algebraMap A B))) a
    rw [hmap, etaleBaseChangeEquiv_def]
    simp

/-- On an `n`-th Frobenius stage element `PerfectClosure.mk A p (n, a)`,
`PerfectClosure.etaleBaseChangeEquiv` maps `b ⊗ₜ mk A p (n, a)` to
`PerfectClosure.of B p b * PerfectClosure.mk B p (n, algebraMap A B a)`. -/
theorem etaleBaseChangeEquiv_tmul_mk [Algebra.Etale A B] (b : B) (n : ℕ) (a : A) :
    etaleBaseChangeEquiv A B p (b ⊗ₜ[A] PerfectClosure.mk A p (n, a)) =
      PerfectClosure.of B p b * PerfectClosure.mk B p (n, algebraMap A B a) := by
  rw [etaleBaseChangeEquiv_def]
  simp

/-- The inverse of `PerfectClosure.etaleBaseChangeEquiv` sends `PerfectClosure.of B p b` to the
pure tensor `b ⊗ₜ[A] 1`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_symm_of [Algebra.Etale A B] (b : B) :
    (etaleBaseChangeEquiv A B p).symm (PerfectClosure.of B p b) = b ⊗ₜ[A] 1 := by
  apply (etaleBaseChangeEquiv A B p).injective
  rw [AlgEquiv.apply_symm_apply, etaleBaseChangeEquiv_tmul, map_one, mul_one]

/-- The inverse of `PerfectClosure.etaleBaseChangeEquiv` sends the `n`-th Frobenius stage image
`PerfectClosure.mk B p (n, algebraMap A B a)` of a base element `a : A` to
`1 ⊗ₜ[A] PerfectClosure.mk A p (n, a)`. -/
@[simp, grind =]
theorem etaleBaseChangeEquiv_symm_mk_algebraMap [Algebra.Etale A B] (n : ℕ) (a : A) :
    (etaleBaseChangeEquiv A B p).symm (PerfectClosure.mk B p (n, algebraMap A B a)) =
      1 ⊗ₜ[A] PerfectClosure.mk A p (n, a) := by
  apply (etaleBaseChangeEquiv A B p).injective
  rw [AlgEquiv.apply_symm_apply, etaleBaseChangeEquiv_tmul_mk, map_one, one_mul]

end EtaleBaseChange

end PerfectClosure

end PRadicalBaseChange

/-! ### 2. Concrete Non-Vacuity Witness -/

section ConcreteWitness

namespace ColimitPerfection

/-- **Non-vacuity witness for Bhatt–Scholze étale base-change perfection**: for
`A := Polynomial (ZMod 2)` and `B := Localization.Away (Polynomial.X : Polynomial (ZMod 2))`, `B` is
nontrivial and étale over `A`, neither `A` nor `B` is perfect of characteristic `2`, and
`B ⊗[A] TauCeti.ColimitPerfection A 2 hA2 ≃ₐ[B] TauCeti.ColimitPerfection B 2 hB2` is inhabited. -/
private theorem nonvacuous_etale_baseChange_laurent :
    let A := Polynomial (ZMod 2)
    let B := Localization.Away (Polynomial.X : A)
    let hA2 : ((2 : ℕ) : A) = 0 := CharP.cast_eq_zero A 2
    let hB2 : ((2 : ℕ) : B) = 0 :=
      (map_natCast (algebraMap A B) 2).symm.trans ((congrArg _ hA2).trans (map_zero _))
    Nontrivial B ∧
      Algebra.Etale A B ∧
      ¬ PerfectRing A 2 ∧
      ¬ PerfectRing B 2 ∧
      Nonempty (B ⊗[A] TauCeti.ColimitPerfection A 2 hA2 ≃ₐ[B]
        TauCeti.ColimitPerfection B 2 hB2) := by
  let A := Polynomial (ZMod 2)
  let B := Localization.Away (Polynomial.X : A)
  let hA2 : ((2 : ℕ) : A) = 0 := CharP.cast_eq_zero A 2
  let hB2 : ((2 : ℕ) : B) = 0 :=
    (map_natCast (algebraMap A B) 2).symm.trans ((congrArg _ hA2).trans (map_zero _))
  have hNotPerfA : ¬ PerfectRing A 2 := not_perfectRing_polynomial_zmod_two.2.2
  have hpow_le : Submonoid.powers (Polynomial.X : A) ≤ nonZeroDivisors A := by
    rintro y ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero)
  have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hpow_le
  have hNontriv : Nontrivial B := hinj.nontrivial
  have hEtale : Algebra.Etale A B := Algebra.Etale.of_isLocalizationAway Polynomial.X
  have hNotPerfB : ¬ PerfectRing B 2 := by
    intro hPB
    obtain ⟨y, hy⟩ := hPB.bijective_frobenius.surjective (algebraMap A B Polynomial.X)
    obtain ⟨k, g, hkg⟩ := IsLocalization.Away.surj (Polynomial.X : A) y
    have hsqB : algebraMap A B (Polynomial.X ^ (2 * k + 1)) = algebraMap A B (g ^ 2) := by
      calc
        algebraMap A B (Polynomial.X ^ (2 * k + 1))
            = algebraMap A B Polynomial.X * (algebraMap A B Polynomial.X ^ k) ^ 2 := by
              rw [pow_succ', map_mul, map_pow, pow_mul']
        _ = (y * algebraMap A B Polynomial.X ^ k) ^ 2 := by rw [← hy, mul_pow]
        _ = algebraMap A B (g ^ 2) := by rw [hkg, map_pow]
    have hdeg := congrArg Polynomial.natDegree (hinj hsqB)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_pow] at hdeg
    omega
  exact ⟨hNontriv, hEtale, hNotPerfA, hNotPerfB, ⟨etaleBaseChangeEquiv hA2 hB2⟩⟩

end ColimitPerfection

end ConcreteWitness

end PaperLib
