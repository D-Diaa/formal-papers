module

public import PaperLib.AlgebraicGeometry.Cohomology.FujitaCharP
public import PaperLib.AlgebraicGeometry.Cohomology.ProjCyclicStep

import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Frobenius.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Graded Frobenius Retractions on `Proj` and Characteristic-Independent Fujita Bounds

Given a homogeneous ideal `P` in `κ[X₀, …, X_N]` over a field `κ` of prime characteristic `p`,
a homogeneous non-zero-divisor `g ∈ κ[X]_{D₀}` modulo `P`, `L' = P ⊔ ⟨g⟩`, and a graded
additive map `Λ : S →+ S` on `S := κ[X] ⧸ P` satisfying `Λ 1 = g`, `Λ (a^p * b) = a * Λ b`,
and `Λ (S_{p k}) ⊆ S_{k + D₀}`, this module constructs a sheaf-of-modules morphism
`ψ : (F_X)_* 𝒪_X ⟶ 𝒪_X(D₀)` on `X := Proj P.quotientGrading` directly on stalks such that
`F_X^# ≫ ψ = ·g`.

Combining this factorization with the cyclic-step short exact sequence from `ProjCyclicStep` and
the prime-characteristic Fujita vanishing theorem from `FujitaCharP` produces the `p`-independent
vanishing bound `max M_Z (2 * D₀ + 1)`.

## Main declarations

* `AlgebraicGeometry.fujita_vanishing_of_graded_frobenius_retraction`
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open HomogeneousLocalization AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor cohomologyMap)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

private lemma cast_prime_eq_zero_proj {κ : Type u} [Field κ] {p : ℕ} [CharP κ p] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) :
    (p : Γ(Proj P.quotientGrading, ⊤)) = 0 := by
  have hpS : (p : MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal) = 0 := by
    change (algebraMap κ (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal)) (p : κ) = 0
    rw [CharP.cast_eq_zero κ p, map_zero]
  apply Subtype.ext
  funext x
  let xp : ProjectiveSpectrum P.quotientGrading := x.1
  apply HomogeneousLocalization.val_injective
  have hv : ∀ n : ℕ, ((n : HomogeneousLocalization P.quotientGrading
      xp.asHomogeneousIdeal.toIdeal.primeCompl)).val =
      (n : Localization.AtPrime xp.asHomogeneousIdeal.toIdeal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [ih]
  have hpLoc : (p : Localization.AtPrime xp.asHomogeneousIdeal.toIdeal) = 0 := by
    rw [← map_natCast (algebraMap (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal)
      (Localization.AtPrime xp.asHomogeneousIdeal.toIdeal)), hpS, map_zero]
  exact (hv p).trans (hpLoc.trans HomogeneousLocalization.val_zero.symm)

private def frobStalkMap {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {p : ℕ} (hp : 1 ≤ p) (Λ : A →+ A) (hΛ_mul : ∀ a b : A, Λ (a ^ p * b) = a * Λ b)
    (x : ProjectiveSpectrum 𝒜) :
    HomogeneousLocalization 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl →+
      ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x := by
  let toFun : HomogeneousLocalization 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl →
      ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x :=
    fun u ↦ Quotient.liftOn' u
      (fun z ↦ Localization.mk (Λ ((z.num : A) * (z.den : A) ^ (p - 1))) ⟨z.den, z.den_mem⟩)
      (fun z₁ z₂ hz ↦ by
        change Localization.mk _ _ = Localization.mk _ _ at hz
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hz ⊢
        obtain ⟨⟨c, hc⟩, hceq⟩ := hz
        refine ⟨⟨c, hc⟩, ?_⟩
        have hmul : (c * z₂.den) ^ p * (z₁.num * z₁.den ^ (p - 1)) =
            (c * z₁.den) ^ p * (z₂.num * z₂.den ^ (p - 1)) := by
          have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
          have h1 : (c * z₂.den) ^ p * (z₁.num * z₁.den ^ (p - 1)) =
              c ^ (p - 1) * (z₁.den * z₂.den) ^ (p - 1) * (c * (z₂.den * z₁.num)) := by
            rw [mul_pow, mul_pow]
            calc c ^ p * z₂.den ^ p * (z₁.num * z₁.den ^ (p - 1))
                = (c ^ (p - 1) * c) * (z₂.den ^ (p - 1) * z₂.den) *
                    (z₁.num * z₁.den ^ (p - 1)) := by
                  rw [← pow_succ, hp1, ← pow_succ, hp1]
              _ = c ^ (p - 1) * (z₁.den ^ (p - 1) * z₂.den ^ (p - 1)) *
                    (c * (z₂.den * z₁.num)) := by ring
          have h2 : (c * z₁.den) ^ p * (z₂.num * z₂.den ^ (p - 1)) =
              c ^ (p - 1) * (z₁.den * z₂.den) ^ (p - 1) * (c * (z₁.den * z₂.num)) := by
            rw [mul_pow, mul_pow]
            calc c ^ p * z₁.den ^ p * (z₂.num * z₂.den ^ (p - 1))
                = (c ^ (p - 1) * c) * (z₁.den ^ (p - 1) * z₁.den) *
                    (z₂.num * z₂.den ^ (p - 1)) := by
                  rw [← pow_succ, hp1, ← pow_succ, hp1]
              _ = c ^ (p - 1) * (z₁.den ^ (p - 1) * z₂.den ^ (p - 1)) *
                    (c * (z₁.den * z₂.num)) := by ring
          rw [h1, h2, hceq]
        have hΛeq := congrArg Λ hmul
        rw [hΛ_mul, hΛ_mul] at hΛeq
        simpa [mul_assoc] using hΛeq)
  refine
    { toFun := toFun
      map_zero' := by
        have h0 : (0 : HomogeneousLocalization 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl) =
            HomogeneousLocalization.mk ⟨0, ⟨0, zero_mem _⟩, ⟨1, SetLike.one_mem_graded _⟩,
              x.asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩ := rfl
        rw [h0]
        change Localization.mk (Λ (0 * 1 ^ (p - 1))) _ = 0
        rw [zero_mul, map_zero, Localization.mk_zero]
      map_add' := fun u₁ u₂ ↦ by
        obtain ⟨z₁, rfl⟩ := HomogeneousLocalization.mk_surjective u₁
        obtain ⟨z₂, rfl⟩ := HomogeneousLocalization.mk_surjective u₂
        have hadd : HomogeneousLocalization.mk z₁ + HomogeneousLocalization.mk z₂ =
            HomogeneousLocalization.mk ⟨z₁.deg + z₂.deg,
              ⟨(z₂.den : A) * (z₁.num : A) + (z₁.den : A) * (z₂.num : A),
                add_mem (by simpa [add_comm] using SetLike.mul_mem_graded z₂.den.2 z₁.num.2)
                  (SetLike.mul_mem_graded z₁.den.2 z₂.num.2)⟩,
              ⟨(z₁.den : A) * (z₂.den : A), SetLike.mul_mem_graded z₁.den.2 z₂.den.2⟩,
              x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem z₁.den_mem z₂.den_mem⟩ := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
            HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
            Localization.add_mk, add_comm]
          congr 1
        rw [hadd]
        change Localization.mk (Λ (((z₂.den : A) * (z₁.num : A) + (z₁.den : A) * (z₂.num : A)) *
              ((z₁.den : A) * (z₂.den : A)) ^ (p - 1))) _ =
          Localization.mk (Λ ((z₁.num : A) * (z₁.den : A) ^ (p - 1))) ⟨z₁.den, z₁.den_mem⟩ +
            Localization.mk (Λ ((z₂.num : A) * (z₂.den : A) ^ (p - 1))) ⟨z₂.den, z₂.den_mem⟩
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
        have hring : ((z₂.den : A) * (z₁.num : A) + (z₁.den : A) * (z₂.num : A)) *
              ((z₁.den : A) * (z₂.den : A)) ^ (p - 1) =
            (z₂.den : A) ^ p * ((z₁.num : A) * (z₁.den : A) ^ (p - 1)) +
              (z₁.den : A) ^ p * ((z₂.num : A) * (z₂.den : A) ^ (p - 1)) := by
          rw [mul_pow, add_mul]
          congr 1
          · calc (z₂.den : A) * z₁.num * (z₁.den ^ (p - 1) * z₂.den ^ (p - 1))
                = (z₂.den ^ (p - 1) * z₂.den) * (z₁.num * z₁.den ^ (p - 1)) := by ring
              _ = z₂.den ^ p * (z₁.num * z₁.den ^ (p - 1)) := by rw [← pow_succ, hp1]
          · calc (z₁.den : A) * z₂.num * (z₁.den ^ (p - 1) * z₂.den ^ (p - 1))
                = (z₁.den ^ (p - 1) * z₁.den) * (z₂.num * z₂.den ^ (p - 1)) := by ring
              _ = z₁.den ^ p * (z₂.num * z₂.den ^ (p - 1)) := by rw [← pow_succ, hp1]
        rw [hring, map_add, hΛ_mul, hΛ_mul, Localization.add_mk]
        congr 1
        exact add_comm _ _ }

private lemma frobStalkMap_mk {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {p : ℕ} (hp : 1 ≤ p) (Λ : A →+ A) (hΛ_mul : ∀ a b : A, Λ (a ^ p * b) = a * Λ b)
    (x : ProjectiveSpectrum 𝒜) (z : NumDenSameDeg 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl) :
    frobStalkMap hp Λ hΛ_mul x (HomogeneousLocalization.mk z) =
      Localization.mk (Λ ((z.num : A) * (z.den : A) ^ (p - 1))) ⟨z.den, z.den_mem⟩ :=
  rfl

private lemma frobStalkMap_pow_mul {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {p : ℕ} (hp : 1 ≤ p) (Λ : A →+ A) (hΛ_mul : ∀ a b : A, Λ (a ^ p * b) = a * Λ b)
    (x : ProjectiveSpectrum 𝒜)
    (a b : HomogeneousLocalization 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl) :
    frobStalkMap hp Λ hΛ_mul x (a ^ p * b) = a.val * frobStalkMap hp Λ hΛ_mul x b := by
  obtain ⟨za, rfl⟩ := HomogeneousLocalization.mk_surjective a
  obtain ⟨zb, rfl⟩ := HomogeneousLocalization.mk_surjective b
  have hpow : HomogeneousLocalization.mk za ^ p * HomogeneousLocalization.mk zb =
      HomogeneousLocalization.mk ⟨p * za.deg + zb.deg,
        ⟨(za.num : A) ^ p * (zb.num : A),
          SetLike.mul_mem_graded (by simpa [smul_eq_mul] using SetLike.pow_mem_graded p za.num.2)
            zb.num.2⟩,
        ⟨(za.den : A) ^ p * (zb.den : A),
          SetLike.mul_mem_graded (by simpa [smul_eq_mul] using SetLike.pow_mem_graded p za.den.2)
            zb.den.2⟩,
        x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
          (x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem za.den_mem p) zb.den_mem⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_mul]
    rfl
  rw [hpow, frobStalkMap_mk, frobStalkMap_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
  have hring : ((za.num : A) ^ p * zb.num) * ((za.den : A) ^ p * zb.den) ^ (p - 1) =
      (za.num * za.den ^ (p - 1)) ^ p * (zb.num * zb.den ^ (p - 1)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p (p - 1)]
    ring
  rw [hring, hΛ_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
  calc (za.den : A) * zb.den * (za.num * za.den ^ (p - 1) * Λ (zb.num * zb.den ^ (p - 1)))
      = (za.den ^ (p - 1) * za.den) * zb.den *
          (za.num * Λ (zb.num * zb.den ^ (p - 1))) := by ring
    _ = za.den ^ p * zb.den * (za.num * Λ (zb.num * zb.den ^ (p - 1))) := by
        rw [← pow_succ, hp1]

private lemma frobStalkMap_one {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {p : ℕ} (hp : 1 ≤ p) (Λ : A →+ A) (hΛ_mul : ∀ a b : A, Λ (a ^ p * b) = a * Λ b)
    (x : ProjectiveSpectrum 𝒜) :
    frobStalkMap hp Λ hΛ_mul x 1 = Localization.mk (Λ 1) 1 := by
  have h1 : (1 : HomogeneousLocalization 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl) =
      HomogeneousLocalization.mk ⟨0, ⟨1, SetLike.one_mem_graded _⟩,
        ⟨1, SetLike.one_mem_graded _⟩, x.asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩ := rfl
  rw [h1, frobStalkMap_mk]
  change Localization.mk (Λ (1 * 1 ^ (p - 1))) 1 = Localization.mk (Λ 1) 1
  rw [one_pow, mul_one]

private lemma frobenius_toOrig_app {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (W : X.Opens) (a : Γ(X, W)) :
    (X.presheaf.map (homOfLE (Scheme.frobenius_preimage hX W).ge).op).hom
        ((X.frobenius p hX).app W a) = a ^ p := by
  have h := Scheme.frobenius_appLE_apply hX W W (Scheme.frobenius_preimage hX W).ge a
  have hid : (X.presheaf.map (homOfLE (le_refl W)).op) a = a := by
    change (X.presheaf.map (𝟙 (op W))) a = a
    rw [X.presheaf.map_id]
    rfl
  simpa only [Scheme.Hom.appLE, ConcreteCategory.comp_apply, hid] using h

section GradedRetractionHelpers

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

private abbrev frobToOrig {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (W : (Proj P.quotientGrading).Opens) :
    Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W) →+*
      Γ(Proj P.quotientGrading, W) :=
  ((Proj P.quotientGrading).presheaf.map
    (homOfLE (Scheme.frobenius_preimage hX W).ge).op).hom

private def frobRetractFun {p : ℕ} [hp : Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (W : (Proj P.quotientGrading).Opens)
    (s : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W))
    (x : W) :
    ProjectiveSpectrum.TwistingSheaf.Localizations P.quotientGrading x.1 :=
  frobStalkMap hp.out.one_le Λ hΛ_mul x.1 ((frobToOrig P hX W s).1 x)

private lemma frobRetractFun_isLocallyFraction {p : ℕ} [hp : Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀))
    (W : (Proj P.quotientGrading).Opens)
    (s : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W)) :
    (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction P.quotientGrading (D₀ : ℤ)).pred
      (frobRetractFun P hX Λ hΛ_mul W s) := by
  intro x
  obtain ⟨V, hxV, hVW, k, r, d, hd, hs⟩ := (frobToOrig P hX W s).2 x
  have hr_deg : r.1 * d.1 ^ (p - 1) ∈ P.quotientGrading (p * k) := by
    have hp1 : 1 + (p - 1) = p := by have := hp.out.one_le; omega
    have hmem := SetLike.mul_mem_graded r.2 (SetLike.pow_mem_graded (p - 1) d.2)
    rw [smul_eq_mul] at hmem
    have hdeg : k + (p - 1) * k = p * k := by
      calc k + (p - 1) * k = (1 + (p - 1)) * k := by ring
        _ = p * k := by rw [hp1]
    rwa [hdeg] at hmem
  refine ⟨V, hxV, hVW, k, k + D₀, by push_cast; omega,
    ⟨Λ (r.1 * d.1 ^ (p - 1)), hΛ_grad k _ hr_deg⟩, d, hd, fun z ↦ ?_⟩
  let zp : ProjectiveSpectrum P.quotientGrading := z.1
  have hsz : (frobToOrig P hX W s).1 (hVW z) = HomogeneousLocalization.mk ⟨k, r, d, hd z⟩ := hs z
  exact (congrArg (frobStalkMap hp.out.one_le Λ hΛ_mul zp) hsz).trans
    (frobStalkMap_mk hp.out.one_le Λ hΛ_mul zp ⟨k, r, d, hd z⟩)

private lemma frobRetractFun_zero {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (W : (Proj P.quotientGrading).Opens) (x : W) :
    frobRetractFun P hX Λ hΛ_mul W 0 x = 0 := by
  unfold frobRetractFun
  rw [map_zero]
  exact map_zero _

private lemma frobRetractFun_add {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (W : (Proj P.quotientGrading).Opens)
    (s₁ s₂ : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W))
    (x : W) :
    frobRetractFun P hX Λ hΛ_mul W (s₁ + s₂) x =
      frobRetractFun P hX Λ hΛ_mul W s₁ x + frobRetractFun P hX Λ hΛ_mul W s₂ x := by
  unfold frobRetractFun
  rw [map_add]
  exact map_add _ _ _

private lemma frobRetractFun_res {p : ℕ} [hp : Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    {W₁ W₂ : (Proj P.quotientGrading).Opens} (h : W₂ ⟶ W₁)
    (s : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W₁))
    (x : W₂) :
    frobRetractFun P hX Λ hΛ_mul W₂
        ((Proj P.quotientGrading).presheaf.map
          ((Opens.map ((Proj P.quotientGrading).frobenius p hX).base).map h).op s) x =
      frobRetractFun P hX Λ hΛ_mul W₁ s ⟨x.1, h.le x.2⟩ := by
  unfold frobRetractFun
  have hnat : frobToOrig P hX W₂
      ((Proj P.quotientGrading).presheaf.map
        ((Opens.map ((Proj P.quotientGrading).frobenius p hX).base).map h).op s) =
      (Proj P.quotientGrading).presheaf.map h.op (frobToOrig P hX W₁ s) := by
    change ((Proj P.quotientGrading).presheaf.map _ ≫
        (Proj P.quotientGrading).presheaf.map _) s =
      ((Proj P.quotientGrading).presheaf.map _ ≫
        (Proj P.quotientGrading).presheaf.map _) s
    rw [← (Proj P.quotientGrading).presheaf.map_comp,
      ← (Proj P.quotientGrading).presheaf.map_comp]
    rfl
  exact congrArg (fun g : Γ(Proj P.quotientGrading, W₂) ↦
    frobStalkMap hp.out.one_le Λ hΛ_mul x.1 (g.1 x)) hnat

private lemma frobRetractFun_smul {p : ℕ} [hp : Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (W : (Proj P.quotientGrading).Opens) (a : Γ(Proj P.quotientGrading, W))
    (s : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W))
    (x : W) :
    frobRetractFun P hX Λ hΛ_mul W
        (((Proj P.quotientGrading).frobenius p hX).app W a * s) x =
      (a.1 x).val * frobRetractFun P hX Λ hΛ_mul W s x := by
  unfold frobRetractFun
  have hmul : frobToOrig P hX W
      (((Proj P.quotientGrading).frobenius p hX).app W a * s) =
      a ^ p * frobToOrig P hX W s := by
    rw [map_mul, frobenius_toOrig_app hX W a]
  refine (congrArg (fun g : Γ(Proj P.quotientGrading, W) ↦
    frobStalkMap hp.out.one_le Λ hΛ_mul x.1 (g.1 x)) hmul).trans ?_
  exact frobStalkMap_pow_mul hp.out.one_le Λ hΛ_mul x.1 (a.1 x) ((frobToOrig P hX W s).1 x)

private def projFrobeniusRetractHom {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀)) :
    (Scheme.Modules.pushforward ((Proj P.quotientGrading).frobenius p hX)).obj
        (𝟙_ (Proj P.quotientGrading).Modules) ⟶
      Proj.twistingSheaf P.quotientGrading (D₀ : ℤ) := by
  let FPush : _root_.SheafOfModules (Proj P.quotientGrading).ringCatSheaf :=
    (Scheme.Modules.pushforward ((Proj P.quotientGrading).frobenius p hX)).obj
      (𝟙_ (Proj P.quotientGrading).Modules)
  let TMod : _root_.SheafOfModules (Proj P.quotientGrading).ringCatSheaf :=
    Proj.twistingSheaf P.quotientGrading (D₀ : ℤ)
  refine ⟨PresheafOfModules.homMk (M₁ := FPush.val) (M₂ := TMod.val)
    { app := fun W ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨frobRetractFun P hX Λ hΛ_mul W.unop s,
            frobRetractFun_isLocallyFraction P hX Λ hΛ_mul hΛ_grad W.unop s⟩
          map_zero' := Proj.twistingSheaf.ext (frobRetractFun_zero P hX Λ hΛ_mul W.unop)
          map_add' := fun s₁ s₂ ↦
            Proj.twistingSheaf.ext (frobRetractFun_add P hX Λ hΛ_mul W.unop s₁ s₂) }
      naturality := fun W₁ W₂ h ↦ by
        ext s
        exact Proj.twistingSheaf.ext (frobRetractFun_res P hX Λ hΛ_mul h.unop s) }
    fun W a s ↦ Proj.twistingSheaf.ext (frobRetractFun_smul P hX Λ hΛ_mul W.unop a s)⟩

private lemma projFrobeniusRetractHom_app_apply {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀))
    (W : (Proj P.quotientGrading).Opens)
    (s : Γ(Proj P.quotientGrading, ((Proj P.quotientGrading).frobenius p hX) ⁻¹ᵁ W))
    (x : W) :
    ((projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad).app W s).1 x =
      frobRetractFun P hX Λ hΛ_mul W s x :=
  rfl

private def schemeUnitToPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private lemma schemeUnitToPushforward_comp_eq {X₁ X₂ Y : Scheme.{u}}
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) {M : Y.Modules}
    (φ₁ : (Scheme.Modules.pushforward f₁).obj (𝟙_ X₁.Modules) ⟶ M)
    (φ₂ : (Scheme.Modules.pushforward f₂).obj (𝟙_ X₂.Modules) ⟶ M)
    (h : ∀ (W : Y.Opens) (a : Γ(Y, W)), φ₁.app W (f₁.app W a) = φ₂.app W (f₂.app W a)) :
    schemeUnitToPushforward f₁ ≫ φ₁ = schemeUnitToPushforward f₂ ≫ φ₂ := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  let a' : Y.ringCatSheaf.obj.obj (op W) := a
  have h₁ : (SheafOfModules.unitToPushforwardObjUnit f₁.toRingCatSheafHom).val.app (op W) a' =
      f₁.app W a :=
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply f₁.toRingCatSheafHom
      (X := op W) a').trans rfl
  have h₂ : (SheafOfModules.unitToPushforwardObjUnit f₂.toRingCatSheafHom).val.app (op W) a' =
      f₂.app W a :=
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply f₂.toRingCatSheafHom
      (X := op W) a').trans rfl
  change φ₁.app W
      ((SheafOfModules.unitToPushforwardObjUnit f₁.toRingCatSheafHom).val.app (op W) a') =
    φ₂.app W ((SheafOfModules.unitToPushforwardObjUnit f₂.toRingCatSheafHom).val.app (op W) a')
  exact (congrArg (φ₁.app W) h₁).trans ((h W a).trans (congrArg (φ₂.app W) h₂).symm)

private lemma exists_factor_of_schemeUnitToPushforward_eq {X : Scheme.{u}}
    (i F : X ⟶ X) (hi : i = 𝟙 X) {M : X.Modules}
    (ψ : (Scheme.Modules.pushforward F).obj (𝟙_ X.Modules) ⟶ M)
    (μ : (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules) ⟶ M)
    (h : schemeUnitToPushforward F ≫ ψ = schemeUnitToPushforward i ≫ μ) :
    ∃ f₁ : (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules) ⟶
        (Scheme.Modules.pushforward F).obj (𝟙_ X.Modules),
      μ = f₁ ≫ ψ := by
  have _ : IsIso (schemeUnitToPushforward i) := by
    subst hi
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro W
    exact (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  refine ⟨inv (schemeUnitToPushforward i) ≫ schemeUnitToPushforward F, ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp]
  exact h.symm

private lemma projFrobeniusRetractHom_app_frobenius {p : ℕ} [hp : Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} {g : A} (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_one : Λ 1 = Ideal.Quotient.mk P.toIdeal g)
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀))
    (W : (Proj P.quotientGrading).Opens) (a : Γ(Proj P.quotientGrading, W)) (x : W) :
    ((projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad).app W
      (((Proj P.quotientGrading).frobenius p hX).app W a)).1 x =
    (a.1 x).val * Localization.mk (Ideal.Quotient.mk P.toIdeal g) 1 := by
  let xp : ProjectiveSpectrum P.quotientGrading := x.1
  refine (projFrobeniusRetractHom_app_apply P hX Λ hΛ_mul hΛ_grad W _ x).trans ?_
  unfold frobRetractFun
  have hpow : frobToOrig P hX W
      (((Proj P.quotientGrading).frobenius p hX).app W a) = a ^ p :=
    frobenius_toOrig_app hX W a
  refine (congrArg (fun u : Γ(Proj P.quotientGrading, W) ↦
    frobStalkMap hp.out.one_le Λ hΛ_mul xp (u.1 x)) hpow).trans ?_
  have h1 : (a ^ p).1 x = (a.1 x) ^ p * 1 := by
    change (a.1 x) ^ p = (a.1 x) ^ p * 1
    rw [mul_one]
  refine (congrArg (frobStalkMap hp.out.one_le Λ hΛ_mul xp) h1).trans ?_
  refine (frobStalkMap_pow_mul hp.out.one_le Λ hΛ_mul xp (a.1 x) 1).trans ?_
  refine congrArg ((a.1 x).val * ·) ?_
  exact (frobStalkMap_one hp.out.one_le Λ hΛ_mul xp).trans
    (congrArg (fun r ↦ Localization.mk r (1 : xp.asHomogeneousIdeal.toIdeal.primeCompl)) hΛ_one)

private lemma projQuotientMap_refl (P : HomogeneousIdeal 𝒜) :
    projQuotientMap (le_refl P) = 𝟙 (Proj P.quotientGrading) := by
  have hq : quotientGradedHom (le_refl P) = GradedRingHom.id P.quotientGrading := by
    ext s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    rfl
  exact (Proj.map_congr hq _ _).trans (Proj.map_id (𝒜 := P.quotientGrading))

private lemma cyclicStepMulHom_app_id
    (P : HomogeneousIdeal 𝒜) {D₀ : ℕ} {g : A} (hg : g ∈ 𝒜 D₀)
    (hcolon : ∀ f : A, f * g ∈ P.toIdeal ↔ f ∈ P.toIdeal)
    (W : (Proj P.quotientGrading).Opens) (a : Γ(Proj P.quotientGrading, W)) (x : W) :
    ((cyclicStepMulHom (le_refl P) hg hcolon).app W
      ((projQuotientMap (le_refl P)).app W a)).1 x =
    (a.1 x).val * Localization.mk (Ideal.Quotient.mk P.toIdeal g) 1 := by
  let iP := projQuotientMap (le_refl P)
  have hiP_id : iP = 𝟙 (Proj P.quotientGrading) := projQuotientMap_refl P
  let xp : ProjectiveSpectrum P.quotientGrading := x.1
  have hix : projQuotientComap (le_refl P) xp = xp := by
    change iP x.1 = x.1; rw [hiP_id]; rfl
  have h1 : ∀ (q : ProjectiveSpectrum P.quotientGrading) (hqW : q ∈ W)
      (hq : projQuotientComap (le_refl P) xp = q),
      ((cyclicStepMulHom (le_refl P) hg hcolon).app W (iP.app W a)).1 ⟨q, hqW⟩ =
        (a.1 ⟨q, hqW⟩).val * Localization.mk (Ideal.Quotient.mk P.toIdeal g) 1 := by
    rintro _ hqW rfl
    refine (cyclicStepMulHom_app_apply_range (le_refl P) hg hcolon W
      (iP.app W a) xp hqW).trans ?_
    have happ : (iP.app W a).1 ⟨xp, hqW⟩ =
        HomogeneousLocalization.map (quotientGradedHom (le_refl P))
          (P := (projQuotientComap (le_refl P) xp).asHomogeneousIdeal.toIdeal.primeCompl)
          (Q := xp.asHomogeneousIdeal.toIdeal.primeCompl) (fun _ h ↦ h)
          (a.1 ⟨projQuotientComap (le_refl P) xp, hqW⟩) * 1 := by
      rw [mul_one]
      exact projQuotientMap_app_apply (le_refl P) W a xp hqW
    refine (congrArg (cyclicStepStalkMul (le_refl P) hcolon xp) happ).trans ?_
    refine (cyclicStepStalkMul_mul (le_refl P) hcolon xp
      (a.1 ⟨projQuotientComap (le_refl P) xp, hqW⟩) 1).trans ?_
    refine congrArg (_ * ·) ?_
    have h1_mk : (1 : HomogeneousLocalization P.quotientGrading
        xp.asHomogeneousIdeal.toIdeal.primeCompl) =
        HomogeneousLocalization.mk ⟨0, ⟨1, SetLike.one_mem_graded _⟩,
          ⟨1, SetLike.one_mem_graded _⟩,
          xp.asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩ := rfl
    refine (congrArg (cyclicStepStalkMul (le_refl P) hcolon xp) h1_mk).trans ?_
    have hmk1 := cyclicStepStalkMul_mk (le_refl P) (g := g) hcolon xp 1 1
      (by simpa only [map_one] using SetLike.one_mem_graded P.quotientGrading)
      (by simpa only [map_one] using SetLike.one_mem_graded P.quotientGrading)
      (by simpa only [map_one] using xp.asHomogeneousIdeal.toIdeal.primeCompl.one_mem)
    have hmk2 : cyclicStepStalkMul (le_refl P) hcolon xp
        (HomogeneousLocalization.mk ⟨0, ⟨1, SetLike.one_mem_graded _⟩,
          ⟨1, SetLike.one_mem_graded _⟩,
          xp.asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩) =
        Localization.mk (Ideal.Quotient.mk P.toIdeal g)
          ⟨1, (projQuotientComap (le_refl P) xp).asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩ :=
      by simpa only [mul_one, map_one] using hmk1
    exact hmk2.trans (congrArg (Localization.mk _) (Subtype.ext rfl))
  exact h1 xp x.2 hix

private lemma projFrobeniusRetractHom_comp_unit {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} {g : A} (hg : g ∈ 𝒜 D₀)
    (hcolon : ∀ f : A, f * g ∈ P.toIdeal ↔ f ∈ P.toIdeal)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_one : Λ 1 = Ideal.Quotient.mk P.toIdeal g)
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀)) :
    schemeUnitToPushforward ((Proj P.quotientGrading).frobenius p hX) ≫
      projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad =
    schemeUnitToPushforward (projQuotientMap (le_refl P)) ≫
      cyclicStepMulHom (le_refl P) hg hcolon := by
  refine schemeUnitToPushforward_comp_eq _ _ _ _ fun W a ↦ ?_
  apply Proj.twistingSheaf.ext
  intro x
  exact (projFrobeniusRetractHom_app_frobenius P hX Λ hΛ_one hΛ_mul hΛ_grad W a x).trans
    (cyclicStepMulHom_app_id P hg hcolon W a x).symm

private lemma subsingleton_cohomology_X₂_of_factor {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {M : X.Modules} (f₁ : S.X₁ ⟶ M) (f₂ : M ⟶ S.X₂) (hf : S.f = f₁ ≫ f₂) (q : ℕ)
    (hM : Subsingleton (Cohomology M q)) (h₃ : Subsingleton (Cohomology S.X₃ q)) :
    Subsingleton (Cohomology S.X₂ q) := by
  refine (subsingleton_iff_forall_eq (0 : Cohomology S.X₂ q)).mpr fun x ↦ ?_
  have hgx : cohomologyMap S.g q x = 0 := Subsingleton.elim _ _
  obtain ⟨y, rfl⟩ := (Scheme.Modules.exact_cohomologyMap_cohomologyMap hS q x).mp hgx
  have hcomp : cohomologyMap S.f q y = cohomologyMap f₂ q (cohomologyMap f₁ q y) := by
    rw [hf]
    have h := (cohomologyFunctor X q).map_comp f₁ f₂
    rw [Scheme.Modules.cohomologyFunctor_map, Scheme.Modules.cohomologyFunctor_map,
      Scheme.Modules.cohomologyFunctor_map] at h
    exact ConcreteCategory.congr_hom h y
  rw [hcomp, Subsingleton.elim (cohomologyMap f₁ q y) 0, map_zero]

private lemma subsingleton_cohomology_tensorRight_of_factor {X : Scheme.{u}}
    {A B C M : X.Modules} (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (f₁ : A ⟶ M) (f₂ : M ⟶ B) (hf : f = f₁ ≫ f₂)
    (L₁ L₂ : X.Modules) [L₁.IsLocallyFree] [L₁.IsFiniteType]
    [L₂.IsLocallyFree] [L₂.IsFiniteType] (q : ℕ)
    (hM : Subsingleton (Cohomology ((M ⊗ L₁) ⊗ L₂) q))
    (hC : Subsingleton (Cohomology ((C ⊗ L₁) ⊗ L₂) q)) :
    Subsingleton (Cohomology ((B ⊗ L₁) ⊗ L₂) q) := by
  have hS' := Scheme.Modules.shortExact_map_tensorRight L₂
    (Scheme.Modules.shortExact_map_tensorRight L₁ hS)
  have hfac' : (((ShortComplex.mk f g hfg).map (tensorRight L₁)).map (tensorRight L₂)).f =
      ((f₁ ▷ L₁) ▷ L₂) ≫ ((f₂ ▷ L₁) ▷ L₂) := by
    change ((f ▷ L₁) ▷ L₂) = _
    rw [hf, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight]
  exact subsingleton_cohomology_X₂_of_factor hS' _ _ hfac' q hM hC

private lemma cyclicStepMulHom_factor_frobenius {p : ℕ} [Fact p.Prime]
    (P : HomogeneousIdeal 𝒜) (hX : (p : Γ(Proj P.quotientGrading, ⊤)) = 0)
    {D₀ : ℕ} {g : A} (hg : g ∈ 𝒜 D₀)
    (hcolon : ∀ f : A, f * g ∈ P.toIdeal ↔ f ∈ P.toIdeal)
    (Λ : (A ⧸ P.toIdeal) →+ (A ⧸ P.toIdeal))
    (hΛ_one : Λ 1 = Ideal.Quotient.mk P.toIdeal g)
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀)) :
    ∃ f₁ : (Scheme.Modules.pushforward (projQuotientMap (le_refl P))).obj
        (𝟙_ (Proj P.quotientGrading).Modules) ⟶
        (Scheme.Modules.pushforward ((Proj P.quotientGrading).frobenius p hX)).obj
          (𝟙_ (Proj P.quotientGrading).Modules),
      cyclicStepMulHom (le_refl P) hg hcolon =
        f₁ ≫ projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad :=
  exists_factor_of_schemeUnitToPushforward_eq
    (projQuotientMap (le_refl P))
    ((Proj P.quotientGrading).frobenius p hX)
    (projQuotientMap_refl P)
    (projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad)
    (cyclicStepMulHom (le_refl P) hg hcolon)
    (projFrobeniusRetractHom_comp_unit P hX hg hcolon Λ hΛ_one hΛ_mul hΛ_grad)

end GradedRetractionHelpers

private lemma fujita_frobenius_step_vanish_X₃
    {κ : Type u} [Field κ] {N : ℕ}
    {P L' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)}
    (hPL' : P ≤ L') (D₀ : ℕ) (m : ℤ)
    (G : InvertibleSheaf (Proj P.quotientGrading)) (hG : G.IsGloballyGenerated) (q : ℕ)
    (hZ : ∀ (G' : InvertibleSheaf (Proj L'.quotientGrading)), G'.IsGloballyGenerated →
      Subsingleton (Cohomology (Proj.twistingSheaf L'.quotientGrading m ⊗ G'.obj) q)) :
    Subsingleton (Cohomology
      (((Scheme.Modules.pushforward (projQuotientMap hPL')).obj
        (Proj.twistingSheaf L'.quotientGrading (D₀ : ℤ)) ⊗
        (projQuotientTwistingInvertible P (m - (D₀ : ℤ))).obj) ⊗ G.obj) q) := by
  let X := Proj P.quotientGrading
  let iZ := projQuotientMap hPL'
  have _ : IsClosedImmersion iZ := isClosedImmersion_projQuotientMap hPL'
  let Ome : InvertibleSheaf X := projQuotientTwistingInvertible P (m - (D₀ : ℤ))
  let OmeFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj Ome
  let GFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj G
  obtain ⟨ePullZ⟩ := nonempty_projQuotientMap_pullback_twistingSheafIso hPL' (m - (D₀ : ℤ))
  obtain ⟨eTenZ⟩ := nonempty_projQuotientTwisting_tensorIso L' (D₀ : ℤ) (m - (D₀ : ℤ))
  let eZ_me : ((FiniteLocallyFreeSheaf.pullback iZ).obj OmeFLF).obj ≅
      Proj.twistingSheaf L'.quotientGrading (m - (D₀ : ℤ)) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ OmeFLF) ≪≫ ePullZ
  let eZ_G : ((FiniteLocallyFreeSheaf.pullback iZ).obj GFLF).obj ≅
      ((InvertibleSheaf.pullback iZ).obj G).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ GFLF)
  let eZ_add : Proj.twistingSheaf L'.quotientGrading (D₀ : ℤ) ⊗
        Proj.twistingSheaf L'.quotientGrading (m - (D₀ : ℤ)) ≅
      Proj.twistingSheaf L'.quotientGrading m :=
    eTenZ ≪≫ eqToIso (by congr 1; omega)
  let e1Z : (Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading (D₀ : ℤ)) ⊗ Ome.obj ≅
      (Scheme.Modules.pushforward iZ).obj (Proj.twistingSheaf L'.quotientGrading m) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ OmeFLF).app _ ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eZ_me ≪≫ eZ_add)
  let e2Z : ((Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading (D₀ : ℤ)) ⊗ Ome.obj) ⊗ G.obj ≅
      (Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading m ⊗
          ((InvertibleSheaf.pullback iZ).obj G).obj) :=
    whiskerRightIso e1Z G.obj ≪≫ β_ _ _ ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ GFLF).app _ ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eZ_G)
  rw [fujita_subsingleton_cohomology_congr e2Z q]
  exact (cohomologyPushforwardIso iZ _ q).addCommGroupIsoToAddEquiv.toEquiv
    |>.subsingleton_congr.mpr (hZ _ (hG.pullback iZ))

private lemma fujita_frobenius_step_vanish_frobenius
    {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (D₀ : ℕ) (m : ℤ) (G : InvertibleSheaf (Proj P.quotientGrading)) (q : ℕ)
    (U : ULift.{u} (Fin (N + 1)) → (Proj P.quotientGrading).Opens)
    (hU_aff : ∀ j, IsAffineOpen (U j)) (hU_cov : ⨆ j, U j = ⊤)
    (hFp : Subsingleton (Cohomology
      (Proj.twistingSheaf P.quotientGrading ((p : ℤ) * (m - (D₀ : ℤ))) ⊗
        (G.npow p).obj) q)) :
    Subsingleton (Cohomology
      (((Scheme.Modules.pushforward
          ((Proj P.quotientGrading).frobenius p (cast_prime_eq_zero_proj P))).obj
          (𝟙_ (Proj P.quotientGrading).Modules) ⊗
        (projQuotientTwistingInvertible P (m - (D₀ : ℤ))).obj) ⊗ G.obj) q) := by
  let X := Proj P.quotientGrading
  let hX : (p : Γ(X, ⊤)) = 0 := cast_prime_eq_zero_proj P
  let F := X.frobenius p hX
  have _ : IsAffineHom F := ⟨fun V hV ↦ by dsimp only [F]; rw [Scheme.frobenius_preimage]; exact hV⟩
  have _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of κ))]; infer_instance
  let Ome : InvertibleSheaf X := projQuotientTwistingInvertible P (m - (D₀ : ℤ))
  let OmeFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj Ome
  let GFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj G
  have hF_Ome : LineBundleClass.mk ((InvertibleSheaf.pullback F).obj Ome) =
      LineBundleClass.mk (projQuotientTwistingInvertible P ((p : ℤ) * (m - (D₀ : ℤ)))) := by
    rw [← LineBundleClass.pullback_mk,
      PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
      projQuotientTwistingInvertible_mk_zpow P (m - (D₀ : ℤ)),
      projQuotientTwistingInvertible_mk_zpow P ((p : ℤ) * (m - (D₀ : ℤ))),
      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hF_G : LineBundleClass.mk ((InvertibleSheaf.pullback F).obj G) =
      LineBundleClass.mk (G.npow p) := by
    rw [← LineBundleClass.pullback_mk,
      PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius, InvertibleSheaf.mk_npow]
  obtain ⟨eF_Ome⟩ := LineBundleClass.mk_eq_mk_iff.mp hF_Ome
  obtain ⟨eF_G⟩ := LineBundleClass.mk_eq_mk_iff.mp hF_G
  let eFOmeObj : ((FiniteLocallyFreeSheaf.pullback F).obj OmeFLF).obj ≅
      Proj.twistingSheaf P.quotientGrading ((p : ℤ) * (m - (D₀ : ℤ))) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj F OmeFLF) ≪≫ eF_Ome
  let eFGObj : ((FiniteLocallyFreeSheaf.pullback F).obj GFLF).obj ≅ (G.npow p).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj F GFLF) ≪≫ eF_G
  let e1F : (Scheme.Modules.pushforward F).obj (𝟙_ X.Modules) ⊗ Ome.obj ≅
      (Scheme.Modules.pushforward F).obj
        (Proj.twistingSheaf P.quotientGrading ((p : ℤ) * (m - (D₀ : ℤ)))) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso F OmeFLF).app _ ≪≫
      (Scheme.Modules.pushforward F).mapIso (ρ_ _ ≪≫ eFOmeObj)
  let e2F : ((Scheme.Modules.pushforward F).obj (𝟙_ X.Modules) ⊗ Ome.obj) ⊗ G.obj ≅
      (Scheme.Modules.pushforward F).obj
        (Proj.twistingSheaf P.quotientGrading ((p : ℤ) * (m - (D₀ : ℤ))) ⊗
          (G.npow p).obj) :=
    whiskerRightIso e1F G.obj ≪≫ β_ _ _ ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso F GFLF).app _ ≪≫
      (Scheme.Modules.pushforward F).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eFGObj)
  have _ : (Proj.twistingSheaf P.quotientGrading
      ((p : ℤ) * (m - (D₀ : ℤ)))).IsQuasicoherent :=
    isQuasicoherent_invertibleObjFV
      (projQuotientTwistingInvertible P ((p : ℤ) * (m - (D₀ : ℤ))))
  have _ : (G.npow p).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (G.npow p)
  rw [fujita_subsingleton_cohomology_congr e2F q]
  exact (F.cohomologyPushforwardIsoOfIsAffineHom
    U hU_aff hU_cov _ q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hFp

private lemma fujita_frobenius_step
    {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {N : ℕ}
    {P L' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)}
    (hPL' : P ≤ L') {D₀ : ℕ} {g : MvPolynomial (Fin (N + 1)) κ}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ D₀)
    (hL' : L'.toIdeal = P.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : MvPolynomial (Fin (N + 1)) κ, f * g ∈ P.toIdeal ↔ f ∈ P.toIdeal)
    (Λ : (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal) →+
      (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal))
    (hΛ_one : Λ 1 = Ideal.Quotient.mk P.toIdeal g)
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀))
    (m : ℤ) (G : InvertibleSheaf (Proj P.quotientGrading)) (hG : G.IsGloballyGenerated)
    (q : ℕ)
    (hZ : ∀ (G' : InvertibleSheaf (Proj L'.quotientGrading)), G'.IsGloballyGenerated →
      Subsingleton (Cohomology (Proj.twistingSheaf L'.quotientGrading m ⊗ G'.obj) q))
    (hFp : Subsingleton (Cohomology
      (Proj.twistingSheaf P.quotientGrading ((p : ℤ) * (m - (D₀ : ℤ))) ⊗
        (G.npow p).obj) q)) :
    Subsingleton (Cohomology (Proj.twistingSheaf P.quotientGrading m ⊗ G.obj) q) := by
  let X := Proj P.quotientGrading
  let hX : (p : Γ(X, ⊤)) = 0 := cast_prime_eq_zero_proj P
  obtain ⟨f₁, hfac⟩ := cyclicStepMulHom_factor_frobenius P hX hg hcolon Λ hΛ_one hΛ_mul hΛ_grad
  let U : ULift.{u} (Fin (N + 1)) → X.Opens := fun j ↦
    Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X j.down))
  have hU_aff : ∀ j, IsAffineOpen (U j) := fun j ↦
    Proj.isAffineOpen_basicOpen P.quotientGrading _ (P.mk_X_mem_quotientGrading j.down) Nat.one_pos
  have hU_cov : ⨆ j, U j = ⊤ := iSup_basicOpen_ulift_eq_top P
  have hS := cyclicStep_shortExact (le_refl P) hPL' hg hL' hcolon
  let Ome : InvertibleSheaf X := projQuotientTwistingInvertible P (m - (D₀ : ℤ))
  have _ : Ome.obj.IsLocallyFree := isLocallyFree_invertibleObjFV Ome
  have _ : Ome.obj.IsFiniteType := isFiniteType_invertibleObjFV Ome
  have _ : G.obj.IsLocallyFree := isLocallyFree_invertibleObjFV G
  have _ : G.obj.IsFiniteType := isFiniteType_invertibleObjFV G
  have h3_van := fujita_frobenius_step_vanish_X₃ hPL' D₀ m G hG q hZ
  have hF_van := fujita_frobenius_step_vanish_frobenius P D₀ m G q U hU_aff hU_cov hFp
  have h2_van := subsingleton_cohomology_tensorRight_of_factor _ _ _ hS f₁
    (projFrobeniusRetractHom P hX Λ hΛ_mul hΛ_grad) hfac Ome.obj G.obj q hF_van h3_van
  obtain ⟨eTenP⟩ := nonempty_projQuotientTwisting_tensorIso P (D₀ : ℤ) (m - (D₀ : ℤ))
  let eMid : (Proj.twistingSheaf P.quotientGrading (D₀ : ℤ) ⊗ Ome.obj) ⊗ G.obj ≅
      Proj.twistingSheaf P.quotientGrading m ⊗ G.obj :=
    whiskerRightIso (eTenP ≪≫ eqToIso (by congr 1; omega)) G.obj
  exact (fujita_subsingleton_cohomology_congr eMid q).mp h2_van

/-- **Characteristic-independent Fujita vanishing bound from a graded Frobenius retraction**:
over a field `κ` of prime characteristic `p`, given a homogeneous ideal `P` in `κ[X₀, …, X_N]`,
a non-zero-divisor `g ∈ κ[X]_{D₀}` mod `P`, `L' = P ⊔ ⟨g⟩`, and `Λ : S →+ S` with `Λ 1 = g`,
`Λ (a^p * b) = a * Λ b`, and `Λ (S_{p k}) ⊆ S_{k + D₀}`, if `Proj L'` satisfies
Fujita vanishing for `m ≥ M_Z`, then `Proj P` satisfies Fujita vanishing for
`m ≥ max M_Z (2 * D₀ + 1)` — a bound independent of `p`. -/
theorem fujita_vanishing_of_graded_frobenius_retraction
    {κ : Type u} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] {N : ℕ}
    {P L' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)}
    (hPL' : P ≤ L') {D₀ : ℕ} {g : MvPolynomial (Fin (N + 1)) κ}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ D₀)
    (hL' : L'.toIdeal = P.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : MvPolynomial (Fin (N + 1)) κ, f * g ∈ P.toIdeal ↔ f ∈ P.toIdeal)
    (Λ : (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal) →+
      (MvPolynomial (Fin (N + 1)) κ ⧸ P.toIdeal))
    (hΛ_one : Λ 1 = Ideal.Quotient.mk P.toIdeal g)
    (hΛ_mul : ∀ a b, Λ (a ^ p * b) = a * Λ b)
    (hΛ_grad : ∀ (k : ℕ) (b), b ∈ P.quotientGrading (p * k) →
      Λ b ∈ P.quotientGrading (k + D₀))
    (M_Z : ℤ)
    (hZ : ∀ m : ℤ, M_Z ≤ m → ∀ (G : InvertibleSheaf (Proj L'.quotientGrading)),
      G.IsGloballyGenerated → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (Proj.twistingSheaf L'.quotientGrading m ⊗ G.obj) q)) :
    ∀ m : ℤ, max M_Z (2 * (D₀ : ℤ) + 1) ≤ m →
      ∀ (G : InvertibleSheaf (Proj P.quotientGrading)), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology (Proj.twistingSheaf P.quotientGrading m ⊗ G.obj) q) := by
  let X := Proj P.quotientGrading
  let O1 : InvertibleSheaf X := projQuotientTwistingInvertible P 1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of κ))
  have hO1_amp : O1.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff]
    exact Proj.isAmple_twistingSheaf
      (fun j : ULift.{u} (Fin (N + 1)) ↦ Ideal.Quotient.mk P.toIdeal (MvPolynomial.X j.down))
      (fun j ↦ P.mk_X_mem_quotientGrading j.down)
      (iSup_basicOpen_ulift_eq_top P) Nat.one_pos
  have _ : IsLocallyNoetherian X := by
    have _ : IsLocallyNoetherian (Spec (.of κ)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of κ))
  obtain ⟨m_p, hm_p⟩ := fujita_vanishing_globallyGenerated_of_charP (k := κ) (p := p) (X := X)
    O1 hO1_amp (𝟙_ X.Modules)
  have hcharP : ∀ m : ℤ, m_p ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (Proj.twistingSheaf P.quotientGrading m ⊗ G.obj) q) := by
    intro m hm G hG q hq
    obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp (projQuotientTwistingInvertible_mk_zpow P m)
    let eIso : (𝟙_ X.Modules ⊗ (O1.zpow m).obj) ⊗ G.obj ≅
        Proj.twistingSheaf P.quotientGrading m ⊗ G.obj :=
      whiskerRightIso (λ_ _ ≪≫ em.symm) G.obj
    exact (fujita_subsingleton_cohomology_congr eIso q).mp (hm_p m hm G hG q hq)
  have hdesc : ∀ (r : ℕ) (m : ℤ),
      max M_Z (2 * (D₀ : ℤ) + 1) ≤ m → m_p - (r : ℤ) ≤ m →
      ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology (Proj.twistingSheaf P.quotientGrading m ⊗ G.obj) q) := by
    intro r
    induction r with
    | zero =>
      intro m _ hmp G hG q hq
      exact hcharP m (by omega) G hG q hq
    | succ r ih =>
      intro m hm hmp G hG q hq
      have hm_Z : M_Z ≤ m := le_trans (le_max_left _ _) hm
      have hm_D : 2 * (D₀ : ℤ) + 1 ≤ m := le_trans (le_max_right _ _) hm
      have hpm_gt : m + 1 ≤ (p : ℤ) * (m - (D₀ : ℤ)) := by
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
        have hpos : (0 : ℤ) ≤ m - (D₀ : ℤ) := by omega
        have hmul : 2 * (m - (D₀ : ℤ)) ≤ (p : ℤ) * (m - (D₀ : ℤ)) :=
          mul_le_mul_of_nonneg_right hp2 hpos
        omega
      have hG_p : (G.npow p).IsGloballyGenerated := by
        rw [← LineBundleClass.isGloballyGenerated_mk_iff, InvertibleSheaf.mk_npow]
        exact (LineBundleClass.isGloballyGenerated_mk_iff.mpr hG).pow p
      refine fujita_frobenius_step hPL' hg hL' hcolon Λ hΛ_one hΛ_mul hΛ_grad m G hG q
        (fun G' hG' ↦ hZ m hm_Z G' hG' q hq) ?_
      exact ih ((p : ℤ) * (m - (D₀ : ℤ))) (by omega) (by omega)
        (G.npow p) hG_p q hq
  intro m hm G hG q hq
  exact hdesc (m_p - m).toNat m hm (by omega) G hG q hq

end

end AlgebraicGeometry
