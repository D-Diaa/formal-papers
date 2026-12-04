module

public import PaperLib.AlgebraicGeometry.Cohomology.ClosedProjIso
public import PaperLib.AlgebraicGeometry.Cohomology.FujitaDevissage
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor

import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Cyclic-Step Exact Sequences on `Proj` of Graded Quotients

Given homogeneous ideals `L ≤ C` in an `ℕ`-graded algebra `𝒜` over `R`, a homogeneous element
`g ∈ 𝒜 e`, `L' = L ⊔ ⟨g⟩`, and `(L : g) = C` (`∀ f, f * g ∈ L ↔ f ∈ C`), this module builds
the multiplication morphism on `X := Proj L.quotientGrading`,
`μ_g : (i_C)_* 𝒪_{Proj C} ⟶ 𝒪_X(e)`,
proves exactness of the cyclic-step short exact sequence
`0 ⟶ (i_C)_* 𝒪_{Proj C} → 𝒪_X(e) → (i_Z)_* 𝒪_Z(e) ⟶ 0`,
and deduces transfer of Fujita vanishing at degree `m` for polynomial quotients
(`AlgebraicGeometry.fujita_vanishing_at_deg_of_cyclic_step`).

## Main declarations

* `AlgebraicGeometry.cyclicStepMulHom`
* `AlgebraicGeometry.cyclicStep_shortExact`
* `AlgebraicGeometry.fujita_vanishing_at_deg_of_cyclic_step`
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open HomogeneousLocalization AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.GradedAlgebra (mem_quotientPiece_iff mk_mem_quotientPiece)

universe u

namespace AlgebraicGeometry

noncomputable section

section GradedQuotientHelpers

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

/-- The graded quotient homomorphism `A ⧸ L →+*ᵍ A ⧸ C` for homogeneous ideals `L ≤ C`. -/
@[expose]
def quotientGradedHom {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    L.quotientGrading →+*ᵍ C.quotientGrading where
  toRingHom := Ideal.quotientMap C.toIdeal (RingHom.id _) (by simpa using hLC)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff 𝒜 L.toIdeal).mp hx
    exact mk_mem_quotientPiece 𝒜 C.toIdeal hp

@[simp] theorem quotientGradedHom_mk {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (p : A) :
    quotientGradedHom hLC (Ideal.Quotient.mk L.toIdeal p) = Ideal.Quotient.mk C.toIdeal p := rfl

theorem quotientGradedHom_surjective {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    Function.Surjective (quotientGradedHom hLC) := fun y ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk L.toIdeal p, rfl⟩

theorem irrelevant_le_map_quotientGradedHom {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    HomogeneousIdeal.irrelevant C.quotientGrading ≤
      (HomogeneousIdeal.irrelevant L.quotientGrading).map (quotientGradedHom hLC) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientGradedHom_surjective hLC)

/-- The closed immersion `Proj (A ⧸ C) ⟶ Proj (A ⧸ L)` induced by `L ≤ C`. -/
@[expose]
def projQuotientMap {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    Proj C.quotientGrading ⟶ Proj L.quotientGrading :=
  Proj.map (quotientGradedHom hLC) (irrelevant_le_map_quotientGradedHom hLC)

/-- The underlying continuous map on `ProjectiveSpectrum` induced by `L ≤ C`. -/
abbrev projQuotientComap {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    (y : ProjectiveSpectrum C.quotientGrading) : ProjectiveSpectrum L.quotientGrading :=
  ProjectiveSpectrum.comap (quotientGradedHom hLC) (irrelevant_le_map_quotientGradedHom hLC) y

theorem isClosedImmersion_projQuotientMap {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    IsClosedImmersion (projQuotientMap hLC) :=
  Proj.isClosedImmersion_map (quotientGradedHom hLC) (irrelevant_le_map_quotientGradedHom hLC)
    (quotientGradedHom_surjective hLC)

@[simp] theorem projQuotientMap_asHomogeneousIdeal {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    (y : ProjectiveSpectrum C.quotientGrading) :
    (projQuotientMap hLC y).asHomogeneousIdeal =
      y.asHomogeneousIdeal.comap (quotientGradedHom hLC) := rfl

private lemma projQuotientComap_injective {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    Function.Injective (projQuotientComap hLC) := by
  intro y₁ y₂ h; apply ProjectiveSpectrum.ext; apply HomogeneousIdeal.ext
  have h' := congrArg (fun x ↦ x.asHomogeneousIdeal.toIdeal) h
  change y₁.asHomogeneousIdeal.toIdeal.comap (quotientGradedHom hLC).toRingHom =
    y₂.asHomogeneousIdeal.toIdeal.comap (quotientGradedHom hLC).toRingHom at h'
  have hsurj : Function.Surjective (quotientGradedHom hLC).toRingHom :=
    quotientGradedHom_surjective hLC
  have hm := congrArg (Ideal.map (quotientGradedHom hLC).toRingHom) h'
  rwa [Ideal.map_comap_of_surjective _ hsurj, Ideal.map_comap_of_surjective _ hsurj] at hm

theorem projQuotientMap_injective {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) :
    Function.Injective (projQuotientMap hLC) :=
  projQuotientComap_injective hLC

private lemma mem_range_projQuotientMap_iff {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    (x : ProjectiveSpectrum L.quotientGrading) :
    x ∈ Set.range (projQuotientComap hLC) ↔
      C.toIdeal ≤ x.asHomogeneousIdeal.toIdeal.comap (Ideal.Quotient.mk L.toIdeal) := by
  constructor
  · rintro ⟨y, rfl⟩ c hc
    change Ideal.Quotient.mk C.toIdeal c ∈ y.asHomogeneousIdeal.toIdeal
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hc]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hC
    let qH : HomogeneousIdeal C.quotientGrading :=
      x.asHomogeneousIdeal.map (quotientGradedHom hLC)
    have hker : RingHom.ker (quotientGradedHom hLC).toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
      intro s hs
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact hC (Ideal.Quotient.eq_zero_iff_mem.mp hs)
    have hcomap : qH.toIdeal.comap (quotientGradedHom hLC).toRingHom =
        x.asHomogeneousIdeal.toIdeal :=
      (Ideal.comap_map_of_surjective _ (quotientGradedHom_surjective hLC) _).trans
        (sup_eq_left.mpr hker)
    have hq_prime : qH.toIdeal.IsPrime := by
      have _ := x.isPrime
      exact Ideal.map_isPrime_of_surjective (quotientGradedHom_surjective hLC) hker
    have hq_irr : ¬ HomogeneousIdeal.irrelevant C.quotientGrading ≤ qH := by
      intro hle
      apply x.not_irrelevant_le
      rw [HomogeneousIdeal.irrelevant_le]
      intro i hi a ha
      change a ∈ x.asHomogeneousIdeal.toIdeal
      rw [← hcomap]
      exact hle (HomogeneousIdeal.mem_irrelevant_of_mem C.quotientGrading hi
        ((quotientGradedHom hLC).map_mem ha))
    exact ⟨⟨qH, hq_prime, hq_irr⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

private lemma exists_homogeneous_mem_not_mem_of_not_mem_range {L C : HomogeneousIdeal 𝒜}
    (hLC : L ≤ C) {x : ProjectiveSpectrum L.quotientGrading}
    (hx : x ∉ Set.range (projQuotientComap hLC)) :
    ∃ (m : ℕ) (c : A), c ∈ 𝒜 m ∧ c ∈ C.toIdeal ∧
      Ideal.Quotient.mk L.toIdeal c ∉ x.asHomogeneousIdeal.toIdeal := by
  classical
  have hnot : ¬ C.toIdeal ≤ x.asHomogeneousIdeal.toIdeal.comap (Ideal.Quotient.mk L.toIdeal) :=
    fun h ↦ hx ((mem_range_projQuotientMap_iff hLC x).mpr h)
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨p, hpC, hp_not⟩ := hnot
  by_contra hall
  push Not at hall
  apply hp_not
  change Ideal.Quotient.mk L.toIdeal p ∈ x.asHomogeneousIdeal.toIdeal
  rw [← DirectSum.sum_support_decompose 𝒜 p, map_sum]
  refine Ideal.sum_mem _ fun m _ ↦ ?_
  exact hall m (DirectSum.decompose 𝒜 p m : A) (DirectSum.decompose 𝒜 p m).2
    (C.isHomogeneous.mem_iff.mp hpC m)

private lemma proj_mul_homogeneous {e k : ℕ} (h g : A) (hg : g ∈ 𝒜 e) :
    GradedRing.proj 𝒜 (k + e) (h * g) = GradedRing.proj 𝒜 k h * g := by
  classical
  have hsum : h * g =
      ∑ i ∈ (DirectSum.decompose 𝒜 h).support, (DirectSum.decompose 𝒜 h i : A) * g := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 h]
    rw [Finset.sum_mul]
  rw [hsum, map_sum]
  by_cases hk : k ∈ (DirectSum.decompose 𝒜 h).support
  · rw [Finset.sum_eq_single k]
    · have hmem : (DirectSum.decompose 𝒜 h k : A) * g ∈ 𝒜 (k + e) :=
        SetLike.mul_mem_graded (DirectSum.decompose 𝒜 h k).2 hg
      rw [GradedRing.proj_apply, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]
    · intro i _ hik
      have hmem : (DirectSum.decompose 𝒜 h i : A) * g ∈ 𝒜 (i + e) :=
        SetLike.mul_mem_graded (DirectSum.decompose 𝒜 h i).2 hg
      have hne : i + e ≠ k + e := fun h' ↦ hik (Nat.add_right_cancel h')
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem hne]
    · exact fun hnot ↦ absurd hk hnot
  · have hkz : GradedRing.proj 𝒜 k h = 0 := by
      rw [GradedRing.proj_apply]
      have : DirectSum.decompose 𝒜 h k = 0 := DFinsupp.notMem_support_iff.mp hk
      rw [this]; rfl
    rw [hkz, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := fun h' ↦ hk (h' ▸ hi)
    have hmem : (DirectSum.decompose 𝒜 h i : A) * g ∈ 𝒜 (i + e) :=
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 h i).2 hg
    have hne : i + e ≠ k + e := fun h' ↦ hik (Nat.add_right_cancel h')
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem hne]

end GradedQuotientHelpers

/-! ### Stalkwise Multiplication and the Cyclic-Step Short Exact Sequence -/

section CyclicStepSES

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

private lemma cyclicStep_stalkMul_wellDefined
    {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) {a₁ b₁ a₂ b₂ : A}
    (hb₁ : Ideal.Quotient.mk L.toIdeal b₁ ∈
      (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
    (hb₂ : Ideal.Quotient.mk L.toIdeal b₂ ∈
      (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
    (heq : (Localization.mk (Ideal.Quotient.mk C.toIdeal a₁)
        ⟨Ideal.Quotient.mk C.toIdeal b₁, hb₁⟩ :
        Localization.AtPrime y.asHomogeneousIdeal.toIdeal) =
      Localization.mk (Ideal.Quotient.mk C.toIdeal a₂)
        ⟨Ideal.Quotient.mk C.toIdeal b₂, hb₂⟩) :
    (Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a₁))
        ⟨Ideal.Quotient.mk L.toIdeal b₁, hb₁⟩ :
        Localization.AtPrime (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal) =
      Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a₂))
        ⟨Ideal.Quotient.mk L.toIdeal b₂, hb₂⟩ := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at heq ⊢
  obtain ⟨⟨tC, htC⟩, ht⟩ := heq
  obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective tC
  refine ⟨⟨Ideal.Quotient.mk L.toIdeal t₀, htC⟩, ?_⟩
  change Ideal.Quotient.mk L.toIdeal (t₀ * (b₂ * (g * a₁))) =
    Ideal.Quotient.mk L.toIdeal (t₀ * (b₁ * (g * a₂)))
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have htC' : t₀ * (b₂ * a₁ - b₁ * a₂) ∈ C.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_mul, map_mul,
      mul_sub, sub_eq_zero]
    exact ht
  have hmul : t₀ * (b₂ * a₁ - b₁ * a₂) * g ∈ L.toIdeal := (hcolon _).mpr htC'
  have hring : t₀ * (b₂ * (g * a₁)) - t₀ * (b₁ * (g * a₂)) =
      t₀ * (b₂ * a₁ - b₁ * a₂) * g := by ring
  rwa [hring]

private def cyclicStepStalkMulFun {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading)
    (u : HomogeneousLocalization C.quotientGrading y.asHomogeneousIdeal.toIdeal.primeCompl) :
    ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading
      (projQuotientComap hLC y) :=
  Quotient.liftOn' u
    (fun z ↦
      let a₀ := (Ideal.Quotient.mk_surjective (z.num : A ⧸ C.toIdeal)).choose
      let b₀ := (Ideal.Quotient.mk_surjective (z.den : A ⧸ C.toIdeal)).choose
      have hb₀ : Ideal.Quotient.mk L.toIdeal b₀ ∈
          (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl := by
        change Ideal.Quotient.mk C.toIdeal b₀ ∉ y.asHomogeneousIdeal.toIdeal
        rw [(Ideal.Quotient.mk_surjective (z.den : A ⧸ C.toIdeal)).choose_spec]
        exact z.den_mem
      Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a₀))
        ⟨Ideal.Quotient.mk L.toIdeal b₀, hb₀⟩)
    (fun z₁ z₂ hz ↦ by
      dsimp only
      have ha₁ := (Ideal.Quotient.mk_surjective (z₁.num : A ⧸ C.toIdeal)).choose_spec
      have hb₁ := (Ideal.Quotient.mk_surjective (z₁.den : A ⧸ C.toIdeal)).choose_spec
      have ha₂ := (Ideal.Quotient.mk_surjective (z₂.num : A ⧸ C.toIdeal)).choose_spec
      have hb₂ := (Ideal.Quotient.mk_surjective (z₂.den : A ⧸ C.toIdeal)).choose_spec
      have hz_loc : (Localization.mk z₁.num.1 ⟨z₁.den.1, z₁.den_mem⟩ :
          Localization.AtPrime y.asHomogeneousIdeal.toIdeal) =
          Localization.mk z₂.num.1 ⟨z₂.den.1, z₂.den_mem⟩ := hz
      have hz' : (Localization.mk
          (Ideal.Quotient.mk C.toIdeal
            (Ideal.Quotient.mk_surjective (z₁.num : A ⧸ C.toIdeal)).choose)
          ⟨Ideal.Quotient.mk C.toIdeal
            (Ideal.Quotient.mk_surjective (z₁.den : A ⧸ C.toIdeal)).choose,
            by rw [hb₁]; exact z₁.den_mem⟩ :
          Localization.AtPrime y.asHomogeneousIdeal.toIdeal) =
        Localization.mk
          (Ideal.Quotient.mk C.toIdeal
            (Ideal.Quotient.mk_surjective (z₂.num : A ⧸ C.toIdeal)).choose)
          ⟨Ideal.Quotient.mk C.toIdeal
            (Ideal.Quotient.mk_surjective (z₂.den : A ⧸ C.toIdeal)).choose,
            by rw [hb₂]; exact z₂.den_mem⟩ := by
        simpa only [ha₁, hb₁, ha₂, hb₂] using hz_loc
      exact cyclicStep_stalkMul_wellDefined hLC hcolon y _ _ hz')

private lemma cyclicStepStalkMulFun_mk {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) {k : ℕ} (a b : A)
    (ha : Ideal.Quotient.mk C.toIdeal a ∈ C.quotientGrading k)
    (hb : Ideal.Quotient.mk C.toIdeal b ∈ C.quotientGrading k)
    (hbn : Ideal.Quotient.mk C.toIdeal b ∈ y.asHomogeneousIdeal.toIdeal.primeCompl) :
    cyclicStepStalkMulFun hLC hcolon y
        (HomogeneousLocalization.mk ⟨k, ⟨_, ha⟩, ⟨_, hb⟩, hbn⟩) =
      Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
        ⟨Ideal.Quotient.mk L.toIdeal b, hbn⟩ := by
  change Localization.mk _ _ = Localization.mk _ _
  refine cyclicStep_stalkMul_wellDefined hLC hcolon y _ hbn ?_
  simp only [(Ideal.Quotient.mk_surjective _).choose_spec]

private lemma cyclicStepStalkMulFun_zero {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) :
    cyclicStepStalkMulFun hLC hcolon y 0 = 0 := by
  have h1_mem : Ideal.Quotient.mk C.toIdeal 1 ∈ C.quotientGrading 0 := by
    rw [map_one]; exact SetLike.one_mem_graded C.quotientGrading
  have h1_not : Ideal.Quotient.mk C.toIdeal 1 ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [map_one]; exact y.asHomogeneousIdeal.toIdeal.primeCompl.one_mem
  have h0 : (0 : HomogeneousLocalization C.quotientGrading
      y.asHomogeneousIdeal.toIdeal.primeCompl) =
      HomogeneousLocalization.mk ⟨0, ⟨Ideal.Quotient.mk C.toIdeal 0, by simp⟩,
        ⟨Ideal.Quotient.mk C.toIdeal 1, h1_mem⟩, h1_not⟩ := rfl
  rw [h0, cyclicStepStalkMulFun_mk]
  simp [mul_zero, Localization.mk_zero]

private lemma cyclicStepStalkMulFun_add {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading)
    (u₁ u₂ : HomogeneousLocalization C.quotientGrading
      y.asHomogeneousIdeal.toIdeal.primeCompl) :
    cyclicStepStalkMulFun hLC hcolon y (u₁ + u₂) =
      cyclicStepStalkMulFun hLC hcolon y u₁ + cyclicStepStalkMulFun hLC hcolon y u₂ := by
  obtain ⟨z₁, rfl⟩ := HomogeneousLocalization.mk_surjective u₁
  obtain ⟨z₂, rfl⟩ := HomogeneousLocalization.mk_surjective u₂
  obtain ⟨a₁, ha₁, hza₁⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z₁.num.2
  obtain ⟨b₁, hb₁, hzb₁⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z₁.den.2
  obtain ⟨a₂, ha₂, hza₂⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z₂.num.2
  obtain ⟨b₂, hb₂, hzb₂⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z₂.den.2
  have hb₁_mem : Ideal.Quotient.mk C.toIdeal b₁ ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [hzb₁]; exact z₁.den_mem
  have hb₂_mem : Ideal.Quotient.mk C.toIdeal b₂ ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [hzb₂]; exact z₂.den_mem
  have hu₁ : HomogeneousLocalization.mk z₁ =
      HomogeneousLocalization.mk ⟨z₁.deg,
        ⟨Ideal.Quotient.mk C.toIdeal a₁, by rw [hza₁]; exact z₁.num.2⟩,
        ⟨Ideal.Quotient.mk C.toIdeal b₁, by rw [hzb₁]; exact z₁.den.2⟩, hb₁_mem⟩ := by
    apply HomogeneousLocalization.val_injective; simp [hza₁, hzb₁]
  have hu₂ : HomogeneousLocalization.mk z₂ =
      HomogeneousLocalization.mk ⟨z₂.deg,
        ⟨Ideal.Quotient.mk C.toIdeal a₂, by rw [hza₂]; exact z₂.num.2⟩,
        ⟨Ideal.Quotient.mk C.toIdeal b₂, by rw [hzb₂]; exact z₂.den.2⟩, hb₂_mem⟩ := by
    apply HomogeneousLocalization.val_injective; simp [hza₂, hzb₂]
  have hterm1 : Ideal.Quotient.mk C.toIdeal b₂ * Ideal.Quotient.mk C.toIdeal a₁ ∈
      C.quotientGrading (z₁.deg + z₂.deg) := by
    simpa [add_comm] using SetLike.mul_mem_graded
      (mk_mem_quotientPiece 𝒜 C.toIdeal hb₂) (mk_mem_quotientPiece 𝒜 C.toIdeal ha₁)
  have hterm2 : Ideal.Quotient.mk C.toIdeal b₁ * Ideal.Quotient.mk C.toIdeal a₂ ∈
      C.quotientGrading (z₁.deg + z₂.deg) :=
    SetLike.mul_mem_graded
      (mk_mem_quotientPiece 𝒜 C.toIdeal hb₁) (mk_mem_quotientPiece 𝒜 C.toIdeal ha₂)
  have hnum_mem : Ideal.Quotient.mk C.toIdeal (b₂ * a₁ + b₁ * a₂) ∈
      C.quotientGrading (z₁.deg + z₂.deg) := by
    rw [map_add, map_mul, map_mul]; exact add_mem hterm1 hterm2
  have hden_mem : Ideal.Quotient.mk C.toIdeal (b₁ * b₂) ∈
      C.quotientGrading (z₁.deg + z₂.deg) := by
    rw [map_mul]
    exact SetLike.mul_mem_graded
      (mk_mem_quotientPiece 𝒜 C.toIdeal hb₁) (mk_mem_quotientPiece 𝒜 C.toIdeal hb₂)
  have hden_not : Ideal.Quotient.mk C.toIdeal (b₁ * b₂) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [map_mul]; exact y.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hb₁_mem hb₂_mem
  have hadd : HomogeneousLocalization.mk z₁ + HomogeneousLocalization.mk z₂ =
      HomogeneousLocalization.mk ⟨z₁.deg + z₂.deg, ⟨_, hnum_mem⟩, ⟨_, hden_mem⟩, hden_not⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.add_mk]
    refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
    · simp only [← hza₁, ← hzb₁, ← hza₂, ← hzb₂, map_add, map_mul]; ring
    · simp only [Submonoid.coe_mul, ← hzb₁, ← hzb₂, map_mul]
  rw [hadd, cyclicStepStalkMulFun_mk, hu₁, hu₂, cyclicStepStalkMulFun_mk,
    cyclicStepStalkMulFun_mk, Localization.add_mk]
  refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
  · simp only [← map_mul, ← map_add]; congr 1; ring
  · simp only [Submonoid.coe_mul, map_mul]

/-- Stalkwise multiplication by `g` sending `𝒪_{Proj C, y}` into `(A / L)_{i_C y}` assuming
`∀ f, f * g ∈ L ↔ f ∈ C`. -/
def cyclicStepStalkMul {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) :
    HomogeneousLocalization C.quotientGrading y.asHomogeneousIdeal.toIdeal.primeCompl →+
      ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading
        (projQuotientComap hLC y) where
  toFun := cyclicStepStalkMulFun hLC hcolon y
  map_zero' := cyclicStepStalkMulFun_zero hLC hcolon y
  map_add' := cyclicStepStalkMulFun_add hLC hcolon y

@[simp]
theorem cyclicStepStalkMul_mk {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) {k : ℕ} (a b : A)
    (ha : Ideal.Quotient.mk C.toIdeal a ∈ C.quotientGrading k)
    (hb : Ideal.Quotient.mk C.toIdeal b ∈ C.quotientGrading k)
    (hbn : Ideal.Quotient.mk C.toIdeal b ∈ y.asHomogeneousIdeal.toIdeal.primeCompl) :
    cyclicStepStalkMul hLC hcolon y
        (HomogeneousLocalization.mk ⟨k, ⟨_, ha⟩, ⟨_, hb⟩, hbn⟩) =
      Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
        ⟨Ideal.Quotient.mk L.toIdeal b, hbn⟩ :=
  cyclicStepStalkMulFun_mk hLC hcolon y a b ha hb hbn

theorem cyclicStepStalkMul_mul {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading)
    (r : HomogeneousLocalization L.quotientGrading
      (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
    (u : HomogeneousLocalization C.quotientGrading y.asHomogeneousIdeal.toIdeal.primeCompl) :
    cyclicStepStalkMul hLC hcolon y
        (HomogeneousLocalization.map (quotientGradedHom hLC)
          (P := (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
          (Q := y.asHomogeneousIdeal.toIdeal.primeCompl) (fun _ h ↦ h) r * u) =
      r.val * cyclicStepStalkMul hLC hcolon y u := by
  obtain ⟨zr, rfl⟩ := HomogeneousLocalization.mk_surjective r
  obtain ⟨zu, rfl⟩ := HomogeneousLocalization.mk_surjective u
  obtain ⟨a₁, ha₁, hza₁⟩ := (mem_quotientPiece_iff 𝒜 L.toIdeal).mp zr.num.2
  obtain ⟨b₁, hb₁, hzb₁⟩ := (mem_quotientPiece_iff 𝒜 L.toIdeal).mp zr.den.2
  obtain ⟨a₂, ha₂, hza₂⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp zu.num.2
  obtain ⟨b₂, hb₂, hzb₂⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp zu.den.2
  have hb₁_mem : Ideal.Quotient.mk L.toIdeal b₁ ∈
      (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [hzb₁]; exact zr.den_mem
  have hb₂_mem : Ideal.Quotient.mk C.toIdeal b₂ ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [hzb₂]; exact zu.den_mem
  have hb₁₂_mem : Ideal.Quotient.mk C.toIdeal (b₁ * b₂) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [map_mul]
    exact y.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (by rw [← quotientGradedHom_mk hLC, hzb₁]; exact zr.den_mem) hb₂_mem
  have hzr : HomogeneousLocalization.mk zr =
      HomogeneousLocalization.mk ⟨zr.deg,
        ⟨Ideal.Quotient.mk L.toIdeal a₁, by rw [hza₁]; exact zr.num.2⟩,
        ⟨Ideal.Quotient.mk L.toIdeal b₁, by rw [hzb₁]; exact zr.den.2⟩, hb₁_mem⟩ := by
    apply HomogeneousLocalization.val_injective; simp [hza₁, hzb₁]
  have hu : HomogeneousLocalization.mk zu =
      HomogeneousLocalization.mk ⟨zu.deg,
        ⟨Ideal.Quotient.mk C.toIdeal a₂, by rw [hza₂]; exact zu.num.2⟩,
        ⟨Ideal.Quotient.mk C.toIdeal b₂, by rw [hzb₂]; exact zu.den.2⟩, hb₂_mem⟩ := by
    apply HomogeneousLocalization.val_injective; simp [hza₂, hzb₂]
  have hle : (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl ≤
      Submonoid.comap (quotientGradedHom hLC) y.asHomogeneousIdeal.toIdeal.primeCompl :=
    fun _ h ↦ h
  have hmul : HomogeneousLocalization.map (quotientGradedHom hLC)
        (P := (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
        (Q := y.asHomogeneousIdeal.toIdeal.primeCompl)
        hle (HomogeneousLocalization.mk zr) * HomogeneousLocalization.mk zu =
      HomogeneousLocalization.mk ⟨zr.deg + zu.deg,
        ⟨Ideal.Quotient.mk C.toIdeal (a₁ * a₂), by
          rw [map_mul]
          exact SetLike.mul_mem_graded
            (mk_mem_quotientPiece 𝒜 C.toIdeal ha₁)
            (mk_mem_quotientPiece 𝒜 C.toIdeal ha₂)⟩,
        ⟨Ideal.Quotient.mk C.toIdeal (b₁ * b₂), by
          rw [map_mul]
          exact SetLike.mul_mem_graded
            (mk_mem_quotientPiece 𝒜 C.toIdeal hb₁)
            (mk_mem_quotientPiece 𝒜 C.toIdeal hb₂)⟩,
        hb₁₂_mem⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.map_mk,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, Localization.mk_mul]
    refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
    · change quotientGradedHom hLC zr.num.1 * zu.num.1 = Ideal.Quotient.mk C.toIdeal (a₁ * a₂)
      rw [← hza₁, ← hza₂, quotientGradedHom_mk, map_mul]
    · change quotientGradedHom hLC zr.den.1 * zu.den.1 = Ideal.Quotient.mk C.toIdeal (b₁ * b₂)
      rw [← hzb₁, ← hzb₂, quotientGradedHom_mk, map_mul]
  rw [hmul, cyclicStepStalkMul_mk, hu, cyclicStepStalkMul_mk, hzr,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
  · simp only [← map_mul]; congr 1; ring
  · simp only [Submonoid.coe_mul, map_mul]

theorem projQuotientMap_app_apply {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    (W : (Proj L.quotientGrading).Opens) (a : Γ(Proj L.quotientGrading, W))
    (y : ProjectiveSpectrum C.quotientGrading) (hyW : projQuotientComap hLC y ∈ W) :
    ((projQuotientMap hLC).app W a).1 ⟨y, hyW⟩ =
      HomogeneousLocalization.map (quotientGradedHom hLC)
        (P := (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
        (Q := y.asHomogeneousIdeal.toIdeal.primeCompl)
        (fun _ h ↦ h) (a.1 ⟨projQuotientComap hLC y, hyW⟩) := by
  apply HomogeneousLocalization.val_injective
  have hval := Proj.twistingSheaf.val_map_appLE_apply (quotientGradedHom hLC)
    (irrelevant_le_map_quotientGradedHom hLC) (U := W) (V := projQuotientMap hLC ⁻¹ᵁ W)
    Set.Subset.rfl a ⟨y, hyW⟩
  have hle : (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl ≤
      Submonoid.comap (quotientGradedHom hLC) y.asHomogeneousIdeal.toIdeal.primeCompl :=
    fun _ h ↦ h
  have hrhs : ∀ u : HomogeneousLocalization L.quotientGrading
        (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl,
      (HomogeneousLocalization.map (quotientGradedHom hLC)
        (P := (projQuotientComap hLC y).asHomogeneousIdeal.toIdeal.primeCompl)
        (Q := y.asHomogeneousIdeal.toIdeal.primeCompl) hle u).val =
      ProjectiveSpectrum.TwistingSheaf.localizationsMap (quotientGradedHom hLC)
        (irrelevant_le_map_quotientGradedHom hLC) y u.val := by
    intro u
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective u
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk]
  exact hval.trans (hrhs (a.1 ⟨projQuotientComap hLC y, hyW⟩)).symm

private lemma cyclicStepStalkMul_injective {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (y : ProjectiveSpectrum C.quotientGrading) :
    Function.Injective (cyclicStepStalkMul hLC hcolon y) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective u
  obtain ⟨a, ha, hza⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z.num.2
  obtain ⟨b, hb, hzb⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp z.den.2
  have hb_mem : Ideal.Quotient.mk C.toIdeal b ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [hzb]; exact z.den_mem
  have hz_eq : HomogeneousLocalization.mk z =
      HomogeneousLocalization.mk ⟨z.deg,
        ⟨Ideal.Quotient.mk C.toIdeal a, by rw [hza]; exact z.num.2⟩,
        ⟨Ideal.Quotient.mk C.toIdeal b, by rw [hzb]; exact z.den.2⟩, hb_mem⟩ := by
    apply HomogeneousLocalization.val_injective; simp [hza, hzb]
  rw [hz_eq, cyclicStepStalkMul_mk, ← Localization.mk_zero (1 : _), Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hu
  obtain ⟨⟨tL, htL⟩, ht⟩ := hu
  obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective tL
  have htg : t₀ * a * g ∈ L.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Ideal.Quotient.mk L.toIdeal (t₀ * (1 * (g * a))) =
        Ideal.Quotient.mk L.toIdeal (t₀ * (b * 0)) := ht
    have h2 : t₀ * a * g = t₀ * (1 * (g * a)) := by ring
    rw [h2, h1, mul_zero, mul_zero, map_zero]
  have htaC : t₀ * a ∈ C.toIdeal := (hcolon _).mp htg
  apply HomogeneousLocalization.val_injective
  rw [hz_eq, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    ← Localization.mk_zero (1 : _), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨Ideal.Quotient.mk C.toIdeal t₀, htL⟩, ?_⟩
  change Ideal.Quotient.mk C.toIdeal (t₀ * (1 * a)) = Ideal.Quotient.mk C.toIdeal (t₀ * (b * 0))
  rw [one_mul, mul_zero, mul_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact htaC

private def cyclicStepMulFun {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W))
    (x : W) :
    ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading x.1 :=
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  @dite _ (xp ∈ Set.range (projQuotientComap hLC)) (Classical.propDecidable _)
    (fun h ↦
      let y : ProjectiveSpectrum C.quotientGrading := h.choose
      have hy : projQuotientComap hLC y = xp := h.choose_spec
      cast (congrArg (ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading) hy)
        (cyclicStepStalkMul hLC hcolon y
          (s.1 ⟨y, by change projQuotientComap hLC y ∈ W; rw [hy]; exact x.2⟩)))
    (fun _ ↦ 0)

private lemma cyclicStepMulFun_at {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W))
    (y : ProjectiveSpectrum C.quotientGrading) (hyW : projQuotientComap hLC y ∈ W) :
    cyclicStepMulFun hLC hcolon W s ⟨projQuotientComap hLC y, hyW⟩ =
      cyclicStepStalkMul hLC hcolon y (s.1 ⟨y, hyW⟩) := by
  have hmem : projQuotientComap hLC y ∈ Set.range (projQuotientComap hLC) := ⟨y, rfl⟩
  unfold cyclicStepMulFun
  dsimp only
  split_ifs with h
  · have hcast : ∀ (y' : ProjectiveSpectrum C.quotientGrading)
        (hy' : projQuotientComap hLC y' = projQuotientComap hLC y)
        (hy'W : projQuotientComap hLC y' ∈ W),
        cast (congrArg (ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading) hy')
          (cyclicStepStalkMul hLC hcolon y' (s.1 ⟨y', hy'W⟩)) =
        cyclicStepStalkMul hLC hcolon y (s.1 ⟨y, hyW⟩) := by
      intro y' hy' hy'W
      have hEq : y' = y := projQuotientComap_injective hLC hy'
      subst hEq; rfl
    exact hcast h.choose h.choose_spec _
  · exact (h hmem).elim

private lemma cyclicStepMulFun_not_range {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W))
    (x : W)
    (hx : (x.1 : ProjectiveSpectrum L.quotientGrading) ∉ Set.range (projQuotientComap hLC)) :
    cyclicStepMulFun hLC hcolon W s x = 0 := by
  unfold cyclicStepMulFun
  dsimp only
  split_ifs with h
  · exact (hx h).elim
  · rfl

private lemma cyclicStepMulFun_isLocallyFraction {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W)) :
    (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction L.quotientGrading (e : ℤ)).pred
      (cyclicStepMulFun hLC hcolon W s) := by
  let fC := ProjectiveSpectrum.comap (quotientGradedHom hLC)
    (irrelevant_le_map_quotientGradedHom hLC)
  have hfC_ind : Topology.IsInducing fC := by
    have _ : IsClosedImmersion (projQuotientMap hLC) := isClosedImmersion_projQuotientMap hLC
    exact (projQuotientMap hLC).isClosedEmbedding.isInducing
  intro x
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have hyW : y ∈ projQuotientMap hLC ⁻¹ᵁ W := by
      change projQuotientComap hLC y ∈ W; rw [hy]; exact x.2
    obtain ⟨Uy, hyUy, hUyW, k, rC, dC, hdC, hs_loc⟩ := s.2 ⟨y, hyW⟩
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp rC.2
    obtain ⟨d₀, hd₀, hd₀_eq⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp dC.2
    obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := hfC_ind.isOpen_iff.mp Uy.isOpen
    let U₀' : (Proj L.quotientGrading).Opens := ⟨U₀, hU₀_open⟩
    let dL : A ⧸ L.toIdeal := Ideal.Quotient.mk L.toIdeal d₀
    let V : (Proj L.quotientGrading).Opens :=
      W ⊓ U₀' ⊓ Proj.basicOpen L.quotientGrading dL
    have hxU₀ : xp ∈ U₀' := by
      rw [← hy]
      have : y ∈ fC ⁻¹' U₀ := by rw [hU₀_pre]; exact hyUy
      exact this
    have hxdL : xp ∈ Proj.basicOpen L.quotientGrading dL := by
      rw [← hy]
      change Ideal.Quotient.mk C.toIdeal d₀ ∉ y.asHomogeneousIdeal.toIdeal
      rw [hd₀_eq]; exact hdC ⟨y, hyUy⟩
    have hVW : V ≤ W := fun _ h ↦ h.1.1
    refine ⟨V, ⟨⟨x.2, hxU₀⟩, hxdL⟩, homOfLE hVW, k, k + e, by push_cast; omega,
      ⟨Ideal.Quotient.mk L.toIdeal (g * r₀), by
        rw [map_mul]
        simpa [add_comm] using SetLike.mul_mem_graded
          (mk_mem_quotientPiece 𝒜 L.toIdeal hg)
          (mk_mem_quotientPiece 𝒜 L.toIdeal hr₀)⟩,
      ⟨dL, mk_mem_quotientPiece 𝒜 L.toIdeal hd₀⟩,
      fun z ↦ z.2.2, fun z ↦ ?_⟩
    let zp : ProjectiveSpectrum L.quotientGrading := z.1
    by_cases hz : zp ∈ Set.range (projQuotientComap hLC)
    · obtain ⟨y', hy'⟩ := hz
      have hy'Uy : y' ∈ Uy := by
        have : y' ∈ fC ⁻¹' U₀ := by
          change projQuotientComap hLC y' ∈ U₀; rw [hy']; exact z.2.1.2
        rwa [hU₀_pre] at this
      have hd₀_mem : Ideal.Quotient.mk C.toIdeal d₀ ∈
          y'.asHomogeneousIdeal.toIdeal.primeCompl := by
        rw [hd₀_eq]; exact hdC ⟨y', hy'Uy⟩
      have hsy' : s.1 ⟨y', hUyW.le hy'Uy⟩ =
          HomogeneousLocalization.mk ⟨k,
            ⟨Ideal.Quotient.mk C.toIdeal r₀, by rw [hr₀_eq]; exact rC.2⟩,
            ⟨Ideal.Quotient.mk C.toIdeal d₀, by rw [hd₀_eq]; exact dC.2⟩, hd₀_mem⟩ := by
        have hloc := hs_loc ⟨y', hy'Uy⟩
        change s.1 ⟨y', hUyW.le hy'Uy⟩ = _ at hloc
        rw [hloc]
        apply HomogeneousLocalization.val_injective; simp [hr₀_eq, hd₀_eq]
      have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
          (hpd : dL ∉ p.asHomogeneousIdeal.toIdeal) (hp : projQuotientComap hLC y' = p),
          cyclicStepMulFun hLC hcolon W s ⟨p, hpW⟩ =
            Localization.mk (Ideal.Quotient.mk L.toIdeal (g * r₀)) ⟨dL, hpd⟩ := by
        rintro _ hpW hpd rfl
        rw [cyclicStepMulFun_at, hsy', cyclicStepStalkMul_mk]
      exact h1 zp (hVW z.2) z.2.2 hy'
    · change cyclicStepMulFun hLC hcolon W s ⟨zp, hVW z.2⟩ = _
      rw [cyclicStepMulFun_not_range hLC hcolon W s ⟨zp, hVW z.2⟩ hz]
      obtain ⟨m, c, _, hcC, hc_not⟩ := exists_homogeneous_mem_not_mem_of_not_mem_range hLC hz
      have hcg : c * g ∈ L.toIdeal := (hcolon c).mpr hcC
      symm
      rw [← Localization.mk_zero (1 : _), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨Ideal.Quotient.mk L.toIdeal c, hc_not⟩, ?_⟩
      change Ideal.Quotient.mk L.toIdeal (c * (1 * (g * r₀))) =
        Ideal.Quotient.mk L.toIdeal (c * (d₀ * 0))
      rw [mul_zero, mul_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      have hring : c * (1 * (g * r₀)) = (c * g) * r₀ := by ring
      rw [hring]
      exact L.toIdeal.mul_mem_right r₀ hcg
  · obtain ⟨m, c, _, hcC, hc_not⟩ := exists_homogeneous_mem_not_mem_of_not_mem_range hLC hx
    let V : (Proj L.quotientGrading).Opens :=
      W ⊓ Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal c)
    have h0 := ProjectiveSpectrum.TwistingSheaf.isLocallyFraction_zero
      (𝒜 := L.quotientGrading) (e : ℤ) V ⟨xp, ⟨x.2, hc_not⟩⟩
    obtain ⟨U', hxU', hU'V, a, b, hab, r, d, hd, hw⟩ := h0
    refine ⟨U', hxU', hU'V ≫ homOfLE inf_le_left, a, b, hab, r, d, hd, fun z ↦ ?_⟩
    let zp : ProjectiveSpectrum L.quotientGrading := z.1
    have hz_not : zp ∉ Set.range (projQuotientComap hLC) := by
      intro hmem
      have hc_in : Ideal.Quotient.mk L.toIdeal c ∈ zp.asHomogeneousIdeal.toIdeal :=
        (mem_range_projQuotientMap_iff hLC zp).mp hmem hcC
      exact (hU'V.le z.2).2 hc_in
    change cyclicStepMulFun hLC hcolon W s ⟨zp, (hU'V.le z.2).1⟩ = _
    rw [cyclicStepMulFun_not_range hLC hcolon W s ⟨zp, (hU'V.le z.2).1⟩ hz_not]
    exact hw z

private lemma cyclicStepMulFun_zero {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens) (x : W) :
    cyclicStepMulFun hLC hcolon W 0 x = 0 := by
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
        (hp : projQuotientComap hLC y = p),
        cyclicStepMulFun hLC hcolon W 0 ⟨p, hpW⟩ = 0 := by
      rintro _ hpW rfl; rw [cyclicStepMulFun_at]; exact map_zero _
    exact h1 xp x.2 hy
  · exact cyclicStepMulFun_not_range hLC hcolon W 0 x hx

private lemma cyclicStepMulFun_add {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s₁ s₂ : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W)) (x : W) :
    cyclicStepMulFun hLC hcolon W (s₁ + s₂) x =
      cyclicStepMulFun hLC hcolon W s₁ x + cyclicStepMulFun hLC hcolon W s₂ x := by
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
        (hp : projQuotientComap hLC y = p),
        cyclicStepMulFun hLC hcolon W (s₁ + s₂) ⟨p, hpW⟩ =
          cyclicStepMulFun hLC hcolon W s₁ ⟨p, hpW⟩ +
            cyclicStepMulFun hLC hcolon W s₂ ⟨p, hpW⟩ := by
      rintro _ hpW rfl; rw [cyclicStepMulFun_at, cyclicStepMulFun_at, cyclicStepMulFun_at]
      exact map_add _ _ _
    exact h1 xp x.2 hy
  · rw [cyclicStepMulFun_not_range hLC hcolon W (s₁ + s₂) x hx,
      cyclicStepMulFun_not_range hLC hcolon W s₁ x hx,
      cyclicStepMulFun_not_range hLC hcolon W s₂ x hx, add_zero]

private lemma cyclicStepMulFun_res {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    {W₁ W₂ : (Proj L.quotientGrading).Opens} (h : W₂ ⟶ W₁)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W₁)) (x : W₂) :
    cyclicStepMulFun hLC hcolon W₂
        ((Proj C.quotientGrading).presheaf.map
          ((Opens.map (projQuotientMap hLC).base).map h).op s) x =
      cyclicStepMulFun hLC hcolon W₁ s ⟨x.1, h.le x.2⟩ := by
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hp₂ : p ∈ W₂)
        (hp : projQuotientComap hLC y = p),
        cyclicStepMulFun hLC hcolon W₂
            ((Proj C.quotientGrading).presheaf.map
              ((Opens.map (projQuotientMap hLC).base).map h).op s) ⟨p, hp₂⟩ =
          cyclicStepMulFun hLC hcolon W₁ s ⟨p, h.le hp₂⟩ := by
      rintro _ hp₂ rfl; rw [cyclicStepMulFun_at, cyclicStepMulFun_at]; rfl
    exact h1 xp x.2 hy
  · rw [cyclicStepMulFun_not_range hLC hcolon W₂ _ x hx,
      cyclicStepMulFun_not_range hLC hcolon W₁ s ⟨xp, h.le x.2⟩ hx]

private lemma cyclicStepMulFun_smul {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {g : A}
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens) (a : Γ(Proj L.quotientGrading, W))
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W)) (x : W) :
    cyclicStepMulFun hLC hcolon W ((projQuotientMap hLC).app W a * s) x =
      (a.1 x).val * cyclicStepMulFun hLC hcolon W s x := by
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
        (hp : projQuotientComap hLC y = p),
        cyclicStepMulFun hLC hcolon W ((projQuotientMap hLC).app W a * s) ⟨p, hpW⟩ =
          (a.1 ⟨p, hpW⟩).val * cyclicStepMulFun hLC hcolon W s ⟨p, hpW⟩ := by
      rintro _ hpW rfl; rw [cyclicStepMulFun_at, cyclicStepMulFun_at]
      change cyclicStepStalkMul hLC hcolon y
          (((projQuotientMap hLC).app W a).1 ⟨y, hpW⟩ * s.1 ⟨y, hpW⟩) = _
      rw [projQuotientMap_app_apply hLC W a y hpW]; exact cyclicStepStalkMul_mul hLC hcolon y _ _
    exact h1 xp x.2 hy
  · rw [cyclicStepMulFun_not_range hLC hcolon W _ x hx,
      cyclicStepMulFun_not_range hLC hcolon W s x hx, mul_zero]

/-- The sheaf-of-modules morphism `(i_C)_* 𝒪_{Proj C} ⟶ 𝒪_{Proj L}(e)` given stalkwise by
multiplication by `g`. -/
def cyclicStepMulHom {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {e : ℕ} {g : A} (hg : g ∈ 𝒜 e)
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal) :
    (Scheme.Modules.pushforward (projQuotientMap hLC)).obj
        (𝟙_ (Proj C.quotientGrading).Modules) ⟶
      Proj.twistingSheaf L.quotientGrading (e : ℤ) := by
  let FPush : _root_.SheafOfModules (Proj L.quotientGrading).ringCatSheaf :=
    (Scheme.Modules.pushforward (projQuotientMap hLC)).obj
      (𝟙_ (Proj C.quotientGrading).Modules)
  let TMod : _root_.SheafOfModules (Proj L.quotientGrading).ringCatSheaf :=
    Proj.twistingSheaf L.quotientGrading (e : ℤ)
  refine ⟨PresheafOfModules.homMk (M₁ := FPush.val) (M₂ := TMod.val)
    { app := fun W ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨cyclicStepMulFun hLC hcolon W.unop s,
            cyclicStepMulFun_isLocallyFraction hLC hg hcolon W.unop s⟩
          map_zero' := Proj.twistingSheaf.ext (cyclicStepMulFun_zero hLC hcolon W.unop)
          map_add' := fun s₁ s₂ ↦
            Proj.twistingSheaf.ext (cyclicStepMulFun_add hLC hcolon W.unop s₁ s₂) }
      naturality := fun W₁ W₂ h ↦ by
        ext s
        exact Proj.twistingSheaf.ext (cyclicStepMulFun_res hLC hcolon h.unop s) }
    fun W a s ↦ Proj.twistingSheaf.ext (cyclicStepMulFun_smul hLC hcolon W.unop a s)⟩

theorem cyclicStepMulHom_app_apply_range {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C) {e : ℕ} {g : A}
    (hg : g ∈ 𝒜 e) (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W))
    (y : ProjectiveSpectrum C.quotientGrading) (hyW : projQuotientComap hLC y ∈ W) :
    ((cyclicStepMulHom hLC hg hcolon).app W s).1 ⟨projQuotientComap hLC y, hyW⟩ =
      cyclicStepStalkMul hLC hcolon y (s.1 ⟨y, hyW⟩) :=
  cyclicStepMulFun_at hLC hcolon W s y hyW

private lemma cyclicStepMulHom_app_apply_not_range {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W))
    (x : W)
    (hx : (x.1 : ProjectiveSpectrum L.quotientGrading) ∉ Set.range (projQuotientComap hLC)) :
    ((cyclicStepMulHom hLC hg hcolon).app W s).1 x = 0 :=
  cyclicStepMulFun_not_range hLC hcolon W s x hx

private lemma cyclicStepMulHom_app_injective {L C : HomogeneousIdeal 𝒜} (hLC : L ≤ C)
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens) :
    Function.Injective ((cyclicStepMulHom hLC hg hcolon).app W) := by
  intro s₁ s₂ hEq
  let s₁' : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W) := s₁
  let s₂' : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W) := s₂
  have hEq' : (cyclicStepMulHom hLC hg hcolon).app W s₁' =
      (cyclicStepMulHom hLC hg hcolon).app W s₂' := hEq
  apply Subtype.ext
  funext y
  let yp : ProjectiveSpectrum C.quotientGrading := y.1
  have hx := congrArg (fun t ↦ t.1 ⟨projQuotientComap hLC yp, y.2⟩) hEq'
  have hx' : cyclicStepStalkMul hLC hcolon yp (s₁'.1 ⟨yp, y.2⟩) =
      cyclicStepStalkMul hLC hcolon yp (s₂'.1 ⟨yp, y.2⟩) :=
    (cyclicStepMulHom_app_apply_range hLC hg hcolon W s₁' yp y.2).symm.trans <|
      hx.trans (cyclicStepMulHom_app_apply_range hLC hg hcolon W s₂' yp y.2)
  exact cyclicStepStalkMul_injective hLC hcolon yp hx'

private abbrev projQuotientRestrictMap {L L' : HomogeneousIdeal 𝒜} (hLL' : L ≤ L') (n : ℤ) :
    Proj.twistingSheaf L.quotientGrading n ⟶
      (Scheme.Modules.pushforward (projQuotientMap hLL')).obj
        (Proj.twistingSheaf L'.quotientGrading n) :=
  Proj.twistingSheafMap (quotientGradedHom hLL') (irrelevant_le_map_quotientGradedHom hLL') n

private lemma projQuotientRestrictMap_app_val {L L' : HomogeneousIdeal 𝒜} (hLL' : L ≤ L') (n : ℤ)
    (W : (Proj L.quotientGrading).Opens) (t : Γ(Proj.twistingSheaf L.quotientGrading n, W))
    (z : ProjectiveSpectrum L'.quotientGrading) (hzW : projQuotientComap hLL' z ∈ W) :
    ((projQuotientRestrictMap hLL' n).app W t).1 ⟨z, hzW⟩ =
      ProjectiveSpectrum.TwistingSheaf.localizationsMap (quotientGradedHom hLL')
        (irrelevant_le_map_quotientGradedHom hLL') z (t.1 ⟨projQuotientComap hLL' z, hzW⟩) := by
  have h1 : (projQuotientRestrictMap hLL' n).app W t =
      Proj.twistingSheaf.comap (quotientGradedHom hLL')
        (irrelevant_le_map_quotientGradedHom hLL') Set.Subset.rfl t :=
    ConcreteCategory.congr_hom (Proj.twistingSheafMap_app (quotientGradedHom hLL')
      (irrelevant_le_map_quotientGradedHom hLL') (n := n) W) t
  exact (congrArg (fun sec ↦ sec.1 ⟨z, hzW⟩) h1).trans
    (Proj.twistingSheaf.comap_apply (quotientGradedHom hLL')
      (irrelevant_le_map_quotientGradedHom hLL') Set.Subset.rfl t ⟨z, hzW⟩)

theorem cyclicStep_comp_eq_zero {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hgL' : g ∈ L'.toIdeal)
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal) :
    cyclicStepMulHom hLC hg hcolon ≫
        (Proj.twistingSheafMap (quotientGradedHom hLL')
          (irrelevant_le_map_quotientGradedHom hLL') (e : ℤ) :
          Proj.twistingSheaf L.quotientGrading (e : ℤ) ⟶
            (Scheme.Modules.pushforward (projQuotientMap hLL')).obj
              (Proj.twistingSheaf L'.quotientGrading (e : ℤ))) = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app]
  let s' : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W) := s
  apply Proj.twistingSheaf.ext
  intro z
  let zp : ProjectiveSpectrum L'.quotientGrading := z.1
  change ((projQuotientRestrictMap hLL' (e : ℤ)).app W
    ((cyclicStepMulHom hLC hg hcolon).app W s')).1 ⟨zp, z.2⟩ = 0
  refine (projQuotientRestrictMap_app_val hLL' (e : ℤ) W
    ((cyclicStepMulHom hLC hg hcolon).app W s') zp z.2).trans ?_
  by_cases hz : projQuotientComap hLL' zp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hz
    have hyW : projQuotientComap hLC y ∈ W := by rw [hy]; exact z.2
    have hval := cyclicStepMulHom_app_apply_range hLC hg hcolon W s' y hyW
    obtain ⟨u, hu⟩ := HomogeneousLocalization.mk_surjective (s'.1 ⟨y, hyW⟩)
    obtain ⟨a, ha, hza⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp u.num.2
    obtain ⟨b, hb, hzb⟩ := (mem_quotientPiece_iff 𝒜 C.toIdeal).mp u.den.2
    have hb_mem : Ideal.Quotient.mk C.toIdeal b ∈ y.asHomogeneousIdeal.toIdeal.primeCompl := by
      rw [hzb]; exact u.den_mem
    have hu_eq : s'.1 ⟨y, hyW⟩ =
        HomogeneousLocalization.mk ⟨u.deg,
          ⟨Ideal.Quotient.mk C.toIdeal a, by rw [hza]; exact u.num.2⟩,
          ⟨Ideal.Quotient.mk C.toIdeal b, by rw [hzb]; exact u.den.2⟩, hb_mem⟩ := by
      rw [← hu]; apply HomogeneousLocalization.val_injective; simp [hza, hzb]
    rw [hu_eq, cyclicStepStalkMul_mk] at hval
    have hga0 : Ideal.Quotient.mk L'.toIdeal (g * a) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (L'.toIdeal.mul_mem_right a hgL')
    have hloc_eq : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
        (hpz : projQuotientComap hLL' zp = p) (hpy : projQuotientComap hLC y = p),
        ProjectiveSpectrum.TwistingSheaf.localizationsMap (quotientGradedHom hLL')
          (irrelevant_le_map_quotientGradedHom hLL') zp
          (cast (congrArg (ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading)
              hpz.symm)
            (((cyclicStepMulHom hLC hg hcolon).app W s').1 ⟨p, hpW⟩)) = 0 := by
      rintro _ hpW hpz rfl
      have hcast : ∀ (q : ProjectiveSpectrum L.quotientGrading)
          (hq : q = projQuotientComap hLC y)
          (hbq : Ideal.Quotient.mk L.toIdeal b ∈ q.asHomogeneousIdeal.toIdeal.primeCompl),
          cast (congrArg (ProjectiveSpectrum.TwistingSheaf.Localizations L.quotientGrading) hq.symm)
            (Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
              ⟨Ideal.Quotient.mk L.toIdeal b, hb_mem⟩) =
          Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
            ⟨Ideal.Quotient.mk L.toIdeal b, hbq⟩ := by
        rintro _ rfl _; rfl
      have hbq : Ideal.Quotient.mk L.toIdeal b ∈
          (projQuotientComap hLL' zp).asHomogeneousIdeal.toIdeal.primeCompl := by
        rw [hpz]; exact hb_mem
      rw [hval, hcast (projQuotientComap hLL' zp) hpz hbq,
        ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk,
        quotientGradedHom_mk, hga0, Localization.mk_zero]
    simpa only [cast_eq] using hloc_eq (projQuotientComap hLL' zp) z.2 rfl hy
  · exact (congrArg _ (cyclicStepMulHom_app_apply_not_range hLC hg hcolon W s'
      ⟨projQuotientComap hLL' zp, z.2⟩ hz)).trans (map_zero _)

private lemma epi_twistingSheafMap_quotient {L L' : HomogeneousIdeal 𝒜} (hLL' : L ≤ L') (n : ℤ) :
    Epi (projQuotientRestrictMap hLL' n) := by
  let iZ := projQuotientMap hLL'
  have _ : IsClosedImmersion iZ := isClosedImmersion_projQuotientMap hLL'
  let f := projQuotientRestrictMap hLL' n
  have _ : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf _).map f) := by
    constructor
    intro U s x hxU
    let xp : ProjectiveSpectrum L.quotientGrading := x
    by_cases hx : xp ∈ Set.range (projQuotientComap hLL')
    · obtain ⟨z, hz⟩ := hx
      have hzU : z ∈ iZ ⁻¹ᵁ U := by change projQuotientComap hLL' z ∈ U; rw [hz]; exact hxU
      obtain ⟨Uz, hzUz, hUzU, i, j, hij, rZ, dZ, hdZ, hs_loc⟩ := s.2 ⟨z, hzU⟩
      obtain ⟨r₀, hr₀, hr₀_eq⟩ := (mem_quotientPiece_iff 𝒜 L'.toIdeal).mp rZ.2
      obtain ⟨d₀, hd₀, hd₀_eq⟩ := (mem_quotientPiece_iff 𝒜 L'.toIdeal).mp dZ.2
      obtain ⟨U₀, hU₀_open, hU₀_pre⟩ :=
        iZ.isClosedEmbedding.isInducing.isOpen_iff.mp Uz.isOpen
      let U₀' : (Proj L.quotientGrading).Opens := ⟨U₀, hU₀_open⟩
      let dL := Ideal.Quotient.mk L.toIdeal d₀
      let V : (Proj L.quotientGrading).Opens := U ⊓ U₀' ⊓ Proj.basicOpen L.quotientGrading dL
      have hxU₀ : x ∈ U₀' := by
        change xp ∈ U₀'; rw [← hz]
        have : z ∈ iZ.base ⁻¹' U₀ := by rw [hU₀_pre]; exact hzUz
        exact this
      have hxdL : x ∈ Proj.basicOpen L.quotientGrading dL := by
        change xp ∈ Proj.basicOpen L.quotientGrading dL; rw [← hz]
        change Ideal.Quotient.mk L'.toIdeal d₀ ∉ z.asHomogeneousIdeal.toIdeal
        rw [hd₀_eq]; exact hdZ ⟨z, hzUz⟩
      have hVU : V ≤ U := fun _ h ↦ h.1.1
      let t : Γ(Proj.twistingSheaf L.quotientGrading n, V) :=
        Proj.twistingSheaf.const hij (Ideal.Quotient.mk L.toIdeal r₀) dL
          (mk_mem_quotientPiece 𝒜 L.toIdeal hr₀) (mk_mem_quotientPiece 𝒜 L.toIdeal hd₀)
          V (fun _ hw ↦ hw.2)
      refine ⟨V, homOfLE hVU, ⟨t, ?_⟩, ⟨⟨hxU, hxU₀⟩, hxdL⟩⟩
      apply Proj.twistingSheaf.ext
      intro z'
      let zp' : ProjectiveSpectrum L'.quotientGrading := z'.1
      have hz'Uz : zp' ∈ Uz := by
        have : zp' ∈ iZ.base ⁻¹' U₀ := z'.2.1.2
        rwa [hU₀_pre] at this
      have ht_val : t.1 ⟨projQuotientComap hLL' zp', z'.2⟩ =
          Localization.mk (Ideal.Quotient.mk L.toIdeal r₀) ⟨dL, z'.2.2⟩ := rfl
      have hgoal : s.1 ⟨zp', hVU z'.2⟩ = Localization.mk rZ.1 ⟨dZ.1, hdZ ⟨zp', hz'Uz⟩⟩ :=
        hs_loc ⟨zp', hz'Uz⟩
      refine (projQuotientRestrictMap_app_val hLL' n V t zp' z'.2).trans ?_
      rw [ht_val, ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk]
      change Localization.mk (quotientGradedHom hLL' (Ideal.Quotient.mk L.toIdeal r₀))
        ⟨quotientGradedHom hLL' dL, _⟩ = s.1 ⟨zp', hVU z'.2⟩
      rw [hgoal]
      simp only [quotientGradedHom_mk, dL, hr₀_eq, hd₀_eq]
    · let V : (Proj L.quotientGrading).Opens :=
        U ⊓ ⟨(Set.range iZ)ᶜ, iZ.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      refine ⟨V, homOfLE inf_le_left, ⟨0, ?_⟩, ⟨hxU, hx⟩⟩
      apply Proj.twistingSheaf.ext
      intro z'
      exact (z'.2.2 ⟨z'.1, rfl⟩).elim
  exact (Scheme.Modules.toSheaf _).epi_of_epi_map
    (Sheaf.epi_of_isLocallySurjective ((Scheme.Modules.toSheaf _).map f))

private lemma exists_homogeneous_mul_factor_mod_ideal {L L' : HomogeneousIdeal 𝒜} (hLL' : L ≤ L')
    {e k : ℕ} {g r₀ d₀ : A} (hg : g ∈ 𝒜 e) (hr₀ : r₀ ∈ 𝒜 (k + e))
    (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (z : ProjectiveSpectrum L'.quotientGrading)
    (hd₀_not : Ideal.Quotient.mk L'.toIdeal d₀ ∈ z.asHomogeneousIdeal.toIdeal.primeCompl)
    (hloc_z : (Localization.mk (Ideal.Quotient.mk L'.toIdeal r₀)
        ⟨Ideal.Quotient.mk L'.toIdeal d₀, hd₀_not⟩ :
        Localization.AtPrime z.asHomogeneousIdeal.toIdeal) = 0) :
    ∃ (m : ℕ) (u₀ a₀ : A), u₀ ∈ 𝒜 m ∧ a₀ ∈ 𝒜 (m + k) ∧
      Ideal.Quotient.mk L.toIdeal u₀ ∉
        (projQuotientComap hLL' z).asHomogeneousIdeal.toIdeal ∧
      Ideal.Quotient.mk L.toIdeal (u₀ * r₀) = Ideal.Quotient.mk L.toIdeal (g * a₀) := by
  classical
  rw [← Localization.mk_zero (1 : _), Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hloc_z
  obtain ⟨⟨uZ, huZ⟩, hu_eq⟩ := hloc_z
  obtain ⟨u_raw, rfl⟩ := Ideal.Quotient.mk_surjective uZ
  have hu_mem : u_raw * r₀ ∈ L'.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Ideal.Quotient.mk L'.toIdeal (u_raw * (1 * r₀)) =
        Ideal.Quotient.mk L'.toIdeal (u_raw * (d₀ * 0)) := hu_eq
    rwa [one_mul, mul_zero, mul_zero, map_zero] at h1
  have hex_u : ∃ (m : ℕ) (u₀ : A), u₀ ∈ 𝒜 m ∧
      Ideal.Quotient.mk L.toIdeal u₀ ∉
        (projQuotientComap hLL' z).asHomogeneousIdeal.toIdeal ∧
      u₀ * r₀ ∈ L'.toIdeal := by
    by_contra hall
    push Not at hall
    apply huZ
    change Ideal.Quotient.mk L'.toIdeal u_raw ∈ z.asHomogeneousIdeal.toIdeal
    rw [← DirectSum.sum_support_decompose 𝒜 u_raw, map_sum]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    have hmul_hom : GradedRing.proj 𝒜 m u_raw * r₀ ∈ L'.toIdeal := by
      rw [← proj_mul_homogeneous u_raw r₀ hr₀]
      exact L'.isHomogeneous.mem_iff.mp hu_mem (m + (k + e))
    by_contra hnot
    exact hall m (GradedRing.proj 𝒜 m u_raw) (DirectSum.decompose 𝒜 u_raw m).2 hnot hmul_hom
  obtain ⟨m, u₀, hu₀_deg, hu₀_not, hu₀r₀⟩ := hex_u
  rw [hL', Submodule.mem_sup] at hu₀r₀
  obtain ⟨l, hlL, q, hq_span, hlq⟩ := hu₀r₀
  rw [Ideal.mem_span_singleton] at hq_span
  obtain ⟨h_raw, rfl⟩ := hq_span
  let a₀ := GradedRing.proj 𝒜 (m + k) h_raw
  refine ⟨m, u₀, a₀, hu₀_deg, (DirectSum.decompose 𝒜 h_raw (m + k)).2, hu₀_not, ?_⟩
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hcomp : GradedRing.proj 𝒜 (m + k + e) (u₀ * r₀) = u₀ * r₀ := by
    have hdeg : u₀ * r₀ ∈ 𝒜 (m + k + e) := by
      simpa [add_assoc] using SetLike.mul_mem_graded hu₀_deg hr₀
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hdeg]
  have hcomp_gq : GradedRing.proj 𝒜 (m + k + e) (g * h_raw) = g * a₀ := by
    rw [mul_comm g h_raw, proj_mul_homogeneous h_raw g hg, mul_comm]
  have heq_comp : u₀ * r₀ - g * a₀ = GradedRing.proj 𝒜 (m + k + e) l := by
    have := congrArg (GradedRing.proj 𝒜 (m + k + e)) hlq
    rw [map_add, hcomp, hcomp_gq] at this
    rw [← this, add_sub_cancel_right]
  rw [heq_comp]
  exact L.isHomogeneous.mem_iff.mp hlL (m + k + e)

private lemma cyclicStep_local_lift {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (t : Γ(Proj.twistingSheaf L.quotientGrading (e : ℤ), W))
    (ht0 : ∀ (z : ProjectiveSpectrum L'.quotientGrading) (hzW : projQuotientComap hLL' z ∈ W),
      ProjectiveSpectrum.TwistingSheaf.localizationsMap (quotientGradedHom hLL')
        (irrelevant_le_map_quotientGradedHom hLL') z (t.1 ⟨projQuotientComap hLL' z, hzW⟩) = 0)
    (x : W) :
    ((x.1 : ProjectiveSpectrum L.quotientGrading) ∉ Set.range (projQuotientComap hLC) →
      t.1 x = 0) ∧
    (∀ (y : ProjectiveSpectrum C.quotientGrading), projQuotientComap hLC y = x.1 →
      ∃ (V : (Proj L.quotientGrading).Opens) (_ : x.1 ∈ V) (hVW : V ≤ W)
        (k : ℕ) (a b : A) (_ : a ∈ 𝒜 k) (_ : b ∈ 𝒜 k)
        (hbV : ∀ w : V, Ideal.Quotient.mk L.toIdeal b ∉ w.1.asHomogeneousIdeal.toIdeal),
        ∀ w : V, t.1 ⟨w.1, hVW w.2⟩ =
          Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
            ⟨Ideal.Quotient.mk L.toIdeal b, hbV w⟩) := by
  obtain ⟨V₀, hxV₀, hV₀W, k, j, hkj, rL, dL, hdL, ht_loc⟩ := t.2 x
  have hj_eq : j = k + e := by omega
  obtain ⟨r₀, hr₀_j, hr₀_eq⟩ := (mem_quotientPiece_iff 𝒜 L.toIdeal).mp rL.2
  have hr₀ : r₀ ∈ 𝒜 (k + e) := by rwa [hj_eq] at hr₀_j
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := (mem_quotientPiece_iff 𝒜 L.toIdeal).mp dL.2
  have ht_at : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpV₀ : p ∈ V₀),
      t.1 ⟨p, hV₀W.le hpV₀⟩ = Localization.mk (Ideal.Quotient.mk L.toIdeal r₀)
        ⟨Ideal.Quotient.mk L.toIdeal d₀, by rw [hd₀_eq]; exact hdL ⟨p, hpV₀⟩⟩ := fun p hpV₀ ↦ by
    have h := ht_loc ⟨p, hpV₀⟩
    change t.1 ⟨p, hV₀W.le hpV₀⟩ = Localization.mk rL.1 ⟨dL.1, hdL ⟨p, hpV₀⟩⟩ at h
    simpa only [hr₀_eq, hd₀_eq] using h
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hxZ : xp ∈ Set.range (projQuotientComap hLL')
  · obtain ⟨z, hz⟩ := hxZ
    have hzW : projQuotientComap hLL' z ∈ W := by rw [hz]; exact x.2
    have hzV₀ : projQuotientComap hLL' z ∈ V₀ := by rw [hz]; exact hxV₀
    have hd₀_not : Ideal.Quotient.mk L'.toIdeal d₀ ∈ z.asHomogeneousIdeal.toIdeal.primeCompl := by
      change Ideal.Quotient.mk L.toIdeal d₀ ∉
        (projQuotientComap hLL' z).asHomogeneousIdeal.toIdeal
      rw [hz, hd₀_eq]; exact hdL ⟨xp, hxV₀⟩
    have hloc_z : (Localization.mk (Ideal.Quotient.mk L'.toIdeal r₀)
        ⟨Ideal.Quotient.mk L'.toIdeal d₀, hd₀_not⟩ :
        Localization.AtPrime z.asHomogeneousIdeal.toIdeal) = 0 := by
      have ht0z := ht0 z hzW
      rw [ht_at (projQuotientComap hLL' z) hzV₀,
        ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk] at ht0z
      simpa only [quotientGradedHom_mk] using ht0z
    obtain ⟨m, u₀, a₀, hu₀_deg, ha₀_deg, hu₀_not_z, hur_mk⟩ :=
      exists_homogeneous_mul_factor_mod_ideal hLL' hg hr₀ hL' z hd₀_not hloc_z
    have hu₀_not : Ideal.Quotient.mk L.toIdeal u₀ ∉ xp.asHomogeneousIdeal.toIdeal := by
      rwa [hz] at hu₀_not_z
    refine ⟨fun hxC ↦ ?_, fun _ _ ↦ ?_⟩
    · obtain ⟨_, c, _, hcC, hc_not⟩ :=
        exists_homogeneous_mem_not_mem_of_not_mem_range hLC hxC
      have hcg : c * g ∈ L.toIdeal := (hcolon c).mpr hcC
      change t.1 ⟨xp, x.2⟩ = 0
      rw [ht_at xp hxV₀, ← Localization.mk_zero (1 : _),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨Ideal.Quotient.mk L.toIdeal (c * u₀),
        xp.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hc_not hu₀_not⟩, ?_⟩
      change Ideal.Quotient.mk L.toIdeal (c * u₀ * (1 * r₀)) =
        Ideal.Quotient.mk L.toIdeal (c * u₀ * (d₀ * 0))
      rw [mul_zero, mul_zero, map_zero, one_mul]
      have hring : Ideal.Quotient.mk L.toIdeal (c * u₀ * r₀) =
          Ideal.Quotient.mk L.toIdeal c * Ideal.Quotient.mk L.toIdeal (u₀ * r₀) := by
        simp only [← map_mul]; congr 1; ring
      rw [hring, hur_mk, ← map_mul]
      have hring2 : c * (g * a₀) = (c * g) * a₀ := by ring
      rw [hring2]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (L.toIdeal.mul_mem_right a₀ hcg)
    · let V : (Proj L.quotientGrading).Opens :=
        V₀ ⊓ Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal u₀)
      have hbV : ∀ w : V,
          Ideal.Quotient.mk L.toIdeal (u₀ * d₀) ∉ w.1.asHomogeneousIdeal.toIdeal := fun w ↦ by
        let wp : ProjectiveSpectrum L.quotientGrading := w.1
        rw [map_mul]
        exact wp.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
          w.2.2 (by rw [hd₀_eq]; exact hdL ⟨wp, w.2.1⟩)
      refine ⟨V, ⟨hxV₀, hu₀_not⟩, fun _ h ↦ hV₀W.le h.1, m + k, a₀, u₀ * d₀, ha₀_deg,
        SetLike.mul_mem_graded hu₀_deg hd₀, hbV, fun w ↦ ?_⟩
      let wp : ProjectiveSpectrum L.quotientGrading := w.1
      change t.1 ⟨wp, hV₀W.le w.2.1⟩ = _
      rw [ht_at wp w.2.1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul, map_mul]
      have hlhs : Ideal.Quotient.mk L.toIdeal u₀ * Ideal.Quotient.mk L.toIdeal d₀ *
          Ideal.Quotient.mk L.toIdeal r₀ =
          Ideal.Quotient.mk L.toIdeal d₀ * Ideal.Quotient.mk L.toIdeal (u₀ * r₀) := by
        rw [map_mul]; ring
      rw [hlhs, hur_mk, map_mul]
  · have hg_not : Ideal.Quotient.mk L.toIdeal g ∉ xp.asHomogeneousIdeal.toIdeal := by
      intro hg_in
      apply hxZ
      rw [mem_range_projQuotientMap_iff, hL']
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hg_in)
      intro l hlL
      change Ideal.Quotient.mk L.toIdeal l ∈ xp.asHomogeneousIdeal.toIdeal
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hlL]
      exact xp.asHomogeneousIdeal.toIdeal.zero_mem
    refine ⟨fun hxC ↦ ?_, fun _ _ ↦ ?_⟩
    · obtain ⟨_, c, _, hcC, hc_not⟩ :=
        exists_homogeneous_mem_not_mem_of_not_mem_range hLC hxC
      have hcg : Ideal.Quotient.mk L.toIdeal c * Ideal.Quotient.mk L.toIdeal g ∈
          xp.asHomogeneousIdeal.toIdeal := by
        rw [← map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr ((hcolon c).mpr hcC)]
        exact xp.asHomogeneousIdeal.toIdeal.zero_mem
      exact ((xp.isPrime.mem_or_mem hcg).elim hc_not hg_not).elim
    · let V : (Proj L.quotientGrading).Opens :=
        V₀ ⊓ Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal g)
      have hbV : ∀ w : V,
          Ideal.Quotient.mk L.toIdeal (g * d₀) ∉ w.1.asHomogeneousIdeal.toIdeal := fun w ↦ by
        let wp : ProjectiveSpectrum L.quotientGrading := w.1
        rw [map_mul]
        exact wp.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
          w.2.2 (by rw [hd₀_eq]; exact hdL ⟨wp, w.2.1⟩)
      refine ⟨V, ⟨hxV₀, hg_not⟩, fun _ h ↦ hV₀W.le h.1, k + e, r₀, g * d₀, hr₀,
        by simpa [add_comm] using SetLike.mul_mem_graded hg hd₀, hbV, fun w ↦ ?_⟩
      let wp : ProjectiveSpectrum L.quotientGrading := w.1
      change t.1 ⟨wp, hV₀W.le w.2.1⟩ = _
      rw [ht_at wp w.2.1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul, map_mul]
      ring

private lemma cyclicStep_ker_surj {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (W : (Proj L.quotientGrading).Opens)
    (t : Γ(Proj.twistingSheaf L.quotientGrading (e : ℤ), W))
    (ht0 : (projQuotientRestrictMap hLL' (e : ℤ)).app W t = 0) :
    ∃ s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W),
      (cyclicStepMulHom hLC hg hcolon).app W s = t := by
  have ht0' : ∀ (z : ProjectiveSpectrum L'.quotientGrading)
      (hzW : projQuotientComap hLL' z ∈ W),
      ProjectiveSpectrum.TwistingSheaf.localizationsMap (quotientGradedHom hLL')
        (irrelevant_le_map_quotientGradedHom hLL') z
        (t.1 ⟨projQuotientComap hLL' z, hzW⟩) = 0 := fun z hzW ↦
    (projQuotientRestrictMap_app_val hLL' (e : ℤ) W t z hzW).symm.trans
      (congrArg (fun sec ↦ sec.1 ⟨z, hzW⟩) ht0)
  have hlocal := cyclicStep_local_lift hLC hLL' hg hL' hcolon W t ht0'
  have hy_lift : ∀ (y : ProjectiveSpectrum C.quotientGrading) (hyW : projQuotientComap hLC y ∈ W),
      ∃ u : HomogeneousLocalization C.quotientGrading y.asHomogeneousIdeal.toIdeal.primeCompl,
        cyclicStepStalkMul hLC hcolon y u = t.1 ⟨projQuotientComap hLC y, hyW⟩ := by
    intro y hyW
    obtain ⟨V, hxV, _, k, a, b, ha, hb, hbV, hw⟩ :=
      (hlocal ⟨projQuotientComap hLC y, hyW⟩).2 y rfl
    refine ⟨HomogeneousLocalization.mk ⟨k,
      ⟨Ideal.Quotient.mk C.toIdeal a, mk_mem_quotientPiece 𝒜 C.toIdeal ha⟩,
      ⟨Ideal.Quotient.mk C.toIdeal b, mk_mem_quotientPiece 𝒜 C.toIdeal hb⟩,
      hbV ⟨projQuotientComap hLC y, hxV⟩⟩, ?_⟩
    exact (cyclicStepStalkMul_mk hLC hcolon y a b
      (mk_mem_quotientPiece 𝒜 C.toIdeal ha) (mk_mem_quotientPiece 𝒜 C.toIdeal hb) _).trans
      (hw ⟨projQuotientComap hLC y, hxV⟩).symm
  let stalkOf (y : ProjectiveSpectrum C.quotientGrading) :=
    HomogeneousLocalization C.quotientGrading y.asHomogeneousIdeal.toIdeal.primeCompl
  let sFun : ∀ y : (projQuotientMap hLC ⁻¹ᵁ W), stalkOf y.1 :=
    fun y ↦ (hy_lift y.1 y.2).choose
  have hsFun_spec : ∀ (y : ProjectiveSpectrum C.quotientGrading)
      (hyW : projQuotientComap hLC y ∈ W),
      cyclicStepStalkMul hLC hcolon y (sFun ⟨y, hyW⟩) = t.1 ⟨projQuotientComap hLC y, hyW⟩ :=
    fun y hyW ↦ (hy_lift y hyW).choose_spec
  have hsFun_loc : (ProjectiveSpectrum.StructureSheaf.isLocallyFraction C.quotientGrading).pred
      sFun := by
    intro y
    let yp : ProjectiveSpectrum C.quotientGrading := y.1
    obtain ⟨V, hxV, hVW, k, a, b, ha, hb, hbV, hw⟩ :=
      (hlocal ⟨projQuotientComap hLC yp, y.2⟩).2 yp rfl
    refine ⟨projQuotientMap hLC ⁻¹ᵁ V, hxV, homOfLE (fun _ h ↦ hVW h), k,
      ⟨Ideal.Quotient.mk C.toIdeal a, mk_mem_quotientPiece 𝒜 C.toIdeal ha⟩,
      ⟨Ideal.Quotient.mk C.toIdeal b, mk_mem_quotientPiece 𝒜 C.toIdeal hb⟩,
      fun y' ↦ hbV ⟨projQuotientComap hLC y'.1, y'.2⟩, fun y' ↦ ?_⟩
    let yp' : ProjectiveSpectrum C.quotientGrading := y'.1
    apply cyclicStepStalkMul_injective hLC hcolon yp'
    have h1 : cyclicStepStalkMul hLC hcolon yp' (sFun ⟨yp', hVW y'.2⟩) =
        t.1 ⟨projQuotientComap hLC yp', hVW y'.2⟩ := hsFun_spec yp' (hVW y'.2)
    have h2 : cyclicStepStalkMul hLC hcolon yp'
        (HomogeneousLocalization.mk ⟨k,
          ⟨Ideal.Quotient.mk C.toIdeal a, mk_mem_quotientPiece 𝒜 C.toIdeal ha⟩,
          ⟨Ideal.Quotient.mk C.toIdeal b, mk_mem_quotientPiece 𝒜 C.toIdeal hb⟩,
          hbV ⟨projQuotientComap hLC yp', y'.2⟩⟩) =
        Localization.mk (Ideal.Quotient.mk L.toIdeal (g * a))
          ⟨Ideal.Quotient.mk L.toIdeal b, hbV ⟨projQuotientComap hLC yp', y'.2⟩⟩ :=
      cyclicStepStalkMul_mk hLC hcolon yp' a b
        (mk_mem_quotientPiece 𝒜 C.toIdeal ha) (mk_mem_quotientPiece 𝒜 C.toIdeal hb) _
    exact h1.trans ((hw ⟨projQuotientComap hLC yp', y'.2⟩).trans h2.symm)
  let s : Γ(Proj C.quotientGrading, projQuotientMap hLC ⁻¹ᵁ W) := ⟨sFun, hsFun_loc⟩
  refine ⟨s, ?_⟩
  apply Proj.twistingSheaf.ext
  intro x
  let xp : ProjectiveSpectrum L.quotientGrading := x.1
  by_cases hx : xp ∈ Set.range (projQuotientComap hLC)
  · obtain ⟨y, hy⟩ := hx
    have h1 : ∀ (p : ProjectiveSpectrum L.quotientGrading) (hpW : p ∈ W)
        (hp : projQuotientComap hLC y = p),
        ((cyclicStepMulHom hLC hg hcolon).app W s).1 ⟨p, hpW⟩ = t.1 ⟨p, hpW⟩ := by
      rintro _ hpW rfl
      exact (cyclicStepMulHom_app_apply_range hLC hg hcolon W s y hpW).trans (hsFun_spec y hpW)
    exact h1 xp x.2 hy
  · rw [cyclicStepMulHom_app_apply_not_range hLC hg hcolon W s x hx]
    exact ((hlocal x).1 hx).symm

private lemma cyclicStep_ker_app_eq_zero {L L' : HomogeneousIdeal 𝒜} (hLL' : L ≤ L')
    {e : ℕ} {M : (Proj L.quotientGrading).Modules}
    (φ : M ⟶ Proj.twistingSheaf L.quotientGrading (e : ℤ))
    (hφ : φ ≫ projQuotientRestrictMap hLL' (e : ℤ) = 0)
    (W : (Proj L.quotientGrading).Opens) (s : Γ(M, W)) :
    (projQuotientRestrictMap hLL' (e : ℤ)).app W (φ.app W s) = 0 := by
  have h0 := ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η W) hφ) s
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h0
  exact h0

private def cyclicStepKerLift {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    {M : (Proj L.quotientGrading).Modules}
    (φ : M ⟶ Proj.twistingSheaf L.quotientGrading (e : ℤ))
    (hφ : φ ≫ projQuotientRestrictMap hLL' (e : ℤ) = 0) :
    M ⟶ (Scheme.Modules.pushforward (projQuotientMap hLC)).obj
      (𝟙_ (Proj C.quotientGrading).Modules) :=
  let μ := cyclicStepMulHom hLC hg hcolon
  let FPush : (Proj L.quotientGrading).Modules :=
    (Scheme.Modules.pushforward (projQuotientMap hLC)).obj (𝟙_ (Proj C.quotientGrading).Modules)
  let liftFun (W : (Proj L.quotientGrading).Opens) (s : Γ(M, W)) : Γ(FPush, W) :=
    (cyclicStep_ker_surj hLC hLL' hg hL' hcolon W (φ.app W s)
      (cyclicStep_ker_app_eq_zero hLL' φ hφ W s)).choose
  have hlift_spec (W : (Proj L.quotientGrading).Opens) (s : Γ(M, W)) :
      μ.app W (liftFun W s) = φ.app W s :=
    (cyclicStep_ker_surj hLC hLL' hg hL' hcolon W (φ.app W s)
      (cyclicStep_ker_app_eq_zero hLL' φ hφ W s)).choose_spec
  { val :=
      { app := fun W ↦ ModuleCat.ofHom (X := M.val.obj W) (Y := FPush.val.obj W)
          { toFun := fun (s : Γ(M, W.unop)) ↦ liftFun W.unop s
            map_add' := fun (s₁ s₂ : Γ(M, W.unop)) ↦ by
              apply cyclicStepMulHom_app_injective hLC hg hcolon W.unop
              change μ.app W.unop (liftFun W.unop (s₁ + s₂)) =
                μ.app W.unop (liftFun W.unop s₁ + liftFun W.unop s₂)
              rw [hlift_spec, map_add, map_add, hlift_spec, hlift_spec]
            map_smul' := fun (a : Γ(Proj L.quotientGrading, W.unop))
                (s : Γ(M, W.unop)) ↦ by
              apply cyclicStepMulHom_app_injective hLC hg hcolon W.unop
              change μ.app W.unop (liftFun W.unop (a • s)) =
                μ.app W.unop (a • liftFun W.unop s)
              rw [hlift_spec, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
                hlift_spec] }
        naturality := fun {W₁ W₂} h ↦ by
          ext (s : Γ(M, W₁.unop))
          apply cyclicStepMulHom_app_injective hLC hg hcolon W₂.unop
          change μ.app W₂.unop (liftFun W₂.unop (M.presheaf.map h s)) =
            μ.app W₂.unop (FPush.presheaf.map h (liftFun W₁.unop s))
          have hnatμ := NatTrans.naturality_apply μ.mapPresheaf h (liftFun W₁.unop s)
          have hnatφ := NatTrans.naturality_apply φ.mapPresheaf h s
          simp only [Scheme.Modules.mapPresheaf_app] at hnatμ hnatφ
          rw [hlift_spec, hnatφ, ← hlift_spec W₁.unop s, ← hnatμ] } }

private lemma cyclicStepKerLift_comp {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    {M : (Proj L.quotientGrading).Modules}
    (φ : M ⟶ Proj.twistingSheaf L.quotientGrading (e : ℤ))
    (hφ : φ ≫ projQuotientRestrictMap hLL' (e : ℤ) = 0) :
    cyclicStepKerLift hLC hLL' hg hL' hcolon φ hφ ≫ cyclicStepMulHom hLC hg hcolon = φ := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  exact (cyclicStep_ker_surj hLC hLL' hg hL' hcolon W (φ.app W s)
    (cyclicStep_ker_app_eq_zero hLL' φ hφ W s)).choose_spec

/-- **Cyclic-step short exact sequence on `Proj`**:
`0 ⟶ (i_C)_* 𝒪_{Proj C} → 𝒪_{Proj L}(e) → (i_Z)_* 𝒪_{Proj L'}(e) ⟶ 0`. -/
theorem cyclicStep_shortExact {L C L' : HomogeneousIdeal 𝒜} (hLC : L ≤ C) (hLL' : L ≤ L')
    {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : A, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal) :
    (ShortComplex.mk
      (cyclicStepMulHom hLC hg hcolon)
      (Proj.twistingSheafMap (quotientGradedHom hLL')
        (irrelevant_le_map_quotientGradedHom hLL') (e : ℤ) :
        Proj.twistingSheaf L.quotientGrading (e : ℤ) ⟶
          (Scheme.Modules.pushforward (projQuotientMap hLL')).obj
            (Proj.twistingSheaf L'.quotientGrading (e : ℤ)))
      (cyclicStep_comp_eq_zero hLC hLL' hg
        (by rw [hL']; exact Ideal.mem_sup_right (Ideal.subset_span rfl)) hcolon)).ShortExact := by
  let μ := cyclicStepMulHom hLC hg hcolon
  let ρ : Proj.twistingSheaf L.quotientGrading (e : ℤ) ⟶
      (Scheme.Modules.pushforward (projQuotientMap hLL')).obj
        (Proj.twistingSheaf L'.quotientGrading (e : ℤ)) :=
    Proj.twistingSheafMap (quotientGradedHom hLL')
      (irrelevant_le_map_quotientGradedHom hLL') (e : ℤ)
  have hcomp : μ ≫ ρ = 0 :=
    cyclicStep_comp_eq_zero hLC hLL' hg
      (by rw [hL']; exact Ideal.mem_sup_right (Ideal.subset_span rfl)) hcolon
  have hmono : Mono μ := by
    apply (SheafOfModules.forget _).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro W
    exact cyclicStepMulHom_app_injective hLC hg hcolon W.unop
  have hepi : Epi ρ := epi_twistingSheafMap_quotient hLL' (e : ℤ)
  have hlim : IsLimit (KernelFork.ofι μ hcomp) :=
    KernelFork.IsLimit.ofι _ _
      (fun {M} φ hφ ↦ cyclicStepKerLift hLC hLL' hg hL' hcolon φ hφ)
      (fun {M} φ hφ ↦ cyclicStepKerLift_comp hLC hLL' hg hL' hcolon φ hφ)
      (fun {M} φ hφ m hm ↦ by
        rw [← cancel_mono μ]
        exact hm.trans (cyclicStepKerLift_comp hLC hLL' hg hL' hcolon φ hφ).symm)
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ hlim
      mono_f := hmono
      epi_g := hepi }

end CyclicStepSES

/-! ### Polynomial-Quotient Twisting Sheaf Isomorphisms and Cyclic-Step Vanishing Transfer -/

section PolynomialQuotientCyclicStep
attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {κ : Type u} [CommRing κ] {N : ℕ}

theorem iSup_basicOpen_ulift_eq_top
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) :
    ⨆ j : ULift.{u} (Fin (N + 1)),
      Proj.basicOpen L.quotientGrading
        (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down)) = ⊤ :=
  le_antisymm le_top <| by
    rw [← L.iSup_basicOpen_eq_top]
    exact iSup_le fun j ↦ le_iSup
      (fun k : ULift.{u} (Fin (N + 1)) ↦
        Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X k.down)))
      (ULift.up j)

/-- The twisting sheaf `𝒪(m)` on `Proj (κ[X] ⧸ L)` packaged as an `InvertibleSheaf`. -/
@[expose] def projQuotientTwistingInvertible
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) (m : ℤ) :
    InvertibleSheaf (Proj L.quotientGrading) := projQuotientTwisting L m

@[simp] theorem projQuotientTwistingInvertible_obj
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) (m : ℤ) :
    (projQuotientTwistingInvertible L m).obj = Proj.twistingSheaf L.quotientGrading m := rfl

theorem projQuotientTwistingInvertible_mk_zpow
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) (m : ℤ) :
    LineBundleClass.mk (projQuotientTwistingInvertible L m) =
      LineBundleClass.mk ((projQuotientTwistingInvertible L 1).zpow m) := by
  rw [InvertibleSheaf.mk_zpow]; exact lineBundleClass_projQuotientTwisting_eq_zpow L m

theorem nonempty_projQuotientTwisting_tensorIso
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)) (m n : ℤ) :
    Nonempty (Proj.twistingSheaf L.quotientGrading m ⊗ Proj.twistingSheaf L.quotientGrading n ≅
      Proj.twistingSheaf L.quotientGrading (m + n)) :=
  let L₁ := projQuotientTwistingInvertible L m
  let L₂ := projQuotientTwistingInvertible L n
  ⟨(InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫
    Scheme.Modules.isoOfSheafIso (Proj L.quotientGrading)
      (eqToIso (InvertibleSheaf.tensorProduct_obj L₁ L₂) ≪≫
        Proj.twistingSheaf.tensorProductIso
          (fun j : ULift.{u} (Fin (N + 1)) ↦ Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down))
          (fun j ↦ L.mk_X_mem_quotientGrading j.down) (iSup_basicOpen_ulift_eq_top L) m n)⟩

theorem nonempty_projQuotientMap_pullback_twistingSheafIso
    {L C : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)}
    (hLC : L ≤ C) (m : ℤ) :
    Nonempty ((Scheme.Modules.pullback (projQuotientMap hLC)).obj
        (Proj.twistingSheaf L.quotientGrading m) ≅
      Proj.twistingSheaf C.quotientGrading m) :=
  ⟨Proj.pullbackTwistingSheafIso (quotientGradedHom hLC) (irrelevant_le_map_quotientGradedHom hLC)
    (fun j : Fin (N + 1) ↦ Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j))
    L.mk_X_mem_quotientGrading L.iSup_basicOpen_eq_top m⟩
end

/-- **Cyclic-step Fujita vanishing transfer on `Proj`**: if `L ≤ C` are homogeneous ideals in
`κ[X₀, …, X_N]`, `g` is homogeneous of degree `e`, `L' = L ⊔ ⟨g⟩`, and `(L : g) = C`, then
vanishing of `H^q(Proj C, 𝒪(m - e) ⊗ G_C)` and `H^q(Proj L', 𝒪(m) ⊗ G')` for all globally
generated invertible sheaves transfers to `H^q(Proj L, 𝒪(m) ⊗ G)`. -/
theorem fujita_vanishing_at_deg_of_cyclic_step {κ : Type u} [Field κ] {N : ℕ}
    {L C L' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)}
    (hLC : L ≤ C) (hLL' : L ≤ L') {e : ℕ} {g : MvPolynomial (Fin (N + 1)) κ}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ e)
    (hL' : L'.toIdeal = L.toIdeal ⊔ Ideal.span {g})
    (hcolon : ∀ f : MvPolynomial (Fin (N + 1)) κ, f * g ∈ L.toIdeal ↔ f ∈ C.toIdeal)
    (m : ℤ) (q : ℕ)
    (hC : ∀ (G : InvertibleSheaf (Proj C.quotientGrading)), G.IsGloballyGenerated →
      Subsingleton (Cohomology (Proj.twistingSheaf C.quotientGrading (m - (e : ℤ)) ⊗ G.obj) q))
    (hZ : ∀ (G : InvertibleSheaf (Proj L'.quotientGrading)), G.IsGloballyGenerated →
      Subsingleton (Cohomology (Proj.twistingSheaf L'.quotientGrading m ⊗ G.obj) q)) :
    ∀ (G : InvertibleSheaf (Proj L.quotientGrading)), G.IsGloballyGenerated →
      Subsingleton (Cohomology (Proj.twistingSheaf L.quotientGrading m ⊗ G.obj) q) := by
  intro G hG
  let X := Proj L.quotientGrading
  let iC := projQuotientMap hLC
  let iZ := projQuotientMap hLL'
  have _ : IsClosedImmersion iC := isClosedImmersion_projQuotientMap hLC
  have _ : IsClosedImmersion iZ := isClosedImmersion_projQuotientMap hLL'
  have hS := cyclicStep_shortExact hLC hLL' hg hL' hcolon
  let Ome : InvertibleSheaf X := projQuotientTwistingInvertible L (m - (e : ℤ))
  have _ : Ome.obj.IsLocallyFree := isLocallyFree_invertibleObjFV Ome
  have _ : Ome.obj.IsFiniteType := isFiniteType_invertibleObjFV Ome
  have _ : G.obj.IsLocallyFree := isLocallyFree_invertibleObjFV G
  have _ : G.obj.IsFiniteType := isFiniteType_invertibleObjFV G
  have hS' := Scheme.Modules.shortExact_map_tensorRight G.obj
    (Scheme.Modules.shortExact_map_tensorRight Ome.obj hS)
  let OmeFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj Ome
  let GFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj G
  obtain ⟨ePullC⟩ := nonempty_projQuotientMap_pullback_twistingSheafIso hLC (m - (e : ℤ))
  let eC_me : ((FiniteLocallyFreeSheaf.pullback iC).obj OmeFLF).obj ≅
      Proj.twistingSheaf C.quotientGrading (m - (e : ℤ)) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iC OmeFLF) ≪≫ ePullC
  let eC_G : ((FiniteLocallyFreeSheaf.pullback iC).obj GFLF).obj ≅
      ((InvertibleSheaf.pullback iC).obj G).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iC GFLF)
  let e1C : (Scheme.Modules.pushforward iC).obj (𝟙_ (Proj C.quotientGrading).Modules) ⊗
        Ome.obj ≅
      (Scheme.Modules.pushforward iC).obj (Proj.twistingSheaf C.quotientGrading (m - (e : ℤ))) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iC OmeFLF).app _ ≪≫
      (Scheme.Modules.pushforward iC).mapIso (ρ_ _ ≪≫ eC_me)
  let e2C : ((Scheme.Modules.pushforward iC).obj (𝟙_ (Proj C.quotientGrading).Modules) ⊗
        Ome.obj) ⊗ G.obj ≅
      (Scheme.Modules.pushforward iC).obj
        (Proj.twistingSheaf C.quotientGrading (m - (e : ℤ)) ⊗
          ((InvertibleSheaf.pullback iC).obj G).obj) :=
    whiskerRightIso e1C G.obj ≪≫ β_ _ _ ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iC GFLF).app _ ≪≫
      (Scheme.Modules.pushforward iC).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eC_G)
  have h1_van : Subsingleton (Cohomology
      (((Scheme.Modules.pushforward iC).obj (𝟙_ (Proj C.quotientGrading).Modules) ⊗
        Ome.obj) ⊗ G.obj) q) := by
    rw [fujita_subsingleton_cohomology_congr e2C q]
    exact (cohomologyPushforwardIso iC _ q).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr (hC _ (hG.pullback iC))
  obtain ⟨ePullZ⟩ := nonempty_projQuotientMap_pullback_twistingSheafIso hLL' (m - (e : ℤ))
  obtain ⟨eTenZ⟩ := nonempty_projQuotientTwisting_tensorIso L' (e : ℤ) (m - (e : ℤ))
  let eZ_me : ((FiniteLocallyFreeSheaf.pullback iZ).obj OmeFLF).obj ≅
      Proj.twistingSheaf L'.quotientGrading (m - (e : ℤ)) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ OmeFLF) ≪≫ ePullZ
  let eZ_G : ((FiniteLocallyFreeSheaf.pullback iZ).obj GFLF).obj ≅
      ((InvertibleSheaf.pullback iZ).obj G).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ GFLF)
  let eZ_add : Proj.twistingSheaf L'.quotientGrading (e : ℤ) ⊗
        Proj.twistingSheaf L'.quotientGrading (m - (e : ℤ)) ≅
      Proj.twistingSheaf L'.quotientGrading m :=
    eTenZ ≪≫ eqToIso (by congr 1; omega)
  let e1Z : (Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading (e : ℤ)) ⊗ Ome.obj ≅
      (Scheme.Modules.pushforward iZ).obj (Proj.twistingSheaf L'.quotientGrading m) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ OmeFLF).app _ ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eZ_me ≪≫ eZ_add)
  let e2Z : ((Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading (e : ℤ)) ⊗ Ome.obj) ⊗ G.obj ≅
      (Scheme.Modules.pushforward iZ).obj
        (Proj.twistingSheaf L'.quotientGrading m ⊗
          ((InvertibleSheaf.pullback iZ).obj G).obj) :=
    whiskerRightIso e1Z G.obj ≪≫ β_ _ _ ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ GFLF).app _ ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (β_ _ _ ≪≫ whiskerLeftIso _ eZ_G)
  have h3_van : Subsingleton (Cohomology
      (((Scheme.Modules.pushforward iZ).obj (Proj.twistingSheaf L'.quotientGrading (e : ℤ)) ⊗
        Ome.obj) ⊗ G.obj) q) := by
    rw [fujita_subsingleton_cohomology_congr e2Z q]
    exact (cohomologyPushforwardIso iZ _ q).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr (hZ _ (hG.pullback iZ))
  have h2_van := Scheme.Modules.subsingleton_cohomology_X₂ hS' q h1_van h3_van
  obtain ⟨eTenL⟩ := nonempty_projQuotientTwisting_tensorIso L (e : ℤ) (m - (e : ℤ))
  let eMid : (Proj.twistingSheaf L.quotientGrading (e : ℤ) ⊗ Ome.obj) ⊗ G.obj ≅
      Proj.twistingSheaf L.quotientGrading m ⊗ G.obj :=
    whiskerRightIso (eTenL ≪≫ eqToIso (by congr 1; omega)) G.obj
  exact (fujita_subsingleton_cohomology_congr eMid q).mp h2_van

end PolynomialQuotientCyclicStep

end

end AlgebraicGeometry
