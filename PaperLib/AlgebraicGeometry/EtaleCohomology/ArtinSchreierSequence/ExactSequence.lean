module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.Kernel

import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra
import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Cover
import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Dichotomy
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# The Artin–Schreier Short Exact Sequence, Long Exact Cohomology Sequence, and Witnesses

This module proves local surjectivity of the Artin–Schreier endomorphism `℘_S : 𝔾_a ⟶ 𝔾_a` on the
small étale site `S_ét` via `TauCeti.ArtinSchreierAlg`, establishes short exactness of
`0 ⟶ (ℤ/pℤ)_{S_ét} ⟶ 𝔾_a ⟶ 𝔾_a ⟶ 0`, constructs the long exact cohomology sequence and
connecting homomorphism `artinSchreierDelta : Γ(S, ⊤) →+ H^1(S_ét, (ℤ/pℤ)_{S_ét})` with its
quotient isomorphism under `Subsingleton (S.smallEtaleGa.H 1)`, and provides nontriviality
witnesses over `Spec(𝔽_p)` alongside vanishing and surjectivity over separably closed fields.

## Main declarations

- `AlgebraicGeometry.Scheme.isLocallySurjective_smallEtaleArtinSchreierHom`,
  `AlgebraicGeometry.Scheme.epi_smallEtaleArtinSchreierHom`,
  `AlgebraicGeometry.Scheme.smallEtaleArtinSchreierShortComplex`,
  `AlgebraicGeometry.Scheme.shortExact_smallEtaleArtinSchreierShortComplex`
- `AlgebraicGeometry.Scheme.injective_H0_map_smallEtaleZModToGa`,
  `AlgebraicGeometry.Scheme.exact_H0_smallEtaleArtinSchreier`,
  `AlgebraicGeometry.Scheme.artinSchreierLongExactSequence`,
  `AlgebraicGeometry.Scheme.exact_artinSchreierLongExactSequence`,
  `AlgebraicGeometry.Scheme.artinSchreierGlobalEndo`,
  `AlgebraicGeometry.Scheme.artinSchreierDelta`,
  `AlgebraicGeometry.Scheme.artinSchreierDelta_eq_zero_iff`,
  `AlgebraicGeometry.Scheme.mem_ker_artinSchreierDelta_iff`,
  `AlgebraicGeometry.Scheme.ker_artinSchreierDelta_eq_range`,
  `AlgebraicGeometry.Scheme.surjective_artinSchreierDelta_of_subsingleton_H1_Ga`,
  `AlgebraicGeometry.Scheme.artinSchreierQuotientAddEquivH1`
- `AlgebraicGeometry.Scheme.natCast_p_spec_zmod_eq_zero`,
  `AlgebraicGeometry.Scheme.artinSchreierDelta_one_spec_zmod_ne_zero`,
  `AlgebraicGeometry.Scheme.nontrivial_H1_smallEtaleZMod_spec_zmod`,
  `AlgebraicGeometry.Scheme.subsingleton_H_succ_smallEtaleZMod_of_isSepClosed`,
  `AlgebraicGeometry.Scheme.surjective_artinSchreier_of_isSepClosed`
-/

public noncomputable section

open CategoryTheory Limits Opposite Polynomial AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-! ### 1. The Artin–Schreier Short Exact Sequence and Long Exact Cohomology Sequence -/

section ArtinSchreierExactSequence

private lemma charP_of_prime_natCast_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] (hR : (p : R) = 0) : CharP R p := by
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (ringChar.dvd hR) with h1 | hp
  · exact False.elim ((CharP.char_ne_one R (ringChar R)) h1)
  · exact hp ▸ ringChar.charP R

private lemma faithfullyFlat_artinSchreierAlg {A : Type u} [CommRing A]
    (p : ℕ) [Fact p.Prime] (a : A) : Module.FaithfullyFlat A (TauCeti.ArtinSchreierAlg p a) := by
  cases subsingleton_or_nontrivial A
  · exact ⟨fun m hm ↦ False.elim (hm.ne_top (Subsingleton.elim m ⊤))⟩
  · exact (monic_artinSchreierPoly p a).faithfullyFlat_adjoinRoot
      (by rw [natDegree_artinSchreierPoly]; exact (Fact.out : p.Prime).pos)

private lemma surjective_specMap_artinSchreierAlg {A : Type u} [CommRing A]
    (p : ℕ) [Fact p.Prime] (a : A) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.ArtinSchreierAlg p a)))) := by
  have := faithfullyFlat_artinSchreierAlg p a
  exact ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2

private lemma etale_specMap_artinSchreierAlg {A : Type u} [CommRing A]
    (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) (a : A) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.ArtinSchreierAlg p a)))) := by
  cases subsingleton_or_nontrivial A
  · have : Algebra.IsStandardEtale A (TauCeti.ArtinSchreierAlg p a) :=
      Polynomial.Monic.isStandardEtale_adjoinRoot (monic_artinSchreierPoly p a)
        ⟨0, 0, by simp [Subsingleton.elim (1 : A[X]) 0]⟩
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  · have : CharP A p := charP_of_prime_natCast_eq_zero hA
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)

private lemma lift_section_spec_artinSchreier {T : Scheme.{u}} {A : CommRingCat.{u}}
    (g₀ : Spec A ⟶ T) (p : ℕ) (a : Γ(T, ⊤)) (a_A : A)
    (ha_A : a_A = (g₀.appTop ≫ (Scheme.ΓSpecIso A).hom) a) :
    ∃ b : Γ(Spec (.of (TauCeti.ArtinSchreierAlg p a_A)), ⊤),
      b ^ p - b =
        (Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.ArtinSchreierAlg p a_A))) ≫
          g₀).appTop a := by
  let B := CommRingCat.of (TauCeti.ArtinSchreierAlg p a_A)
  let q := Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.ArtinSchreierAlg p a_A)))
  refine ⟨(Scheme.ΓSpecIso B).inv (TauCeti.artinSchreierRoot p a_A), ?_⟩
  rw [← map_pow, ← map_sub, TauCeti.artinSchreierRoot_pow_sub_self]
  have hnat := congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap A (TauCeti.ArtinSchreierAlg p a_A)))) a_A)
  have haA : (Scheme.ΓSpecIso A).inv a_A = g₀.appTop a := by
    rw [ha_A, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hnat ⊢
  exact hnat.trans (congrArg q.appTop haA)

private lemma exists_etale_arrows_artinSchreier_eq (S : Scheme.{u}) (U : S.Etale)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (a : Γ(U.left, ⊤)) :
    ∃ (ι : Type u) (Z : ι → S.Etale) (g : ∀ i, Z i ⟶ U),
      Sieve.ofArrows Z g ∈ S.smallEtaleTopology U ∧
      ∀ i, ∃ b : Γ((Z i).left, ⊤), b ^ p - b = (g i).left.appTop a := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let 𝒰 := U.left.affineOpenCover
  let a_i : ∀ i : 𝒰.I₀, 𝒰.X i := fun i ↦ ((𝒰.f i).appTop ≫ (Scheme.ΓSpecIso (𝒰.X i)).hom) a
  have hp_i : ∀ i : 𝒰.I₀, (p : 𝒰.X i) = 0 := fun i ↦ by
    rw [← map_natCast ((𝒰.f i ≫ U.hom).appTop ≫ (Scheme.ΓSpecIso (𝒰.X i)).hom).hom, hS, map_zero]
  let p_i : ∀ i : 𝒰.I₀,
      Spec (.of (TauCeti.ArtinSchreierAlg p (a_i i))) ⟶ Spec (𝒰.X i) := fun i ↦
    Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X i) (TauCeti.ArtinSchreierAlg p (a_i i))))
  have hp_etale : ∀ i : 𝒰.I₀, Etale (p_i i) := fun i ↦
    etale_specMap_artinSchreierAlg p (hp_i i) (a_i i)
  have hZ_etale : ∀ i : 𝒰.I₀, Etale ((p_i i ≫ 𝒰.f i) ≫ U.hom) := fun i ↦ by
    have := hp_etale i
    exact MorphismProperty.comp_mem (@Etale) (p_i i ≫ 𝒰.f i) U.hom
      (MorphismProperty.comp_mem (@Etale) (p_i i) (𝒰.f i) inferInstance inferInstance) U.prop
  let Z : 𝒰.I₀ → S.Etale := fun i ↦ @Etale.mk S _ ((p_i i ≫ 𝒰.f i) ≫ U.hom) (hZ_etale i)
  let g : ∀ i : 𝒰.I₀, Z i ⟶ U := fun i ↦
    (Etale.forget S).preimage (Over.homMk (p_i i ≫ 𝒰.f i) rfl)
  have hg_left : ∀ i : 𝒰.I₀, (g i).left = p_i i ≫ 𝒰.f i := fun i ↦
    congrArg CommaMorphism.left ((Etale.forget S).map_preimage _)
  refine ⟨𝒰.I₀, Z, g, ?_, fun i ↦ ?_⟩
  · rw [ofArrows_mem_smallEtaleTopology_iff]; ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, y, rfl⟩ := 𝒰.openCover.exists_eq x
    obtain ⟨z, rfl⟩ := (surjective_specMap_artinSchreierAlg p (a_i i)).1 y
    exact ⟨i, z, by rw [hg_left i]; rfl⟩
  · obtain ⟨b_i, hb_i⟩ := lift_section_spec_artinSchreier (𝒰.f i) p a (a_i i) rfl
    exact ⟨b_i, hb_i.trans (congrArg (fun (k : (Z i).left ⟶ U.left) ↦ k.appTop a)
      (hg_left i).symm)⟩

/-- When `p` is prime and `(p : Γ(S, ⊤)) = 0`, `S.smallEtaleArtinSchreierHom p hS` is locally
surjective for `S.smallEtaleTopology`. -/
theorem isLocallySurjective_smallEtaleArtinSchreierHom (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) :
    Sheaf.IsLocallySurjective (S.smallEtaleArtinSchreierHom p hS) where
  imageSieve_mem {U} a := by
    obtain ⟨ι, Z, g, hcov, hb⟩ := exists_etale_arrows_artinSchreier_eq S U p hS a
    refine S.smallEtaleTopology.superset_covering ?_ hcov
    rintro W f ⟨W₀, h, _, ⟨i⟩, rfl⟩
    obtain ⟨b_i, hb_i⟩ := hb i
    let b_Z : ToType (S.smallEtaleGa.obj.obj (op (Z i))) := b_i
    refine ⟨S.smallEtaleGa.obj.map h.op b_Z, ?_⟩
    rw [NatTrans.naturality_apply]
    have has : (S.smallEtaleArtinSchreierHom p hS).hom.app (op (Z i)) b_Z =
        S.smallEtaleGa.obj.map (g i).op a :=
      (S.smallEtaleArtinSchreierHom_app_apply p hS (Z i) b_i).trans
        (hb_i.trans (S.smallEtaleGa_map_apply (g i) a).symm)
    rw [has, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- When `p` is prime and `(p : Γ(S, ⊤)) = 0`, `S.smallEtaleArtinSchreierHom p hS` is an
epimorphism in `Sheaf S.smallEtaleTopology AddCommGrpCat.{u}`. -/
theorem epi_smallEtaleArtinSchreierHom (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : Epi (S.smallEtaleArtinSchreierHom p hS) :=
  have := isLocallySurjective_smallEtaleArtinSchreierHom S p hS
  Sheaf.epi_of_isLocallySurjective _

/-- The Artin–Schreier short complex `(ℤ/pℤ)_{S_ét} ⟶ 𝔾_a ⟶ 𝔾_a` on `S_ét`. -/
@[expose] def smallEtaleArtinSchreierShortComplex (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (S.smallEtaleZModToGa p hS) (S.smallEtaleArtinSchreierHom p hS)
    (S.smallEtaleZModToGa_comp_artinSchreierHom p hS)

/-- Definitional unfolding of `S.smallEtaleArtinSchreierShortComplex p hS`. -/
theorem smallEtaleArtinSchreierShortComplex_def (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : S.smallEtaleArtinSchreierShortComplex p hS =
      ShortComplex.mk (S.smallEtaleZModToGa p hS) (S.smallEtaleArtinSchreierHom p hS)
        (S.smallEtaleZModToGa_comp_artinSchreierHom p hS) := rfl

/-- The first term of `S.smallEtaleArtinSchreierShortComplex p hS` is `S.smallEtaleZMod p`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierShortComplex_X₁ (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    (S.smallEtaleArtinSchreierShortComplex p hS).X₁ = S.smallEtaleZMod p := rfl

/-- The middle term of `S.smallEtaleArtinSchreierShortComplex p hS` is `S.smallEtaleGa`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierShortComplex_X₂ (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    (S.smallEtaleArtinSchreierShortComplex p hS).X₂ = S.smallEtaleGa := rfl

/-- The third term of `S.smallEtaleArtinSchreierShortComplex p hS` is `S.smallEtaleGa`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierShortComplex_X₃ (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    (S.smallEtaleArtinSchreierShortComplex p hS).X₃ = S.smallEtaleGa := rfl

/-- The first morphism of `S.smallEtaleArtinSchreierShortComplex p hS` is
`S.smallEtaleZModToGa p hS`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierShortComplex_f (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    (S.smallEtaleArtinSchreierShortComplex p hS).f = S.smallEtaleZModToGa p hS := rfl

/-- The second morphism of `S.smallEtaleArtinSchreierShortComplex p hS` is
`S.smallEtaleArtinSchreierHom p hS`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierShortComplex_g (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    (S.smallEtaleArtinSchreierShortComplex p hS).g = S.smallEtaleArtinSchreierHom p hS := rfl

/-- **The Artin–Schreier short exact sequence on `S_ét`.** For any scheme `S` and prime `p` with
`(p : Γ(S, ⊤)) = 0`, `0 ⟶ (ℤ/pℤ)_{S_ét} ⟶ 𝔾_a ⟶ 𝔾_a ⟶ 0` is short exact. -/
theorem shortExact_smallEtaleArtinSchreierShortComplex (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : (S.smallEtaleArtinSchreierShortComplex p hS).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((S.smallEtaleArtinSchreierShortComplex p hS).exact_of_f_is_kernel
      (S.isLimitSmallEtaleZModKernelFork p hS))
    (S.instMonoSmallEtaleZModToGa p hS) (epi_smallEtaleArtinSchreierHom S p hS)

/-- The induced map `H^0(S_ét, (ℤ/pℤ)_{S_ét}) →+ H^0(S_ét, 𝔾_a)` is injective. -/
theorem injective_H0_map_smallEtaleZModToGa (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) :
    Function.Injective (Sheaf.H.map (S.smallEtaleZModToGa p hS) 0) := fun x y hxy ↦ by
  let e := Sheaf.H.equiv₀ (S.smallEtaleZMod p) (Etale.mkIdTerminal S)
  apply e.injective
  have h1 : (S.smallEtaleZModToGa p hS).hom.app (op (Etale.mk (𝟙 S))) (e x) =
      (S.smallEtaleZModToGa p hS).hom.app (op (Etale.mk (𝟙 S))) (e y) := by
    rw [Sheaf.H.equiv₀_naturality, Sheaf.H.equiv₀_naturality, hxy]
  have : Mono (S.smallEtaleZModToGa p hS).hom :=
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u}).map_mono (S.smallEtaleZModToGa p hS)
  have : Mono ((S.smallEtaleZModToGa p hS).hom.app (op (Etale.mk (𝟙 S)))) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).mp this h1

/-- Exactness at the first `H^0(S_ét, 𝔾_a)` term of the Artin–Schreier cohomology sequence. -/
theorem exact_H0_smallEtaleArtinSchreier (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (x : S.smallEtaleGa.H 0) :
    Sheaf.H.map (S.smallEtaleArtinSchreierHom p hS) 0 x = 0 ↔
      ∃ z : (S.smallEtaleZMod p).H 0, Sheaf.H.map (S.smallEtaleZModToGa p hS) 0 z = x :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂' (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0) x

/-- The 6-term low-degree Artin–Schreier long exact cohomology sequence in `AddCommGrpCat.{u}`. -/
def artinSchreierLongExactSequence (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : ComposableArrows AddCommGrpCat.{u} 5 :=
  Sheaf.H.longSequence (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0 1 rfl

/-- Exactness of `artinSchreierLongExactSequence S p hS` in `AddCommGrpCat.{u}`. -/
theorem exact_artinSchreierLongExactSequence (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : (artinSchreierLongExactSequence S p hS).Exact :=
  Sheaf.H.longSequence_exact (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0 1 rfl

/-- The global Artin–Schreier additive endomorphism `x ↦ x ^ p - x` on `Γ(S, ⊤)`. -/
def artinSchreierGlobalEndo (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    Γ(S, ⊤) →+ Γ(S, ⊤) :=
  ((S.smallEtaleArtinSchreierHom p hS).hom.app (op (Etale.mk (𝟙 S)))).hom

/-- Evaluating `S.artinSchreierGlobalEndo p hS` at `a : Γ(S, ⊤)` gives `a ^ p - a`. -/
@[simp, grind =] lemma artinSchreierGlobalEndo_apply (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (a : Γ(S, ⊤)) :
    S.artinSchreierGlobalEndo p hS a = a ^ p - a :=
  S.smallEtaleArtinSchreierHom_app_apply p hS (Etale.mk (𝟙 S)) a

/-- The Artin–Schreier connecting homomorphism `δ_AS : Γ(S, ⊤) →+ H^1(S_ét, (ℤ/pℤ)_{S_ét})`. -/
@[expose] def artinSchreierDelta (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : Γ(S, ⊤) →+ (S.smallEtaleZMod p).H 1 :=
  (Sheaf.H.δ (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0 1 rfl).comp
    S.smallEtaleGaH0AddEquiv.symm.toAddMonoidHom

/-- Definitional unfolding of `S.artinSchreierDelta p hS` via the degree-`0` connecting map
`Sheaf.H.δ`. -/
theorem artinSchreierDelta_def (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) : S.artinSchreierDelta p hS =
      (Sheaf.H.δ (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0 1 rfl).comp
        S.smallEtaleGaH0AddEquiv.symm.toAddMonoidHom := rfl

/-- Evaluating `S.artinSchreierDelta p hS` at `a : Γ(S, ⊤)` applies `Sheaf.H.δ` to
`S.smallEtaleGaH0AddEquiv.symm a`. -/
@[simp, grind =] lemma artinSchreierDelta_apply (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (a : Γ(S, ⊤)) : S.artinSchreierDelta p hS a =
      Sheaf.H.δ (shortExact_smallEtaleArtinSchreierShortComplex S p hS) 0 1 rfl
        (S.smallEtaleGaH0AddEquiv.symm a) := rfl

/-- **Kernel of the Artin–Schreier connecting homomorphism.** Under `(p : Γ(S, ⊤)) = 0`,
`S.artinSchreierDelta p hS a = 0` if and only if `a = b ^ p - b` for some `b : Γ(S, ⊤)`. -/
theorem artinSchreierDelta_eq_zero_iff (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (a : Γ(S, ⊤)) :
    S.artinSchreierDelta p hS a = 0 ↔ ∃ b : Γ(S, ⊤), b ^ p - b = a := by
  let hex := shortExact_smallEtaleArtinSchreierShortComplex S p hS
  let T₀ : S.Etale := Etale.mk (𝟙 S)
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_equiv₀_exact₃ hex (Etale.mkIdTerminal S) a ha
    let x₂' : Γ(T₀.left, ⊤) := x₂
    have hx₂'' : (S.smallEtaleArtinSchreierHom p hS).hom.app (op T₀) x₂' = a := hx₂
    exact ⟨x₂', (S.smallEtaleArtinSchreierHom_app_apply p hS T₀ x₂').symm.trans hx₂''⟩
  · let b₀ : (S.smallEtaleArtinSchreierShortComplex p hS).X₂.obj.obj (op T₀) := b
    have ha_eq : (S.smallEtaleArtinSchreierShortComplex p hS).g.hom.app (op T₀) b₀ = a :=
      (S.smallEtaleArtinSchreierHom_app_apply p hS T₀ b).trans hb
    let e₂ := Sheaf.H.equiv₀ (S.smallEtaleArtinSchreierShortComplex p hS).X₂ (Etale.mkIdTerminal S)
    let e₃ := Sheaf.H.equiv₀ (S.smallEtaleArtinSchreierShortComplex p hS).X₃ (Etale.mkIdTerminal S)
    refine ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃' hex 0 1 rfl) (e₃.symm a)).mpr ⟨e₂.symm b₀, ?_⟩
    exact (Sheaf.H.equiv₀_symm_naturality (Etale.mkIdTerminal S)
      (S.smallEtaleArtinSchreierShortComplex p hS).g b₀).trans (congrArg e₃.symm ha_eq)

/-- Subgroup-level characterization of `(S.artinSchreierDelta p hS).ker` as the range of
`S.artinSchreierGlobalEndo p hS`. -/
@[grind =] theorem mem_ker_artinSchreierDelta_iff (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (a : Γ(S, ⊤)) :
    a ∈ (S.artinSchreierDelta p hS).ker ↔ a ∈ (S.artinSchreierGlobalEndo p hS).range := by
  rw [AddMonoidHom.mem_ker, artinSchreierDelta_eq_zero_iff, AddMonoidHom.mem_range]
  simp only [artinSchreierGlobalEndo_apply]

/-- Exact equality `(S.artinSchreierDelta p hS).ker = (S.artinSchreierGlobalEndo p hS).range`. -/
theorem ker_artinSchreierDelta_eq_range (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) :
    (S.artinSchreierDelta p hS).ker = (S.artinSchreierGlobalEndo p hS).range := by
  ext a; exact mem_ker_artinSchreierDelta_iff S p hS a

/-- Whenever `Subsingleton (S.smallEtaleGa.H 1)`, `artinSchreierDelta S p hS` is surjective. -/
theorem surjective_artinSchreierDelta_of_subsingleton_H1_Ga (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) [Subsingleton (S.smallEtaleGa.H 1)] :
    Function.Surjective (S.artinSchreierDelta p hS) := by
  intro x₁
  have hex := shortExact_smallEtaleArtinSchreierShortComplex S p hS
  have hx₁ : Sheaf.H.map (S.smallEtaleZModToGa p hS) 1 x₁ = 0 := Subsingleton.elim _ _
  obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hex x₁ hx₁ rfl
  let x₃' : S.smallEtaleGa.H 0 := x₃
  refine ⟨S.smallEtaleGaH0AddEquiv x₃', ?_⟩
  rw [artinSchreierDelta_apply, AddEquiv.symm_apply_apply]; exact hx₃

/-- **Cohomological Artin–Schreier isomorphism under `H^1(S_ét, 𝔾_a) = 0`.** Whenever
`Subsingleton (S.smallEtaleGa.H 1)`, `artinSchreierDelta` induces
`Γ(S, ⊤) ⧸ (S.artinSchreierGlobalEndo p hS).range ≃+ H^1(S_ét, (ℤ/pℤ)_{S_ét})`. -/
def artinSchreierQuotientAddEquivH1 (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) [Subsingleton (S.smallEtaleGa.H 1)] :
    (Γ(S, ⊤) ⧸ (S.artinSchreierGlobalEndo p hS).range) ≃+ (S.smallEtaleZMod p).H 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_artinSchreierDelta_eq_range S p hS).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (S.artinSchreierDelta p hS)
      (surjective_artinSchreierDelta_of_subsingleton_H1_Ga S p hS))

/-- On the coset `QuotientAddGroup.mk a`, `S.artinSchreierQuotientAddEquivH1 p hS` agrees with
`S.artinSchreierDelta p hS a`. -/
@[simp, grind =] lemma artinSchreierQuotientAddEquivH1_mk (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) [Subsingleton (S.smallEtaleGa.H 1)] (a : Γ(S, ⊤)) :
    S.artinSchreierQuotientAddEquivH1 p hS (QuotientAddGroup.mk a) =
      S.artinSchreierDelta p hS a := by
  simp [artinSchreierQuotientAddEquivH1, QuotientAddGroup.quotientKerEquivOfSurjective]

end ArtinSchreierExactSequence

/-! ### 2. Non-Vacuity Over `Spec(𝔽_p)` vs. Vanishing Over Separably Closed Fields -/

section Witnesses

/-- Over `S = Spec (.of (ZMod p))`, the natural number `p` casts to `0` in `Γ(S, ⊤)`. -/
theorem natCast_p_spec_zmod_eq_zero (p : ℕ) : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (.of (ZMod p))).inv.hom, ZMod.natCast_self, map_zero]

/-- Over `S = Spec (.of (ZMod p))` (`p` prime), `1 ∈ Γ(S, ⊤)` maps to a nonzero class under
`artinSchreierDelta`. -/
theorem artinSchreierDelta_one_spec_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    artinSchreierDelta (Spec (.of (ZMod p))) p (natCast_p_spec_zmod_eq_zero p) 1 ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ :=
    (artinSchreierDelta_eq_zero_iff (Spec (.of (ZMod p))) p (natCast_p_spec_zmod_eq_zero p) 1).mp
      h0
  let c : ZMod p := (Scheme.ΓSpecIso (.of (ZMod p))).hom b
  have hc : c ^ p - c = 1 := by
    have hb' := congrArg (Scheme.ΓSpecIso (.of (ZMod p))).hom hb
    rwa [map_sub, map_pow, map_one] at hb'
  rw [ZMod.pow_card, sub_self] at hc
  exact zero_ne_one hc

/-- `H^1_ét(Spec(𝔽_p), ℤ/pℤ)` is nontrivial for every prime `p`. -/
theorem nontrivial_H1_smallEtaleZMod_spec_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (((Spec (.of (ZMod p))).smallEtaleZMod p).H 1) :=
  ⟨⟨_, 0, artinSchreierDelta_one_spec_zmod_ne_zero p⟩⟩

/-- Over any separably closed field `Ω`, `H^{n + 1}_ét(Spec Ω, ℤ/mℤ)` vanishes (`Subsingleton`). -/
instance subsingleton_H_succ_smallEtaleZMod_of_isSepClosed (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (m n : ℕ) :
    Subsingleton (((Spec (.of Ω)).smallEtaleZMod m).H (n + 1)) :=
  subsingleton_H_succ_of_isSepClosed Ω ((Spec (.of Ω)).smallEtaleZMod m) n

/-- **Cohomological surjectivity of `℘ : Ω → Ω` over a separably closed field.** For any separably
closed field `Ω` of prime characteristic `p`, vanishing of `H^1_ét(Spec Ω, ℤ/pℤ)` implies that
every `a : Ω` equals `b ^ p - b` for some `b : Ω`. -/
theorem surjective_artinSchreier_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (a : Ω) : ∃ b : Ω, b ^ p - b = a := by
  have hp0 : (p : Γ(Spec (.of Ω), ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (.of Ω)).inv.hom, CharP.cast_eq_zero, map_zero]
  let a_S : Γ(Spec (.of Ω), ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv a
  have hδ0 : artinSchreierDelta (Spec (.of Ω)) p hp0 a_S = 0 := Subsingleton.elim _ _
  obtain ⟨b_S, hb_S⟩ := (artinSchreierDelta_eq_zero_iff (Spec (.of Ω)) p hp0 a_S).mp hδ0
  refine ⟨(Scheme.ΓSpecIso (.of Ω)).hom b_S, ?_⟩
  have hb := congrArg (Scheme.ΓSpecIso (.of Ω)).hom hb_S
  simpa [a_S, map_sub, map_pow] using hb

end Witnesses

end AlgebraicGeometry.Scheme
