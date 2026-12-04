module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Cover
public import PaperLib.CategoryTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.AlgebraicGeometry.FiniteEtale.Kummer

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Algebra.Pi
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Etale.Splitting

/-!
# Artin–Schreier Field Dichotomy and Non-Galois Kummer Separation over `ℚ`

This module establishes the sharp dichotomy for Artin–Schreier finite étale covers over fields of
characteristic `p` and contrasts connected Galois versus connected non-Galois Kummer covers over
`Spec (.of ℚ)`:

1. **Characteristic-`p` field dichotomy**: over a field `K` of characteristic `p`,
   `artinSchreierCover p a` has Galois degree `p`, is `IsSplitTrivial` if and only if
   `∃ r : K, r ^ p - r = a`, and otherwise is connected and `IsGalois` with automorphism group of
   order `p` (realized by the injective `ZMod p`-deck homomorphism `artinSchreierCoverDeckHom`).
2. **Connected Galois versus non-Galois Kummer covers over `Spec (.of ℚ)`**: the quadratic Kummer
   cover `quadraticNegOneKummerCoverRat` (`X ^ 2 + 1`) is connected and Galois of degree `2`,
   whereas the cubic Kummer cover `cubicTwoKummerCoverRat` (`X ^ 3 - 2`) is connected of degree `3`
   with trivial automorphism group (`Nat.card = 1`) and hence not Galois.

## Main declarations

- `TauCeti.FiniteEtaleScheme.degree_artinSchreierCover`,
  `TauCeti.FiniteEtaleScheme.isSplitTrivial_artinSchreierCover_iff`,
  `TauCeti.FiniteEtaleScheme.isConnected_artinSchreierCover_of_forall_pow_sub_ne`,
  `TauCeti.FiniteEtaleScheme.isConnected_artinSchreierCover_iff`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeckHom_injective`,
  `TauCeti.FiniteEtaleScheme.card_aut_artinSchreierCover_of_forall_pow_sub_ne`,
  `TauCeti.FiniteEtaleScheme.isGalois_artinSchreierCover_of_forall_pow_sub_ne`
- `TauCeti.FiniteEtaleScheme.quadraticNegOneKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.isConnected_quadraticNegOneKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.degree_quadraticNegOneKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.isGalois_quadraticNegOneKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.cubicTwoKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.isConnected_cubicTwoKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.degree_cubicTwoKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.instSubsingletonAutCubicTwoKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.card_aut_cubicTwoKummerCoverRat`,
  `TauCeti.FiniteEtaleScheme.not_isGalois_cubicTwoKummerCoverRat`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial

universe u

namespace TauCeti

namespace FiniteEtaleScheme

/-! ### 1. Field Dichotomy over Characteristic `p` -/

private lemma isInitial_iff_isEmpty_finiteEtale {S : Scheme.{u}} (X : FiniteEtaleScheme S) :
    Nonempty (IsInitial X) ↔ IsEmpty X.obj.left := by
  refine ⟨fun ⟨hI⟩ ↦ isInitial_iff_isEmpty.mp
    ⟨hI.isInitialObj ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S) X⟩, fun hE ↦ ?_⟩
  obtain ⟨hInitSch⟩ := isInitial_iff_isEmpty.mpr hE
  refine ⟨IsInitial.ofUniqueHom (fun Y ↦ ObjectProperty.homMk
    (Over.homMk (hInitSch.to Y.obj.left) (hInitSch.hom_ext _ _))) fun Y _ ↦
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hInitSch.hom_ext _ _))⟩

private lemma isConnected_spec_of_field {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [Algebra.Etale K L] :
    PreGaloisCategory.IsConnected ((spec (CommRingCat.of K)).obj (op (.of K L))) := by
  set X := (spec (CommRingCat.of K)).obj (op (.of K L))
  have hXleft : X.obj.left = Spec (.of L) := congrArg Comma.left (spec_obj_obj (.of K) _)
  have hConn : ConnectedSpace X.obj.left := hXleft ▸ inferInstance
  refine ⟨fun hI ↦ not_isEmpty_of_nonempty X.obj.left
    ((isInitial_iff_isEmpty_finiteEtale X).mp ⟨hI⟩), fun Z i _ hni ↦ ?_⟩
  have hZne : Nonempty Z.obj.left := by
    rw [← not_isEmpty_iff, ← isInitial_iff_isEmpty_finiteEtale]; exact fun ⟨hZ⟩ ↦ hni hZ
  have hclopen : IsClopen (Set.range i.hom.left) :=
    ⟨i.hom.left.isClosedMap.isClosed_range, i.hom.left.isOpenEmbedding.isOpen_range⟩
  have : Surjective i.hom.left :=
    ⟨Set.range_eq_univ.mp (hclopen.eq_univ ⟨i.hom.left hZne.some, Set.mem_range_self _⟩)⟩
  have : Epi i := epi_of_surjective i
  exact Balanced.isIso_of_mono_of_epi i

private lemma degree_spec_eq_finrank {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Algebra.Etale K A] :
    GaloisCategory.degree ((spec (CommRingCat.of K)).obj (op (.of K A))) =
      Module.finrank K A := by
  let Ω := AlgebraicClosure K
  let x : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  rw [← GaloisCategory.card_fiber_eq_degree (fiber x),
    Nat.card_congr (specFiberEquiv (.of K) Ω (.of K A)),
    show Nat.card (CommAlgCat.of K A →ₐ[K] Ω) = Nat.card (A →ₐ[K] Ω) from rfl,
    TauCeti.Algebra.Etale.card_algHom_eq_finrank K A Ω]

private noncomputable def isInitialBaseField (K : Type u) [Field K] :
    IsInitial (CommAlgCat.FiniteEtale.of K K) :=
  IsInitial.ofUniqueHom (fun B ↦ CommAlgCat.FiniteEtale.ofHom (Algebra.ofId K B.obj))
    fun _ _ ↦ by ext

private noncomputable def isTerminalSpecBaseField (K : Type u) [Field K] :
    IsTerminal ((spec (CommRingCat.of K)).obj (op (CommAlgCat.FiniteEtale.of K K))) := by
  let E := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (CommRingCat.of K)
  have hT := IsTerminal.isTerminalObj E.functor _ (terminalOpOfInitial (isInitialBaseField K))
  rwa [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor] at hT

private noncomputable def specFullyFaithful (R : CommRingCat.{u}) : (spec R).FullyFaithful :=
  finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor R ▸
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme R).fullyFaithfulFunctor

private lemma nonempty_algHom_of_isSplitTrivial {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [Algebra.Etale K A] [Nontrivial A]
    (h : PreGaloisCategory.IsSplitTrivial ((spec (CommRingCat.of K)).obj (op (.of K A)))) :
    Nonempty (A →ₐ[K] K) := by
  let FF := specFullyFaithful (CommRingCat.of K)
  set X := (spec (CommRingCat.of K)).obj (op (.of K A))
  obtain ⟨ι, hfin, ⟨e⟩⟩ := h
  have hF : Fintype ι := Fintype.ofFinite ι
  have hdeg : 0 < GaloisCategory.degree X := by
    rw [degree_spec_eq_finrank]; exact Module.finrank_pos
  have hdeg_sum : GaloisCategory.degree X = Fintype.card ι := by
    rw [← GaloisCategory.degree_congr e, GaloisCategory.degree_sigma]; simp
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hdeg_sum ▸ hdeg)
  let sec : (spec (CommRingCat.of K)).obj (op (.of K K)) ⟶ X :=
    (IsTerminal.uniqueUpToIso (isTerminalSpecBaseField K) terminalIsTerminal).hom ≫
      Sigma.ι (fun _ : ι ↦ ⊤_ _) hne.some ≫ e.hom
  exact ⟨(FF.preimage sec).unop.hom.hom⟩

private lemma isSplitTrivial_spec_pi {K : Type u} [Field K] {ι : Type} [Finite ι] :
    PreGaloisCategory.IsSplitTrivial ((spec (CommRingCat.of K)).obj (op (.of K (ι → K)))) := by
  let Ω := AlgebraicClosure K
  let x : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  rw [PreGaloisCategory.isSplitTrivial_iff_forall_aut_smul_eq (fiber x)]
  intro σ y
  obtain ⟨i, ψ, hψ⟩ := (specFiberEquiv (.of K) Ω (.of K (ι → K)) y).exists_eq_comp_piEvalAlgHom
  have hψ' : ψ = Algebra.ofId K Ω := by ext
  let TK : CommAlgCat.FiniteEtale.{u} K := .of K K
  let piHom : CommAlgCat.FiniteEtale.of K (ι → K) ⟶ TK :=
    CommAlgCat.FiniteEtale.ofHom (Pi.evalAlgHom K (fun _ : ι ↦ K) i)
  have hUnique : Unique ((fiber x).obj ((spec (CommRingCat.of K)).obj (op TK))) :=
    Types.isTerminalEquivUnique _
      (IsTerminal.isTerminalObj (fiber x ⋙ FintypeCat.incl) _ (isTerminalSpecBaseField K))
  let y₀ : (fiber x).obj ((spec (CommRingCat.of K)).obj (op TK)) := hUnique.default
  have hy : (fiber x).map ((spec (CommRingCat.of K)).map piHom.op) y₀ = y := by
    apply (specFiberEquiv (.of K) Ω (.of K (ι → K))).injective
    rw [specFiberEquiv_map, hψ, hψ']; congr 1; ext
  rw [← hy, PreGaloisCategory.mulAction_naturality, hUnique.uniq (σ • y₀)]

private lemma subsingleton_aut_spec_of_subsingleton_algEquiv {R : Type u} [CommRing R]
    (A : CommAlgCat.FiniteEtale.{u} R) (h : Subsingleton (A.obj ≃ₐ[R] A.obj)) :
    Subsingleton (Aut ((spec (CommRingCat.of R)).obj (op A))) := by
  refine ⟨fun σ τ ↦ Aut.ext (Iso.ext ?_)⟩
  let FF := specFullyFaithful (CommRingCat.of R)
  let α := FF.preimageIso σ.asIso
  let β := FF.preimageIso τ.asIso
  rw [← FF.map_preimage σ.asIso.hom, ← FF.map_preimage τ.asIso.hom]
  apply congrArg (spec (CommRingCat.of R)).map
  let αe : A.obj ≃ₐ[R] A.obj :=
    AlgEquiv.ofAlgHom α.unop.hom.hom.hom α.unop.inv.hom.hom
      (AlgHom.ext fun x ↦ DFunLike.congr_fun
        (congrArg (fun f : A ⟶ A ↦ f.hom.hom) α.unop.inv_hom_id) x)
      (AlgHom.ext fun x ↦ DFunLike.congr_fun
        (congrArg (fun f : A ⟶ A ↦ f.hom.hom) α.unop.hom_inv_id) x)
  let βe : A.obj ≃ₐ[R] A.obj :=
    AlgEquiv.ofAlgHom β.unop.hom.hom.hom β.unop.inv.hom.hom
      (AlgHom.ext fun x ↦ DFunLike.congr_fun
        (congrArg (fun f : A ⟶ A ↦ f.hom.hom) β.unop.inv_hom_id) x)
      (AlgHom.ext fun x ↦ DFunLike.congr_fun
        (congrArg (fun f : A ⟶ A ↦ f.hom.hom) β.unop.hom_inv_id) x)
  apply Quiver.Hom.unop_inj; ext x
  exact DFunLike.congr_fun (congrArg AlgEquiv.toAlgHom (h.elim αe βe)) x

section FieldDichotomy

variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

/-- Over a field `K` of characteristic `p`, `artinSchreierCover p a` has intrinsic Galois degree
`p` in `FiniteEtaleScheme (Spec (.of K))`. -/
@[simp, grind =]
theorem degree_artinSchreierCover (a : K) :
    GaloisCategory.degree (artinSchreierCover p a) = p := by
  rw [artinSchreierCover_def, degree_spec_eq_finrank, finrank_artinSchreierAlg]

/-- Over a field `K` of characteristic `p`, `artinSchreierCover p a` is split-trivial in
`FiniteEtaleScheme (Spec (.of K))` if and only if `a = r ^ p - r` for some `r : K`. -/
@[grind =]
theorem isSplitTrivial_artinSchreierCover_iff (a : K) :
    PreGaloisCategory.IsSplitTrivial (artinSchreierCover p a) ↔ ∃ r : K, r ^ p - r = a := by
  constructor
  · intro hsplit
    have : Nontrivial (ArtinSchreierAlg p a) := by
      apply Module.nontrivial_of_finrank_pos (R := K)
      rw [finrank_artinSchreierAlg]; exact (Fact.out : p.Prime).pos
    obtain ⟨ψ⟩ := nonempty_algHom_of_isSplitTrivial hsplit
    refine ⟨ψ (artinSchreierRoot p a), ?_⟩
    have h := congrArg ψ (artinSchreierRoot_pow_sub_self p a)
    rwa [map_sub, map_pow, AlgHom.commutes] at h
  · rintro ⟨r, hr⟩
    exact PreGaloisCategory.IsSplitTrivial.of_iso (artinSchreierCoverSplitIso p hr.symm).symm
      isSplitTrivial_spec_pi

/-- Over a field `K` of characteristic `p`, when no `r : K` satisfies `r ^ p - r = a`,
`artinSchreierCover p a` is a connected object of `FiniteEtaleScheme (Spec (.of K))`. -/
theorem isConnected_artinSchreierCover_of_forall_pow_sub_ne {a : K}
    (ha : ∀ r : K, r ^ p - r ≠ a) :
    PreGaloisCategory.IsConnected (artinSchreierCover p a) := by
  have hirr : Irreducible (artinSchreierPoly p a) := by
    rw [artinSchreierPoly_def]; exact TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p ha
  have : Fact (Irreducible (artinSchreierPoly p a)) := ⟨hirr⟩
  rw [artinSchreierCover_def]
  exact isConnected_spec_of_field (K := K) (L := ArtinSchreierAlg p a)

/-- Over a field `K` of characteristic `p`, `artinSchreierCover p a` is connected in
`FiniteEtaleScheme (Spec (.of K))` if and only if there is no `r : K` with `r ^ p - r = a`. -/
@[grind =]
theorem isConnected_artinSchreierCover_iff (a : K) :
    PreGaloisCategory.IsConnected (artinSchreierCover p a) ↔ ¬ ∃ r : K, r ^ p - r = a := by
  constructor
  · intro hconn ⟨r, hr⟩
    have hsplit := (isSplitTrivial_artinSchreierCover_iff p a).mpr ⟨r, hr⟩
    have hterm := (PreGaloisCategory.isSplitTrivial_iff_isTerminal (artinSchreierCover p a)).mp
      hsplit
    have hdeg1 := (GaloisCategory.degree_eq_one_iff_isTerminal _).mpr hterm
    rw [degree_artinSchreierCover] at hdeg1
    exact (Fact.out : p.Prime).ne_one hdeg1
  · intro hne; push Not at hne
    exact isConnected_artinSchreierCover_of_forall_pow_sub_ne p hne

/-- The deck homomorphism `artinSchreierCoverDeckHom p a` is injective over any field `K` of
characteristic `p`. -/
theorem artinSchreierCoverDeckHom_injective (a : K) :
    Function.Injective (artinSchreierCoverDeckHom p a) := by
  let Ω := AlgebraicClosure K
  let x : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have hpos : 0 < Nat.card ((fiber x).obj (artinSchreierCover p a)) := by
    rw [GaloisCategory.card_fiber_eq_degree (fiber x), degree_artinSchreierCover]
    exact (Fact.out : p.Prime).pos
  obtain ⟨y⟩ := Finite.card_pos_iff.mp hpos
  intro c d hcd
  have hhom : (artinSchreierCoverDeck p a c.toAdd).hom =
      (artinSchreierCoverDeck p a d.toAdd).hom := by
    simpa only [Function.comp_apply, artinSchreierCoverDeckHom_apply] using
      congrArg (Iso.hom ∘ Aut.asIso) hcd
  have hfib := congrArg (fun f ↦ (artinSchreierCoverFiberEquiv p Ω a ((fiber x).map f y) : Ω)) hhom
  rw [artinSchreierCoverFiberEquiv_map_deck, artinSchreierCoverFiberEquiv_map_deck] at hfib
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  exact Multiplicative.toAdd.injective
    ((ZMod.castHom (dvd_refl p) Ω).injective (add_left_cancel hfib))

/-- Over a field `K` of characteristic `p`, when no `r : K` satisfies `r ^ p - r = a`, the
automorphism group of `artinSchreierCover p a` in `FiniteEtaleScheme (Spec (.of K))` has order `p`.
-/
theorem card_aut_artinSchreierCover_of_forall_pow_sub_ne {a : K}
    (ha : ∀ r : K, r ^ p - r ≠ a) :
    Nat.card (Aut (artinSchreierCover p a)) = p := by
  have : PreGaloisCategory.IsConnected (artinSchreierCover p a) :=
    isConnected_artinSchreierCover_of_forall_pow_sub_ne p ha
  have hle : p ≤ Nat.card (Aut (artinSchreierCover p a)) := by
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
      Nat.card_le_card_of_injective (artinSchreierCoverDeckHom p a)
        (artinSchreierCoverDeckHom_injective p a)
  have hdvd : Nat.card (Aut (artinSchreierCover p a)) ∣ p := by
    simpa only [degree_artinSchreierCover] using
      PreGaloisCategory.card_aut_dvd_degree (artinSchreierCover p a)
  exact le_antisymm (Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd) hle

/-- Over a field `K` of characteristic `p`, when no `r : K` satisfies `r ^ p - r = a`,
`artinSchreierCover p a` is a Galois object of `FiniteEtaleScheme (Spec (.of K))`. -/
theorem isGalois_artinSchreierCover_of_forall_pow_sub_ne {a : K}
    (ha : ∀ r : K, r ^ p - r ≠ a) :
    PreGaloisCategory.IsGalois (artinSchreierCover p a) := by
  have : PreGaloisCategory.IsConnected (artinSchreierCover p a) :=
    isConnected_artinSchreierCover_of_forall_pow_sub_ne p ha
  rw [PreGaloisCategory.isGalois_iff_card_aut_eq_degree, degree_artinSchreierCover]
  exact card_aut_artinSchreierCover_of_forall_pow_sub_ne p ha

end FieldDichotomy

/-! ### 2. Connected Galois vs Connected Non-Galois Kummer Covers over `Spec (.of ℚ)` -/

/-- The unit `-1` in `CommRingCat.of ℚ` for the quadratic Kummer cover `X ^ 2 + 1`. -/
noncomputable def ratNegOneUnit : (CommRingCat.of ℚ)ˣ :=
  Units.mkOfMulEqOne (-1 : ℚ) (-1 : ℚ) (by norm_num)

/-- The underlying rational value of `ratNegOneUnit` is `-1`. -/
@[simp]
theorem coe_ratNegOneUnit : ((ratNegOneUnit : (CommRingCat.of ℚ)ˣ) : ℚ) = -1 := (rfl)

/-- Invertibility of `2` in `CommRingCat.of ℚ`. -/
theorem isUnit_two_rat : IsUnit ((2 : ℕ) : (CommRingCat.of ℚ)) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

/-- The quadratic Kummer cover `Spec(ℚ[X]/(X ^ 2 + 1)) ⟶ Spec ℚ` (`t = -1`, `n = 2`). -/
noncomputable abbrev quadraticNegOneKummerCoverRat : FiniteEtaleScheme (Spec (.of ℚ)) :=
  kummerCover ratNegOneUnit 2 isUnit_two_rat

/-- The unit `2` in `CommRingCat.of ℚ` for the cubic Kummer cover `X ^ 3 - 2`. -/
noncomputable def ratTwoUnit : (CommRingCat.of ℚ)ˣ :=
  Units.mkOfMulEqOne (2 : ℚ) (1 / 2 : ℚ) (by norm_num)

/-- The underlying rational value of `ratTwoUnit` is `2`. -/
@[simp]
theorem coe_ratTwoUnit : ((ratTwoUnit : (CommRingCat.of ℚ)ˣ) : ℚ) = 2 := (rfl)

/-- Invertibility of `3` in `CommRingCat.of ℚ`. -/
theorem isUnit_three_rat : IsUnit ((3 : ℕ) : (CommRingCat.of ℚ)) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

/-- The cubic Kummer cover `Spec(ℚ[X]/(X ^ 3 - 2)) ⟶ Spec ℚ` (`t = 2`, `n = 3`). -/
noncomputable abbrev cubicTwoKummerCoverRat : FiniteEtaleScheme (Spec (.of ℚ)) :=
  kummerCover ratTwoUnit 3 isUnit_three_rat

private lemma irreducible_quad_neg_one_rat : Irreducible (X ^ 2 - C (-1 : ℚ)) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b h ↦ by
    have : 0 ≤ b ^ 2 := sq_nonneg b; linarith

private lemma rat_cube_ne_two (b : ℚ) : b ^ 3 ≠ 2 := by
  intro h
  have hd0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have h1 : b.num.natAbs ^ 3 = 2 * b.den ^ 3 := by
    have hq : (b.num : ℚ) ^ 3 = 2 * (b.den : ℚ) ^ 3 := by
      have hbd : (b.num : ℚ) / (b.den : ℚ) = b := Rat.num_div_den b
      calc (b.num : ℚ) ^ 3 = ((b.num : ℚ) / (b.den : ℚ)) ^ 3 * (b.den : ℚ) ^ 3 := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hd0)]
        _ = 2 * (b.den : ℚ) ^ 3 := by rw [hbd, h]
    have hz : b.num ^ 3 = 2 * (b.den : ℤ) ^ 3 := by exact_mod_cast hq
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hz
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b.den ^ 3, h1⟩ with ⟨k, hk⟩
  have h2 : b.den ^ 3 = 2 * (2 * k ^ 3) := by
    have hk3 : (2 * k) ^ 3 = 2 * (4 * k ^ 3) := by ring
    rw [hk, hk3] at h1; omega
  have hd2 : 2 ∣ b.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, h2⟩
  have : 2 ∣ 1 := b.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ hd2
  omega

private lemma irreducible_cubic_two_rat : Irreducible (X ^ 3 - C (2 : ℚ)) :=
  irreducible_X_pow_sub_C_of_prime (by decide) rat_cube_ne_two

/-- The quadratic Kummer cover `Spec(ℚ[X]/(X ^ 2 + 1))` is connected over `Spec (.of ℚ)`. -/
instance isConnected_quadraticNegOneKummerCoverRat :
    PreGaloisCategory.IsConnected quadraticNegOneKummerCoverRat := by
  have : Fact (Irreducible (X ^ 2 - C (ratNegOneUnit : ℚ))) := ⟨irreducible_quad_neg_one_rat⟩
  have : Algebra.Etale ℚ (standardTameCover ℚ (ratNegOneUnit : ℚ) 2) :=
    standardTameCover_etale (A := ℚ) ratNegOneUnit.isUnit isUnit_two_rat
  rw [quadraticNegOneKummerCoverRat, kummerCover_def]
  exact isConnected_spec_of_field (K := ℚ) (L := standardTameCover ℚ (ratNegOneUnit : ℚ) 2)

/-- The quadratic Kummer cover `Spec(ℚ[X]/(X ^ 2 + 1))` has Galois degree `2` over `ℚ`. -/
@[simp, grind =]
theorem degree_quadraticNegOneKummerCoverRat :
    GaloisCategory.degree quadraticNegOneKummerCoverRat = 2 := by
  have : Algebra.Etale ℚ (standardTameCover ℚ (ratNegOneUnit : ℚ) 2) :=
    standardTameCover_etale (A := ℚ) ratNegOneUnit.isUnit isUnit_two_rat
  rw [quadraticNegOneKummerCoverRat, kummerCover_def, degree_spec_eq_finrank]
  exact (standardTameCover_free ℚ (ratNegOneUnit : ℚ) 2 (by decide)).2

/-- The quadratic Kummer cover `Spec(ℚ[X]/(X ^ 2 + 1))` is a Galois object over `Spec (.of ℚ)`. -/
instance isGalois_quadraticNegOneKummerCoverRat :
    PreGaloisCategory.IsGalois quadraticNegOneKummerCoverRat := by
  rw [PreGaloisCategory.isGalois_iff_card_aut_eq_degree, degree_quadraticNegOneKummerCoverRat]
  have hdvd : Nat.card (Aut quadraticNegOneKummerCoverRat) ∣ 2 := by
    simpa only [degree_quadraticNegOneKummerCoverRat] using
      PreGaloisCategory.card_aut_dvd_degree quadraticNegOneKummerCoverRat
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd with h1 | h2
  · exfalso
    let ζ : rootsOfUnity 2 (CommRingCat.of ℚ) :=
      ⟨ratNegOneUnit,
        (mem_rootsOfUnity 2 _).mpr (Units.ext (by change (-1 : ℚ) ^ 2 = 1; norm_num))⟩
    let δ : Aut quadraticNegOneKummerCoverRat :=
      .of (kummerCoverDeck ratNegOneUnit isUnit_two_rat ζ)
    let Ω := AlgebraicClosure ℚ
    let x : Spec (.of Ω) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ Ω))
    obtain ⟨y⟩ := PreGaloisCategory.nonempty_fiber_of_isConnected (fiber x)
      quadraticNegOneKummerCoverRat
    have hsub : Subsingleton (Aut quadraticNegOneKummerCoverRat) :=
      Finite.card_le_one_iff_subsingleton.mp h1.le
    have hδ1 : (kummerCoverDeck ratNegOneUnit isUnit_two_rat ζ).hom = 𝟙 _ :=
      congrArg (Iso.hom ∘ Aut.asIso) (hsub.elim δ 1)
    have hfib := kummerCoverFiberEquiv_map_kummerCoverDeck ratNegOneUnit isUnit_two_rat ζ (Ω := Ω) y
    rw [hδ1, (fiber x).map_id, FintypeCat.id_apply] at hfib
    let ω : Ω := (kummerCoverFiberEquiv ratNegOneUnit Ω 2 isUnit_two_rat y : Ω)
    have hω2 : ω ^ 2 = -1 := by
      have hp := (kummerCoverFiberEquiv ratNegOneUnit Ω 2 isUnit_two_rat y).2
      change ω ^ 2 = algebraMap (CommRingCat.of ℚ) Ω (ratNegOneUnit : ℚ) at hp
      simpa [coe_ratNegOneUnit] using hp
    have hneg : (-1 : Ω) * ω = ω := by
      change ω = algebraMap (CommRingCat.of ℚ) Ω ((ζ : (CommRingCat.of ℚ)ˣ) : ℚ) * ω at hfib
      simpa [ζ, coe_ratNegOneUnit] using hfib.symm
    have hω0 : (2 : Ω) * ω = 0 := by linear_combination -hneg
    have h2ne : (2 : Ω) ≠ 0 := by norm_num
    have h0 : ω = 0 := (mul_eq_zero.mp hω0).resolve_left h2ne
    rw [h0] at hω2; norm_num at hω2
  · exact h2

/-- The cubic Kummer cover `Spec(ℚ[X]/(X ^ 3 - 2))` is connected over `Spec (.of ℚ)`. -/
instance isConnected_cubicTwoKummerCoverRat :
    PreGaloisCategory.IsConnected cubicTwoKummerCoverRat := by
  have : Fact (Irreducible (X ^ 3 - C (ratTwoUnit : ℚ))) := ⟨irreducible_cubic_two_rat⟩
  have : Algebra.Etale ℚ (standardTameCover ℚ (ratTwoUnit : ℚ) 3) :=
    standardTameCover_etale (A := ℚ) ratTwoUnit.isUnit isUnit_three_rat
  rw [cubicTwoKummerCoverRat, kummerCover_def]
  exact isConnected_spec_of_field (K := ℚ) (L := standardTameCover ℚ (ratTwoUnit : ℚ) 3)

/-- The cubic Kummer cover `Spec(ℚ[X]/(X ^ 3 - 2))` has Galois degree `3` over `ℚ`. -/
@[simp, grind =]
theorem degree_cubicTwoKummerCoverRat : GaloisCategory.degree cubicTwoKummerCoverRat = 3 := by
  have : Algebra.Etale ℚ (standardTameCover ℚ (ratTwoUnit : ℚ) 3) :=
    standardTameCover_etale (A := ℚ) ratTwoUnit.isUnit isUnit_three_rat
  rw [cubicTwoKummerCoverRat, kummerCover_def, degree_spec_eq_finrank]
  exact (standardTameCover_free ℚ (ratTwoUnit : ℚ) 3 (by decide)).2

private lemma subsingleton_algEquiv_cubic_two_rat :
    Subsingleton (AdjoinRoot (X ^ 3 - C (2 : ℚ)) ≃ₐ[ℚ] AdjoinRoot (X ^ 3 - C (2 : ℚ))) := by
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun z ↦ ?_⟩
  have hr : ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  let emb : AdjoinRoot (X ^ 3 - C (2 : ℚ)) →ₐ[ℚ] ℝ :=
    (AdjoinRoot.algHomEquiv ℝ (X ^ 3 - C (2 : ℚ))).symm ⟨(2 : ℝ) ^ ((3 : ℝ)⁻¹), by simp [hr]⟩
  have : Fact (Irreducible (X ^ 3 - C (2 : ℚ))) := ⟨irreducible_cubic_two_rat⟩
  apply emb.injective
  have heq : emb.comp σ.toAlgHom = emb.comp τ.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    apply (Odd.strictMono_pow (R := ℝ) (n := 3) ⟨1, by ring⟩).injective
    have hcube (φ : AdjoinRoot (X ^ 3 - C (2 : ℚ)) ≃ₐ[ℚ] AdjoinRoot (X ^ 3 - C (2 : ℚ))) :
        (emb (φ (AdjoinRoot.root _))) ^ 3 = 2 := by
      rw [← map_pow, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
        AlgEquiv.commutes, AlgHom.commutes]
      norm_num
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hcube]
  exact DFunLike.congr_fun heq z

/-- The cubic Kummer cover `Spec(ℚ[X]/(X ^ 3 - 2))` has trivial automorphism group over `ℚ`. -/
instance instSubsingletonAutCubicTwoKummerCoverRat :
    Subsingleton (Aut cubicTwoKummerCoverRat) := by
  rw [cubicTwoKummerCoverRat, kummerCover_def]
  exact subsingleton_aut_spec_of_subsingleton_algEquiv
    (kummerAlgebra ratTwoUnit 3 isUnit_three_rat) subsingleton_algEquiv_cubic_two_rat

/-- The automorphism group of `cubicTwoKummerCoverRat` has cardinality `1`. -/
@[grind =]
theorem card_aut_cubicTwoKummerCoverRat : Nat.card (Aut cubicTwoKummerCoverRat) = 1 :=
  Nat.card_unique

/-- The connected degree-`3` Kummer cover `Spec(ℚ[X]/(X ^ 3 - 2))` over `ℚ` is **not** a Galois
object of `FiniteEtaleScheme (Spec (.of ℚ))`. -/
theorem not_isGalois_cubicTwoKummerCoverRat :
    ¬ PreGaloisCategory.IsGalois cubicTwoKummerCoverRat := by
  rw [PreGaloisCategory.isGalois_iff_card_aut_eq_degree, card_aut_cubicTwoKummerCoverRat,
    degree_cubicTwoKummerCoverRat]
  decide

end FiniteEtaleScheme

end TauCeti

end
