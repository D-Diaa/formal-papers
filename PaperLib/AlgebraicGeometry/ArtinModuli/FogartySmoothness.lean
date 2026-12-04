module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPointsProjective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import PaperLib.AlgebraicGeometry.ArtinModuli.HilbEtaleDecomp
import PaperLib.AlgebraicGeometry.ArtinModuli.HilbEtaleLocal
import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPlaneSmooth
import PaperLib.AlgebraicGeometry.ArtinModuli.HilbSmoothLocus
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Fogarty's Smoothness Theorem for Hilbert Schemes of Points on Smooth Surfaces

This module completes the proof of Fogarty's smoothness theorem: for any smooth quasi-projective
surface `f : X ⟶ Spec k` over an arbitrary field `k` and any `n : ℕ`, the Hilbert scheme of `n`
points `Hilb^n_{X / Spec k}` is quasi-projective and smooth of relative dimension `2 * n` over
`Spec k`.

## Proof outline

1. **Field-extension descent of `SmoothOfRelativeDimension`**
   (`smoothOfRelativeDimension_of_pullback_snd_field`): combines fpqc descent of `Smooth`
   (`LocalFlatDescent`) with Krull-dimension invariance on standard-smooth open neighborhoods
   (`topologicalKrullDim_eq_of_smoothOfRelativeDimension`).
2. **Étale products and Artinian local decomposition** (`etale_piMap`, `artinian_local_decomp`):
   finite products of étale maps are étale (using `IsLocalization.Away (Pi.single i 1)` and
   `Algebra.FormallyEtale.instEtalePi`), and any finite-dimensional `K`-algebra quotient `S ⧸ I`
   decomposes via `IsArtinianRing.quotNilradicalPowEquivPi` into a finite product of local Artinian
   `K`-algebras `S ⧸ J i`.
3. **Étale-local smoothness on affine smooth surfaces over `K = K̄`**
   (`smoothOfRelativeDimension_hilbToSpec_surface_algClosed`): at a closed point corresponding to a
   colength-`n` ideal `I ⊆ S`, choose standard-smooth-of-relative-dimension-2 localizations
   `B i = Localization.Away (g i)` at the maximal ideals of `S ⧸ I` and form the étale roof
   `∏ i, K[X, Y] ──► ∏ i, B i ◄── S`. Smoothness of `Hilb^{m_i}(𝔸²_K)`
   (`smoothOfRelativeDimension_hilbToSpec_mvPolynomial_fin2`), product chart smoothness
   (`smoothOfRelativeDimension_hilbChartRing_pi`), étaleness of `hilbChartRingMap`
   (`etale_hilbChartRingMap`), and open étale image smoothness
   (`smoothOfRelativeDimension_image_of_etale`) transfer `SmoothOfRelativeDimension (2 * n)` from
   `∏ i, K[X, Y]` across `∏ i, B i` down to `S`.
4. **Globalization and descent** (`smoothOfRelativeDimension_hilbPointsRep_algClosed`,
   `smoothOfRelativeDimension_hilbPointsRep_surface`, `fogarty_hilb_points_smooth_rep`):
   any closed point of `Hilb^n(X_{K̄})` has finite support in `X_{K̄}`, hence lies inside an affine
   open `W ⊆ X_{K̄}` (`exists_affineOpen_containing_finset_of_isQuasiProjective`) giving an open
   embedding `hilbScheme K̄ Γ(X_{K̄}, W) n ↪ Hilb^n(X_{K̄})`
   (`openImmersion_hilbScheme_of_specOpen`), and base-change descent along
   `Spec (AlgebraicClosure k) ⟶ Spec k` (`isPullback_hilbRepBaseChangeHom`) concludes over `k`.

## Main declarations

- `smoothOfRelativeDimension_of_pullback_snd_field`: descent of `SmoothOfRelativeDimension d` along
  any field extension `Spec K ⟶ Spec k`.
- `smoothOfRelativeDimension_hilbToSpec_surface_algClosed`: smoothness of relative dimension `2 * n`
  for `hilbToSpec K S n` when `Spec S ⟶ Spec K` is a smooth affine surface over `K = K̄`.
- `smoothOfRelativeDimension_hilbPointsRep_algClosed`: smoothness of relative dimension `2 * n` for
  any representing scheme of `Hilb^n_{X / Spec K}` over an algebraically closed field `K`.
- `smoothOfRelativeDimension_hilbPointsRep_surface`: smoothness of relative dimension `2 * n` for
  any representing scheme of `Hilb^n_{X / Spec k}` over an arbitrary field `k`.
- `fogarty_hilb_points_smooth_rep`: packaged Fogarty smoothness theorem asserting representability
  by a quasi-projective `k`-scheme smooth of relative dimension `2 * n`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Descent of `SmoothOfRelativeDimension` along field extensions -/

section FieldDescent

/-- `SmoothOfRelativeDimension d` descends along any field extension `Spec K ⟶ Spec k`. -/
theorem smoothOfRelativeDimension_of_pullback_snd_field {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X X_K : Scheme.{u}} {π : X ⟶ Spec (.of k)} {π_K : X_K ⟶ Spec (.of K)}
    {pX : X_K ⟶ X}
    (hpb : IsPullback pX π_K π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (d : ℕ) [SmoothOfRelativeDimension d π_K] :
    SmoothOfRelativeDimension d π := by
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsurj_b : Surjective b := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Module.Free k K := Module.Free.of_divisionRing k K
  have hflat_b : Flat b :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2
      (RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free)
  have hqc_b : QuasiCompact b := inferInstance
  have hsm_K : Smooth π_K := SmoothOfRelativeDimension.smooth d π_K
  have hsm : Smooth π :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hpb.flip ⟨⟨hsurj_b, hflat_b⟩, hqc_b⟩ hsm_K
  have hsurj_pX : Surjective pX := MorphismProperty.of_isPullback hpb.flip hsurj_b
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth π x
  obtain ⟨m, hm⟩ :
      ∃ m, (π.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
    let := (π.appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd
    exact ⟨P.dimension, _, _, _, ‹_›, P, rfl⟩
  have hSpec : SmoothOfRelativeDimension m (Spec.map (π.appLE U V e)) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
  have hV_sm : SmoothOfRelativeDimension m (V.ι ≫ π) := by
    have hfac : hV.isoSpec.hom ≫ Spec.map (π.appLE U V e) ≫ hU.fromSpec = V.ι ≫ π := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec π hU hV e, IsAffineOpen.fromSpec,
        ← Category.assoc, Iso.hom_inv_id_assoc]
    have h1 : SmoothOfRelativeDimension (m + 0) (Spec.map (π.appLE U V e) ≫ hU.fromSpec) :=
      inferInstance
    have h2 : SmoothOfRelativeDimension m (Spec.map (π.appLE U V e) ≫ hU.fromSpec) := by
      simpa only [add_zero] using h1
    have h3 : SmoothOfRelativeDimension (0 + m)
        (hV.isoSpec.hom ≫ Spec.map (π.appLE U V e) ≫ hU.fromSpec) := inferInstance
    rw [← hfac]
    simpa only [zero_add] using h3
  let V_K : X_K.Opens := pX ⁻¹ᵁ V
  obtain ⟨y, hy⟩ := hsurj_pX.1 x
  have hyV : y ∈ V_K := by
    change pX y ∈ V
    rwa [hy]
  have : Nonempty V_K := ⟨⟨y, hyV⟩⟩
  have hpb_V : IsPullback (pX ∣_ V) (V_K.ι ≫ π_K) (V.ι ≫ π) b :=
    (isPullback_morphismRestrict pX V).paste_vert hpb
  have hVK_m : SmoothOfRelativeDimension m (V_K.ι ≫ π_K) :=
    MorphismProperty.of_isPullback hpb_V hV_sm
  have hVK_d : SmoothOfRelativeDimension d (V_K.ι ≫ π_K) := by
    have h0d : SmoothOfRelativeDimension (0 + d) (V_K.ι ≫ π_K) := inferInstance
    simpa only [zero_add] using h0d
  have hdim_m : topologicalKrullDim V_K = m :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (V_K.ι ≫ π_K)
  have hdim_d : topologicalKrullDim V_K = d :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (V_K.ι ≫ π_K)
  have hmd : m = d := by exact_mod_cast hdim_m.symm.trans hdim_d
  exact ⟨U, hU, V, hV, hxV, e, hmd ▸ hm⟩

end FieldDescent

/-! ### 2. Étale products and Artinian local decomposition -/

section EtalePiAndArtinian

private lemma isLocalization_away_piEval {ι : Type*} [DecidableEq ι] (P : ι → Type u)
    [∀ j, CommRing (P j)] (i : ι) :
    let _ : Algebra (∀ j, P j) (P i) := (Pi.evalRingHom P i).toAlgebra
    IsLocalization.Away (Pi.single i (1 : P i) : ∀ j, P j) (P i) := by
  let _ : Algebra (∀ j, P j) (P i) := (Pi.evalRingHom P i).toAlgebra
  refine
    { map_units := fun ⟨x, hx⟩ ↦ by
        rcases hx with ⟨k, rfl⟩
        change IsUnit (((Pi.single i (1 : P i) : ∀ j, P j) ^ k) i)
        rw [Pi.pow_apply, Pi.single_eq_same, one_pow]
        exact isUnit_one
      surj := fun z ↦ ⟨(Pi.single i z, 1), by
        change z * ((1 : ∀ j, P j) i) = (Pi.single i z : ∀ j, P j) i
        simp⟩
      exists_of_eq := fun {x y} hxy ↦ ⟨⟨Pi.single i (1 : P i), 1, pow_one _⟩, by
        funext j
        change (Pi.single i (1 : P i) : ∀ t, P t) j * x j =
          (Pi.single i (1 : P i) : ∀ t, P t) j * y j
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same, one_mul, one_mul]
          exact hxy
        · rw [Pi.single_eq_of_ne hj, zero_mul, zero_mul]⟩ }

private lemma etale_piMap {K : Type u} [Field K] {r : ℕ} (P B : Fin r → Type u)
    [∀ i, CommRing (P i)] [∀ i, CommRing (B i)] [∀ i, Algebra K (P i)] [∀ i, Algebra K (B i)]
    (ψ : ∀ i, P i →ₐ[K] B i) (hψ : ∀ i, (ψ i).toRingHom.Etale) :
    (AlgHom.pi fun i ↦ (ψ i).comp (Pi.evalAlgHom K P i)).toRingHom.Etale := by
  let _ : ∀ i, Algebra (∀ j, P j) (B i) := fun i ↦
    ((ψ i).toRingHom.comp (Pi.evalRingHom P i)).toAlgebra
  have hcomp : ∀ i, Algebra.Etale (∀ j, P j) (B i) := fun i ↦ by
    let _ : Algebra (∀ j, P j) (P i) := (Pi.evalRingHom P i).toAlgebra
    let _ : Algebra (P i) (B i) := (ψ i).toRingHom.toAlgebra
    have : IsScalarTower (∀ j, P j) (P i) (B i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalization.Away (Pi.single i (1 : P i) : ∀ j, P j) (P i) :=
      isLocalization_away_piEval P i
    have : Algebra.Etale (∀ j, P j) (P i) :=
      Algebra.Etale.of_isLocalizationAway (Pi.single i (1 : P i) : ∀ j, P j)
    have : Algebra.Etale (P i) (B i) := hψ i
    exact Algebra.Etale.comp (∀ j, P j) (P i) (B i)
  have heq : (AlgHom.pi fun i ↦ (ψ i).comp (Pi.evalAlgHom K P i)).toRingHom =
      algebraMap (∀ j, P j) (∀ j, B j) :=
    RingHom.ext fun x ↦ funext fun i ↦ rfl
  rw [heq]
  exact RingHom.etale_algebraMap.mpr inferInstance

private lemma isUnit_mk_maximal_pow_iff {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal]
    {d : ℕ} (hd : 0 < d) (x : R) :
    IsUnit (Ideal.Quotient.mk (m ^ d) x) ↔ x ∉ m := by
  have hle : m ^ d ≤ m := Ideal.pow_le_self (by omega)
  constructor
  · rintro ⟨u, hu⟩ hxm
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective u.inv
    have hmul : Ideal.Quotient.mk (m ^ d) (y * x) = 1 := by
      rw [map_mul, hy, ← hu]
      exact u.inv_val
    have hsub : y * x - 1 ∈ m ^ d := Ideal.Quotient.eq.1 (by simpa only [map_one] using hmul)
    have h1 : (1 : R) ∈ m := by
      have h1' : y * x - (y * x - 1) ∈ m := m.sub_mem (m.mul_mem_left y hxm) (hle hsub)
      simpa only [sub_sub_cancel] using h1'
    exact Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  · intro hxm
    have hcop : IsCoprime (Ideal.span ({x} : Set R)) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have hle_sup : m = Ideal.span ({x} : Set R) ⊔ m :=
        Ideal.IsMaximal.eq_of_le ‹_› hne le_sup_right
      exact hxm (hle_sup ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton x)))
    have hcop_d : IsCoprime (Ideal.span ({x} : Set R)) (m ^ d) := hcop.pow_right
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_d
    obtain ⟨a, ha, r, hr, har⟩ := hcop_d
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨y, rfl⟩ := ha
    refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk (m ^ d) y, ?_⟩
    rw [← map_mul]
    have heq : x * y - 1 = -r := by
      have h1 : x * y + r = 1 := har
      linear_combination h1
    rw [← map_one (Ideal.Quotient.mk (m ^ d))]
    exact Ideal.Quotient.eq.2 (heq ▸ (m ^ d).neg_mem hr)

private lemma isLocalRing_quotient_maximal_pow {R : Type u} [CommRing R] (m : Ideal R)
    [m.IsMaximal] {d : ℕ} (hd : 0 < d) : IsLocalRing (R ⧸ m ^ d) := by
  have hle : m ^ d ≤ m := Ideal.pow_le_self (by omega)
  have hne : m ^ d ≠ ⊤ := fun h ↦ Ideal.IsMaximal.ne_top ‹_› (top_le_iff.1 (h ▸ hle))
  have : Nontrivial (R ⧸ m ^ d) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [mem_nonunits_iff, isUnit_mk_maximal_pow_iff m hd, not_not] at ha hb
  rw [← map_add, mem_nonunits_iff, isUnit_mk_maximal_pow_iff m hd, not_not]
  exact m.add_mem ha hb

private lemma artinian_local_decomp {K S : Type u} [Field K] [CommRing S] [Algebra K S]
    (I : Ideal S) [Module.Finite K (S ⧸ I)] :
    ∃ (r : ℕ) (J 𝔪 : Fin r → Ideal S),
      (∀ i, (𝔪 i).IsMaximal) ∧
      (∀ i, Module.Finite K (S ⧸ J i)) ∧
      (∀ i, IsLocalRing (S ⧸ J i)) ∧
      (∀ i (s : S), s ∉ 𝔪 i → IsUnit (Ideal.Quotient.mk (J i) s)) ∧
      ∃ e : (S ⧸ I) ≃ₐ[K] ∀ i : Fin r, S ⧸ J i,
        ∀ i (s : S), e (Ideal.Quotient.mk I s) i = Ideal.Quotient.mk (J i) s := by
  let Q := S ⧸ I
  have : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  obtain ⟨d₀, hd₀⟩ := IsArtinianRing.isNilpotent_nilradical Q
  let d : ℕ := max d₀ 1
  have hd_pos : 0 < d := by omega
  have hd_bot : nilradical Q ^ d = ⊥ :=
    eq_bot_iff.2 ((Ideal.pow_le_pow_right (le_max_left d₀ 1)).trans hd₀.le)
  let r : ℕ := Nat.card (MaximalSpectrum Q)
  let eFin : MaximalSpectrum Q ≃ Fin r := Finite.equivFin (MaximalSpectrum Q)
  let q : Fin r → MaximalSpectrum Q := fun i ↦ eFin.symm i
  let J : Fin r → Ideal S := fun i ↦ ((q i).asIdeal ^ d).comap (Ideal.Quotient.mk I)
  let 𝔪 : Fin r → Ideal S := fun i ↦ (q i).asIdeal.comap (Ideal.Quotient.mk I)
  have h𝔪_max : ∀ i, (𝔪 i).IsMaximal := fun i ↦ by
    have : (q i).asIdeal.IsMaximal := (q i).isMaximal
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let π : ∀ i, S →ₐ[K] Q ⧸ (q i).asIdeal ^ d := fun i ↦
    (Ideal.Quotient.mkₐ K ((q i).asIdeal ^ d)).comp (Ideal.Quotient.mkₐ K I)
  have hπ_surj : ∀ i, Function.Surjective (π i) := fun _ ↦
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hπ_ker : ∀ i, RingHom.ker (π i).toRingHom = J i := fun i ↦ by
    ext s
    rw [RingHom.mem_ker, Ideal.mem_comap]
    change Ideal.Quotient.mk ((q i).asIdeal ^ d) (Ideal.Quotient.mk I s) = 0 ↔
      Ideal.Quotient.mk I s ∈ (q i).asIdeal ^ d
    exact Ideal.Quotient.eq_zero_iff_mem
  let eComp : ∀ i, (S ⧸ J i) ≃ₐ[K] (Q ⧸ (q i).asIdeal ^ d) := fun i ↦
    (Ideal.quotientEquivAlgOfEq K (hπ_ker i).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (hπ_surj i))
  have heComp_mk : ∀ i (s : S),
      eComp i (Ideal.Quotient.mk (J i) s) =
        Ideal.Quotient.mk ((q i).asIdeal ^ d) (Ideal.Quotient.mk I s) := fun _ _ ↦ rfl
  have hfin_J : ∀ i, Module.Finite K (S ⧸ J i) := fun i ↦ by
    have hfin_Q : Module.Finite K (Q ⧸ (q i).asIdeal ^ d) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K ((q i).asIdeal ^ d)).toLinearMap
        Ideal.Quotient.mk_surjective
    exact Module.Finite.equiv (eComp i).symm.toLinearEquiv
  have hloc_J : ∀ i, IsLocalRing (S ⧸ J i) := fun i ↦ by
    have : (q i).asIdeal.IsMaximal := (q i).isMaximal
    have : IsLocalRing (Q ⧸ (q i).asIdeal ^ d) :=
      isLocalRing_quotient_maximal_pow (q i).asIdeal hd_pos
    exact (eComp i).symm.toRingEquiv.isLocalRing
  have hunit_J : ∀ i (s : S), s ∉ 𝔪 i → IsUnit (Ideal.Quotient.mk (J i) s) := fun i s hs ↦ by
    have : (q i).asIdeal.IsMaximal := (q i).isMaximal
    have hu : IsUnit (Ideal.Quotient.mk ((q i).asIdeal ^ d) (Ideal.Quotient.mk I s)) :=
      (isUnit_mk_maximal_pow_iff (q i).asIdeal hd_pos (Ideal.Quotient.mk I s)).2 hs
    rw [← heComp_mk i s] at hu
    have hu' := hu.map (eComp i).symm.toRingHom
    have heq_u : (eComp i).symm.toRingHom (eComp i (Ideal.Quotient.mk (J i) s)) =
        Ideal.Quotient.mk (J i) s := (eComp i).symm_apply_apply _
    rwa [heq_u] at hu'
  let e1 : Q ≃ₐ[K] Q ⧸ nilradical Q ^ d :=
    ((AlgEquiv.quotientBot Q Q).symm.trans
      (Ideal.quotientEquivAlgOfEq Q hd_bot.symm)).restrictScalars K
  let e2 : (Q ⧸ nilradical Q ^ d) ≃ₐ[K] (∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal ^ d) :=
    (IsArtinianRing.quotNilradicalPowEquivPi Q d).restrictScalars K
  let e3 : (∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal ^ d) ≃ₐ[K] (∀ i : Fin r, S ⧸ J i) :=
    { toFun := fun f i ↦ (eComp i).symm (f (q i))
      invFun := fun g m ↦
        Ideal.quotientEquivAlgOfEq K
          (congrArg (fun x : MaximalSpectrum Q ↦ x.asIdeal ^ d) (eFin.symm_apply_apply m))
          (eComp (eFin m) (g (eFin m)))
      left_inv := fun f ↦ funext fun m ↦ by
        dsimp only
        rw [AlgEquiv.apply_symm_apply]
        have hq_eq : ∀ (m₁ m₂ : MaximalSpectrum Q) (h : m₁ = m₂),
            Ideal.quotientEquivAlgOfEq K
              (congrArg (fun x : MaximalSpectrum Q ↦ x.asIdeal ^ d) h) (f m₁) = f m₂ := by
          rintro m₁ _ rfl
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f m₁)
          rw [← hx]; rfl
        exact hq_eq (q (eFin m)) m (eFin.symm_apply_apply m)
      right_inv := fun g ↦ funext fun i ↦ by
        dsimp only
        have hval : ∀ (i₁ i₂ : Fin r) (h : i₁ = i₂),
            Ideal.quotientEquivAlgOfEq K
              (congrArg (fun x : MaximalSpectrum Q ↦ x.asIdeal ^ d) (congrArg q h))
              (eComp i₁ (g i₁)) = eComp i₂ (g i₂) := by
          rintro i₁ _ rfl
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eComp i₁ (g i₁))
          rw [← hx]; rfl
        rw [hval (eFin (q i)) i (eFin.apply_symm_apply i), AlgEquiv.symm_apply_apply]
      map_mul' := fun _ _ ↦ funext fun i ↦ map_mul (eComp i).symm _ _
      map_add' := fun _ _ ↦ funext fun i ↦ map_add (eComp i).symm _ _
      commutes' := fun c ↦ funext fun i ↦ (eComp i).symm.commutes c }
  refine ⟨r, J, 𝔪, h𝔪_max, hfin_J, hloc_J, hunit_J, e1.trans (e2.trans e3), fun i s ↦ ?_⟩
  change (eComp i).symm (Ideal.Quotient.mk ((q i).asIdeal ^ d) (Ideal.Quotient.mk I s)) =
    Ideal.Quotient.mk (J i) s
  rw [← heComp_mk i s, AlgEquiv.symm_apply_apply]

end EtalePiAndArtinian

/-! ### 3. Étale-local smoothness on affine smooth surfaces over `K = K̄` -/

section AffineSurfaceSmooth

private lemma exists_hilbChartEv_of_ideal_basis {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    {n : ℕ} (I : Ideal B) (c : Fin n → B) (b : Module.Basis (Fin n) K (B ⧸ I))
    (hb : ∀ i, b i = Ideal.Quotient.mk I (c i)) :
    ∃ ev : HilbChartRing K B n c →ₐ[K] K,
      (hilbChartHomEquiv K B n c K ev).1.hilbIdeal (hilbChartHomEquiv K B n c K ev).2.2 =
        I.comap (Algebra.TensorProduct.lid K B).toRingHom := by
  let eLid := Algebra.TensorProduct.lid K B
  let L : K ⊗[K] B →ₗ[K] Fin n → K :=
    b.equivFun.toLinearMap.comp ((Ideal.Quotient.mkₐ K I).toLinearMap.comp eLid.toLinearMap)
  have hLc : ∀ i : Fin n, L ((1 : K) ⊗ₜ[K] c i) = Pi.single i (1 : K) := fun i ↦ by
    change b.equivFun (Ideal.Quotient.mk I (eLid ((1 : K) ⊗ₜ[K] c i))) = Pi.single i 1
    rw [Algebra.TensorProduct.lid_tmul, one_smul, ← hb i]
    funext j
    by_cases hij : j = i
    · subst hij; simp
    · simp [Ne.symm hij]
  let N_chart : chart K (fun i ↦ (1 : K) ⊗ₜ[K] c i) :=
    (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] c i)).symm ⟨L, hLc⟩
  have hsub : N_chart.1.toSubmodule =
      (I.comap eLid.toRingHom).restrictScalars K := by
    rw [toSubmodule_chartEquiv_symm_apply]
    ext z
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_comap]
    change b.equivFun (Ideal.Quotient.mk I (eLid z)) = 0 ↔ eLid z ∈ I
    rw [map_eq_zero_iff _ b.equivFun.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hN : N_chart.1.hilbIdealLocus = ⊥ :=
    (hilbIdealLocus_eq_bot_iff N_chart.1).2 ⟨I.comap eLid.toRingHom, hsub.symm⟩
  let ev : HilbChartRing K B n c →ₐ[K] K :=
    (hilbChartHomEquiv K B n c K).symm ⟨N_chart.1, N_chart.2, hN⟩
  refine ⟨ev, ?_⟩
  have hval : (hilbChartHomEquiv K B n c K ev).1 = N_chart.1 :=
    congrArg Subtype.val ((hilbChartHomEquiv K B n c K).apply_symm_apply ⟨N_chart.1, N_chart.2, hN⟩)
  ext z
  rw [mem_hilbIdeal, hval, hsub, Submodule.restrictScalars_mem]

private lemma hilbChartι_kernelPoint_eq_of_hilbIdeal_eq {K B : Type u} [Field K] [CommRing B]
    [Algebra K B] {n : ℕ} {c₁ c₂ : Fin n → B}
    (ev₁ : HilbChartRing K B n c₁ →ₐ[K] K) (ev₂ : HilbChartRing K B n c₂ →ₐ[K] K)
    (hI : (hilbChartHomEquiv K B n c₁ K ev₁).1.hilbIdeal
        (hilbChartHomEquiv K B n c₁ K ev₁).2.2 =
      (hilbChartHomEquiv K B n c₂ K ev₂).1.hilbIdeal
        (hilbChartHomEquiv K B n c₂ K ev₂).2.2) :
    hilbChartι K B n c₁ (AlgHom.kernelPoint ev₁) =
      hilbChartι K B n c₂ (AlgHom.kernelPoint ev₂) := by
  have hN_eq : (hilbChartHomEquiv K B n c₁ K ev₁).1 = (hilbChartHomEquiv K B n c₂ K ev₂).1 := by
    ext w
    rw [← mem_hilbIdeal _ (hilbChartHomEquiv K B n c₁ K ev₁).2.2,
      ← mem_hilbIdeal _ (hilbChartHomEquiv K B n c₂ K ev₂).2.2, hI]
  have hmap : Spec.map (CommRingCat.ofHom (ev₁ : HilbChartRing K B n c₁ →+* K)) ≫
      hilbChartι K B n c₁ =
      Spec.map (CommRingCat.ofHom (ev₂ : HilbChartRing K B n c₂ →+* K)) ≫
        hilbChartι K B n c₂ := by
    rw [specMap_comp_hilbChartι c₁ ev₁, specMap_comp_hilbChartι c₂ ev₂]
    exact congrArg (fun x ↦ (schemeHilbIdealLocusHomEquiv K B n K x).1) (Subtype.ext hN_eq)
  let xK : Spec (.of K) := IsLocalRing.closedPoint K
  have hpt : ∀ {c : Fin n → B} (ev : HilbChartRing K B n c →ₐ[K] K),
      Spec.map (CommRingCat.ofHom (ev : HilbChartRing K B n c →+* K)) xK =
        AlgHom.kernelPoint ev := fun ev ↦ by
    apply PrimeSpectrum.ext
    rw [AlgHom.kernelPoint_asIdeal]
    ext a
    change ev a ∈ IsLocalRing.maximalIdeal K ↔ ev a = 0
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have h0 := congrArg (fun f : Spec (.of K) ⟶ hilbScheme K B n ↦ f xK) hmap
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpt ev₁, hpt ev₂] at h0
  exact h0

private lemma smoothOfRelativeDimension_hilbChartRing_mvPolynomial_fin2 {K : Type u} [Field K]
    [IsAlgClosed K] (m : ℕ) (c : Fin m → MvPolynomial (Fin 2) K) :
    SmoothOfRelativeDimension (2 * m)
      (Spec.map (CommRingCat.ofHom (algebraMap K
        (HilbChartRing K (MvPolynomial (Fin 2) K) m c)))) := by
  have : SmoothOfRelativeDimension (2 * m) (hilbToSpec K (MvPolynomial (Fin 2) K) m) :=
    smoothOfRelativeDimension_hilbToSpec_mvPolynomial_fin2 K m
  rw [← hilbChartι_comp_hilbToSpec c]
  have h0d : SmoothOfRelativeDimension (0 + 2 * m)
      (hilbChartι K (MvPolynomial (Fin 2) K) m c ≫ hilbToSpec K (MvPolynomial (Fin 2) K) m) :=
    inferInstance
  simpa only [zero_add] using h0d

/-- **Étale-local smoothness on affine smooth surfaces over `K = K̄`**: if `Spec S ⟶ Spec K` is
smooth of relative dimension `2` over an algebraically closed field `K`, then `hilbToSpec K S n`
is smooth of relative dimension `2 * n`. -/
theorem smoothOfRelativeDimension_hilbToSpec_surface_algClosed {K S : Type u} [Field K]
    [IsAlgClosed K] [CommRing S] [Algebra K S]
    [hsmS : SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom (algebraMap K S)))]
    (n : ℕ) :
    SmoothOfRelativeDimension (2 * n) (hilbToSpec K S n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : SmoothOfRelativeDimension 0 (hilbToSpec K S 0) := inferInstance
    simpa only [Nat.mul_zero] using h0
  · have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
      SmoothOfRelativeDimension.smooth 2 _
    have hft_spec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
      inferInstance
    have hftS : Algebra.FiniteType K S := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
        RingHom.finiteType_algebraMap] at hft_spec
      exact hft_spec
    have hlocS : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)
        (algebraMap K S) := by
      rw [← CommRingCat.hom_ofHom (algebraMap K S),
        ← HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
      exact hsmS
    obtain ⟨sCover, hsCover_top, hsCover_sm⟩ := hlocS
    refine smoothOfRelativeDimension_of_forall_closedPoints_mem_smoothDimLocus
      (hilbToSpec K S n) (2 * n) fun z hz ↦ ?_
    let pt : Spec (.of K) ⟶ hilbScheme K S n := pointOfClosedPoint (hilbToSpec K S n) z hz
    have hpt_comp : pt ≫ hilbToSpec K S n = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
      simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
        pointOfClosedPoint_comp (hilbToSpec K S n) z hz
    let Nsub := (schemeHilbIdealLocusHomEquiv K S n K).symm ⟨pt, hpt_comp⟩
    have hNsub_pt : (schemeHilbIdealLocusHomEquiv K S n K Nsub).1 = pt :=
      congrArg Subtype.val ((schemeHilbIdealLocusHomEquiv K S n K).apply_symm_apply ⟨pt, hpt_comp⟩)
    let eLidS := Algebra.TensorProduct.lid K S
    let I : Ideal S := (Nsub.1.hilbIdeal Nsub.2).map eLidS.toRingHom
    let eQuotS : ((K ⊗[K] S) ⧸ Nsub.1.hilbIdeal Nsub.2) ≃ₗ[K] (S ⧸ I) :=
      (Ideal.quotientEquivAlg (I := Nsub.1.hilbIdeal Nsub.2) (J := I) eLidS rfl).toLinearEquiv
    have hfin_I : Module.Finite K (S ⧸ I) := Module.Finite.equiv eQuotS
    have hrank_ten : Module.finrank K ((K ⊗[K] S) ⧸ Nsub.1.hilbIdeal Nsub.2) = n := by
      have hr := rankAtStalk_quotient_hilbIdeal Nsub.1 Nsub.2 (IsLocalRing.closedPoint K)
      rw [Module.rankAtStalk_eq_finrank_of_free] at hr
      exact hr
    have hrank_I : Module.finrank K (S ⧸ I) = n :=
      (LinearEquiv.finrank_eq eQuotS).symm.trans hrank_ten
    -- Decompose `S ⧸ I` into a finite product of local Artinian `K`-algebras `S ⧸ J i`.
    obtain ⟨r, J, 𝔪, h𝔪_max, hfin_J, hloc_J, hunit_J, eDecomp, heDecomp⟩ :=
      artinian_local_decomp (K := K) I
    -- For each component `i`, pick `g i ∈ sCover` avoiding `𝔪 i`.
    have hg_ex : ∀ i : Fin r, ∃ g ∈ sCover, g ∉ 𝔪 i := fun i ↦ by
      by_contra hall
      push Not at hall
      have hle : Ideal.span sCover ≤ 𝔪 i := Ideal.span_le.2 hall
      exact Ideal.IsMaximal.ne_top (h𝔪_max i) (top_le_iff.1 (hsCover_top ▸ hle))
    let g : Fin r → S := fun i ↦ (hg_ex i).choose
    have hg_mem : ∀ i, g i ∈ sCover := fun i ↦ (hg_ex i).choose_spec.1
    have hg_not : ∀ i, g i ∉ 𝔪 i := fun i ↦ (hg_ex i).choose_spec.2
    let B : Fin r → Type u := fun i ↦ Localization.Away (g i)
    let B_prod : Type u := ∀ i : Fin r, B i
    let P_comp : Fin r → Type u := fun _ ↦ MvPolynomial (Fin 2) K
    let P_prod : Type u := ∀ i : Fin r, P_comp i
    -- `Φ_loc : S →ₐ[K] B_prod` is étale.
    let Φ_loc : S →ₐ[K] B_prod :=
      AlgHom.pi fun i ↦ IsScalarTower.toAlgHom K S (B i)
    have hΦ_etale : Φ_loc.toRingHom.Etale := by
      let _ : ∀ i, Algebra S (B i) := fun i ↦ inferInstance
      have hloc_et : ∀ i, Algebra.Etale S (B i) := fun i ↦
        Algebra.Etale.of_isLocalizationAway (g i)
      have heq : Φ_loc.toRingHom = algebraMap S B_prod :=
        RingHom.ext fun x ↦ funext fun i ↦ rfl
      rw [heq]
      exact RingHom.etale_algebraMap.mpr inferInstance
    -- Étale coordinates `ψ_i : K[X, Y] →ₐ[K] B i` and product map `Ψ_coord : P_prod →ₐ[K] B_prod`.
    have hψ_ex : ∀ i : Fin r, ∃ ψ : MvPolynomial (Fin 2) K →ₐ[K] B i, ψ.toRingHom.Etale :=
      fun i ↦ by
        have hsm_i := hsCover_sm (g i) (hg_mem i)
        obtain ⟨ψ_r, hψ_c, hψ_et⟩ :=
          RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hsm_i
        refine ⟨{ __ := ψ_r
                  commutes' := fun c ↦ by
                    have hc := RingHom.congr_fun hψ_c c
                    exact hc }, hψ_et⟩
    let ψ : ∀ i, P_comp i →ₐ[K] B i := fun i ↦ (hψ_ex i).choose
    have hψ_et : ∀ i, (ψ i).toRingHom.Etale := fun i ↦ (hψ_ex i).choose_spec
    let Ψ_coord : P_prod →ₐ[K] B_prod :=
      AlgHom.pi fun i ↦ (ψ i).comp (Pi.evalAlgHom K P_comp i)
    have hΨ_etale : Ψ_coord.toRingHom.Etale := etale_piMap P_comp B ψ hψ_et
    -- Lift `S →ₐ[K] S ⧸ J i` to `q_B i : B i →ₐ[K] S ⧸ J i` since `g i` is a unit mod `J i`.
    let q_B : ∀ i, B i →ₐ[K] S ⧸ J i := fun i ↦
      IsLocalization.Away.liftAlgHom (R := S) (S := B i) (A := K)
        (f := Ideal.Quotient.mkₐ K (J i)) (g i) (hunit_J i (g i) (hg_not i))
    have hq_B_comp : ∀ i (s : S), q_B i (algebraMap S (B i) s) = Ideal.Quotient.mk (J i) s :=
      fun i s ↦ by
        change IsLocalization.Away.lift (g i) (hunit_J i (g i) (hg_not i))
          (algebraMap S (B i) s) = _
        exact IsLocalization.Away.lift_eq _ _ s
    have hq_B_surj : ∀ i, Function.Surjective (q_B i) := fun i y ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨algebraMap S (B i) s, hq_B_comp i s⟩
    -- Surjectivity of `q_B i ∘ ψ i : K[X, Y] → S ⧸ J i` via formal unramifiedness.
    have hqψ_surj : ∀ i, Function.Surjective ((q_B i).comp (ψ i)) := fun i ↦ by
      let I_Bi : Ideal (B i) := RingHom.ker (q_B i).toRingHom
      let eBi : (B i ⧸ I_Bi) ≃ₐ[K] (S ⧸ J i) :=
        Ideal.quotientKerAlgEquivOfSurjective (hq_B_surj i)
      have : Module.Finite K (B i ⧸ I_Bi) := Module.Finite.equiv eBi.symm.toLinearEquiv
      have : IsLocalRing (B i ⧸ I_Bi) := eBi.symm.toRingEquiv.isLocalRing
      have hfu : (ψ i).toRingHom.FormallyUnramified := (hψ_et i).formallyUnramified
      have hsurj_mk : Function.Surjective ((Ideal.Quotient.mkₐ K I_Bi).comp (ψ i)) :=
        surjective_comp_quotientMk_of_formallyUnramified (ψ i) hfu I_Bi
      have hcomp : ((q_B i).comp (ψ i) : P_comp i → S ⧸ J i) =
          eBi ∘ ((Ideal.Quotient.mkₐ K I_Bi).comp (ψ i)) := funext fun _ ↦ rfl
      rw [hcomp]
      exact eBi.surjective.comp hsurj_mk
    -- Combine `q_B i` into `q_B_prod : B_prod →ₐ[K] S ⧸ I`.
    let q_B_prod : B_prod →ₐ[K] S ⧸ I :=
      eDecomp.symm.toAlgHom.comp (AlgHom.pi
        fun i ↦ (q_B i).comp (Pi.evalAlgHom K B i))
    have hq_B_prod_Φ : q_B_prod.comp Φ_loc = Ideal.Quotient.mkₐ K I := by
      ext s
      apply eDecomp.injective
      funext i
      change (eDecomp (eDecomp.symm (fun j ↦ q_B j (algebraMap S (B j) s)))) i =
        eDecomp (Ideal.Quotient.mk I s) i
      rw [AlgEquiv.apply_symm_apply, hq_B_comp i s, heDecomp i s]
    have hq_B_prod_surj : Function.Surjective q_B_prod := fun y ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Φ_loc s, AlgHom.congr_fun hq_B_prod_Φ s⟩
    let I_B : Ideal B_prod := RingHom.ker q_B_prod.toRingHom
    let eQuotB : (B_prod ⧸ I_B) ≃ₐ[K] (S ⧸ I) :=
      Ideal.quotientKerAlgEquivOfSurjective hq_B_prod_surj
    have heQuotB_mk : ∀ b : B_prod, eQuotB (Ideal.Quotient.mk I_B b) = q_B_prod b := fun _ ↦ rfl
    -- Basis `c_P` of `P_prod` lifting bases of `S ⧸ J i`, and `c_S` lifting a basis of `S ⧸ I`.
    let m : Fin r → ℕ := fun i ↦ Module.finrank K (S ⧸ J i)
    have hsum_m : ∑ i : Fin r, m i = n := by
      rw [← hrank_I, LinearEquiv.finrank_eq eDecomp.toLinearEquiv, Module.finrank_pi_fintype]
    let eIdx0 : (Σ i : Fin r, Fin (m i)) ≃ Fin (∑ i, m i) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eIdx : (Σ i : Fin r, Fin (m i)) ≃ Fin n := eIdx0.trans (finCongr hsum_m)
    let bComp : ∀ i, Module.Basis (Fin (m i)) K (S ⧸ J i) := fun i ↦ Module.finBasis K (S ⧸ J i)
    let cP_comp : ∀ i, Fin (m i) → P_comp i := fun i j ↦ (hqψ_surj i (bComp i j)).choose
    have hcP_comp : ∀ i j, q_B i (ψ i (cP_comp i j)) = bComp i j :=
      fun i j ↦ (hqψ_surj i (bComp i j)).choose_spec
    let cP0 : Fin (∑ i, m i) → P_prod :=
      fun k ↦ Pi.single (eIdx0.symm k).1 (cP_comp (eIdx0.symm k).1 (eIdx0.symm k).2)
    let cP : Fin n → P_prod :=
      fun k ↦ Pi.single (eIdx.symm k).1 (cP_comp (eIdx.symm k).1 (eIdx.symm k).2)
    -- `Spec (HilbChartRing K P_prod n cP)` is `SmoothOfRelativeDimension (2 * n)` over `K`.
    have hsm_P0 : SmoothOfRelativeDimension (∑ i : Fin r, 2 * m i)
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P_prod (∑ i, m i) cP0)))) :=
      smoothOfRelativeDimension_hilbChartRing_pi r P_comp m cP_comp (fun i ↦ 2 * m i) eIdx0
        fun i ↦ smoothOfRelativeDimension_hilbChartRing_mvPolynomial_fin2 (m i) (cP_comp i)
    have hdim_sum : (∑ i : Fin r, 2 * m i) = 2 * n := by
      rw [← Finset.mul_sum, hsum_m]
    rw [hdim_sum] at hsm_P0
    have hcP_eq : (fun j ↦ (AlgEquiv.refl (R := K) (A₁ := P_prod))
        (cP0 ((finCongr hsum_m).symm j))) = cP := by
      funext k
      rfl
    let eChartP : HilbChartRing K P_prod (∑ i, m i) cP0 ≃ₐ[K] HilbChartRing K P_prod n cP :=
      (hilbChartRingCongrEquiv K AlgEquiv.refl (finCongr hsum_m) cP0).trans
        (hilbChartRingEqEquiv K hcP_eq)
    have hsm_P : SmoothOfRelativeDimension (2 * n)
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P_prod n cP)))) :=
      smoothOfRelativeDimension_spec_of_algEquiv eChartP.symm
    -- Transfer smoothness along the étale map `hilbChartRingMap K Ψ_coord cP`.
    have hft_Pprod : Algebra.FiniteType K P_prod := by
      let φ : MvPolynomial (Fin r ⊕ (Fin r × Fin 2)) K →ₐ[K] P_prod :=
        MvPolynomial.aeval fun s ↦ match s with
          | Sum.inl i => Pi.single i (1 : P_comp i)
          | Sum.inr (i, j) => Pi.single i (MvPolynomial.X j : P_comp i)
      refine Algebra.FiniteType.of_surjective φ fun f ↦ ?_
      have hsingle : ∀ (i : Fin r) (p : MvPolynomial (Fin 2) K),
          (Pi.single i (p : P_comp i) : P_prod) ∈ φ.range := fun i p ↦ by
        induction p using MvPolynomial.induction_on with
        | C c =>
          refine ⟨MvPolynomial.C c * MvPolynomial.X (Sum.inl i), ?_⟩
          have heval : φ (MvPolynomial.C c * MvPolynomial.X (Sum.inl i)) =
              algebraMap K P_prod c * (Pi.single i (1 : P_comp i) : P_prod) := by
            dsimp only [φ]
            rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          change φ (MvPolynomial.C c * MvPolynomial.X (Sum.inl i)) = _
          rw [heval]
          funext t
          by_cases ht : t = i
          · subst ht
            rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
            rfl
          · rw [Pi.mul_apply, Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, mul_zero]
        | add p q hp hq =>
          rw [Pi.single_add]
          exact φ.range.add_mem hp hq
        | mul_X p j hp =>
          have hxj : (Pi.single i (MvPolynomial.X j : P_comp i) : P_prod) ∈ φ.range :=
            ⟨MvPolynomial.X (Sum.inr (i, j)), by simp [φ]⟩
          have hmul : (Pi.single i (p * MvPolynomial.X j : P_comp i) : P_prod) =
              (Pi.single i (p : P_comp i) : P_prod) *
                (Pi.single i (MvPolynomial.X j : P_comp i) : P_prod) := by
            funext t
            by_cases ht : t = i
            · subst ht; simp [Pi.single_eq_same]
            · simp [Pi.single_eq_of_ne ht]
          rw [hmul]
          exact φ.range.mul_mem hp hxj
      have hf_eq : f = ∑ i : Fin r, (Pi.single i (f i) : P_prod) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf_eq]
      exact φ.range.sum_mem fun i _ ↦ hsingle i (f i)
    have hEt_Ψ : (hilbChartRingMap K Ψ_coord cP).toRingHom.Etale :=
      etale_hilbChartRingMap K Ψ_coord hΨ_etale cP
    have hEt_spec_Ψ : Etale
        (Spec.map (CommRingCat.ofHom (hilbChartRingMap K Ψ_coord cP).toRingHom)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).2 hEt_Ψ
    have hsm_B1 : SmoothOfRelativeDimension (2 * n)
        (Spec.map (CommRingCat.ofHom
          (algebraMap K (HilbChartRing K B_prod n (Ψ_coord ∘ cP))))) := by
      have hfac : Spec.map (CommRingCat.ofHom (hilbChartRingMap K Ψ_coord cP).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P_prod n cP))) =
          Spec.map (CommRingCat.ofHom
            (algebraMap K (HilbChartRing K B_prod n (Ψ_coord ∘ cP)))) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext c; exact (hilbChartRingMap K Ψ_coord cP).commutes c
      rw [← hfac]
      have h0d : SmoothOfRelativeDimension (0 + 2 * n)
          (Spec.map (CommRingCat.ofHom (hilbChartRingMap K Ψ_coord cP).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P_prod n cP)))) :=
        inferInstance
      simpa only [zero_add] using h0d
    -- Build `ev₁` in chart `Ψ_coord ∘ cP` and `ev₂` in chart `Φ_loc ∘ cS` classifying `I_B`.
    let bPi : Module.Basis (Σ i : Fin r, Fin (m i)) K (∀ i : Fin r, S ⧸ J i) :=
      Pi.basis bComp
    let bB1 : Module.Basis (Fin n) K (B_prod ⧸ I_B) :=
      (bPi.reindex eIdx).map (eDecomp.symm.toLinearEquiv.trans eQuotB.symm.toLinearEquiv)
    have hbB1 : ∀ k : Fin n, bB1 k = Ideal.Quotient.mk I_B ((Ψ_coord ∘ cP) k) := fun k ↦ by
      apply eQuotB.injective
      rw [heQuotB_mk]
      simp only [bB1, Module.Basis.map_apply, Module.Basis.reindex_apply,
        LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply]
      apply eDecomp.injective
      rw [AlgEquiv.apply_symm_apply]
      funext j
      dsimp only [bPi, Function.comp_apply]
      rw [Pi.basis_apply]
      have hq_j : (eDecomp (q_B_prod (Ψ_coord (cP k)))) j = q_B j (ψ j (cP k j)) := by
        change (eDecomp (eDecomp.symm (fun i ↦ q_B i (ψ i (cP k i))))) j = _
        rw [AlgEquiv.apply_symm_apply]
      rw [hq_j]
      by_cases hj : j = (eIdx.symm k).1
      · subst hj
        rw [Pi.single_eq_same]
        dsimp only [cP]
        rw [Pi.single_eq_same, hcP_comp]
      · rw [Pi.single_eq_of_ne hj]
        dsimp only [cP]
        rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
    obtain ⟨ev₁, hev₁⟩ := exists_hilbChartEv_of_ideal_basis I_B (Ψ_coord ∘ cP) bB1 hbB1
    let bS : Module.Basis (Fin n) K (S ⧸ I) :=
      (Module.finBasis K (S ⧸ I)).reindex (finCongr hrank_I)
    let cS : Fin n → S := fun k ↦ (Ideal.Quotient.mk_surjective (bS k)).choose
    have hcS : ∀ k, Ideal.Quotient.mk I (cS k) = bS k :=
      fun k ↦ (Ideal.Quotient.mk_surjective (bS k)).choose_spec
    let bB2 : Module.Basis (Fin n) K (B_prod ⧸ I_B) := bS.map eQuotB.symm.toLinearEquiv
    have hbB2 : ∀ k : Fin n, bB2 k = Ideal.Quotient.mk I_B ((Φ_loc ∘ cS) k) := fun k ↦ by
      apply eQuotB.injective
      rw [heQuotB_mk]
      change eQuotB (eQuotB.symm (bS k)) = q_B_prod (Φ_loc (cS k))
      rw [AlgEquiv.apply_symm_apply, ← AlgHom.comp_apply, hq_B_prod_Φ]
      exact (hcS k).symm
    obtain ⟨ev₂, hev₂⟩ := exists_hilbChartEv_of_ideal_basis I_B (Φ_loc ∘ cS) bB2 hbB2
    -- `z_B` lies in `smoothDimLocus (hilbToSpec K B_prod n) (2 * n)` via chart `Ψ_coord ∘ cP`.
    have hzB_sm : hilbChartι K B_prod n (Φ_loc ∘ cS) (AlgHom.kernelPoint ev₂) ∈
        smoothDimLocus (hilbToSpec K B_prod n) (2 * n) := by
      rw [← hilbChartι_kernelPoint_eq_of_hilbIdeal_eq ev₁ ev₂ (hev₁.trans hev₂.symm)]
      have hmem1 : AlgHom.kernelPoint ev₁ ∈
          smoothDimLocus (hilbChartι K B_prod n (Ψ_coord ∘ cP) ≫ hilbToSpec K B_prod n)
            (2 * n) := by
        rw [hilbChartι_comp_hilbToSpec]
        exact le_smoothDimLocus _ (2 * n)
          (W := (⊤ : (Spec (.of (HilbChartRing K B_prod n (Ψ_coord ∘ cP)))).Opens))
          (hW := by
            have h0d : SmoothOfRelativeDimension (0 + 2 * n)
                ((⊤ : (Spec (.of (HilbChartRing K B_prod n (Ψ_coord ∘ cP)))).Opens).ι ≫
                  Spec.map (CommRingCat.ofHom
                    (algebraMap K (HilbChartRing K B_prod n (Ψ_coord ∘ cP))))) := inferInstance
            simpa only [zero_add] using h0d) trivial
      exact mem_smoothDimLocus_of_isOpenImmersion (hilbChartι K B_prod n (Ψ_coord ∘ cP))
        (hilbToSpec K B_prod n) (2 * n) hmem1
    -- Extract an open `W_B` around `AlgHom.kernelPoint ev₂` that is smooth of relative dim `2 * n`.
    obtain ⟨U_B, hzB_UB, hUB_sm⟩ :=
      (mem_smoothDimLocus_iff (hilbToSpec K B_prod n) (2 * n)).1 hzB_sm
    let W_B : (Spec (.of (HilbChartRing K B_prod n (Φ_loc ∘ cS)))).Opens :=
      hilbChartι K B_prod n (Φ_loc ∘ cS) ⁻¹ᵁ U_B
    have hpB_WB : AlgHom.kernelPoint ev₂ ∈ W_B := hzB_UB
    have hWB_sm : SmoothOfRelativeDimension (2 * n)
        (W_B.ι ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K (HilbChartRing K B_prod n (Φ_loc ∘ cS))))) := by
      rw [← hilbChartι_comp_hilbToSpec (Φ_loc ∘ cS), ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc]
      have hopen : IsOpenImmersion (hilbChartι K B_prod n (Φ_loc ∘ cS) ∣_ U_B) :=
        MorphismProperty.of_isPullback
          (isPullback_morphismRestrict (hilbChartι K B_prod n (Φ_loc ∘ cS)) U_B).flip inferInstance
      have h0d : SmoothOfRelativeDimension (0 + 2 * n)
          ((hilbChartι K B_prod n (Φ_loc ∘ cS) ∣_ U_B) ≫ U_B.ι ≫ hilbToSpec K B_prod n) :=
        inferInstance
      simpa only [zero_add] using h0d
    -- Push smoothness down along the étale map `g_chart := Spec.map (hilbChartRingMap K Φ_loc cS)`.
    have hEt_Φ : (hilbChartRingMap K Φ_loc cS).toRingHom.Etale :=
      etale_hilbChartRingMap K Φ_loc hΦ_etale cS
    let g_chart : Spec (.of (HilbChartRing K B_prod n (Φ_loc ∘ cS))) ⟶
        Spec (.of (HilbChartRing K S n cS)) :=
      Spec.map (CommRingCat.ofHom (hilbChartRingMap K Φ_loc cS).toRingHom)
    have hEt_g : Etale g_chart := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hEt_Φ
    have hEt_Wg : Etale (W_B.ι ≫ g_chart) := inferInstance
    let fS_chart : Spec (.of (HilbChartRing K S n cS)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K S n cS)))
    have hft_chart : LocallyOfFiniteType fS_chart :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (RingHom.finiteType_algebraMap.2 inferInstance)
    have hWg_comp : (W_B.ι ≫ g_chart) ≫ fS_chart =
        W_B.ι ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K (HilbChartRing K B_prod n (Φ_loc ∘ cS)))) := by
      rw [Category.assoc]
      congr 1
      dsimp only [g_chart, fS_chart]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext c; exact (hilbChartRingMap K Φ_loc cS).commutes c
    have hWg_sm : SmoothOfRelativeDimension (2 * n) ((W_B.ι ≫ g_chart) ≫ fS_chart) :=
      hWg_comp.symm ▸ hWB_sm
    have himg_sm :=
      smoothOfRelativeDimension_image_of_etale (d := 2 * n) (W_B.ι ≫ g_chart) fS_chart
    let evS : HilbChartRing K S n cS →ₐ[K] K := ev₂.comp (hilbChartRingMap K Φ_loc cS)
    have hg_pt : g_chart (AlgHom.kernelPoint ev₂) = AlgHom.kernelPoint evS := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext a
      change hilbChartRingMap K Φ_loc cS a ∈ (AlgHom.kernelPoint ev₂).asIdeal ↔ evS a = 0
      rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
      rfl
    have hpS_mem : AlgHom.kernelPoint evS ∈ smoothDimLocus fS_chart (2 * n) :=
      (mem_smoothDimLocus_iff fS_chart (2 * n)).2
        ⟨⟨Set.range (W_B.ι ≫ g_chart), (W_B.ι ≫ g_chart).isOpenMap.isOpen_range⟩,
          ⟨⟨AlgHom.kernelPoint ev₂, hpB_WB⟩, hg_pt⟩, himg_sm⟩
    -- Identify `hilbChartι K S n cS (AlgHom.kernelPoint evS) = z`.
    have hNS_eq : (hilbChartHomEquiv K S n cS K evS).1 = Nsub.1 := by
      ext w
      rw [← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K S n cS K evS).1,
        (hilbChartHomEquiv K S n cS K evS).2.1⟩, LinearMap.mem_ker]
      rw [chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap K Φ_loc cS ev₂ w]
      rw [← LinearMap.mem_ker, ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K B_prod n (Φ_loc ∘ cS) K
        ev₂).1, (hilbChartHomEquiv K B_prod n (Φ_loc ∘ cS) K ev₂).2.1⟩]
      rw [← mem_hilbIdeal _ (hilbChartHomEquiv K B_prod n (Φ_loc ∘ cS) K ev₂).2.2, hev₂]
      rw [Ideal.mem_comap]
      have hlid_map : (Algebra.TensorProduct.lid K B_prod).toRingEquiv.toRingHom
          (Algebra.TensorProduct.map (AlgHom.id K K) Φ_loc w) = Φ_loc (eLidS w) := by
        induction w using TensorProduct.inductionOn with
        | tmul a s =>
          change Algebra.TensorProduct.lid K B_prod (a ⊗ₜ[K] Φ_loc s) = Φ_loc (eLidS (a ⊗ₜ[K] s))
          simp only [eLidS, Algebra.TensorProduct.lid_tmul, map_smul]
        | add u v hu hv =>
          rw [map_add, map_add, map_add, map_add, hu, hv]
      rw [hlid_map]
      change q_B_prod (Φ_loc (eLidS w)) = 0 ↔ w ∈ Nsub.1.toSubmodule
      rw [← AlgHom.comp_apply, hq_B_prod_Φ, ← mem_hilbIdeal _ Nsub.2]
      change Ideal.Quotient.mk I (eLidS w) = 0 ↔ w ∈ Nsub.1.hilbIdeal Nsub.2
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.mem_map_iff_of_surjective eLidS.toRingEquiv.toRingHom eLidS.surjective]
      exact ⟨fun ⟨w', hw', heq⟩ ↦ eLidS.injective heq ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
    have hmap_S : Spec.map (CommRingCat.ofHom (evS : HilbChartRing K S n cS →+* K)) ≫
        hilbChartι K S n cS = pt := by
      rw [specMap_comp_hilbChartι cS evS, ← hNsub_pt]
      exact congrArg (fun x ↦ (schemeHilbIdealLocusHomEquiv K S n K x).1) (Subtype.ext hNS_eq)
    have hpt_z : hilbChartι K S n cS (AlgHom.kernelPoint evS) = z := by
      have h0 := congrArg (fun f : Spec (.of K) ⟶ hilbScheme K S n ↦
        f (IsLocalRing.closedPoint K)) hmap_S
      have hev_pt : Spec.map (CommRingCat.ofHom (evS : HilbChartRing K S n cS →+* K))
          (IsLocalRing.closedPoint K) = AlgHom.kernelPoint evS := by
        apply PrimeSpectrum.ext
        rw [AlgHom.kernelPoint_asIdeal]
        ext a
        change evS a ∈ IsLocalRing.maximalIdeal K ↔ evS a = 0
        rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
      rw [← hev_pt]
      exact h0.trans (pointOfClosedPoint_apply (hilbToSpec K S n) z hz _)
    rw [← hpt_z]
    have hmem_comp : AlgHom.kernelPoint evS ∈
        smoothDimLocus (hilbChartι K S n cS ≫ hilbToSpec K S n) (2 * n) := by
      rwa [hilbChartι_comp_hilbToSpec cS]
    exact mem_smoothDimLocus_of_isOpenImmersion (hilbChartι K S n cS) (hilbToSpec K S n)
      (2 * n) hmem_comp

end AffineSurfaceSmooth

/-! ### 4. Globalization to quasi-projective smooth surfaces and field-extension descent -/

section GlobalSmoothness

/-- Over an algebraically closed field `K`, any representing scheme `R` of `Hilb^n_{X / Spec K}`
for a smooth quasi-projective surface `f : X ⟶ Spec K` is smooth of relative dimension `2 * n`. -/
theorem smoothOfRelativeDimension_hilbPointsRep_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f]
    (n : ℕ) (R : HilbPointsRep f n) :
    SmoothOfRelativeDimension (2 * n) R.toBase := by
  have : IsQuasiProjective R.toBase := isQuasiProjective_hilbPointsRepQuasiProj f n R
  have : LocallyOfFiniteType R.toBase := inferInstance
  refine smoothOfRelativeDimension_of_forall_closedPoints_mem_smoothDimLocus R.toBase (2 * n)
    fun h _ ↦ ?_
  let p := R.univIdeal.subschemeι ≫ pullback.fst R.toBase f
  let q := R.univIdeal.subschemeι ≫ pullback.snd R.toBase f
  have : IsFinite p := R.univ_valid.1
  have hfin_fib : (p ⁻¹' ({h} : Set R.scheme)).Finite := p.finite_preimage_singleton h
  let s : Finset X := (hfin_fib.image q).toFinset
  obtain ⟨W, hW_aff, hsW⟩ := exists_affineOpen_containing_finset_of_isQuasiProjective f s
  let j : Spec (.of Γ(X, W)) ⟶ X := hW_aff.isoSpec.inv ≫ W.ι
  have hj_range : Set.range j = (W : Set X) := by
    have hcomp : ⇑j = W.ι ∘ hW_aff.isoSpec.inv := funext fun x ↦ Scheme.Hom.comp_apply _ _ x
    have hsurj : Function.Surjective hW_aff.isoSpec.inv := fun y ↦ ⟨hW_aff.isoSpec.hom y, by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl⟩
    rw [hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ, Scheme.Opens.range_ι]
  let _ : Algebra K Γ(X, W) := (Spec.preimage (j ≫ f)).hom.toAlgebra
  have hj_spec : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, W))) :=
    (Spec.map_preimage (j ≫ f)).symm
  have hsm_W : SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, W)))) := by
    rw [← hj_spec]
    have h02 : SmoothOfRelativeDimension (0 + 2) (j ≫ f) := inferInstance
    simpa only [zero_add] using h02
  have hsm_hilbW : SmoothOfRelativeDimension (2 * n) (hilbToSpec K Γ(X, W) n) :=
    smoothOfRelativeDimension_hilbToSpec_surface_algClosed n
  obtain ⟨u, hu_open, hu_base, hu_range⟩ := openImmersion_hilbScheme_of_specOpen R j hj_spec
  have hh_mem : h ∈ Set.range u := by
    rw [hu_range, mem_openSubfunctorOpen_iff]
    intro z hz
    rw [hj_range]
    refine hsW ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨z, hz, rfl⟩
  obtain ⟨y, rfl⟩ := hh_mem
  have hy_sm : y ∈ smoothDimLocus (u ≫ R.toBase) (2 * n) := by
    rw [hu_base]
    exact le_smoothDimLocus _ (2 * n) (W := ⊤) (hW := by
      have h0d : SmoothOfRelativeDimension (0 + 2 * n)
          ((⊤ : (hilbScheme K Γ(X, W) n).Opens).ι ≫ hilbToSpec K Γ(X, W) n) := inferInstance
      simpa only [zero_add] using h0d) trivial
  exact mem_smoothDimLocus_of_isOpenImmersion u R.toBase (2 * n) hy_sm

/-- **Fogarty smoothness over an arbitrary field `k`**: any representing scheme `R` of
`Hilb^n_{X / Spec k}` for a smooth quasi-projective surface `f : X ⟶ Spec k` is smooth of relative
dimension `2 * n` over `Spec k`. -/
theorem smoothOfRelativeDimension_hilbPointsRep_surface {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ)
    (R : HilbPointsRep f n) :
    SmoothOfRelativeDimension (2 * n) R.toBase := by
  let K := AlgebraicClosure k
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let X_K := pullback f b
  let pX : X_K ⟶ X := pullback.fst f b
  let f_K : X_K ⟶ Spec (.of K) := pullback.snd f b
  have hpb : IsPullback pX f_K f b := IsPullback.of_hasPullback f b
  have : IsQuasiProjective f_K := IsQuasiProjective.pullback_snd_spec_algebraMap f
  have : SmoothOfRelativeDimension 2 f_K := MorphismProperty.of_isPullback hpb inferInstance
  let R_K := hilbPointsRepQuasiProj f_K n
  have : SmoothOfRelativeDimension (2 * n) R_K.toBase :=
    smoothOfRelativeDimension_hilbPointsRep_algClosed f_K n R_K
  exact smoothOfRelativeDimension_of_pullback_snd_field
    (isPullback_hilbRepBaseChangeHom hpb R R_K) (2 * n)

/-- Packaged Fogarty smoothness theorem in terms of `HilbPointsRep`: for a smooth quasi-projective
surface `f : X ⟶ Spec k` and `n : ℕ`, `Hilb^n_{X / Spec k}` is represented by a quasi-projective
`k`-scheme smooth of relative dimension `2 * n`. -/
theorem fogarty_hilb_points_smooth_rep {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ) :
    ∃ R : HilbPointsRep f n,
      IsQuasiProjective R.toBase ∧ SmoothOfRelativeDimension (2 * n) R.toBase :=
  ⟨hilbPointsRepQuasiProj f n,
    isQuasiProjective_hilbPointsRepQuasiProj f n (hilbPointsRepQuasiProj f n),
    smoothOfRelativeDimension_hilbPointsRep_surface f n (hilbPointsRepQuasiProj f n)⟩

end GlobalSmoothness

end TauCeti.AlgebraicGeometry
