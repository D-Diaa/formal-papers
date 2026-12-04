module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AffineDistanceVanishing
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.RegularNeighborhood
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# Proof of the Goresky–MacPherson Complement Compact-Support Lefschetz Theorem

This module assembles the fiber-preserving regular neighborhood of a complex projective
hypersurface (`RegularNeighborhood`) and the affine-distance Morse cohomology vanishing
(`AffineDistanceVanishing`) into the complete proof under standard Lean axioms of the
Goresky–MacPherson complement
compact-support Lefschetz theorem.

The proof proceeds in four steps: establishing the integral singular cohomology long exact
sequence of a topological triple `(X, A, B)`, proving `H^j(ℙ^N, {s < c}; ℤ) = 0` for `0 < c ≤ 1`
and `j < N` by sandwiching a regular affine-distance sublevel between two NDR sublevels, deducing
injectivity (`k + 1 ≤ N`) and surjectivity (`k + 1 < N`) on `H_c^k(-; ℤ)` for the proper closed
inclusion `H \ T ↪ ℙ^N \ T` on `ℙ ℂ (Fin (N + 1) → ℂ)`, and transporting along the canonical
homeomorphism `(ℙ^N_ℂ)^an ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ)` to arbitrary `Proj I.quotientGrading` with
`I.toIdeal = Ideal.span {F}`.

## Main declarations

* `AlgebraicGeometry.ComplementLefschetzProof.projQuotientGrading_complement_lefschetz`:
  for any homogeneous ideal `I` with `I.toIdeal = Ideal.span {F}` (`F ≠ 0` homogeneous of degree
  `d ≥ 1`) and any closed subset `T` of `(Proj I.quotientGrading).Analytification ℂ`, the proper
  inclusion of complements induces a bijection on integral compactly supported cohomology `H_c^k`
  for `k + 1 < N` and an injection for `k + 1 = N`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

namespace AlgebraicGeometry.ComplementLefschetzProof

/-! ### Cohomology long exact sequence of a topological triple -/

private lemma shortExact_triple_cochain (T : TauCeti.TopTriple.{0}) :
    ((T.singularChainComplexShortComplex ℤₘ).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ ℤₘ)).ShortExact := by
  have hS := T.shortExact_singularChainComplexShortComplex ℤₘ
  have : ∀ i, IsSplitMono ((T.singularChainComplexShortComplex ℤₘ).f.f i) := fun i ↦ by
    have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS i
    have : Projective (ℤₘ : ModuleCat.{0} ℤ) :=
      ModuleCat.projective_of_categoryTheory_projective ℤₘ
    have : Projective (((TopPair.toSSetPair.obj
        (TauCeti.TopTriple.outerPair.obj T)).right.chainComplex ℤₘ).X i) :=
      SSet.projective_chainComplex_X_of_projective _ ℤₘ i
    have : Projective (((T.singularChainComplexShortComplex ℤₘ).map
        (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) i)).X₃) :=
      SSetPair.projective_chainComplex_X ℤₘ _ i
    exact hSi.splittingOfProjective.isSplitMono_f
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℤ ℤₘ hS

private lemma injective_triple_innerToTotal (T : TauCeti.TopTriple.{0}) (k : ℕ)
    (hZero : IsZero ((TauCeti.TopTriple.outerPair.obj T).singularCohomology ℤₘ ℤ ℤₘ k)) :
    Function.Injective (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TauCeti.TopTriple.innerToTotal.app T) k) := by
  have hCoh := shortExact_triple_cochain T
  have hEx := hCoh.homology_exact₂ k
  have hMono : Mono (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TauCeti.TopTriple.innerToTotal.app T) k) :=
    hEx.mono_g_iff.mpr (hZero.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).1 hMono

private lemma surjective_triple_innerToTotal (T : TauCeti.TopTriple.{0}) (k : ℕ)
    (hZero :
      IsZero ((TauCeti.TopTriple.outerPair.obj T).singularCohomology ℤₘ ℤ ℤₘ (k + 1))) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TauCeti.TopTriple.innerToTotal.app T) k) := by
  have hCoh := shortExact_triple_cochain T
  have hEx := hCoh.homology_exact₃ k (k + 1) (by simp)
  have hEpi : Epi (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TauCeti.TopTriple.innerToTotal.app T) k) :=
    hEx.epi_f_iff.mpr (hZero.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).1 hEpi

/-! ### Vanishing of relative cohomology for NDR sublevel neighborhoods -/

private lemma exists_pos_le_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx ↦ hmin hx⟩

private lemma isZero_singularCohomology_sublevel {N d : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    (ndr : RegularNeighborhood.FiberPreservingNDR (ℙ ℂ (Fin (N + 1) → ℂ))
      (TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {j : ℕ} (hj : j < N) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
      (ndr.sublevel c)).singularCohomology ℤₘ ℤ ℤₘ j) := by
  let P := ℙ ℂ (Fin (N + 1) → ℂ)
  let H := TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  obtain ⟨g, hg_cont, hg_nonneg, hg_zero, hg_van⟩ :=
    AffineDistanceVanishing.exists_affineDistance_isZero_singularCohomology hd hF hFne
  have hK1 : IsCompact (ndr.sublevel c)ᶜ := (ndr.isOpen_sublevel c).isClosed_compl.isCompact
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_on_compact hK1 hg_cont fun x hx ↦ by
    have hxH : x ∉ H := fun hxH ↦ hx (ndr.subset_sublevel hc0 hxH)
    exact lt_of_le_of_ne (hg_nonneg x) (Ne.symm (mt (hg_zero x).1 hxH))
  obtain ⟨ε, ⟨hε0, hε_lt⟩, hε_zero⟩ := hg_van δ hδ
  have hsub₂ : {x : P | g x ≤ ε} ⊆ ndr.sublevel c := fun x hx ↦ by
    have hgx : g x ≤ ε := hx
    by_contra hx'
    have hle := hδ_le x hx'
    linarith
  have hK2 : IsCompact {x : P | ε ≤ g x} := (isClosed_le continuous_const hg_cont).isCompact
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_le_on_compact hK2
      (continuous_subtype_val.comp ndr.s.continuous) fun x hx ↦ by
    have hge : ε ≤ g x := hx
    have hgx : g x ≠ 0 := by linarith
    have hxH : x ∉ H := mt (hg_zero x).2 hgx
    have hs0 : ndr.s x ≠ 0 := mt (ndr.s_eq_zero_iff x).1 hxH
    exact lt_of_le_of_ne (ndr.s x).2.1 (Ne.symm fun h ↦ hs0 (Subtype.ext h))
  let c₁ : ℝ := min (c₀ / 2) c
  have hc₁0 : 0 < c₁ := lt_min (half_pos hc₀) hc0
  have hc₁c : c₁ ≤ c := min_le_right _ _
  have hc₁1 : c₁ ≤ 1 := hc₁c.trans hc1
  have hsub₁ : ndr.sublevel c₁ ⊆ {x : P | g x ≤ ε} := fun x hx ↦ by
    by_contra hx'
    have hge : ε ≤ g x := le_of_not_ge hx'
    have hle : c₀ ≤ (ndr.s x : ℝ) := hc₀_le x hge
    have hlt : (ndr.s x : ℝ) < c₀ / 2 :=
      lt_of_lt_of_le (ndr.mem_sublevel c₁ x |>.1 hx) (min_le_left _ _)
    linarith
  let i₁ : TopPair.ofSubset (X := TopCat.of P) (ndr.sublevel c₁) ⟶
      TopPair.ofSubset (X := TopCat.of P) {x : P | g x ≤ ε} :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of P)) fun _ hx ↦ hsub₁ hx
  let i₂ : TopPair.ofSubset (X := TopCat.of P) {x : P | g x ≤ ε} ⟶
      TopPair.ofSubset (X := TopCat.of P) (ndr.sublevel c) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of P)) fun _ hx ↦ hsub₂ hx
  have hiso : IsIso
      (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) (i₁ ≫ i₂) j) := by
    have hmaps : Set.MapsTo (𝟙 (TopCat.of P)) (ndr.sublevel c₁) (ndr.sublevel c) :=
      fun _ hx ↦ hsub₂ (hsub₁ hx)
    have hi₁₂ : i₁ ≫ i₂ = TopPair.ofSubsetMap (𝟙 (TopCat.of P)) hmaps :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hmaps (Category.comp_id _)
    rw [hi₁₂]
    refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) j
    · change IsIso (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        (X := TopCat.of P) (Y := TopCat.of P)
        (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of P)) hmaps)) m)
      rw [TopPair.ofSubsetMap_fst (𝟙 (TopCat.of P)) hmaps, TopCat.singularCohomologyMap_id]
      infer_instance
    · let incl : TopCat.of (ndr.sublevel c₁) ⟶ TopCat.of (ndr.sublevel c) :=
        TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of P)) hmaps)
      have hcomp : TopCat.ofHom (ndr.inclSublevel hc₁0) ≫ incl =
          TopCat.ofHom (ndr.inclSublevel hc0) := by
        ext h
        exact TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of P)) hmaps (ndr.inclSublevel hc₁0 h)
      have hcoh :=
        congrArg (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) · m) hcomp
      rw [TopCat.singularCohomologyMap_comp] at hcoh
      have : IsIso (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          (TopCat.ofHom (ndr.inclSublevel hc₁0)) m) :=
        ndr.isIso_singularCohomologyMap_sublevel ℤₘ ℤ ℤₘ hc₁0 hc₁1 m
      have : IsIso (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          (TopCat.ofHom (ndr.inclSublevel hc0)) m) :=
        ndr.isIso_singularCohomologyMap_sublevel ℤₘ ℤ ℤₘ hc0 hc1 m
      have : IsIso (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) incl m ≫
          TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
            (TopCat.ofHom (ndr.inclSublevel hc₁0)) m) := hcoh ▸ inferInstance
      exact IsIso.of_isIso_comp_right
        (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) incl m)
        (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          (TopCat.ofHom (ndr.inclSublevel hc₁0)) m)
  have hzero_comp : TopPair.singularCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) (i₁ ≫ i₂) j = 0 := by
    rw [TopPair.singularCohomologyMap_comp,
      (hε_zero j hj).eq_of_tgt (TopPair.singularCohomologyMap i₂ j) 0, zero_comp]
  have hid : 𝟙 ((TopPair.ofSubset (X := TopCat.of P) (ndr.sublevel c)).singularCohomology
      ℤₘ ℤ ℤₘ j) = 0 := by
    have hmul := congrArg (· ≫ inv (TopPair.singularCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) (i₁ ≫ i₂) j)) hzero_comp
    rw [IsIso.hom_inv_id, zero_comp] at hmul
    exact hmul
  exact (IsZero.iff_id_eq_zero _).mpr hid

/-! ### Complement compact-support Lefschetz on `ℙ ℂ (Fin (N + 1) → ℂ)` -/

private lemma injective_compactSupportCohomology_projectivization
    {N d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    (T : Set (TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F))) (hT : IsClosed T)
    (j : TopCat.of {y : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F) // y ∉ T} ⟶
      TopCat.of {p : ℙ ℂ (Fin (N + 1) → ℂ) // p ∉ Subtype.val '' T})
    (hj_eq : ∀ y, (j y).1 = y.1.1) (hj : IsProperMap j) {k : ℕ} (hk : k < N) :
    Function.Injective (TopCat.compactSupportCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k) := by
  let P := ℙ ℂ (Fin (N + 1) → ℂ)
  let H := TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  let T_P : Set P := Subtype.val '' T
  have hH_closed : IsClosed H := TauCeti.isClosed_complexProjectiveZeroLocus _
  have hTP_closed : IsClosed T_P := hH_closed.isClosedEmbedding_subtypeVal.isClosedMap T hT
  let U_H : TopCat.{0} := TopCat.of {y : H // y ∉ T}
  let U_P : TopCat.{0} := TopCat.of {p : P // p ∉ T_P}
  let i_P : U_P ⟶ TopCat.of P := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i_H : U_H ⟶ TopCat.of H := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let ι_H : TopCat.of H ⟶ TopCat.of P := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hi_P : IsOpenEmbedding i_P := hTP_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hi_H : IsOpenEmbedding i_H := hT.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨ndr⟩ := RegularNeighborhood.exists_fiberPreservingNDR_complexProjectiveZeroLocus hF
  have hH_comp : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  refine (injective_iff_map_eq_zero (TopCat.compactSupportCohomologyMap
    (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k).hom).2 fun α hα ↦ ?_
  obtain ⟨K, -, β, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq α ⊥
  have hα' : TopCat.compactSupportCohomologyι (R := ℤₘ) (k := ℤ) (M := ℤₘ) k
      (Compacts.comap j hj K)
      (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K)) k β) = 0 := by
    rw [← ConcreteCategory.comp_apply,
      ← TopCat.compactSupportCohomologyι_compactSupportCohomologyMap]
    exact hα
  obtain ⟨L_H, hKL_H, hβL⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff _).1 hα'
  let K₁ : Compacts U_P := K ⊔ L_H.map j j.hom.continuous
  have hKK₁ : K ≤ K₁ := le_sup_left
  have hL_H_le : L_H ≤ Compacts.comap j hj K₁ := fun y hy ↦ by
    rw [Compacts.mem_comap]
    exact (le_sup_right : L_H.map j j.hom.continuous ≤ K₁) ⟨y, hy, rfl⟩
  let β₁ : (TopPair.ofSubset (K₁ : Set U_P)ᶜ).singularCohomology ℤₘ ℤ ℤₘ k :=
    TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 U_P) (TopCat.mapsTo_id_compl_compacts hKK₁)) k β
  have hα_eq :
      TopCat.compactSupportCohomologyι (R := ℤₘ) (k := ℤ) (M := ℤₘ) k K₁ β₁ =
        TopCat.compactSupportCohomologyι k K β :=
    TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply k hKK₁ β
  rw [← hα_eq]
  let KH₁ : Compacts U_H := Compacts.comap j hj K₁
  have hβ₁_zero : TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K₁)) k β₁ = 0 := by
    have hpair : TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K₁) ≫
          TopPair.ofSubsetMap (𝟙 U_P) (TopCat.mapsTo_id_compl_compacts hKK₁) =
        TopPair.ofSubsetMap (𝟙 U_H) (TopCat.mapsTo_id_compl_compacts hL_H_le) ≫
          TopPair.ofSubsetMap (𝟙 U_H) (TopCat.mapsTo_id_compl_compacts hKL_H) ≫
          TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K) :=
      TopPair.hom_ext_of_fst _ (by
        simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
        ext y; rfl)
    change TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K₁)) k
      (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 U_P) (TopCat.mapsTo_id_compl_compacts hKK₁)) k β) = 0
    rw [← TopPair.singularCohomologyMap_comp_apply, hpair,
      TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
      hβL, map_zero]
  let KP₁ : Compacts (TopCat.of P) := K₁.map i_P i_P.hom.continuous
  let βtilde := (TopCat.singularCohomologyComplCompactsMapIso ℤₘ ℤ ℤₘ hi_P K₁ k).inv β₁
  let KH₁_H : Compacts (TopCat.of H) := KH₁.map i_H i_H.hom.continuous
  have hmaps_H : Set.MapsTo ι_H (KH₁_H : Set H)ᶜ (KP₁ : Set P)ᶜ := by
    intro x hx hmem
    obtain ⟨u, huK₁, hu_eq⟩ := hmem
    have hu_val : u.1 = x.1 := hu_eq
    have hxT : x ∉ T := fun hxT ↦ u.2 ⟨x, hxT, hu_val.symm⟩
    have hju : j ⟨x, hxT⟩ = u := Subtype.ext ((hj_eq ⟨x, hxT⟩).trans hu_val.symm)
    have hxKH₁ : (⟨x, hxT⟩ : U_H) ∈ KH₁ := by
      simpa [KH₁, hju] using huK₁
    exact hx ⟨⟨x, hxT⟩, hxKH₁, rfl⟩
  have hβtilde_H : TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TopPair.ofSubsetMap ι_H hmaps_H) k βtilde = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyComplCompactsMapIso ℤₘ ℤ ℤₘ hi_H KH₁ k).hom).1
    rw [map_zero, TopCat.singularCohomologyComplCompactsMapIso_hom,
      ← TopPair.singularCohomologyMap_comp_apply]
    have hsq : TopPair.ofSubsetMap i_H (TopCat.mapsTo_compl_compacts_map hi_H.injective KH₁) ≫
          TopPair.ofSubsetMap ι_H hmaps_H =
        TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K₁) ≫
          TopPair.ofSubsetMap i_P (TopCat.mapsTo_compl_compacts_map hi_P.injective K₁) := by
      refine TopPair.hom_ext_of_fst _ ?_
      simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
      ext y
      exact (hj_eq y).symm
    rw [hsq, TopPair.singularCohomologyMap_comp_apply,
      ← TopCat.singularCohomologyComplCompactsMapIso_hom (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        hi_P K₁ k,
      Iso.inv_hom_id_apply]
    exact hβ₁_zero
  let W_H : Set H := (KH₁_H : Set H)ᶜ
  have hW_H_open : IsOpen W_H := KH₁_H.isCompact.isClosed.isOpen_compl
  have hT_sub_W_H : T ⊆ W_H := fun x hxT ⟨y, _, hyx⟩ ↦ by
    have hyx' : y.1 = x := hyx
    exact y.2 (hyx'.symm ▸ hxT)
  have : CompactSpace H := hH_comp
  obtain ⟨W₁, hW₁_open, hT_sub_W₁, hcl_sub⟩ :=
    normal_exists_closure_subset hT hW_H_open hT_sub_W_H
  let M_half : Set P := {x : P | (ndr.s x : ℝ) ≤ 1 / 2}
  have hM_comp : IsCompact M_half :=
    (isClosed_le (continuous_subtype_val.comp ndr.s.continuous) continuous_const).isCompact
  have : CompactSpace M_half := isCompact_iff_compactSpace.mp hM_comp
  let r_half : M_half → H := fun x ↦
    ndr.r ⟨x.1, Subtype.coe_lt_coe.mp (lt_of_le_of_lt x.2 (by norm_num))⟩
  have hr_half_cont : Continuous r_half :=
    ndr.r.continuous.comp (continuous_subtype_val.subtype_mk _)
  let B_sub : Set M_half :=
    (Subtype.val ⁻¹' (KP₁ : Set P)) ∩ (r_half ⁻¹' closure W₁)
  have hB_comp : IsCompact B_sub :=
    ((KP₁.isCompact.isClosed.preimage continuous_subtype_val).inter
      (isClosed_closure.preimage hr_half_cont)).isCompact
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_le_on_compact hB_comp
      (continuous_subtype_val.comp (ndr.s.continuous.comp continuous_subtype_val)) fun x hx ↦ by
    have hs0 : ndr.s x.1 ≠ 0 := by
      intro h0
      have hxH : x.1 ∈ H := (ndr.s_eq_zero_iff x.1).1 h0
      have hr_eq : r_half x = ⟨x.1, hxH⟩ :=
        Subtype.ext (ndr.r_of_mem x.1 _ hxH)
      have hmemW : (⟨x.1, hxH⟩ : H) ∈ W_H := hcl_sub (hr_eq ▸ hx.2)
      exact hmaps_H hmemW hx.1
    exact lt_of_le_of_ne (ndr.s x.1).2.1 (Ne.symm fun h ↦ hs0 (Subtype.ext h))
  let c : ℝ := min (c₀ / 2) (1 / 2)
  have hc0 : 0 < c := lt_min (half_pos hc₀) (by norm_num)
  have hc_half : c ≤ 1 / 2 := min_le_right _ _
  have hc1 : c ≤ 1 := hc_half.trans (by norm_num)
  have hTube_sub : ndr.tube c W₁ ⊆ (KP₁ : Set P)ᶜ := by
    intro x hx hxKP
    obtain ⟨_, hrx, hxc⟩ := (ndr.mem_tube c W₁ x).1 hx
    have hxM : x ∈ M_half := le_of_lt (lt_of_lt_of_le hxc hc_half)
    have hxB : (⟨x, hxM⟩ : M_half) ∈ B_sub := ⟨hxKP, subset_closure hrx⟩
    have hge : c₀ ≤ (ndr.s x : ℝ) := hc₀_le ⟨x, hxM⟩ hxB
    have hlt : (ndr.s x : ℝ) < c₀ / 2 := lt_of_lt_of_le hxc (min_le_left _ _)
    linarith
  let L_P : Compacts (TopCat.of P) :=
    ⟨(ndr.tube c W₁)ᶜ, (ndr.isOpen_tube hc1 hW₁_open).isClosed_compl.isCompact⟩
  have hKP₁_le : KP₁ ≤ L_P := fun x hx htube ↦ hTube_sub htube hx
  have hLP_range : (L_P : Set P) ⊆ Set.range i_P := by
    intro x hxL
    have hxTP : x ∉ T_P := by
      rintro ⟨y, hyT, rfl⟩
      exact hxL (ndr.inclTube hc0 hc1 W₁ ⟨y, hT_sub_W₁ hyT⟩).2
    exact ⟨⟨x, hxTP⟩, rfl⟩
  refine TopCat.compactSupportCohomologyι_eq_zero_of_restrict_eq_zero hi_P β₁ hKP₁_le
    hLP_range ?_
  let T_trip := TauCeti.TopTriple.ofSubset (X := TopCat.of P) (ndr.tube_subset_sublevel c W₁)
  let eTube : TopPair.ofSubset (X := TopCat.of P) (L_P : Set P)ᶜ ⟶
      TauCeti.TopTriple.totalPair.obj T_trip :=
    TopPair.ofHom (𝟙 (TopCat.of P))
      (TopCat.ofHom ⟨fun x ↦ ⟨x.1, by simpa [L_P] using x.2⟩,
        continuous_induced_rng.mpr continuous_subtype_val⟩)
      (by ext x; rfl)
  let iTube : TauCeti.TopTriple.totalPair.obj T_trip ⟶
      TopPair.ofSubset (X := TopCat.of P) (KP₁ : Set P)ᶜ :=
    TopPair.ofHom (𝟙 (TopCat.of P))
      (TopCat.ofHom ⟨fun x ↦ ⟨x.1, hTube_sub x.2⟩,
        continuous_induced_rng.mpr continuous_subtype_val⟩)
      (by ext x; rfl)
  have hfac :
      TopPair.ofSubsetMap (𝟙 (TopCat.of P)) (TopCat.mapsTo_id_compl_compacts hKP₁_le) =
        eTube ≫ iTube :=
    TopPair.hom_ext_of_fst _ (by
      simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
      ext x; rfl)
  rw [hfac, TopPair.singularCohomologyMap_comp_apply]
  suffices hγ :
      TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) iTube k βtilde = 0 by
    rw [hγ, map_zero]
  have hγ_sub : TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TauCeti.TopTriple.innerToTotal.app T_trip) k
      (TopPair.singularCohomologyMap iTube k βtilde) = 0 := by
    let pIncl : TopPair.ofSubset (X := TopCat.of H) W₁ ⟶
        TauCeti.TopTriple.innerPair.obj T_trip := ndr.pairInclusion hc0 hc1 W₁
    have hiso_pair : IsIso (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        pIncl k) :=
      ndr.isIso_singularCohomologyMap_pair ℤₘ ℤ ℤₘ hc0 hc1 W₁ k
    apply (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) pIncl k)).1
    rw [map_zero, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply]
    have hW₁_sub : Set.MapsTo (𝟙 (TopCat.of H)) W₁ W_H := fun _ hx ↦
      hcl_sub (subset_closure hx)
    have hcomm : (pIncl ≫ TauCeti.TopTriple.innerToTotal.app T_trip) ≫ iTube =
        TopPair.ofSubsetMap (𝟙 (TopCat.of H)) hW₁_sub ≫ TopPair.ofSubsetMap ι_H hmaps_H := by
      refine TopPair.hom_ext_of_fst _ ?_
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
        TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
        TauCeti.TopTriple.innerToTotal_app_fst]
      have hp : TopPair.Hom.fst pIncl = TopCat.ofHom (ndr.inclSublevel hc0) :=
        ndr.pairInclusion_fst hc0 hc1 W₁
      rw [hp]
      ext y
      rfl
    rw [hcomm, TopPair.singularCohomologyMap_comp_apply, hβtilde_H, map_zero]
  have hZero_k : IsZero ((TauCeti.TopTriple.outerPair.obj T_trip).singularCohomology
      ℤₘ ℤ ℤₘ k) :=
    isZero_singularCohomology_sublevel hd hF hFne ndr hc0 hc1 hk
  exact injective_triple_innerToTotal T_trip k hZero_k (hγ_sub.trans (map_zero _).symm)

private lemma surjective_compactSupportCohomology_projectivization
    {N d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    (T : Set (TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F))) (hT : IsClosed T)
    (j : TopCat.of {y : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F) // y ∉ T} ⟶
      TopCat.of {p : ℙ ℂ (Fin (N + 1) → ℂ) // p ∉ Subtype.val '' T})
    (hj_eq : ∀ y, (j y).1 = y.1.1) (hj : IsProperMap j) {k : ℕ} (hk : k + 1 < N) :
    Function.Surjective (TopCat.compactSupportCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k) := by
  let P := ℙ ℂ (Fin (N + 1) → ℂ)
  let H := TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  let T_P : Set P := Subtype.val '' T
  have hH_closed : IsClosed H := TauCeti.isClosed_complexProjectiveZeroLocus _
  have hTP_closed : IsClosed T_P := hH_closed.isClosedEmbedding_subtypeVal.isClosedMap T hT
  let U_H : TopCat.{0} := TopCat.of {y : H // y ∉ T}
  let U_P : TopCat.{0} := TopCat.of {p : P // p ∉ T_P}
  let i_P : U_P ⟶ TopCat.of P := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i_H : U_H ⟶ TopCat.of H := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hi_P : IsOpenEmbedding i_P := hTP_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hi_H : IsOpenEmbedding i_H := hT.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨ndr⟩ := RegularNeighborhood.exists_fiberPreservingNDR_complexProjectiveZeroLocus hF
  intro α
  obtain ⟨K_H, -, β, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq α ⊥
  let KH : Compacts (TopCat.of H) := K_H.map i_H i_H.hom.continuous
  let W : Set H := (KH : Set H)ᶜ
  have hW_open : IsOpen W := KH.isCompact.isClosed.isOpen_compl
  have hT_sub_W : T ⊆ W := fun x hxT ⟨y, _, hyx⟩ ↦ by
    have hyx' : y.1 = x := hyx
    exact y.2 (hyx'.symm ▸ hxT)
  let β' := (TopCat.singularCohomologyComplCompactsMapIso ℤₘ ℤ ℤₘ hi_H K_H k).inv β
  let c : ℝ := 1 / 2
  have hc0 : 0 < c := by norm_num
  have hc1 : c ≤ 1 := by norm_num
  let T_trip := TauCeti.TopTriple.ofSubset (X := TopCat.of P) (ndr.tube_subset_sublevel c W)
  let pIncl : TopPair.ofSubset (X := TopCat.of H) W ⟶
      TauCeti.TopTriple.innerPair.obj T_trip := ndr.pairInclusion hc0 hc1 W
  have : IsIso (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) pIncl k) :=
    ndr.isIso_singularCohomologyMap_pair ℤₘ ℤ ℤₘ hc0 hc1 W k
  let β_sub := (asIso (TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
    pIncl k)).inv β'
  have hZero_succ : IsZero ((TauCeti.TopTriple.outerPair.obj T_trip).singularCohomology
      ℤₘ ℤ ℤₘ (k + 1)) :=
    isZero_singularCohomology_sublevel hd hF hFne ndr hc0 hc1 hk
  obtain ⟨γ, hγ⟩ := surjective_triple_innerToTotal T_trip k hZero_succ β_sub
  let KP_set : Set P := (ndr.tube c W)ᶜ
  have hKP_comp : IsCompact KP_set := (ndr.isOpen_tube hc1 hW_open).isClosed_compl.isCompact
  have hKP_range : KP_set ⊆ Set.range i_P := by
    intro x hxKP
    have hxTP : x ∉ T_P := by
      rintro ⟨y, hyT, rfl⟩
      exact hxKP (ndr.inclTube hc0 hc1 W ⟨y, hT_sub_W hyT⟩).2
    exact ⟨⟨x, hxTP⟩, rfl⟩
  let K_P : Compacts U_P := ⟨i_P ⁻¹' KP_set, hi_P.isInducing.isCompact_preimage' hKP_comp
    hKP_range⟩
  have hmaps_P : Set.MapsTo i_P (K_P : Set U_P)ᶜ (ndr.tube c W) := fun u hu ↦
    by_contra fun hnot ↦ hu hnot
  let iP_trip : TopPair.ofSubset (K_P : Set U_P)ᶜ ⟶ TauCeti.TopTriple.totalPair.obj T_trip :=
    TopPair.ofHom i_P
      (TopCat.ofHom ⟨fun u ↦ ⟨i_P u.1, hmaps_P u.2⟩,
        continuous_induced_rng.mpr (i_P.hom.continuous.comp continuous_subtype_val)⟩)
      (by ext u; rfl)
  let γ_U : (TopPair.ofSubset (K_P : Set U_P)ᶜ).singularCohomology ℤₘ ℤ ℤₘ k :=
    TopPair.singularCohomologyMap iP_trip k γ
  refine ⟨TopCat.compactSupportCohomologyι k K_P γ_U, ?_⟩
  have hcomap_le : Compacts.comap j hj K_P ≤ K_H := by
    intro y hy
    by_contra hyK
    have hyW : y.1 ∈ W := fun ⟨y', hy', hEq⟩ ↦ hyK (Subtype.ext hEq ▸ hy')
    have hmem : (y.1 : P) ∈ ndr.tube c W := (ndr.inclTube hc0 hc1 W ⟨y.1, hyW⟩).2
    have hmem' : (j y).1 ∈ ndr.tube c W := (hj_eq y).symm ▸ hmem
    have hy' : (j y).1 ∈ KP_set := (Compacts.mem_comap).1 hy
    exact hy' hmem'
  rw [← ConcreteCategory.comp_apply,
    TopCat.compactSupportCohomologyι_compactSupportCohomologyMap, ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply k hcomap_le]
  congr 1
  change TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (𝟙 U_H) (TopCat.mapsTo_id_compl_compacts hcomap_le)) k
    (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K_P)) k
      (TopPair.singularCohomologyMap iP_trip k γ)) = β
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
  have hcomm : (TopPair.ofSubsetMap (𝟙 U_H) (TopCat.mapsTo_id_compl_compacts hcomap_le) ≫
        TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_comap j hj K_P)) ≫
        iP_trip =
      (TopPair.ofSubsetMap i_H (TopCat.mapsTo_compl_compacts_map hi_H.injective K_H) ≫
        pIncl) ≫ TauCeti.TopTriple.innerToTotal.app T_trip := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TauCeti.TopTriple.innerToTotal_app_fst]
    have hp : TopPair.Hom.fst pIncl = TopCat.ofHom (ndr.inclSublevel hc0) :=
      ndr.pairInclusion_fst hc0 hc1 W
    rw [hp]
    ext y
    exact hj_eq y
  rw [hcomm, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, hγ]
  have hβ_sub : TopPair.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      pIncl k β_sub = β' :=
    Iso.inv_hom_id_apply (asIso (TopPair.singularCohomologyMap
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) pIncl k)) β'
  rw [hβ_sub, ← TopCat.singularCohomologyComplCompactsMapIso_hom
    (R := ℤₘ) (k := ℤ) (M := ℤₘ) hi_H K_H k]
  exact Iso.inv_hom_id_apply _ β

/-! ### Transport to `Proj I.quotientGrading` analytification -/

private lemma compactSupportCohomologyMap_congr {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f = g)
    (hf : IsProperMap f) (hg : IsProperMap g) (k : ℕ) :
    TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k =
      TopCat.compactSupportCohomologyMap g hg k := by
  subst h
  rfl

private lemma bijective_compactSupportCohomologyMap_of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ) :
    Function.Bijective (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TopCat.ofHom ⟨e, e.continuous⟩) e.isProperMap k) := by
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨e, e.continuous⟩
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  have hfg : f ≫ g = 𝟙 (TopCat.of X) := by ext x; exact e.symm_apply_apply x
  have hgf : g ≫ f = 𝟙 (TopCat.of Y) := by ext y; exact e.apply_symm_apply y
  have hleft : TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        g e.symm.isProperMap k ≫
      TopCat.compactSupportCohomologyMap f e.isProperMap k = 𝟙 _ := by
    rw [← TopCat.compactSupportCohomologyMap_comp,
      compactSupportCohomologyMap_congr hfg _ (by simp),
      TopCat.compactSupportCohomologyMap_id k (by simp)]
  have hright : TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        f e.isProperMap k ≫
      TopCat.compactSupportCohomologyMap g e.symm.isProperMap k = 𝟙 _ := by
    rw [← TopCat.compactSupportCohomologyMap_comp,
      compactSupportCohomologyMap_congr hgf _ (by simp),
      TopCat.compactSupportCohomologyMap_id k (by simp)]
  exact ⟨Function.HasLeftInverse.injective
      ⟨TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) g e.symm.isProperMap k,
        fun y ↦ by
          change (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
              f e.isProperMap k ≫
            TopCat.compactSupportCohomologyMap g e.symm.isProperMap k) y = y
          rw [hright]; rfl⟩,
    Function.HasRightInverse.surjective
      ⟨TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) g e.symm.isProperMap k,
        fun x ↦ by
          change (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
              g e.symm.isProperMap k ≫
            TopCat.compactSupportCohomologyMap f e.isProperMap k) x = x
          rw [hleft]; rfl⟩⟩

/-- **Goresky–MacPherson Complement Compact-Support Lefschetz Theorem.** For any homogeneous ideal
`I` with `I.toIdeal = Ideal.span {F}` (`F ≠ 0` homogeneous of degree `d ≥ 1`) and any closed subset
`T` of `(Proj I.quotientGrading).Analytification ℂ`, the proper map `f` restricting the canonical
closed immersion of analytifications to the complements of `T` and its image induces a bijection on
integral compactly supported cohomology `H_c^k(-; ℤ)` for `k + 1 < N` and an injection for
`k + 1 = N`. -/
theorem projQuotientGrading_complement_lefschetz
    {N d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hI : I.toIdeal = Ideal.span {F})
    (T : Set ((Proj I.quotientGrading).Analytification ℂ)) (hT : IsClosed T)
    (f : TopCat.of { y : (Proj I.quotientGrading).Analytification ℂ // y ∉ T } ⟶
      TopCat.of { p : (projectiveSpace ℂ N).Analytification ℂ //
        p ∉ (projQuotientGradingι I).analytificationMap '' T })
    (hf_eq : ∀ y, (f y).1 = (projQuotientGradingι I).analytificationMap y.1)
    (hf : IsProperMap f) (k : ℕ) :
    (k + 1 < N →
      Function.Bijective (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        f hf k)) ∧
    (k + 1 = N →
      Function.Injective (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        f hf k)) := by
  let P := ℙ ℂ (Fin (N + 1) → ℂ)
  let H := TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  let eP : (projectiveSpace ℂ N).Analytification ℂ ≃ₜ P :=
    AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization N
  have hι_closed : IsClosedEmbedding ((projQuotientGradingι I).analytificationMap (K := ℂ)) :=
    isClosedEmbedding_analytificationMap_projQuotientGradingι I
  have himg : eP '' Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) = H := by
    open AffineDistanceVanishing in
    exact image_projectiveSpaceAnalytificationEquivProjectivization_projQuotientGrading hF I hI
  let eH : (Proj I.quotientGrading).Analytification ℂ ≃ₜ H :=
    (eP.isEmbedding.comp hι_closed.isEmbedding).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [Set.range_comp, himg]))
  have heH_val :
      ∀ y, (eH y).1 = eP ((projQuotientGradingι I).analytificationMap y) := fun _ ↦ rfl
  let T' : Set H := eH '' T
  have hT' : IsClosed T' := eH.isClosedMap T hT
  have hTP_eq : eP '' ((projQuotientGradingι I).analytificationMap '' T) = Subtype.val '' T' := by
    ext p
    constructor
    · rintro ⟨_, ⟨y, hyT, rfl⟩, rfl⟩
      exact ⟨eH y, ⟨y, hyT, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hyT, rfl⟩, rfl⟩
      exact ⟨(projQuotientGradingι I).analytificationMap y, ⟨y, hyT, rfl⟩, rfl⟩
  let eUH : {y : (Proj I.quotientGrading).Analytification ℂ // y ∉ T} ≃ₜ
      {y : H // y ∉ T'} :=
    { toFun := fun y ↦ ⟨eH y.1, fun ⟨z, hzT, hzeq⟩ ↦ y.2 (eH.injective hzeq ▸ hzT)⟩
      invFun := fun y ↦
        ⟨eH.symm y.1, fun hmem ↦ y.2 ⟨eH.symm y.1, hmem, eH.apply_symm_apply y.1⟩⟩
      left_inv := fun y ↦ Subtype.ext (eH.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (eH.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (eH.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (eH.symm.continuous.comp continuous_subtype_val) }
  let eUP : {p : (projectiveSpace ℂ N).Analytification ℂ //
        p ∉ (projQuotientGradingι I).analytificationMap '' T} ≃ₜ
      {p : P // p ∉ Subtype.val '' T'} :=
    { toFun := fun p ↦ ⟨eP p.1, fun hmem ↦ p.2 (by
        rw [← hTP_eq] at hmem
        obtain ⟨q, hq, hqp⟩ := hmem
        exact eP.injective hqp ▸ hq)⟩
      invFun := fun p ↦ ⟨eP.symm p.1, fun hmem ↦ by
        have h : p.1 ∈ eP '' ((projQuotientGradingι I).analytificationMap '' T) :=
          ⟨eP.symm p.1, hmem, eP.apply_symm_apply p.1⟩
        exact p.2 ((Set.ext_iff.mp hTP_eq p.1).mp h)⟩
      left_inv := fun p ↦ Subtype.ext (eP.symm_apply_apply p.1)
      right_inv := fun p ↦ Subtype.ext (eP.apply_symm_apply p.1)
      continuous_toFun := continuous_induced_rng.mpr (eP.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (eP.symm.continuous.comp continuous_subtype_val) }
  let j : TopCat.of {y : H // y ∉ T'} ⟶ TopCat.of {p : P // p ∉ Subtype.val '' T'} :=
    TopCat.ofHom ⟨fun y ↦ ⟨y.1.1, fun ⟨z, hz, hzy⟩ ↦ y.2 (Subtype.ext hzy ▸ hz)⟩,
      continuous_induced_rng.mpr
        ((continuous_subtype_val (p := fun x : P ↦ x ∈ H)).comp continuous_subtype_val)⟩
  have hj_closed : IsClosedEmbedding j := by
    have hH_closed : IsClosed H := TauCeti.isClosed_complexProjectiveZeroLocus _
    refine ⟨⟨?_, fun _ _ h ↦ ?_⟩, ?_⟩
    · rw [isInducing_iff_nhds]
      intro y
      simp only [nhds_induced, Filter.comap_comap]
      rfl
    · have hval : ((j _).1 : P) = (j _).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
    · have hrange : Set.range j = Subtype.val ⁻¹' H := by
        ext p
        constructor
        · rintro ⟨y, rfl⟩
          exact y.1.2
        · intro hpH
          have hpT' : (⟨p.1, hpH⟩ : H) ∉ T' := fun hm ↦ p.2 ⟨⟨p.1, hpH⟩, hm, rfl⟩
          exact ⟨⟨⟨p.1, hpH⟩, hpT'⟩, Subtype.ext rfl⟩
      rw [hrange]
      exact hH_closed.preimage continuous_subtype_val
  have hj : IsProperMap j := hj_closed.isProperMap
  let gH : TopCat.of {y : (Proj I.quotientGrading).Analytification ℂ // y ∉ T} ⟶
      TopCat.of {y : H // y ∉ T'} := TopCat.ofHom ⟨eUH, eUH.continuous⟩
  let gP : TopCat.of {p : (projectiveSpace ℂ N).Analytification ℂ //
        p ∉ (projQuotientGradingι I).analytificationMap '' T} ⟶
      TopCat.of {p : P // p ∉ Subtype.val '' T'} := TopCat.ofHom ⟨eUP, eUP.continuous⟩
  have hsq : f ≫ gP = gH ≫ j := by
    ext y
    change eP (f y).1 = (eH y.1).1
    rw [hf_eq y, heH_val]
  have hcoh_sq :
      TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          gP eUP.isProperMap k ≫
        TopCat.compactSupportCohomologyMap f hf k =
      TopCat.compactSupportCohomologyMap j hj k ≫
        TopCat.compactSupportCohomologyMap gH eUH.isProperMap k := by
    rw [← TopCat.compactSupportCohomologyMap_comp,
      ← TopCat.compactSupportCohomologyMap_comp]
    exact compactSupportCohomologyMap_congr hsq _ _ k
  have hgP_bij := bijective_compactSupportCohomologyMap_of_homeomorph eUP k
  have hgH_bij := bijective_compactSupportCohomologyMap_of_homeomorph eUH k
  have hfun : (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k) ∘
        (TopCat.compactSupportCohomologyMap gP eUP.isProperMap k) =
      (TopCat.compactSupportCohomologyMap gH eUH.isProperMap k) ∘
        (TopCat.compactSupportCohomologyMap j hj k) := by
    ext x
    exact ConcreteCategory.congr_hom hcoh_sq x
  constructor
  · intro hk
    have hj_bij : Function.Bijective
        (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k) :=
      ⟨injective_compactSupportCohomology_projectivization hd hF hFne T' hT' j
          (fun _ ↦ rfl) hj (k := k) (by omega),
        surjective_compactSupportCohomology_projectivization hd hF hFne T' hT' j
          (fun _ ↦ rfl) hj hk⟩
    have hcomp_bij : Function.Bijective
        ((TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k) ∘
          (TopCat.compactSupportCohomologyMap gP eUP.isProperMap k)) := by
      rw [hfun]
      exact hgH_bij.comp hj_bij
    exact ⟨fun x₁ x₂ hx ↦ by
        obtain ⟨y₁, rfl⟩ := hgP_bij.2 x₁
        obtain ⟨y₂, rfl⟩ := hgP_bij.2 x₂
        exact congrArg _ (hcomp_bij.1 hx),
      fun z ↦ by
        obtain ⟨y, hy⟩ := hcomp_bij.2 z
        exact ⟨_, hy⟩⟩
  · intro hk
    have hj_inj := injective_compactSupportCohomology_projectivization hd hF hFne T' hT' j
      (fun _ ↦ rfl) hj (k := k) (by omega)
    have hcomp_inj : Function.Injective
        ((TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k) ∘
          (TopCat.compactSupportCohomologyMap gP eUP.isProperMap k)) := by
      rw [hfun]
      exact hgH_bij.1.comp hj_inj
    intro x₁ x₂ hx
    obtain ⟨y₁, rfl⟩ := hgP_bij.2 x₁
    obtain ⟨y₂, rfl⟩ := hgP_bij.2 x₂
    exact congrArg _ (hcomp_inj hx)

end AlgebraicGeometry.ComplementLefschetzProof

end
