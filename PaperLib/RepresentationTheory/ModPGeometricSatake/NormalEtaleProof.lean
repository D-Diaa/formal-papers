module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ExactSequence
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.Kernel
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Localization.Integral

/-!
# Open-Dense Étale Local-System Constancy on Integral Normal Schemes

This module proves that on an integral normal scheme `X`, any small étale `ZMod p`-sheaf `F` that
is locally constant in the étale topology and becomes constant on a nonempty open subscheme
`j : U ⟶ X` is already constant on `X`.

## Proof architecture

1. **Local irreducibility over normal integral bases**: For an étale algebra `S` over an
   integrally closed domain `R`, the generic fibre `E = S ⊗_R Frac(R)` is reduced and Artinian and
   `S` is integrally closed in `E`. Lifting an idempotent of `E` isolating a prime over a given
   `Q : PrimeSpectrum S` produces a distinguished open `D(s) ∋ Q` whose coordinate ring
   `Localization.Away s` embeds into a field, hence is an integral domain. Consequently every
   scheme `V` étale over an integral normal scheme `X` has a basis of irreducible open subsets.
2. **Locally constant rigidity along dense open immersions**: For any `V : X.Etale` over an
   integral normal scheme `X` and nonempty open immersion `j : U ⟶ X`, every irreducible open
   `W ⊆ V` meets `V ×_X U` in an irreducible (hence connected and nonempty) open subset, so
   restriction `LocallyConstant V M → LocallyConstant (V ×_X U) M` is bijective.
3. **Locally constant representation of `constantSheaf`**: For any scheme `S` and `p : ℕ`,
   `M ↦ LocallyConstant (-).left M` is left adjoint to global sections at `Etale.mk (𝟙 S)`,
   identifying `(constantSheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M` with the
   sheaf of locally constant `M`-valued functions.
4. **Étale pullback via site restriction and unit isomorphism**: For any étale `u : W ⟶ X`,
   `u.smallEtalePullback` is naturally isomorphic to restriction along
   `etalePush u : W.Etale ⥤ X.Etale`. Using the resulting concrete adjunction for `j`, the unit
   `F ⟶ j_* (L_j F)` is locally bijective (hence an isomorphism) for every étale locally constant
   sheaf `F` and for every constant sheaf `C_M`, yielding `F ≅ j_* (j^* F) ≅ j_* (j^* C_M) ≅ C_M`.

## Main declarations

- `AlgebraicGeometry.Scheme.exists_iso_constantSheaf_of_isOpenImmersion_normal`
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

universe u u' v

namespace AlgebraicGeometry.Scheme

/-! ### 1. Local Irreducibility of Étale Schemes over Integral Normal Schemes -/

section LocalIrreducibility

private lemma exists_notMem_isDomain_away_of_etale
    {R S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] (Q : PrimeSpectrum S) :
    ∃ s : S, s ∉ Q.asIdeal ∧ IsDomain (Localization.Away s) := by
  let E := S ⊗[R] FractionRing R
  have hQ : Q.asIdeal.IsPrime := Q.isPrime
  have : Nontrivial S := nontrivial_of_ne 0 1 fun h ↦
    hQ.ne_top ((Ideal.eq_top_iff_one Q.asIdeal).mpr (h ▸ Q.asIdeal.zero_mem))
  have hinjSE : Function.Injective (algebraMap S E) :=
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn S E)).1
  let M := Algebra.algebraMapSubmonoid E Q.asIdeal.primeCompl
  have hclq : IsIntegrallyClosedIn (Localization.AtPrime Q.asIdeal) (Localization M) :=
    TauCeti.IsLocalization.isIntegrallyClosedIn (R := S) (S := E) Q.asIdeal.primeCompl
  have : Nontrivial (Localization M) := (isIntegrallyClosedIn_iff.mp hclq).1.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization M)
  have : m.IsPrime := hm.isPrime
  let P : Ideal E := m.under E
  have hP : P.IsPrime := inferInstance
  have hPQ : P.under S ≤ Q.asIdeal := fun r hr ↦ by
    by_contra hrQ
    have hunit : IsUnit (algebraMap E (Localization M) (algebraMap S E r)) :=
      IsLocalization.map_units (Localization M)
        (⟨algebraMap S E r,
          Algebra.mem_algebraMapSubmonoid_of_mem (⟨r, hrQ⟩ : Q.asIdeal.primeCompl)⟩ : M)
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hr hunit)
  obtain ⟨e, heP, hidem, hall⟩ := IsArtinianRing.exists_notMem_forall_mem_of_ne P
  have hint : _root_.IsIntegral S e := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; decide)
    · simp [pow_two, hidem.eq]
  obtain ⟨s, hs⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  have hsQ : s ∉ Q.asIdeal := fun hsMem ↦ by
    have hzero : algebraMap S E (1 - s) * e = 0 := by
      rw [map_sub, map_one, hs, sub_mul, one_mul, hidem.eq, sub_self]
    have h1s : algebraMap S E (1 - s) ∈ P :=
      (hP.mem_or_mem (hzero ▸ P.zero_mem)).resolve_right heP
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q.asIdeal).mpr (by
      simpa using Q.asIdeal.add_mem hsMem (hPQ h1s)))
  let Ee := Localization.Away e
  have hle : Submonoid.powers s ≤ (Submonoid.powers e).comap (algebraMap S E) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, hs]⟩
  let ψ : Localization.Away s →+* Ee := IsLocalization.map Ee (algebraMap S E) hle
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
    rw [IsLocalization.map_mk'] at hz
    obtain ⟨⟨_, k, rfl⟩, hc⟩ :=
      (IsLocalization.mk'_eq_zero_iff (S := Ee) (algebraMap S E a) _).mp hz
    have hmul : algebraMap S E (s ^ k * a) = 0 := by
      rw [map_mul, map_pow, hs]; exact hc
    exact (IsLocalization.mk'_eq_zero_iff (S := Localization.Away s) a t).mpr
      ⟨⟨s ^ k, k, rfl⟩, hinjSE (hmul.trans (map_zero _).symm)⟩
  have h0s : (0 : S) ∉ Submonoid.powers s := by
    rintro ⟨n, hn⟩
    dsimp only at hn
    exact hsQ (hQ.mem_of_pow_mem n (hn ▸ Q.asIdeal.zero_mem))
  have : Nontrivial (Localization.Away s) := nontrivial_of_ne 0 1 fun h01 ↦ by
    have h1 : IsLocalization.mk' (Localization.Away s) (1 : S) (1 : Submonoid.powers s) = 0 := by
      rw [IsLocalization.mk'_one, map_one]
      exact h01.symm
    obtain ⟨⟨_, k, rfl⟩, hc⟩ :=
      (IsLocalization.mk'_eq_zero_iff (S := Localization.Away s) (1 : S)
        (1 : Submonoid.powers s)).mp h1
    exact h0s ⟨k, by simpa using hc⟩
  have : Nontrivial Ee := hψ.nontrivial
  have : IsArtinianRing Ee := IsArtinianRing.localization_artinian (Submonoid.powers e) Ee
  have : IsLocalRing Ee := by
    obtain ⟨n, hn⟩ := Ideal.exists_maximal Ee
    refine IsLocalRing.of_unique_max_ideal ⟨n, hn, fun n' hn' ↦ ?_⟩
    have hunder_eq : ∀ I : Ideal Ee, I.IsMaximal → I.under E = P := fun I hI ↦ by
      have : I.IsPrime := hI.isPrime
      by_contra hne
      have heI : e ∈ I.under E := hall (I.under E) inferInstance hne
      exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I heI (IsLocalization.Away.algebraMap_isUnit e))
    rw [← IsLocalization.map_under (Submonoid.powers e) Ee n', hunder_eq n' hn',
      ← hunder_eq n hn, IsLocalization.map_under (Submonoid.powers e) Ee n]
  let _ : Field Ee := (IsArtinianRing.isField_of_isReduced_of_isLocalRing Ee).toField
  exact ⟨s, hsQ, hψ.isDomain _⟩

private lemma exists_isIrreducible_open_mem_of_etale_normal
    {X V : Scheme.{u}} [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    (f : V ⟶ X) [Etale f] (v : V) :
    ∃ W : Set V, IsOpen W ∧ v ∈ W ∧ IsIrreducible W := by
  obtain ⟨_, ⟨UX, hUX, rfl⟩, hfvX, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f v)) isOpen_univ
  obtain ⟨_, ⟨UV, hUV, rfl⟩, hvV, hVU⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open
      (show v ∈ (f ⁻¹ᵁ UX : Set V) from hfvX) (f ⁻¹ᵁ UX).isOpen
  have : Nonempty UX := ⟨⟨f v, hfvX⟩⟩
  have : IsDomain Γ(X, UX) := IsIntegral.component_integral UX
  have : IsIntegrallyClosed Γ(X, UX) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hUX
  have hφ : (f.appLE UX UV hVU).hom.Etale := f.etale_appLE hUX hUV hVU
  let _ : Algebra Γ(X, UX) Γ(V, UV) := (f.appLE UX UV hVU).hom.toAlgebra
  have : Algebra.Etale Γ(X, UX) Γ(V, UV) := RingHom.etale_algebraMap.mp hφ
  let eSpec : ↥UV ≃ₜ PrimeSpectrum Γ(V, UV) := Scheme.homeoOfIso hUV.isoSpec
  let Q : PrimeSpectrum Γ(V, UV) := eSpec ⟨v, hvV⟩
  obtain ⟨s, hsQ, hdom⟩ := exists_notMem_isDomain_away_of_etale (R := Γ(X, UX)) Q
  have hIrrB : IsIrreducible (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(V, UV))) := by
    have hrange : Set.range (PrimeSpectrum.comap (algebraMap Γ(V, UV) (Localization.Away s))) =
        (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(V, UV))) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
    rw [← hrange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (Localization.Away s))).image _
      (PrimeSpectrum.continuous_comap (algebraMap Γ(V, UV) (Localization.Away s))).continuousOn
  let B' : Set ↥UV := eSpec ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(V, UV)))
  have hB'_open : IsOpen B' := PrimeSpectrum.isOpen_basicOpen.preimage eSpec.continuous
  have hB'_mem : (⟨v, hvV⟩ : ↥UV) ∈ B' := hsQ
  have hB'_irr : IsIrreducible B' := by
    have heq : B' = eSpec.symm '' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(V, UV))) := by
      ext x
      constructor
      · intro hx
        exact ⟨eSpec x, hx, eSpec.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [B'] using hy
    rw [heq]
    exact hIrrB.image _ eSpec.symm.continuous.continuousOn
  refine ⟨Subtype.val '' B', UV.isOpen.isOpenMap_subtype_val _ hB'_open, ⟨⟨v, hvV⟩, hB'_mem, rfl⟩,
    hB'_irr.image _ continuous_subtype_val.continuousOn⟩

end LocalIrreducibility

/-! ### 2. Open-Dense Rigidity for Locally Constant Functions -/

section LocallyConstantRigidity

private lemma isPreconnected_preimage_of_isOpenEmbedding_of_isIrreducible
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → β} (hg : Topology.IsOpenEmbedding g) {W : Set β} (hWopen : IsOpen W)
    (hWirr : IsIrreducible W) : IsPreconnected (g ⁻¹' W) := by
  have hWO : IsPreconnected (W ∩ Set.range g) :=
    (hWirr.isPreirreducible.open_subset (hWopen.inter hg.isOpen_range)
      Set.inter_subset_left).isPreconnected
  intro U₁ U₂ hU₁ hU₂ hsub ⟨a₁, ha₁W, ha₁U₁⟩ ⟨a₂, ha₂W, ha₂U₂⟩
  have hsub' : W ∩ Set.range g ⊆ g '' U₁ ∪ g '' U₂ := by
    rintro _ ⟨hbW, a, rfl⟩
    rcases hsub hbW with haU₁ | haU₂
    · exact Or.inl ⟨a, haU₁, rfl⟩
    · exact Or.inr ⟨a, haU₂, rfl⟩
  obtain ⟨_, ⟨hbW, -⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩ :=
    hWO (g '' U₁) (g '' U₂) (hg.isOpenMap _ hU₁) (hg.isOpenMap _ hU₂) hsub'
      ⟨g a₁, ⟨ha₁W, a₁, rfl⟩, a₁, ha₁U₁, rfl⟩
      ⟨g a₂, ⟨ha₂W, a₂, rfl⟩, a₂, ha₂U₂, rfl⟩
  exact ⟨x₁, hbW, hx₁, hg.injective heq ▸ hx₂⟩

private lemma exists_preimage_in_open_of_etale_isOpenImmersion
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [IsOpenImmersion j] [Nonempty U]
    (V : X.Etale) {W : Set V.left} (hWopen : IsOpen W) (hWne : W.Nonempty) :
    ∃ z : ↥(Limits.pullback V.hom j), Limits.pullback.fst V.hom j z ∈ W := by
  let vHom : V.left ⟶ X := V.hom
  have : Etale vHom := inferInstanceAs (Etale V.hom)
  have hne : ((vHom '' W) ∩ Set.range j).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hWne
    obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨x, -, hxW, hxj⟩ := PreirreducibleSpace.isPreirreducible_univ
      (vHom '' W) (Set.range j) (vHom.isOpenMap W hWopen) j.isOpenEmbedding.isOpen_range
      ⟨vHom w₀, trivial, w₀, hw₀, rfl⟩ ⟨j u₀, trivial, u₀, rfl⟩
    exact ⟨x, hxW, hxj⟩
  obtain ⟨_, ⟨w, hwW, hVw⟩, u, hju⟩ := hne
  obtain ⟨z, hz₁, -⟩ :=
    exists_preimage_of_isPullback (IsPullback.of_hasPullback V.hom j) w u (hVw.trans hju.symm)
  exact ⟨z, hz₁.symm ▸ hwW⟩

private lemma bijective_locallyConstant_comap_pullback_of_isOpenImmersion_normal
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] (V : X.Etale) (M : Type*) :
    Function.Bijective
      (LocallyConstant.comap (Limits.pullback.fst V.hom j).base.hom :
        LocallyConstant V.left M → LocallyConstant ↥(Limits.pullback V.hom j) M) := by
  let vHom : V.left ⟶ X := V.hom
  have : Etale vHom := inferInstanceAs (Etale V.hom)
  let p₁ : Limits.pullback V.hom j ⟶ V.left := Limits.pullback.fst V.hom j
  have hp₁ : Topology.IsOpenEmbedding p₁.base.hom := p₁.isOpenEmbedding
  constructor
  · intro c₁ c₂ hEq
    refine LocallyConstant.ext fun v ↦ ?_
    obtain ⟨W, hWopen, hvW, hWirr⟩ := exists_isIrreducible_open_mem_of_etale_normal vHom v
    obtain ⟨z, hzW⟩ := exists_preimage_in_open_of_etale_isOpenImmersion j V hWopen ⟨v, hvW⟩
    have hval : c₁ (p₁ z) = c₂ (p₁ z) := congrArg (fun k : LocallyConstant _ M ↦ k z) hEq
    exact (c₁.apply_eq_of_isPreconnected hWirr.isPreirreducible.isPreconnected hvW hzW).trans
      (hval.trans (c₂.apply_eq_of_isPreconnected hWirr.isPreirreducible.isPreconnected hzW hvW))
  · intro d
    have hnbhd : ∀ v : V.left, ∃ W : Set V.left, IsOpen W ∧ v ∈ W ∧ IsIrreducible W :=
      exists_isIrreducible_open_mem_of_etale_normal vHom
    let Wv : V.left → Set V.left := fun v ↦ (hnbhd v).choose
    have hWv_open : ∀ v, IsOpen (Wv v) := fun v ↦ (hnbhd v).choose_spec.1
    have hWv_mem : ∀ v, v ∈ Wv v := fun v ↦ (hnbhd v).choose_spec.2.1
    have hWv_irr : ∀ v, IsIrreducible (Wv v) := fun v ↦ (hnbhd v).choose_spec.2.2
    have hzv_ex : ∀ v : V.left, ∃ z : ↥(Limits.pullback V.hom j), p₁ z ∈ Wv v := fun v ↦
      exists_preimage_in_open_of_etale_isOpenImmersion j V (hWv_open v) ⟨v, hWv_mem v⟩
    let zv : V.left → ↥(Limits.pullback V.hom j) := fun v ↦ (hzv_ex v).choose
    have hzv_mem : ∀ v, p₁ (zv v) ∈ Wv v := fun v ↦ (hzv_ex v).choose_spec
    let cFun : V.left → M := fun v ↦ d (zv v)
    have hagree : ∀ (W : Set V.left), IsOpen W → IsIrreducible W →
        ∀ (v : V.left), v ∈ W → ∀ (z : ↥(Limits.pullback V.hom j)), p₁ z ∈ W → d z = cFun v := by
      intro W hWopen hWirr v hvW z hzW
      obtain ⟨z', hz'W, hz'Wv⟩ := exists_preimage_in_open_of_etale_isOpenImmersion j V
        (hWopen.inter (hWv_open v)) ⟨v, hvW, hWv_mem v⟩
      have h1 : d z = d z' := d.apply_eq_of_isPreconnected
        (isPreconnected_preimage_of_isOpenEmbedding_of_isIrreducible hp₁ hWopen hWirr) hzW hz'W
      have h2 : d z' = d (zv v) := d.apply_eq_of_isPreconnected
        (isPreconnected_preimage_of_isOpenEmbedding_of_isIrreducible hp₁ (hWv_open v) (hWv_irr v))
        hz'Wv (hzv_mem v)
      exact h1.trans h2
    have hcLoc : IsLocallyConstant cFun := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro v₀
      filter_upwards [(hWv_open v₀).mem_nhds (hWv_mem v₀)] with v hv
      exact (hagree (Wv v₀) (hWv_open v₀) (hWv_irr v₀) v hv (zv v₀) (hzv_mem v₀)).symm
    refine ⟨⟨cFun, hcLoc⟩, LocallyConstant.ext fun z ↦ ?_⟩
    exact (hagree (Wv (p₁ z)) (hWv_open (p₁ z)) (hWv_irr (p₁ z)) (p₁ z) (hWv_mem (p₁ z)) z
      (hWv_mem (p₁ z))).symm

end LocallyConstantRigidity

/-! ### 3. Locally Constant Sheaf Representation of `constantSheaf` -/

section ConstantSheafLocallyConstant

private lemma bot_mem_smallEtaleTopology_of_isEmpty {S : Scheme.{u}} (U : S.Etale)
    [IsEmpty U.left] : ⊥ ∈ S.smallEtaleTopology U := by
  have hbot : (⊥ : Sieve U) = Sieve.ofArrows (fun i : PEmpty.{u + 1} ↦ i.elim)
      (fun i : PEmpty.{u + 1} ↦ i.elim) :=
    le_antisymm bot_le fun _ _ ⟨_, _, _, ⟨i⟩, _⟩ ↦ i.elim
  rw [hbot, ofArrows_mem_smallEtaleTopology_iff]
  ext x
  exact IsEmpty.elim ‹_› x

private def smallEtaleLocallyConstantModPPresheaf (S : Scheme.{u}) (p : ℕ)
    (M : ModuleCat.{u} (ZMod p)) : S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod p) where
  obj V := ModuleCat.of (ZMod p) (LocallyConstant V.unop.left M)
  map h := ModuleCat.ofHom
    { toFun := LocallyConstant.comap h.unop.left.base.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isSheaf_smallEtaleLocallyConstantModPPresheaf (S : Scheme.{u}) (p : ℕ)
    (M : ModuleCat.{u} (ZMod p)) :
    Presheaf.IsSheaf S.smallEtaleTopology (smallEtaleLocallyConstantModPPresheaf S p M) := by
  intro N
  let A := ModuleCat.{u} (ZMod p)
  let eN : (S.smallEtaleLocallyConstantAb M).obj ⋙
      coyoneda.obj (op ((forget₂ A AddCommGrpCat.{u}).obj N)) ≅
      smallEtaleLocallyConstantModPPresheaf S p M ⋙ coyoneda.obj (op N) :=
    NatIso.ofComponents (fun V ↦ Equiv.toIso
      { toFun := fun f ↦
          let g : N →+ LocallyConstant V.unop.left M := f.hom
          ModuleCat.ofHom (g.toZModLinearMap p)
        invFun := fun f ↦ AddCommGrpCat.ofHom f.hom.toAddMonoidHom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
  exact (isSheaf_iff_isSheaf_of_type _ _).mp <| (Presheaf.isSheaf_of_iso_iff eN).mp
    ((isSheaf_iff_isSheaf_of_type _ _).mpr ((S.smallEtaleLocallyConstantAb M).property _))

private def smallEtaleLocallyConstantModPFunctor (S : Scheme.{u}) (p : ℕ) :
    ModuleCat.{u} (ZMod p) ⥤ Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)) where
  obj M := ⟨smallEtaleLocallyConstantModPPresheaf S p M,
    isSheaf_smallEtaleLocallyConstantModPPresheaf S p M⟩
  map {M N} α := ⟨{
    app := fun V ↦ ModuleCat.ofHom
      { toFun := fun c ↦ c.map α.hom
        map_add' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ map_add α.hom _ _
        map_smul' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ map_smul α.hom _ _ }
    naturality := fun _ _ _ ↦ by ext; rfl }⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def etaleToTerminal {S : Scheme.{u}} (V : S.Etale) : V ⟶ Etale.mk (𝟙 S) :=
  MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk V.hom (Category.comp_id _)) trivial

private lemma etaleToTerminal_comp {S : Scheme.{u}} {W V : S.Etale} (g : W ⟶ V) :
    g ≫ etaleToTerminal V = etaleToTerminal W :=
  (Etale.forget S).map_injective (by
    ext
    change g.left ≫ V.hom = W.hom
    exact CategoryTheory.Over.w ((Etale.forget S).map g))

private lemma smallEtaleSheaf_sep {S : Scheme.{u}} {p : ℕ}
    (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p))) (V : S.Etale)
    (R : Sieve V) (hR : R ∈ S.smallEtaleTopology V) {x y : G.obj.obj (op V)}
    (hxy : ∀ {W : S.Etale} (g : W ⟶ V), R g → G.obj.map g.op x = G.obj.map g.op y) :
    x = y := by
  have := hasSheafCompose_smallEtaleTopology S (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))
  let Gt := (sheafCompose S.smallEtaleTopology
    (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))).obj G
  exact (((isSheaf_iff_isSheaf_of_type _ _).mp Gt.property).isSeparated _ hR).ext
    fun _ g hg ↦ hxy g hg

private lemma subsingleton_sheaf_of_isEmpty {S : Scheme.{u}} {p : ℕ}
    (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p))) (W : S.Etale) [IsEmpty W.left] :
    Subsingleton (G.obj.obj (op W)) :=
  ⟨fun _ _ ↦ smallEtaleSheaf_sep G W ⊥ (bot_mem_smallEtaleTopology_of_isEmpty W)
    fun _ h ↦ h.elim⟩

private def etaleOpenSubobj {S : Scheme.{u}} (V : S.Etale) (U : V.left.Opens) : S.Etale :=
  Etale.mk (U.ι ≫ V.hom)

private def etaleOpenSubobjHom {S : Scheme.{u}} (V : S.Etale) (U : V.left.Opens) :
    etaleOpenSubobj V U ⟶ V :=
  MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk U.ι rfl) trivial

private def fiberCover {S : Scheme.{u}} {M : Type u} (V : S.Etale)
    (c : LocallyConstant V.left M) : Sieve V :=
  Sieve.ofArrows (fun m : M ↦ etaleOpenSubobj V ⟨c ⁻¹' {m}, c.isLocallyConstant {m}⟩)
    (fun m : M ↦ etaleOpenSubobjHom V ⟨c ⁻¹' {m}, c.isLocallyConstant {m}⟩)

private lemma fiberCover_mem_smallEtaleTopology {S : Scheme.{u}} {M : Type u}
    (V : S.Etale) (c : LocallyConstant V.left M) :
    fiberCover V c ∈ S.smallEtaleTopology V := by
  rw [fiberCover, ofArrows_mem_smallEtaleTopology_iff]
  ext v
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨c v, ⟨v, rfl⟩, rfl⟩

private lemma exists_const_of_mem_fiberCover {S : Scheme.{u}} {M : Type u}
    {V W : S.Etale} {c : LocallyConstant V.left M} {g : W ⟶ V}
    (hg : fiberCover V c g) : ∃ m : M, ∀ w : W.left, c (g.left w) = m := by
  obtain ⟨_, u, _, ⟨m⟩, hfac⟩ := hg
  refine ⟨m, fun w ↦ ?_⟩
  have hmem : g.left w ∈ Set.range
      (etaleOpenSubobjHom V ⟨c ⁻¹' {m}, c.isLocallyConstant {m}⟩).left :=
    ⟨u.left w, congrArg (fun k ↦ k w)
      (congrArg (fun k ↦ ((Etale.forget S).map k).left) hfac)⟩
  obtain ⟨⟨_, hy⟩, hyw⟩ := hmem
  exact hyw ▸ hy

private lemma mem_fiberCover_of_const {S : Scheme.{u}} {M : Type u}
    {V W : S.Etale} {c : LocallyConstant V.left M} {g : W ⟶ V} (m : M)
    (hgm : ∀ w : W.left, c (g.left w) = m) : fiberCover V c g := by
  let U : V.left.Opens := ⟨c ⁻¹' {m}, c.isLocallyConstant {m}⟩
  let uLeft : W.left ⟶ U := IsOpenImmersion.lift U.ι g.left (by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨g.left w, hgm w⟩, rfl⟩)
  have huLeft : uLeft ≫ U.ι = g.left := IsOpenImmersion.lift_fac U.ι g.left _
  have huw : uLeft ≫ U.ι ≫ V.hom = W.hom := by
    rw [← Category.assoc, huLeft]
    exact CategoryTheory.Over.w ((Etale.forget S).map g)
  let u : W ⟶ etaleOpenSubobj V U :=
    MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk uLeft huw) trivial
  have hu : u ≫ etaleOpenSubobjHom V U = g :=
    (Etale.forget S).map_injective (by ext; exact huLeft)
  exact ⟨etaleOpenSubobj V U, u, etaleOpenSubobjHom V U, ⟨m⟩, hu⟩

private def smallEtaleGlueFamily {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale) (c : LocallyConstant V.left M) :
    Presieve.FamilyOfElements (G.obj ⋙ CategoryTheory.forget (ModuleCat.{u} (ZMod p)))
      (fiberCover V c).arrows :=
  fun W g _ ↦
    @dite _ (Nonempty W.left) (Classical.dec _)
      (fun hne ↦ G.obj.map (etaleToTerminal W).op (ψ (c (g.left hne.some))))
      (fun _ ↦ 0)

private lemma smallEtaleGlueFamily_compatible {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale) (c : LocallyConstant V.left M) :
    (smallEtaleGlueFamily M G ψ V c).Compatible := by
  intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
  dsimp only [smallEtaleGlueFamily]
  by_cases hZ : Nonempty Z.left
  · have hY₁ : Nonempty Y₁.left := ⟨g₁.left hZ.some⟩
    have hY₂ : Nonempty Y₂.left := ⟨g₂.left hZ.some⟩
    rw [dite_eq_left hY₁, dite_eq_left hY₂]
    obtain ⟨m₁, hm₁⟩ := exists_const_of_mem_fiberCover hf₁
    obtain ⟨m₂, hm₂⟩ := exists_const_of_mem_fiberCover hf₂
    have hm12 : m₁ = m₂ := by
      have h1 : c ((g₁ ≫ f₁).left hZ.some) = m₁ := hm₁ (g₁.left hZ.some)
      have h2 : c ((g₂ ≫ f₂).left hZ.some) = m₂ := hm₂ (g₂.left hZ.some)
      have heq : (g₁ ≫ f₁).left hZ.some = (g₂ ≫ f₂).left hZ.some :=
        congrArg (fun k ↦ ((Etale.forget S).map k).left hZ.some) hcomm
      exact h1.symm.trans ((congrArg c heq).trans h2)
    rw [hm₁ hY₁.some, hm₂ hY₂.some, hm12]
    change (G.obj.map (etaleToTerminal Y₁).op ≫ G.obj.map g₁.op) _ =
      (G.obj.map (etaleToTerminal Y₂).op ≫ G.obj.map g₂.op) _
    rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp,
      etaleToTerminal_comp, etaleToTerminal_comp]
  · have : IsEmpty Z.left := not_nonempty_iff.mp hZ
    exact (subsingleton_sheaf_of_isEmpty G Z).elim _ _

private def smallEtaleGlue {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale) (c : LocallyConstant V.left M) :
    G.obj.obj (op V) :=
  let _ := hasSheafCompose_smallEtaleTopology S (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))
  let Gt := (sheafCompose S.smallEtaleTopology
    (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))).obj G
  (((isSheaf_iff_isSheaf_of_type _ _).mp Gt.property) (fiberCover V c)
    (fiberCover_mem_smallEtaleTopology V c)).amalgamate
    (smallEtaleGlueFamily M G ψ V c) (smallEtaleGlueFamily_compatible M G ψ V c)

private lemma smallEtaleGlue_spec {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale) (c : LocallyConstant V.left M)
    {W : S.Etale} (g : W ⟶ V) (m : M) (hgm : ∀ w : W.left, c (g.left w) = m) :
    G.obj.map g.op (smallEtaleGlue M G ψ V c) = G.obj.map (etaleToTerminal W).op (ψ m) := by
  have := hasSheafCompose_smallEtaleTopology S (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))
  let Gt := (sheafCompose S.smallEtaleTopology
    (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))).obj G
  have hval := (((isSheaf_iff_isSheaf_of_type _ _).mp Gt.property) (fiberCover V c)
    (fiberCover_mem_smallEtaleTopology V c)).valid_glue
    (smallEtaleGlueFamily_compatible M G ψ V c) g (mem_fiberCover_of_const m hgm)
  change G.obj.map g.op (smallEtaleGlue M G ψ V c) = _ at hval
  rw [hval]
  dsimp only [smallEtaleGlueFamily]
  by_cases hW : Nonempty W.left
  · rw [dite_eq_left hW, hgm hW.some]
  · have : IsEmpty W.left := not_nonempty_iff.mp hW
    exact (subsingleton_sheaf_of_isEmpty G W).elim _ _

private lemma smallEtaleGlue_add {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale)
    (c₁ c₂ : LocallyConstant V.left M) :
    smallEtaleGlue M G ψ V (c₁ + c₂) =
      smallEtaleGlue M G ψ V c₁ + smallEtaleGlue M G ψ V c₂ := by
  let cPair : LocallyConstant V.left (M × M) :=
    ⟨fun v ↦ (c₁ v, c₂ v), by
      intro s
      have hsub : (fun v ↦ (c₁ v, c₂ v)) ⁻¹' s =
          ⋃ q ∈ s, (c₁ ⁻¹' {q.1} ∩ c₂ ⁻¹' {q.2}) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun hv ↦ ⟨(c₁ v, c₂ v), hv, rfl, rfl⟩,
          fun ⟨q, hq, h1, h2⟩ ↦ by rwa [h1, h2]⟩
      rw [hsub]
      exact isOpen_biUnion fun q _ ↦
        (c₁.isLocallyConstant {q.1}).inter (c₂.isLocallyConstant {q.2})⟩
  refine smallEtaleSheaf_sep G V (fiberCover V cPair) (fiberCover_mem_smallEtaleTopology V cPair)
    fun g hg ↦ ?_
  obtain ⟨⟨m₁, m₂⟩, hm⟩ := exists_const_of_mem_fiberCover hg
  have h1 : ∀ w, c₁ (g.left w) = m₁ := fun w ↦ congrArg Prod.fst (hm w)
  have h2 : ∀ w, c₂ (g.left w) = m₂ := fun w ↦ congrArg Prod.snd (hm w)
  rw [smallEtaleGlue_spec M G ψ V (c₁ + c₂) g (m₁ + m₂) (fun w ↦ by simp [h1 w, h2 w]),
    map_add, map_add, map_add,
    smallEtaleGlue_spec M G ψ V c₁ g m₁ h1, smallEtaleGlue_spec M G ψ V c₂ g m₂ h2]

private lemma smallEtaleGlue_smul {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) (V : S.Etale) (r : ZMod p)
    (c : LocallyConstant V.left M) :
    smallEtaleGlue M G ψ V (r • c) = r • smallEtaleGlue M G ψ V c := by
  refine smallEtaleSheaf_sep G V (fiberCover V c) (fiberCover_mem_smallEtaleTopology V c)
    fun g hg ↦ ?_
  obtain ⟨m, hm⟩ := exists_const_of_mem_fiberCover hg
  rw [smallEtaleGlue_spec M G ψ V (r • c) g (r • m) (fun w ↦ by simp [hm w]),
    map_smul, map_smul, map_smul, smallEtaleGlue_spec M G ψ V c g m hm]

private def smallEtaleGlueSheafHom {S : Scheme.{u}} {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (ψ : M ⟶ G.obj.obj (op (Etale.mk (𝟙 S)))) :
    (smallEtaleLocallyConstantModPFunctor S p).obj M ⟶ G :=
  ⟨{ app := fun V ↦ ModuleCat.ofHom
       { toFun := smallEtaleGlue M G ψ V.unop
         map_add' := smallEtaleGlue_add M G ψ V.unop
         map_smul' := fun r c ↦ smallEtaleGlue_smul M G ψ V.unop r c }
     naturality := fun {V₁ V₂} f ↦ by
       ext c
       change smallEtaleGlue M G ψ V₂.unop (c.comap f.unop.left.base.hom) =
         G.obj.map f (smallEtaleGlue M G ψ V₁.unop c)
       let c' := c.comap f.unop.left.base.hom
       refine smallEtaleSheaf_sep G V₂.unop (fiberCover V₂.unop c')
         (fiberCover_mem_smallEtaleTopology V₂.unop c') fun g hg ↦ ?_
       obtain ⟨m, hm⟩ := exists_const_of_mem_fiberCover hg
       have hcomp : G.obj.map g.op (G.obj.map f (smallEtaleGlue M G ψ V₁.unop c)) =
           G.obj.map (g ≫ f.unop).op (smallEtaleGlue M G ψ V₁.unop c) := by
         change (G.obj.map f ≫ G.obj.map g.op) _ = _
         rw [← G.obj.map_comp]
         exact congrArg (fun k ↦ G.obj.map k _) (Quiver.Hom.unop_inj rfl)
       rw [hcomp, smallEtaleGlue_spec M G ψ V₁.unop c (g ≫ f.unop) m hm,
         smallEtaleGlue_spec M G ψ V₂.unop c' g m hm] }⟩

private def smallEtaleLocallyConstantModPAdj (S : Scheme.{u}) (p : ℕ) :
    smallEtaleLocallyConstantModPFunctor S p ⊣
      (sheafSections S.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj (op (Etale.mk (𝟙 S))) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M G ↦
        { toFun := fun φ ↦ ModuleCat.ofHom
            { toFun := fun m ↦ φ.hom.app (op (Etale.mk (𝟙 S))) (LocallyConstant.const S m)
              map_add' := fun m₁ m₂ ↦
                map_add (φ.hom.app (op (Etale.mk (𝟙 S)))).hom
                  (LocallyConstant.const S m₁) (LocallyConstant.const S m₂)
              map_smul' := fun r m ↦
                map_smul (φ.hom.app (op (Etale.mk (𝟙 S)))).hom r
                  (LocallyConstant.const S m) }
          invFun := smallEtaleGlueSheafHom M G
          left_inv := fun φ ↦ by
            ext V c
            refine smallEtaleSheaf_sep G V.unop (fiberCover V.unop c)
              (fiberCover_mem_smallEtaleTopology V.unop c) fun {W} g hg ↦ ?_
            obtain ⟨m, hm⟩ := exists_const_of_mem_fiberCover hg
            change G.obj.map g.op (smallEtaleGlue M G _ V.unop c) = _
            rw [smallEtaleGlue_spec M G _ V.unop c g m hm]
            have hnat1 := congrArg (fun k ↦ k (LocallyConstant.const S m))
              (φ.hom.naturality (etaleToTerminal W).op)
            have hnat2 := congrArg (fun k ↦ k c) (φ.hom.naturality g.op)
            have hceq : c.comap g.left.base.hom =
                (LocallyConstant.const S m).comap (etaleToTerminal W).left.base.hom :=
              LocallyConstant.ext fun w ↦ hm w
            exact (hnat1.symm.trans (congrArg (φ.hom.app (op W)) hceq.symm)).trans hnat2
          right_inv := fun ψ ↦ by
            ext m
            have h := smallEtaleGlue_spec M G ψ (Etale.mk (𝟙 S)) (LocallyConstant.const S m)
              (𝟙 (Etale.mk (𝟙 S))) m (fun _ ↦ rfl)
            have hid : etaleToTerminal (Etale.mk (𝟙 S)) = 𝟙 (Etale.mk (𝟙 S)) :=
              (Etale.forget S).map_injective (by ext; rfl)
            rw [hid, op_id, G.obj.map_id] at h
            exact h }
      homEquiv_naturality_left_symm := fun {M₁ M₂ G} f g ↦ by
        ext V c
        refine smallEtaleSheaf_sep G V.unop (fiberCover V.unop c)
          (fiberCover_mem_smallEtaleTopology V.unop c) fun {W} h hh ↦ ?_
        obtain ⟨m, hm⟩ := exists_const_of_mem_fiberCover hh
        change G.obj.map h.op (smallEtaleGlue M₁ G (f ≫ g) V.unop c) =
          G.obj.map h.op (smallEtaleGlue M₂ G g V.unop (c.map f.hom))
        rw [smallEtaleGlue_spec M₁ G (f ≫ g) V.unop c h m hm,
          smallEtaleGlue_spec M₂ G g V.unop (c.map f.hom) h (f m) (fun w ↦ congrArg f.hom (hm w))]
        rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

private def smallEtaleConstantSheafIso (S : Scheme.{u}) (p : ℕ)
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))] :
    constantSheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod p)) ≅
      smallEtaleLocallyConstantModPFunctor S p :=
  Adjunction.leftAdjointUniq
    (constantSheafAdj S.smallEtaleTopology (ModuleCat.{u} (ZMod p)) (Etale.mkIdTerminal S))
    (smallEtaleLocallyConstantModPAdj S p)

end ConstantSheafLocallyConstant

/-! ### 4. Étale Pullback as Restriction Along `etalePush` -/

section EtalePushPullback

private def etalePush {W X : Scheme.{u}} (u : W ⟶ X) [Etale u] : W.Etale ⥤ X.Etale :=
  etaleLocalizationFunctor (Etale.mk u) ⋙ CategoryTheory.Over.forget (Etale.mk u)

private instance instIsContinuousEtalePush {W X : Scheme.{u}} (u : W ⟶ X) [Etale u] :
    (etalePush u).IsContinuous W.smallEtaleTopology X.smallEtaleTopology :=
  let _ : (etaleLocalizationFunctor (Etale.mk u)).IsContinuous W.smallEtaleTopology
      (X.smallEtaleTopology.over (Etale.mk u)) :=
    instIsContinuousEtaleLocalizationFunctorEtale (Etale.mk u)
  Functor.isContinuous_comp (etaleLocalizationFunctor (Etale.mk u))
    (CategoryTheory.Over.forget (Etale.mk u))
    W.smallEtaleTopology (X.smallEtaleTopology.over (Etale.mk u)) X.smallEtaleTopology

private def etalePushAdj {W X : Scheme.{u}} (u : W ⟶ X) [Etale u] :
    etalePush u ⊣ u.smallEtaleBaseChange :=
  let A := CategoryTheory.Over.mapPullbackAdj u
  let e := u.smallEtaleBaseChangeCompForgetIso
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V Z ↦ (Etale.forgetFullyFaithful X).homEquiv.trans <|
        (A.homEquiv ((Etale.forget W).obj V) ((Etale.forget X).obj Z)).trans <|
        (Iso.homCongr (Iso.refl _) ((e.app Z).symm : _ ≅ _)).trans <|
        (Etale.forgetFullyFaithful W).homEquiv.symm
      homEquiv_naturality_left_symm := fun {V' V Z} f g ↦ (Etale.forget X).map_injective <| by
        change (A.homEquiv _ _).symm
            (((Etale.forget W).map f ≫ (Etale.forget W).map g) ≫ e.hom.app Z) =
          (CategoryTheory.Over.map u).map ((Etale.forget W).map f) ≫
            (A.homEquiv _ _).symm ((Etale.forget W).map g ≫ e.hom.app Z)
        rw [Category.assoc, A.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun {V Z Z'} f g ↦ (Etale.forget W).map_injective <| by
        let f' : (CategoryTheory.Over.map u).obj ((Etale.forget W).obj V) ⟶
            (Etale.forget X).obj Z := (Etale.forget X).map f
        change (A.homEquiv _ _) (f' ≫ (Etale.forget X).map g) ≫ e.inv.app Z' =
          ((A.homEquiv _ _) f' ≫ e.inv.app Z) ≫
            (Etale.forget W).map (u.smallEtaleBaseChange.map g)
        rw [A.homEquiv_naturality_right f' ((Etale.forget X).map g), Category.assoc]
        exact congrArg (_ ≫ ·) (e.inv.naturality g) }

private lemma etalePushAdj_counit_left {W X : Scheme.{u}} (u : W ⟶ X) [Etale u] (V : X.Etale) :
    ((etalePushAdj u).counit.app V).left =
      (Comma.leftIso (u.smallEtaleBaseChangeCompForgetIso.app V)).hom ≫
        Limits.pullback.fst V.hom u := by
  have hc : (Etale.forget X).map ((etalePushAdj u).counit.app V) =
      ((CategoryTheory.Over.mapPullbackAdj u).homEquiv _ _).symm
        (𝟙 _ ≫ (Etale.forget W).map (𝟙 (u.smallEtaleBaseChange.obj V)) ≫
          u.smallEtaleBaseChangeCompForgetIso.hom.app V) :=
    (Etale.forgetFullyFaithful X).map_preimage _
  have hleft : ((etalePushAdj u).counit.app V).left =
      (((CategoryTheory.Over.mapPullbackAdj u).homEquiv _ _).symm
        (𝟙 _ ≫ (Etale.forget W).map (𝟙 (u.smallEtaleBaseChange.obj V)) ≫
          u.smallEtaleBaseChangeCompForgetIso.hom.app V)).left :=
    congrArg (fun k ↦ k.left) hc
  rw [hleft, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  rfl

private def etaleSheafPushAdj {W X : Scheme.{u}} (u : W ⟶ X) [Etale u]
    (A : Type u') [Category.{v} A] :
    (etalePush u).sheafPushforwardContinuous A W.smallEtaleTopology X.smallEtaleTopology ⊣
      u.smallEtalePushforward A :=
  let adj := etalePushAdj u
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F ↦
            ⟨{ app := fun Z ↦ F.obj.map (adj.counit.app Z.unop).op
               naturality := fun {Z₁ Z₂} h ↦ by
                 change F.obj.map h ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
                 rw [← F.obj.map_comp, ← F.obj.map_comp]
                 exact congrArg F.obj.map
                   (Quiver.Hom.unop_inj (adj.counit.naturality h.unop).symm) }⟩
          naturality := fun {_ _} η ↦ by ext Z; exact (η.hom.naturality _).symm }
      counit :=
        { app := fun G ↦
            ⟨{ app := fun V ↦ G.obj.map (adj.unit.app V.unop).op
               naturality := fun {V₁ V₂} h ↦ by
                 change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map h
                 rw [← G.obj.map_comp, ← G.obj.map_comp]
                 exact congrArg G.obj.map
                   (Quiver.Hom.unop_inj (adj.unit.naturality h.unop).symm) }⟩
          naturality := fun {_ _} η ↦ by ext V; exact (η.hom.naturality _).symm }
      left_triangle := by
        ext F V
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Category.id_comp]
        change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
        rw [← F.obj.map_comp, Functor.op_map, ← op_comp]
        simp
      right_triangle := by
        ext G Z
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Category.id_comp]
        change G.obj.map _ ≫ G.obj.map _ = 𝟙 _
        rw [← G.obj.map_comp, Functor.op_map, ← op_comp]
        simp }

private def smallEtalePullbackEtaleIso {W X : Scheme.{u}} (u : W ⟶ X) [Etale u]
    (A : Type u') [Category.{v} A] [(u.smallEtalePushforward A).IsRightAdjoint] :
    u.smallEtalePullback A ≅
      (etalePush u).sheafPushforwardContinuous A W.smallEtaleTopology X.smallEtaleTopology :=
  Adjunction.leftAdjointUniq (u.smallEtaleAdjunction A) (etaleSheafPushAdj u A)

end EtalePushPullback

/-! ### 5. Unit Isomorphism and Proof of Open-Dense Constancy -/

section MainProof

private lemma bijective_locallyConstant_comap_counit
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] (V : X.Etale) (M : Type*) :
    Function.Bijective
      (LocallyConstant.comap ((etalePushAdj j).counit.app V).left.base.hom :
        LocallyConstant V.left M →
          LocallyConstant ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).left M) := by
  let eV := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V)
  have hfac : ((etalePushAdj j).counit.app V).left = eV.hom ≫ Limits.pullback.fst V.hom j :=
    etalePushAdj_counit_left j V
  have hcomp :
      (LocallyConstant.comap ((etalePushAdj j).counit.app V).left.base.hom :
          LocallyConstant V.left M →
            LocallyConstant ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).left M) =
        LocallyConstant.comap eV.hom.base.hom ∘
          LocallyConstant.comap (Limits.pullback.fst V.hom j).base.hom := by
    funext c
    refine LocallyConstant.ext fun x ↦ ?_
    exact congrArg c (congrArg (fun k ↦ k x) hfac)
  rw [hcomp]
  have heV : Function.Bijective
      (LocallyConstant.comap eV.hom.base.hom :
        LocallyConstant ↥(Limits.pullback V.hom j) M →
          LocallyConstant ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).left M) :=
    (Equiv.mk (LocallyConstant.comap eV.hom.base.hom) (LocallyConstant.comap eV.inv.base.hom)
      (fun c ↦ LocallyConstant.ext fun x ↦ congrArg c (by
        change (eV.inv ≫ eV.hom) x = x; rw [eV.inv_hom_id]; rfl))
      (fun c ↦ LocallyConstant.ext fun x ↦ congrArg c (by
        change (eV.hom ≫ eV.inv) x = x; rw [eV.hom_inv_id]; rfl))).bijective
  exact heV.comp (bijective_locallyConstant_comap_pullback_of_isOpenImmersion_normal j V M)

private lemma isIso_etaleSheafPushAdj_unit_app_of_etale_constant
    {U X W : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] {p : ℕ}
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (u : W ⟶ X) [Etale u] (M : ModuleCat.{u} (ZMod p))
    (e : (u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F ≅
      (constantSheaf W.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)
    (T : W.Etale) :
    IsIso (((etaleSheafPushAdj j (ModuleCat.{u} (ZMod p))).unit.app F).hom.app
      (op ((etalePush u).obj T))) := by
  let A := ModuleCat.{u} (ZMod p)
  let V : X.Etale := (etalePush u).obj T
  let Fu := ((etalePush u).sheafPushforwardContinuous A
    W.smallEtaleTopology X.smallEtaleTopology).obj F
  let isoW : Fu.obj ≅ ((smallEtaleLocallyConstantModPFunctor W p).obj M).obj :=
    (sheafToPresheaf W.smallEtaleTopology A).mapIso
      ((smallEtalePullbackEtaleIso u A).symm.app F ≪≫ e ≪≫ (smallEtaleConstantSheafIso W p).app M)
  let counitV : (etalePush j).obj (j.smallEtaleBaseChange.obj V) ⟶ V :=
    (etalePushAdj j).counit.app V
  let counitLeft : ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).left ⟶ T.left :=
    counitV.left
  have : Etale counitLeft := inferInstanceAs (Etale counitV.left)
  let T' : W.Etale := Etale.mk (counitLeft ≫ T.hom)
  let φ : T' ⟶ T := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk counitLeft rfl) trivial
  let hobj_iso : (etalePush u).obj T' ≅ (etalePush j).obj (j.smallEtaleBaseChange.obj V) := by
    have hw : 𝟙 _ ≫ ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).hom =
        ((etalePush u).obj T').hom := by
      rw [Category.id_comp]
      change ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).hom = (counitLeft ≫ T.hom) ≫ u
      rw [Category.assoc]
      exact (CategoryTheory.Over.w ((Etale.forget X).map counitV)).symm
    have hw' : 𝟙 _ ≫ ((etalePush u).obj T').hom =
        ((etalePush j).obj (j.smallEtaleBaseChange.obj V)).hom :=
      (Category.id_comp _).trans (hw.symm.trans (Category.id_comp _))
    exact
      { hom := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk (𝟙 _) hw) trivial
        inv := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk (𝟙 _) hw') trivial
        hom_inv_id := (Etale.forget X).map_injective (by ext; exact Category.id_comp _)
        inv_hom_id := (Etale.forget X).map_injective (by ext; exact Category.id_comp _) }
  have hcomm : (etalePush u).map φ = hobj_iso.hom ≫ counitV :=
    (Etale.forget X).map_injective (by
      ext
      change counitLeft = 𝟙 _ ≫ counitV.left
      exact (Category.id_comp _).symm)
  have hnat : Fu.obj.map φ.op ≫ (isoW.app (op T')).hom =
      (isoW.app (op T)).hom ≫
        ((smallEtaleLocallyConstantModPFunctor W p).obj M).obj.map φ.op :=
    isoW.hom.naturality φ.op
  have hbi : Function.Bijective
      (((smallEtaleLocallyConstantModPFunctor W p).obj M).obj.map φ.op) :=
    bijective_locallyConstant_comap_counit j V M
  have : IsIso (((smallEtaleLocallyConstantModPFunctor W p).obj M).obj.map φ.op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbi
  have : IsIso (F.obj.map ((etalePush u).map φ).op) := by
    change IsIso (Fu.obj.map φ.op)
    have hEq : Fu.obj.map φ.op =
        (isoW.app (op T)).hom ≫
          ((smallEtaleLocallyConstantModPFunctor W p).obj M).obj.map φ.op ≫
          (isoW.app (op T')).inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, (isoW.app (op T')).hom_inv_id, Category.comp_id]
    rw [hEq]
    infer_instance
  change IsIso (F.obj.map counitV.op)
  have hEq' : F.obj.map counitV.op =
      F.obj.map ((etalePush u).map φ).op ≫ F.obj.map hobj_iso.inv.op := by
    rw [hcomm, op_comp, F.obj.map_comp, Category.assoc, ← F.obj.map_comp, ← op_comp,
      hobj_iso.inv_hom_id, op_id, F.obj.map_id, Category.comp_id]
  have : IsIso (F.obj.map hobj_iso.inv.op) := (F.obj.mapIso hobj_iso.op).isIso_inv
  rw [hEq']
  infer_instance

private lemma isIso_etaleSheafPushAdj_unit_of_local_constant
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] {p : ℕ}
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (hloc : ∀ x : X, ∃ (W : Scheme.{u}) (u : W ⟶ X), Etale u ∧ x ∈ Set.range u ∧
      ∃ M : ModuleCat.{u} (ZMod p), Nonempty
        ((u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F ≅
          (constantSheaf W.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)) :
    IsIso ((etaleSheafPushAdj j (ModuleCat.{u} (ZMod p))).unit.app F) := by
  let A := ModuleCat.{u} (ZMod p)
  let η := (etaleSheafPushAdj j A).unit.app F
  have := hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget A)
  have hcov_iso : ∀ V : X.Etale, ∃ S : Sieve V, S ∈ X.smallEtaleTopology V ∧
      ∀ {Z : X.Etale} (g : Z ⟶ V), S g → IsIso (η.hom.app (op Z)) := by
    intro V
    let Wx : X → Scheme.{u} := fun x ↦ (hloc x).choose
    let ux : ∀ x : X, Wx x ⟶ X := fun x ↦ (hloc x).choose_spec.choose
    have hux_et : ∀ x : X, Etale (ux x) := fun x ↦ (hloc x).choose_spec.choose_spec.1
    have hux_mem : ∀ x : X, x ∈ Set.range (ux x) := fun x ↦ (hloc x).choose_spec.choose_spec.2.1
    have hux_const : ∀ x : X, ∃ M : A, Nonempty
        (((ux x).smallEtalePullback A).obj F ≅ (constantSheaf (Wx x).smallEtaleTopology A).obj M) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2
    let Tx : ∀ x : X, (Wx x).Etale := fun x ↦ Etale.mk (Limits.pullback.snd V.hom (ux x))
    let Zx : X → X.Etale := fun x ↦
      have := hux_et x
      (etalePush (ux x)).obj (Tx x)
    let πx : ∀ x : X, Zx x ⟶ V := fun x ↦
      MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk (Limits.pullback.fst V.hom (ux x))
        (by
          change Limits.pullback.fst V.hom (ux x) ≫ V.hom =
            Limits.pullback.snd V.hom (ux x) ≫ ux x
          exact Limits.pullback.condition)) trivial
    let S : Sieve V := Sieve.ofArrows Zx πx
    refine ⟨S, ?_, ?_⟩
    · rw [ofArrows_mem_smallEtaleTopology_iff]
      ext v
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := hux_mem (V.hom v)
      obtain ⟨z, hz₁, -⟩ := exists_preimage_of_isPullback
        (IsPullback.of_hasPullback V.hom (ux (V.hom v))) v w hw.symm
      exact ⟨V.hom v, z, hz₁⟩
    · intro Z g hg
      obtain ⟨_, h, _, ⟨x⟩, hfac⟩ := hg
      have := hux_et x
      obtain ⟨M, ⟨e⟩⟩ := hux_const x
      let hLeft : Z.left ⟶ Limits.pullback V.hom (ux x) := h.left
      have : Etale hLeft := inferInstanceAs (Etale h.left)
      let TZ : (Wx x).Etale := Etale.mk (hLeft ≫ Limits.pullback.snd V.hom (ux x))
      have hZ_iso : (etalePush (ux x)).obj TZ ≅ Z := by
        have hw : 𝟙 Z.left ≫ Z.hom = ((etalePush (ux x)).obj TZ).hom := by
          rw [Category.id_comp]
          change Z.hom = (hLeft ≫ Limits.pullback.snd V.hom (ux x)) ≫ ux x
          rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
          have h1 : hLeft ≫ Limits.pullback.fst V.hom (ux x) = g.left :=
            congrArg (fun k ↦ ((Etale.forget X).map k).left) hfac
          rw [h1]
          exact (CategoryTheory.Over.w ((Etale.forget X).map g)).symm
        have hw' : 𝟙 Z.left ≫ ((etalePush (ux x)).obj TZ).hom = Z.hom :=
          (Category.id_comp _).trans (hw.symm.trans (Category.id_comp _))
        exact
          { hom := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk (𝟙 Z.left) hw) trivial
            inv := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk (𝟙 Z.left) hw') trivial
            hom_inv_id := (Etale.forget X).map_injective (by ext; exact Category.id_comp _)
            inv_hom_id := (Etale.forget X).map_injective (by ext; exact Category.id_comp _) }
      have hisoTZ : IsIso (η.hom.app (op ((etalePush (ux x)).obj TZ))) :=
        isIso_etaleSheafPushAdj_unit_app_of_etale_constant j F (ux x) M e TZ
      let G := ((etalePush j).sheafPushforwardContinuous A
        U.smallEtaleTopology X.smallEtaleTopology ⋙ j.smallEtalePushforward A).obj F
      have hnat : F.obj.map hZ_iso.hom.op ≫ η.hom.app (op ((etalePush (ux x)).obj TZ)) =
          η.hom.app (op Z) ≫ G.obj.map hZ_iso.hom.op :=
        η.hom.naturality hZ_iso.hom.op
      have hEq : η.hom.app (op Z) =
          F.obj.map hZ_iso.hom.op ≫ η.hom.app (op ((etalePush (ux x)).obj TZ)) ≫
            G.obj.map hZ_iso.inv.op := by
        rw [← Category.assoc, hnat, Category.assoc, ← G.obj.map_comp, ← op_comp,
          hZ_iso.inv_hom_id, op_id, G.obj.map_id, Category.comp_id]
      rw [hEq]
      infer_instance
  have hInj : Sheaf.IsLocallyInjective η := by
    refine ⟨fun {V} x y hxy ↦ ?_⟩
    obtain ⟨S, hS, hSiso⟩ := hcov_iso V.unop
    refine X.smallEtaleTopology.superset_covering ?_ hS
    intro Z g hg
    have := hSiso g hg
    have hinj : Function.Injective (η.hom.app (op Z)) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
    apply hinj
    have h1 := NatTrans.naturality_apply η.hom g.op x
    have h2 := NatTrans.naturality_apply η.hom g.op y
    rw [h1, h2, hxy]
  have hSurj : Sheaf.IsLocallySurjective η := by
    refine ⟨fun {V} s ↦ ?_⟩
    obtain ⟨S, hS, hSiso⟩ := hcov_iso V
    refine X.smallEtaleTopology.superset_covering ?_ hS
    intro Z g hg
    have := hSiso g hg
    have hsurj : Function.Surjective (η.hom.app (op Z)) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
    exact hsurj _
  exact (Sheaf.isLocallyBijective_iff_isIso η).mp ⟨hInj, hSurj⟩

/-- **Open-dense constancy for locally constant small étale `ZMod p`-sheaves on integral normal
schemes**: if `X` is integral and normal, `j : U ⟶ X` is a nonempty open immersion, and `F` is a
small étale `ZMod p`-sheaf that is étale-locally constant on `X` and constant after pullback to `U`,
then `F` is globally constant on `X`. -/
theorem exists_iso_constantSheaf_of_isOpenImmersion_normal
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] {p : ℕ}
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} (ZMod p)))]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p)))
    (hloc : ∀ x : X, ∃ (W : Scheme.{u}) (u : W ⟶ X), Etale u ∧ x ∈ Set.range u ∧
      ∃ M : ModuleCat.{u} (ZMod p), Nonempty
        ((u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F ≅
          (constantSheaf W.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M))
    (hconst : ∃ M : ModuleCat.{u} (ZMod p), Nonempty
      ((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)) :
    ∃ M : ModuleCat.{u} (ZMod p), Nonempty
      (F ≅ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M) := by
  let A := ModuleCat.{u} (ZMod p)
  obtain ⟨M, ⟨e⟩⟩ := hconst
  let CM : Sheaf X.smallEtaleTopology A := (constantSheaf X.smallEtaleTopology A).obj M
  have hIsoF : IsIso ((etaleSheafPushAdj j A).unit.app F) :=
    isIso_etaleSheafPushAdj_unit_of_local_constant j F hloc
  have hIsoCM : IsIso ((etaleSheafPushAdj j A).unit.app CM) := by
    refine isIso_etaleSheafPushAdj_unit_of_local_constant j CM fun x ↦
      ⟨X, 𝟙 X, inferInstance, ⟨x, rfl⟩, M, ⟨?_⟩⟩
    let _ : ((Hom.smallEtaleBaseChange (𝟙 X)).sheafPushforwardContinuous A
        X.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
      Hom.instIsRightAdjointSmallEtalePushforward (𝟙 X) A
    exact (Hom.smallEtaleBaseChange (𝟙 X)).sheafPullbackConstantSheafIso A
      X.smallEtaleTopology X.smallEtaleTopology M
  let pullConstIso : (j.smallEtalePullback A).obj CM ≅
      (constantSheaf U.smallEtaleTopology A).obj M :=
    let _ : (j.smallEtaleBaseChange.sheafPushforwardContinuous A
        X.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint :=
      j.instIsRightAdjointSmallEtalePushforward A
    j.smallEtaleBaseChange.sheafPullbackConstantSheafIso A
      X.smallEtaleTopology U.smallEtaleTopology M
  exact ⟨M, ⟨asIso ((etaleSheafPushAdj j A).unit.app F) ≪≫
    (j.smallEtalePushforward A).mapIso
      ((smallEtalePullbackEtaleIso j A).symm.app F ≪≫ e ≪≫ pullConstIso.symm ≪≫
        (smallEtalePullbackEtaleIso j A).app CM) ≪≫
    (asIso ((etaleSheafPushAdj j A).unit.app CM)).symm⟩⟩

end MainProof

end AlgebraicGeometry.Scheme
