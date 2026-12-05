module

public import PaperLib.RingTheory.FormalGroup.Landweber
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor

import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Landweber Filtrations, Higher `Tor` Vanishing, and Landweber's Exact Functor Theorem

Finite Landweber filtrations, higher `Tor` vanishing on height quotients and directed-union
quotients, Landweber's exact functor theorem on pretriangulated categories (both over an arbitrary
commutative formal group law and universally over `TauCeti.LazardRing`), and sharpness witnesses:
1. Short exactness preservation under `- ⊗_R M` from `Tor₁` vanishing and the abstract
   `Tor₁`-acyclic form of Landweber's exact functor theorem.
2. `FormalGroup.HasLandweberFiltration`, higher `Tor` vanishing for height quotients, filtered
   modules, and directed-union quotients, and the Landweber-filtered exact functor theorem.
3. Universal `TauCeti.LazardRing` specializations and sharpness witnesses (`ℕ →₀ ℤ`, `ZMod 2`, and
   `HomotopyCategory.homologyFunctor` tensored with `ℤ × ℤ`).

## Main declarations

- `CategoryTheory.ShortComplex.ShortExact.map_tensoringRight_of_isZero_Tor_one`,
  `CategoryTheory.Functor.isHomological_comp_tensoringRight`.
- `FormalGroup.HasLandweberFiltration`, `FormalGroup.hasLandweberFiltration_congr`,
  `FormalGroup.hasLandweberFiltration_self`, `FormalGroup.HasLandweberFiltration.biprod`,
  `FormalGroup.isZero_Tor_succ_quotient_heightIdeal`,
  `FormalGroup.HasLandweberFiltration.isZero_Tor_succ`,
  `FormalGroup.isZero_Tor_succ_quotient_iSup_of_hasLandweberFiltration`,
  `FormalGroup.HasLandweberFiltration.shortExact_map_tensoringRight`,
  `FormalGroup.isHomological_comp_tensoringRight_of_hasLandweberFiltration`.
- `LazardRing.isZero_Tor_succ_of_hasLandweberFiltration`,
  `LazardRing.isHomological_comp_tensoringRight_of_hasLandweberFiltration`.
- `FormalGroup.not_hasLandweberFiltration_𝔾ₘ_finsupp_int`,
  `FormalGroup.hasLandweberFiltration_𝔾ₘ_quotient_two`, `FormalGroup.intMulTwoShortComplex`,
  `FormalGroup.intMulTwoShortComplex_shortExact`,
  `FormalGroup.not_shortExact_intMulTwoShortComplex_tensor_zmod_two`,
  `FormalGroup.not_isZero_Tor_one_𝔾ₘ_zmod_two`,
  `FormalGroup.isHomological_homologyFunctor_tensor_prod_int`.
-/

public section
open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
universe u u₁ v₁

namespace CategoryTheory.ShortComplex.ShortExact
section ShortExactTensor
variable {R : Type u} [CommRing R]
private abbrev tensorRes {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (X : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft (ModuleCat.{u} R)).obj X).mapHomologicalComplex _).obj P.complex

private abbrev tensorResShortComplex {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (S : ShortComplex (ModuleCat.{u} R)) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex)
    (by ext n : 2; simp [← comp_whiskerRight])

/-- **Short exactness under `- ⊗_R M` from `Tor₁` vanishing**: if `S` is a short exact sequence in
`ModuleCat.{u} R` and `Tor₁^R(S.X₃, M) = 0`, then tensoring `S` on the right with `M` yields a
short exact sequence. -/
theorem map_tensoringRight_of_isZero_Tor_one {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (M : ModuleCat.{u} R)
    (hTor : IsZero (((Tor (ModuleCat.{u} R) 1).obj S.X₃).obj M)) :
    (S.map ((tensoringRight (ModuleCat.{u} R)).obj M)).ShortExact := by
  let P := CategoryTheory.projectiveResolution M
  have hTS : (tensorResShortComplex P S).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
    exact .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact)
      ((ModuleCat.mono_iff_injective _).2 <| Module.Flat.rTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hS.mono_f))
      ((ModuleCat.epi_iff_surjective _).2 <| LinearMap.rTensor_surjective _
        ((ModuleCat.epi_iff_surjective _).1 hS.epi_g))
  have hH₁ : IsZero ((tensorRes P S.X₃).homology 1) :=
    hTor.of_iso (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1).symm
  have : Mono (HomologicalComplex.homologyMap (tensorResShortComplex P S).f 0) :=
    (hTS.homology_exact₁ 1 0 rfl).mono_g_iff.2 (hH₁.eq_of_src _ _)
  have : ∀ X : ModuleCat.{u} R, PreservesFiniteColimits ((tensoringLeft (ModuleCat.{u} R)).obj X) :=
    fun _ ↦ PreservesColimitsOfSize.preservesFiniteColimits _
  let e (X : ModuleCat.{u} R) : (tensorRes P X).homology 0 ⟶ X ⊗ M :=
    (tensorRes P X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft (ModuleCat.{u} R)).obj X)
  have heIso (X : ModuleCat.{u} R) : IsIso (e X) := by
    have : IsIso ((tensorRes P X).homologyι 0) :=
      inferInstanceAs (IsIso (ChainComplex.isoHomologyι₀ (tensorRes P X)).hom)
    dsimp only [e]; infer_instance
  have key : HomologicalComplex.homologyMap (tensorResShortComplex P S).f 0 ≫ e S.X₂ =
      e S.X₁ ≫ S.f ▷ M := by
    simp only [e, HomologicalComplex.homologyι_naturality_assoc, Category.assoc]; congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (whisker_exchange S.f (P.π.f 0)).symm
  have hmono_f : Mono (S.f ▷ M) := by
    have : Mono (e S.X₁ ≫ S.f ▷ M) := by rw [← key]; infer_instance
    simpa only [IsIso.inv_hom_id_assoc] using (mono_comp (inv (e S.X₁)) (e S.X₁ ≫ S.f ▷ M))
  refine ShortComplex.ShortExact.mk' ?_ hmono_f ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    simpa [ModuleCat.hom_whiskerRight] using
      rTensor_exact M ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
        ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
  · rw [ModuleCat.epi_iff_surjective]
    simpa [ModuleCat.hom_whiskerRight] using
      LinearMap.rTensor_surjective M ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
end ShortExactTensor
end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Functor
/-- **Landweber's Exact Functor Theorem (abstract `Tor₁`-acyclic form)**: if `C` is a
pretriangulated category, `H : C ⥤ ModuleCat.{u} R` is a homological functor, and `M` is an
`R`-module such that `Tor₁^R(coker(H(f)), M) = 0` for every morphism `f` in `C`, then the composite
functor `H(-) ⊗_R M` is homological. -/
theorem isHomological_comp_tensoringRight {R : Type u} [CommRing R]
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (H : C ⥤ ModuleCat.{u} R) [H.IsHomological] (M : ModuleCat.{u} R)
    (hTor : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      IsZero (((Tor (ModuleCat.{u} R) 1).obj (Limits.cokernel (H.map f))).obj M)) :
    (H ⋙ (tensoringRight (ModuleCat.{u} R)).obj M).IsHomological where
  exact T hT := by
    set f := H.map T.mor₁; set g := H.map T.mor₂
    have hrange_ker : LinearMap.range f.hom = LinearMap.ker g.hom :=
      (H.map_distinguished_exact T hT).moduleCat_range_eq_ker
    set B := LinearMap.range f.hom
    let gbar : (H.obj T.obj₂ ⧸ B) →ₗ[R] H.obj T.obj₃ := B.liftQ g.hom (by rw [hrange_ker])
    have hgbar_inj : Function.Injective gbar := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, ← hrange_ker, Submodule.mkQ_map_self]
    have hgbar_range : LinearMap.range gbar = LinearMap.range g.hom := by
      ext z; simp only [LinearMap.mem_range]
      exact ⟨fun ⟨q, hq⟩ ↦ Submodule.Quotient.induction_on B q (fun y hy ↦ ⟨y, hy⟩) hq,
        fun ⟨y, hy⟩ ↦ ⟨Submodule.Quotient.mk y, hy⟩⟩
    let S₂ : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.moduleCatMk gbar g.hom.range.mkQ (LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on B q fun y ↦
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)
    have hS₂ : S₂.ShortExact := ShortComplex.ShortExact.mk'
      (by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact hgbar_range.trans (Submodule.ker_mkQ _).symm)
      ((ModuleCat.mono_iff_injective _).2 hgbar_inj)
      ((ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _))
    have hTor_S₂ : IsZero (((Tor (ModuleCat.{u} R) 1).obj S₂.X₃).obj M) :=
      (hTor T.mor₂).of_iso (((Tor (ModuleCat.{u} R) 1).mapIso
        (ModuleCat.cokernelIsoRangeQuotient g)).app M).symm
    have hgbarM_inj : Function.Injective (gbar.rTensor M) :=
      (ModuleCat.mono_iff_injective (ModuleCat.ofHom gbar ▷ M)).1
        (hS₂.map_tensoringRight_of_isZero_Tor_one M hTor_S₂).mono_f
    have hex_mid := rTensor_exact M (LinearMap.exact_subtype_mkQ B) B.mkQ_surjective
    have hsurj_f := LinearMap.rTensor_surjective M f.hom.surjective_rangeRestrict
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (f.hom.rTensor M) (g.hom.rTensor M)
    have hf_fac : f.hom.rTensor M = (B.subtype.rTensor M).comp (f.hom.rangeRestrict.rTensor M) := by
      rw [← LinearMap.rTensor_comp]; rfl
    have hg_fac : g.hom.rTensor M = (gbar.rTensor M).comp (B.mkQ.rTensor M) := by
      rw [← LinearMap.rTensor_comp, Submodule.liftQ_mkQ]
    intro x
    rw [hf_fac, hg_fac, LinearMap.comp_apply, LinearMap.map_eq_zero_iff _ hgbarM_inj, hex_mid]
    refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨f.hom.rangeRestrict.rTensor M v, hv⟩⟩
    rintro ⟨u, hu⟩; obtain ⟨v, hv⟩ := hsurj_f u
    exact ⟨v, by rw [LinearMap.comp_apply, hv, hu]⟩
end CategoryTheory.Functor

namespace FormalGroup
section LandweberFiltration
variable {R : Type u} [CommRing R]
/-- An `R`-module `N : ModuleCat.{u} R` **admits a finite Landweber filtration** for a formal group
law `F` over `R` if `N` belongs to the smallest class of `R`-modules containing all zero modules
and all prime height quotients `R ⧸ F.heightIdeal p n` (`p` prime, `n : ℕ`), closed under `R`-linear
isomorphisms and extensions in short exact sequences. -/
inductive HasLandweberFiltration (F : FormalGroup R) : ModuleCat.{u} R → Prop
  /-- Every zero object in `ModuleCat.{u} R` admits a finite Landweber filtration. -/
  | of_isZero {N : ModuleCat.{u} R} : IsZero N → F.HasLandweberFiltration N
  /-- Every prime height quotient `R ⧸ F.heightIdeal p n` admits a finite Landweber filtration. -/
  | of_quotient {p : ℕ} (hp : p.Prime) (n : ℕ) :
      F.HasLandweberFiltration (ModuleCat.of R (R ⧸ F.heightIdeal p n))
  /-- Closure of finite Landweber filtrations under module isomorphisms. -/
  | of_iso {N₁ N₂ : ModuleCat.{u} R} (e : N₁ ≅ N₂) :
      F.HasLandweberFiltration N₁ → F.HasLandweberFiltration N₂
  /-- Closure of finite Landweber filtrations under extensions in short exact sequences. -/
  | of_shortExact {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
      F.HasLandweberFiltration S.X₁ → F.HasLandweberFiltration S.X₃ →
      F.HasLandweberFiltration S.X₂

/-- Isomorphic `R`-modules have equivalent `HasLandweberFiltration` predicates. -/
theorem hasLandweberFiltration_congr {F : FormalGroup R} {N₁ N₂ : ModuleCat.{u} R}
    (e : N₁ ≅ N₂) : F.HasLandweberFiltration N₁ ↔ F.HasLandweberFiltration N₂ :=
  ⟨HasLandweberFiltration.of_iso e, HasLandweberFiltration.of_iso e.symm⟩

/-- The free rank-one module `R` admits a finite Landweber filtration for every formal group law
`F`, realized at `n = 0` via `R ⧸ F.heightIdeal 2 0 ≅ R`. -/
theorem hasLandweberFiltration_self (F : FormalGroup R) :
    F.HasLandweberFiltration (ModuleCat.of R R) :=
  HasLandweberFiltration.of_iso
    ((Submodule.quotEquivOfEq _ _ F.heightIdeal_zero).trans
      (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl)).toModuleIso
    (HasLandweberFiltration.of_quotient Nat.prime_two 0)

/-- Binary biproducts of Landweber-filtered modules admit a finite Landweber filtration. -/
theorem HasLandweberFiltration.biprod {F : FormalGroup R} {N₁ N₂ : ModuleCat.{u} R}
    (h₁ : F.HasLandweberFiltration N₁) (h₂ : F.HasLandweberFiltration N₂) :
    F.HasLandweberFiltration (N₁ ⊞ N₂) :=
  HasLandweberFiltration.of_shortExact
    (ShortComplex.Splitting.shortExact
      (S := ShortComplex.mk (Limits.biprod.inl : N₁ ⟶ N₁ ⊞ N₂)
        (Limits.biprod.snd : N₁ ⊞ N₂ ⟶ N₂) Limits.biprod.inl_snd)
      { r := Limits.biprod.fst, s := Limits.biprod.inr,
        f_r := Limits.biprod.inl_fst, s_g := Limits.biprod.inr_snd, id := Limits.biprod.total })
    h₁ h₂

/-- **Higher `Tor` vanishing on Landweber height quotients**: if `F` is commutative and both `R`
and `M` are Landweber exact for `F`, then `Tor_{d+1}^R(R ⧸ F.heightIdeal p n, M) = 0` for every
prime `p` and all `n, d : ℕ`. -/
theorem isZero_Tor_succ_quotient_heightIdeal (F : FormalGroup R) [F.IsComm]
    (hR : F.IsLandweberExact R) (M : ModuleCat.{u} R) (hM : F.IsLandweberExact M)
    {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    IsZero
      (((Tor (ModuleCat.{u} R) (d + 1)).obj (ModuleCat.of R (R ⧸ F.heightIdeal p n))).obj M) := by
  induction n generalizing d with
  | zero =>
    have : Module.Flat R (R ⧸ F.heightIdeal p 0) := Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ F.heightIdeal_zero).trans
        (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl))
    exact ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R (R ⧸ F.heightIdeal p 0)) M d
  | succ n ih =>
    set I := F.heightIdeal p n; set J := F.heightIdeal p (n + 1)
    set v := PowerSeries.coeff (p ^ n) (F.nsmulSeries p)
    have hJ : J = I ⊔ Ideal.span {v} := F.heightIdeal_succ hp n
    let mulV : (R ⧸ I) →ₗ[R] (R ⧸ I) := v • LinearMap.id
    let projJ : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.factor (F.heightIdeal_mono n.le_succ)
    have hcomp : projJ.comp mulV = 0 := LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on I q fun r ↦ by
        change Submodule.Quotient.mk (v * r) = (0 : R ⧸ J)
        rw [Submodule.Quotient.mk_eq_zero, hJ]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
    let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.moduleCatMk mulV projJ hcomp
    have hS : S.ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ ?_
        ((ModuleCat.epi_iff_surjective _).2
          (Submodule.factor_surjective (F.heightIdeal_mono n.le_succ)))
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range mulV = LinearMap.ker projJ
        ext q; refine Submodule.Quotient.induction_on I q fun r ↦ ⟨?_, ?_⟩
        · rintro ⟨q', hq'⟩
          obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective I q'
          change Submodule.Quotient.mk (v * s) = Submodule.Quotient.mk r at hq'
          change Submodule.Quotient.mk r = (0 : R ⧸ J)
          rw [Submodule.Quotient.mk_eq_zero, hJ]
          have hsub : r - v * s ∈ I := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
            exact sub_eq_zero.mpr hq'.symm
          exact Submodule.mem_sup.mpr ⟨r - v * s, hsub, v * s,
            Ideal.mem_span_singleton.mpr ⟨s, rfl⟩, sub_add_cancel r (v * s)⟩
        · intro hr
          rcases Submodule.mem_sup.mp (hJ ▸ (Submodule.Quotient.mk_eq_zero J).mp hr) with
            ⟨a, ha, _, hb, rfl⟩
          rcases Ideal.mem_span_singleton.mp hb with ⟨s, rfl⟩
          refine ⟨Submodule.Quotient.mk s, ?_⟩
          change Submodule.Quotient.mk (v * s) = Submodule.Quotient.mk (a + v * s)
          rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero I).mpr ha, _root_.zero_add]
      · rw [ModuleCat.mono_iff_injective]; change Function.Injective mulV
        let eqR : (R ⧸ I) ≃ₗ[R] R ⧸ (I • (⊤ : Submodule R R)) :=
          Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])
        intro q₁ q₂ hq; apply eqR.injective
        refine (FormalGroup.isLandweberExact_iff_injective.mp hR) p hp n ?_
        dsimp only; rw [← eqR.map_smul v q₁, ← eqR.map_smul v q₂]; exact congrArg eqR hq
    rcases d with _ | d
    · refine hS.isZero_Tor_one_X₃ M (ih 0) ?_
      change Function.Injective (mulV.rTensor M)
      let eM : (R ⧸ I) ⊗[R] M ≃ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
        TensorProduct.quotTensorEquivQuotSMul M I
      have hcomm : ∀ z : (R ⧸ I) ⊗[R] M, eM (mulV.rTensor M z) = v • eM z := fun z ↦
        TensorProduct.inductionOn z
          (fun q m ↦ Submodule.Quotient.induction_on I q fun r ↦ by
            simp only [mulV, LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply]
            rw [← eM.map_smul v (Submodule.Quotient.mk r ⊗ₜ[R] m), TensorProduct.smul_tmul'])
          (fun _ _ hx hy ↦ by rw [map_add, eM.map_add, hx, hy, eM.map_add, _root_.smul_add])
      intro z₁ z₂ hz; apply eM.injective
      refine (FormalGroup.isLandweberExact_iff_injective.mp hM) p hp n ?_
      dsimp only; rw [← hcomm z₁, ← hcomm z₂, hz]
    · exact hS.isZero_Tor_succ_X₃ M (ih (d + 1)) (ih d)

/-- **Higher `Tor` vanishing on Landweber-filtered modules**: if `F` is commutative, `R` and `M`
are Landweber exact for `F`, and `N` admits a finite Landweber filtration for `F`, then
`Tor_{d+1}^R(N, M) = 0` for every `d : ℕ`. -/
theorem HasLandweberFiltration.isZero_Tor_succ {F : FormalGroup R} [F.IsComm]
    {N : ModuleCat.{u} R} (hN : F.HasLandweberFiltration N) (hR : F.IsLandweberExact R)
    (M : ModuleCat.{u} R) (hM : F.IsLandweberExact M) (d : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj N).obj M) := by
  induction hN with
  | @of_isZero Z h0 =>
    let P := CategoryTheory.projectiveResolution M
    refine IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj Z) (d + 1))
    rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _
      (((tensoringRight (ModuleCat.{u} R)).obj (P.complex.X (d + 1))).map_isZero h0)
  | of_quotient hp n => exact F.isZero_Tor_succ_quotient_heightIdeal hR M hM hp n d
  | of_iso e _ ih => exact ih.of_iso (((Tor (ModuleCat.{u} R) (d + 1)).mapIso e).app M).symm
  | of_shortExact hS _ _ ih₁ ih₃ => exact hS.isZero_Tor_X₂ M ih₁ ih₃

/-- **Directed-union quotient extension**: if `(K i)` is a nonempty directed family of submodules
of `X` such that every quotient `X ⧸ K i` admits a finite Landweber filtration for `F`, and both `R`
and `M` are Landweber exact for `F`, then `Tor_{d+1}^R(X ⧸ ⨆ i, K i, M) = 0`. -/
theorem isZero_Tor_succ_quotient_iSup_of_hasLandweberFiltration {F : FormalGroup R} [F.IsComm]
    {X : ModuleCat.{u} R} {ι : Type*} [Nonempty ι] {K : ι → Submodule R X}
    (hK : Directed (· ≤ ·) K) (hfilt : ∀ i, F.HasLandweberFiltration (ModuleCat.of R (X ⧸ K i)))
    (hR : F.IsLandweberExact R) (M : ModuleCat.{u} R) (hM : F.IsLandweberExact M) (d : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj (ModuleCat.of R (X ⧸ ⨆ i, K i))).obj M) :=
  ModuleCat.isZero_Tor_succ_quotient_iSup hK d fun i ↦ (hfilt i).isZero_Tor_succ hR M hM d

/-- Short exact sequences whose third term admits a finite Landweber filtration remain short exact
after tensoring with any Landweber exact module `M` (when `R` is Landweber exact for `F`). -/
theorem HasLandweberFiltration.shortExact_map_tensoringRight {F : FormalGroup R} [F.IsComm]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hX₃ : F.HasLandweberFiltration S.X₃) (hR : F.IsLandweberExact R)
    (M : ModuleCat.{u} R) (hM : F.IsLandweberExact M) :
    (S.map ((tensoringRight (ModuleCat.{u} R)).obj M)).ShortExact :=
  hS.map_tensoringRight_of_isZero_Tor_one M (hX₃.isZero_Tor_succ hR M hM 0)

/-- **Landweber's Exact Functor Theorem (Landweber-filtered form)**: if `H : C ⥤ ModuleCat.{u} R`
is a homological functor on a pretriangulated category `C` such that `coker(H(f))` admits a finite
Landweber filtration for `F` for every morphism `f` in `C`, and both `R` and `M` are Landweber
exact for `F`, then `H(-) ⊗_R M` is a homological functor. -/
theorem isHomological_comp_tensoringRight_of_hasLandweberFiltration {F : FormalGroup R} [F.IsComm]
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (H : C ⥤ ModuleCat.{u} R) [H.IsHomological]
    (hcoker : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.HasLandweberFiltration (Limits.cokernel (H.map f)))
    (hR : F.IsLandweberExact R) (M : ModuleCat.{u} R) (hM : F.IsLandweberExact M) :
    (H ⋙ (tensoringRight (ModuleCat.{u} R)).obj M).IsHomological :=
  H.isHomological_comp_tensoringRight M fun _ _ f ↦ (hcoker f).isZero_Tor_succ hR M hM 0
end LandweberFiltration
end FormalGroup

namespace LazardRing
open TauCeti.LazardRing
/-- **Universal higher `Tor` vanishing over the Lazard ring**: for every Landweber exact
`TauCeti.LazardRing`-module `M` and every `TauCeti.LazardRing`-module `N` admitting a finite
Landweber filtration for `formalGroup`, `Tor_{d+1}^L(N, M) = 0` for all `d : ℕ`. -/
theorem isZero_Tor_succ_of_hasLandweberFiltration {N : ModuleCat.{0} TauCeti.LazardRing}
    (hN : formalGroup.HasLandweberFiltration N) (M : ModuleCat.{0} TauCeti.LazardRing)
    (hM : formalGroup.IsLandweberExact M) (d : ℕ) :
    IsZero (((Tor (ModuleCat.{0} TauCeti.LazardRing) (d + 1)).obj N).obj M) :=
  hN.isZero_Tor_succ isLandweberExact_self M hM d

/-- **Universal Landweber Exact Functor Theorem over the Lazard ring**: if `H : C ⥤ ModuleCat L`
is a homological functor on a pretriangulated category `C` whose morphism cokernels admit finite
Landweber filtrations for `formalGroup`, then `H(-) ⊗_L M` is homological for every Landweber exact
`L`-module `M`. -/
theorem isHomological_comp_tensoringRight_of_hasLandweberFiltration
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (H : C ⥤ ModuleCat.{0} TauCeti.LazardRing) [H.IsHomological]
    (hcoker : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      formalGroup.HasLandweberFiltration (Limits.cokernel (H.map f)))
    (M : ModuleCat.{0} TauCeti.LazardRing) (hM : formalGroup.IsLandweberExact M) :
    (H ⋙ (tensoringRight (ModuleCat.{0} TauCeti.LazardRing)).obj M).IsHomological :=
  FormalGroup.isHomological_comp_tensoringRight_of_hasLandweberFiltration H hcoker
    isLandweberExact_self M hM
end LazardRing

namespace FormalGroup
section SharpnessWitnesses
private lemma hasLandweberFiltration_finite {R : Type u} [CommRing R]
    {F : FormalGroup R} {N : ModuleCat.{u} R} (hN : F.HasLandweberFiltration N) :
    Module.Finite R N := by
  induction hN with
  | @of_isZero Z h0 =>
    have : Subsingleton Z := ⟨fun x y ↦ by
      have hid : (𝟙 Z : Z ⟶ Z) = 0 := h0.eq_of_src _ _
      exact (congrArg (fun φ : Z ⟶ Z ↦ φ x) hid).trans (congrArg (fun φ : Z ⟶ Z ↦ φ y) hid).symm⟩
    infer_instance
  | of_quotient _ _ => infer_instance
  | of_iso e _ _ => exact Module.Finite.equiv e.toLinearEquiv
  | of_shortExact hS _ _ _ _ =>
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
      ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- **Negative witness for `HasLandweberFiltration`**: over `ℤ`, the free infinitely generated
module `ℕ →₀ ℤ` does not admit a finite Landweber filtration for `𝔾ₘ`. -/
theorem not_hasLandweberFiltration_𝔾ₘ_finsupp_int :
    ¬ (𝔾ₘ : FormalGroup ℤ).HasLandweberFiltration (ModuleCat.of ℤ (ℕ →₀ ℤ)) := by
  intro hfilt
  obtain ⟨s, hs⟩ := (hasLandweberFiltration_finite hfilt).fg_top
  let bound : ℕ := s.sup fun f ↦ f.support.sup id
  have hmem : Finsupp.single (bound + 1) (1 : ℤ) ∈ Submodule.span ℤ (s : Set (ℕ →₀ ℤ)) := by
    rw [hs]; trivial
  have hzero : Finsupp.single (bound + 1) (1 : ℤ) (bound + 1) = 0 := by
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hmem
    by_contra hne
    have hsup1 : bound + 1 ≤ f.support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have hsup2 : f.support.sup id ≤ bound :=
      Finset.le_sup (f := fun g : ℕ →₀ ℤ ↦ g.support.sup id) hf
    omega
  simp at hzero

/-- The height-`1` quotient `ℤ ⧸ (𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1` admits a finite Landweber
filtration over `ℤ`. -/
theorem hasLandweberFiltration_𝔾ₘ_quotient_two :
    (𝔾ₘ : FormalGroup ℤ).HasLandweberFiltration
      (ModuleCat.of ℤ (ℤ ⧸ (𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1)) :=
  HasLandweberFiltration.of_quotient Nat.prime_two 1

/-- Multiplication-by-`2` short complex `0 → ℤ → ℤ → ℤ ⧸ I₁(𝔾ₘ, 2) → 0` in `ModuleCat.{0} ℤ`. -/
noncomputable def intMulTwoShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.moduleCatMk ((2 : ℤ) • LinearMap.id) ((𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1).mkQ
    (LinearMap.ext fun n ↦ by
      change Ideal.Quotient.mk ((𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1) ((2 : ℤ) * n) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, (𝔾ₘ : FormalGroup ℤ).heightIdeal_one Nat.prime_two]
      exact Ideal.mem_span_singleton.mpr ⟨n, rfl⟩)

/-- `intMulTwoShortComplex` is a short exact sequence in `ModuleCat.{0} ℤ`. -/
theorem intMulTwoShortComplex_shortExact : intMulTwoShortComplex.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_
    ((ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _))
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range ((2 : ℤ) • LinearMap.id) =
      LinearMap.ker ((𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1).mkQ
    rw [Submodule.ker_mkQ, (𝔾ₘ : FormalGroup ℤ).heightIdeal_one Nat.prime_two]
    ext n; simp only [LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    intro a b (hab : (2 : ℤ) * a = (2 : ℤ) * b); omega

/-- **Sharpness of Landweber exactness on `M`**: over `(ℤ, 𝔾ₘ)`, tensoring `intMulTwoShortComplex`
with the non-Landweber-exact module `ZMod 2` fails to be short exact. -/
theorem not_shortExact_intMulTwoShortComplex_tensor_zmod_two :
    ¬ (intMulTwoShortComplex.map ((tensoringRight (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ZMod 2)))).ShortExact := by
  intro hSE
  have hinj : Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).rTensor (ZMod 2)) :=
    (ModuleCat.mono_iff_injective (intMulTwoShortComplex.f ▷ ModuleCat.of ℤ (ZMod 2))).1 hSE.mono_f
  have hzero : (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).rTensor (ZMod 2))
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
    rw [LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul]
    have hz : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [hz, TensorProduct.tmul_zero]
  have h10 : (1 : ZMod 2) = 0 := by
    simpa using congrArg (TensorProduct.lid ℤ (ZMod 2)) (hinj (hzero.trans (map_zero _).symm))
  exact absurd h10 (by decide)

/-- Consequently, `Tor₁^ℤ(ℤ ⧸ I₁(𝔾ₘ, 2), ZMod 2)` is non-zero when the Landweber exactness
hypothesis on `M = ZMod 2` is omitted. -/
theorem not_isZero_Tor_one_𝔾ₘ_zmod_two :
    ¬ IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ℤ ⧸ (𝔾ₘ : FormalGroup ℤ).heightIdeal 2 1))).obj
        (ModuleCat.of ℤ (ZMod 2))) :=
  fun hTor ↦ not_shortExact_intMulTwoShortComplex_tensor_zmod_two
    (intMulTwoShortComplex_shortExact.map_tensoringRight_of_isZero_Tor_one _ hTor)

/-- **Positive homological functor witness**: composing the degree-`0` homology functor on
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)` with tensoring by the Landweber-exact
module `ℤ × ℤ` yields a homological functor via `isHomological_comp_tensoringRight`. -/
theorem isHomological_homologyFunctor_tensor_prod_int :
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0) ⋙
      (tensoringRight (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ℤ × ℤ))).IsHomological :=
  CategoryTheory.Functor.isHomological_comp_tensoringRight _ _ fun _ _ f ↦
    isZero_Tor_succ_of_projective (ModuleCat.{0} ℤ)
      (Limits.cokernel ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ)
        (ComplexShape.up ℤ) 0).map f))
      (ModuleCat.of ℤ (ℤ × ℤ)) 0
end SharpnessWitnesses
end FormalGroup
