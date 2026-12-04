module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.LocalRing.Module

/-!
# Coherent-Ring and Valuation-Domain Mumford Resolution

Extends `ChainComplex.exists_quasiIso_finite_free` and
`CochainComplex.exists_quasiIso_finite_projective` from `[IsNoetherianRing R]` to any commutative
coherent ring `[TauCeti.IsCoherentRing R]` (for finite free resolutions of complexes with coherent
cohomology) and any valuation domain `[CommRing R] [IsDomain R] [ValuationRing R]` (for finite
projective models of bounded flat complexes with coherent cohomology).

The key observation avoiding `[IsNoetherianRing R]` is that at every inductive stage `S` in degree
`k`, the cycles `S.Z` are a coherent `R`-module and `S.g` maps `S.Z` into cycles of `K.X k`,
inducing `φZ : S.Z →ₗ[R] K.homology k`. Because both `S.Z` and `K.homology k` are coherent,
`LinearMap.ker φZ` is coherent, hence finitely generated, so its image `N` in `S.Z` is finitely
generated without assuming `R` Noetherian or `K.X k` coherent.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace AlgebraicGeometry.CoherentMumford

section CoherentChain

variable {R : Type u} [CommRing R] [TauCeti.IsCoherentRing R]
variable (K : ChainComplex (ModuleCat.{u} R) ℕ)

private structure Stage (k : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  g : (ι → R) →ₗ[R] K.X k
  Z : Submodule R (ι → R)
  cohZ : Module.IsCoherent R Z
  cycles_g : ∀ z ∈ Z, ∀ l, K.d k l (g z) = 0
  surj : ∀ x : K.X k, (∀ l, K.d k l x = 0) →
    ∃ z ∈ Z, ∃ y : K.X (k + 1), g z + K.d (k + 1) k y = x

attribute [instance] Stage.fintype Stage.cohZ

variable {K}

private structure Stage.Extension {k : ℕ} (S : Stage K k) where
  ι : Type
  [fintype : Fintype ι]
  δ : (ι → R) →ₗ[R] (S.ι → R)
  g : (ι → R) →ₗ[R] K.X (k + 1)
  range_le : LinearMap.range δ ≤ S.Z
  comm : ∀ v, K.d (k + 1) k (g v) = S.g (δ v)
  mem_range : ∀ z ∈ S.Z, ∀ y : K.X (k + 1), K.d (k + 1) k y = S.g z → z ∈ LinearMap.range δ
  surj : ∀ x : K.X (k + 1), K.d (k + 1) k x = 0 →
    ∃ z ∈ LinearMap.ker δ, ∃ y : K.X (k + 1 + 1), g z + K.d (k + 1 + 1) (k + 1) y = x

attribute [instance] Stage.Extension.fintype

private def Stage.Extension.toStage {k : ℕ} {S : Stage K k} (E : S.Extension) :
    Stage K (k + 1) where
  ι := E.ι
  g := E.g
  Z := LinearMap.ker E.δ
  cohZ := by
    have _ : Module.IsCoherent R (E.ι → R) :=
      TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
    have _ : Module.IsCoherent R (S.ι → R) :=
      TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
    exact Module.IsCoherent.ker E.δ
  cycles_g z hz l := by
    by_cases hl : l = k
    · subst hl
      rw [E.comm z, LinearMap.mem_ker.mp hz, map_zero]
    · have hrel : ¬ (ComplexShape.down ℕ).Rel (k + 1) l := by
        simp [ComplexShape.down, hl]
      rw [K.shape (k + 1) l hrel]
      rfl
  surj x hx := E.surj x (hx k)

omit [TauCeti.IsCoherentRing R] in
private lemma Stage.nonempty_extension {k : ℕ} (S : Stage K k)
    (hKk : Module.IsCoherent R (K.homology k))
    (hKnext : Module.Finite R (K.homology (k + 1))) : Nonempty S.Extension := by
  classical
  let m := (ComplexShape.down ℕ).next k
  have hm : (ComplexShape.down ℕ).next k = m := rfl
  have hp : (ComplexShape.down ℕ).prev k = k + 1 := ChainComplex.prev ℕ k
  let φZ : S.Z →ₗ[R] K.homology k :=
    K.moduleCatHomologyClass hm (S.g.comp S.Z.subtype) (fun z ↦ S.cycles_g z.1 z.2 m)
  have _ : Module.IsCoherent R (LinearMap.ker φZ) := Module.IsCoherent.ker φZ
  have hker_fg : (LinearMap.ker φZ).FG := Module.Finite.iff_fg.mp inferInstance
  let N : Submodule R (S.ι → R) := S.Z ⊓ (LinearMap.range (K.d (k + 1) k).hom).comap S.g
  have hN_eq : N = (LinearMap.ker φZ).map S.Z.subtype := by
    ext x
    constructor
    · rintro ⟨hxZ, y, hy⟩
      refine ⟨⟨x, hxZ⟩, ?_, rfl⟩
      exact LinearMap.mem_ker.2
        ((K.moduleCatHomologyClass_eq_zero_iff hm _ _ hp (⟨x, hxZ⟩ : S.Z)).2 ⟨y, hy⟩)
    · rintro ⟨z, hzker, rfl⟩
      have hz0 : φZ z = 0 := LinearMap.mem_ker.mp hzker
      obtain ⟨y, hy⟩ := (K.moduleCatHomologyClass_eq_zero_iff hm _ _ hp z).1 hz0
      exact ⟨z.2, y, hy⟩
  have hN_fg : N.FG := by
    rw [hN_eq]
    exact hker_fg.map S.Z.subtype
  obtain ⟨m₁, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN_fg
  have hvN (i : Fin m₁) : v i ∈ N := hv ▸ Submodule.subset_span ⟨i, rfl⟩
  choose y hy using fun i ↦ (hvN i).2
  obtain ⟨m₂, c, hc, hcgen⟩ :=
    K.exists_fin_moduleCat_cycles_generating hKnext (ChainComplex.prev ℕ (k + 1))
  refine ⟨{ ι := Fin m₁ ⊕ Fin m₂
            δ := Fintype.linearCombination R (Sum.elim v 0)
            g := Fintype.linearCombination R (Sum.elim y c)
            range_le := ?_
            comm := fun a ↦ ?_
            mem_range := fun z hz y' hy' ↦ ?_
            surj := fun x hx ↦ ?_ }⟩
  · rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · exact (hvN i).1
    · exact S.Z.zero_mem
  · simp [Fintype.linearCombination_apply, Fintype.sum_sum_type, map_sum, map_smul, hc, ← hy]
  · have hz' : z ∈ Submodule.span R (Set.range v) := hv ▸ ⟨hz, y', hy'⟩
    rw [Fintype.range_linearCombination]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) hz'
  · obtain ⟨r, y', hy'⟩ := hcgen x (K.d_apply_eq_zero_of_d_next_apply_eq_zero (by simp) hx)
    refine ⟨Sum.elim 0 r, ?_, y', ?_⟩
    · simp [Fintype.linearCombination_apply, Fintype.sum_sum_type]
    · simpa [Fintype.linearCombination_apply, Fintype.sum_sum_type] using hy'

private noncomputable def Stage.extension {k : ℕ} (S : Stage K k)
    (hKk : Module.IsCoherent R (K.homology k))
    (hKnext : Module.Finite R (K.homology (k + 1))) : S.Extension :=
  Classical.choice (S.nonempty_extension hKk hKnext)

variable (K)

private noncomputable def stageZero (hK : Module.Finite R (K.homology 0)) : Stage K 0 where
  ι := Fin (K.exists_fin_moduleCat_cycles_generating hK (ChainComplex.prev ℕ 0)).choose
  g := Fintype.linearCombination R
    (K.exists_fin_moduleCat_cycles_generating hK (ChainComplex.prev ℕ 0)).choose_spec.choose
  Z := ⊤
  cohZ := by
    have _ : Module.IsCoherent R
        (Fin (K.exists_fin_moduleCat_cycles_generating hK (ChainComplex.prev ℕ 0)).choose → R) :=
      TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
    exact Module.IsCoherent.of_equiv (Submodule.topEquiv (R := R)).symm
  cycles_g _ _ l := by
    have hrel : ¬ (ComplexShape.down ℕ).Rel 0 l := by simp [ComplexShape.down]
    rw [K.shape 0 l hrel]
    rfl
  surj x hx := by
    obtain ⟨r, y, hy⟩ := (K.exists_fin_moduleCat_cycles_generating hK
      (ChainComplex.prev ℕ 0)).choose_spec.choose_spec.2 x hx
    exact ⟨r, Submodule.mem_top, y, by rwa [Fintype.linearCombination_apply]⟩

variable (hK : ∀ k, Module.IsCoherent R (K.homology k))

include hK in
omit [TauCeti.IsCoherentRing R] in
private lemma finite_homology (k : ℕ) : Module.Finite R (K.homology k) :=
  (hK k).toFinite

private noncomputable def stage : (k : ℕ) → Stage K k
  | 0 => stageZero K (finite_homology K hK 0)
  | k + 1 => ((stage k).extension (hK k) (finite_homology K hK (k + 1))).toStage

private lemma stage_zero_Z : (stage K hK 0).Z = ⊤ := rfl

private lemma stage_succ_g (k : ℕ) :
    (stage K hK (k + 1)).g =
      ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).g := rfl

private lemma stage_succ_Z (k : ℕ) :
    (stage K hK (k + 1)).Z =
      LinearMap.ker ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).δ := rfl

private noncomputable abbrev resolution : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of R ((stage K hK k).ι → R))
    (fun k ↦ ModuleCat.ofHom ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).δ)
    (fun k ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ LinearMap.mem_ker.1 <|
      ((stage K hK (k + 1)).extension (hK (k + 1))
        (finite_homology K hK (k + 1 + 1))).range_le ⟨z, rfl⟩)

private lemma resolution_d_apply (k : ℕ) (z : (resolution K hK).X (k + 1)) :
    (resolution K hK).d (k + 1) k z =
      ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).δ z := by
  simp only [resolution, ChainComplex.of_d]
  exact ModuleCat.ofHom_apply _ z

private noncomputable def toComplex : resolution K hK ⟶ K where
  f k := ModuleCat.ofHom (stage K hK k).g
  comm' := by
    rintro _ k rfl
    ext z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [stage_succ_g, resolution_d_apply]
    exact ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).comm z

private lemma mem_Z_iff (k : ℕ) (z : (stage K hK k).ι → R) :
    z ∈ (stage K hK k).Z ↔ (resolution K hK).d k ((ComplexShape.down ℕ).next k) z = 0 := by
  cases k with
  | zero =>
    rw [stage_zero_Z, (resolution K hK).shape 0 _ (by simp)]
    simp
  | succ k =>
    have h : (ComplexShape.down ℕ).next (k + 1) = k := by simp
    rw [stage_succ_Z, h, resolution_d_apply]
    exact LinearMap.mem_ker
      (f := ((stage K hK k).extension (hK k) (finite_homology K hK (k + 1))).δ)

private lemma quasiIsoAt_toComplex (k : ℕ) : QuasiIsoAt (toComplex K hK) k := by
  set L := resolution K hK
  set φ := toComplex K hK
  set E := (stage K hK k).extension (hK k) (finite_homology K hK (k + 1))
  set m := (ComplexShape.down ℕ).next k
  have hm : (ComplexShape.down ℕ).next k = m := rfl
  have hp : (ComplexShape.down ℕ).prev k = k + 1 := ChainComplex.prev ℕ k
  let cL := L.moduleCatHomologyClass hm (LinearMap.ker (L.d k m).hom).subtype
    fun z ↦ LinearMap.mem_ker.1 z.2
  let cK := K.moduleCatHomologyClass hm (LinearMap.ker (K.d k m).hom).subtype
    fun z ↦ LinearMap.mem_ker.1 z.2
  let φZ := (φ.f k).hom.restrict fun x (hx : x ∈ LinearMap.ker (L.d k m).hom) ↦
    LinearMap.mem_ker.2 (φ.d_apply_eq_zero_of_d_apply_eq_zero k m x hx)
  have hnat (z) : HomologicalComplex.homologyMap φ k (cL z) = cK (φZ z) :=
    HomologicalComplex.homologyMap_moduleCatHomologyClass hm _ _ φ _ _ φZ (fun _ ↦ rfl) z
  have hLsurj : Function.Surjective cL :=
    L.moduleCatHomologyClass_surjective hm _ _ fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have hKsurj : Function.Surjective cK :=
    K.moduleCatHomologyClass_surjective hm _ _ fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ k).hom).2 fun h hh ↦ ?_,
    fun h ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hLsurj h
    obtain ⟨y, hy⟩ := (K.moduleCatHomologyClass_eq_zero_iff hm _ _ hp _).1 ((hnat z).symm.trans hh)
    obtain ⟨w, hw⟩ := E.mem_range z.1 ((mem_Z_iff K hK k z.1).2 z.2) y hy
    exact (L.moduleCatHomologyClass_eq_zero_iff hm _ _ hp _).2
      ⟨w, (resolution_d_apply K hK k w).trans hw⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := hKsurj h
    have hx' : ∀ l, K.d k l x = 0 :=
      K.d_apply_eq_zero_of_d_next_apply_eq_zero hm (LinearMap.mem_ker.1 hx)
    obtain ⟨z, hz, y, hy⟩ := (stage K hK k).surj x hx'
    refine ⟨cL ⟨z, (mem_Z_iff K hK k z).1 hz⟩, ?_⟩
    rw [hnat, eq_comm, ← sub_eq_zero, ← map_sub]
    exact (K.moduleCatHomologyClass_eq_zero_iff hm _ _ hp _).2 ⟨y, eq_sub_of_add_eq' hy⟩

/-- Coherent-ring generalization of `ChainComplex.exists_quasiIso_finite_free`: over any coherent
commutative ring `R`, a chain complex of `R`-modules with coherent homology admits a
quasi-isomorphism from a chain complex of finitely generated free `R`-modules. -/
theorem exists_quasiIso_finite_free_chain (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hK : ∀ k, Module.IsCoherent R (K.homology k)) :
    ∃ (L : ChainComplex (ModuleCat.{u} R) ℕ) (φ : L ⟶ K), QuasiIso φ ∧
      ∀ k, Module.Free R (L.X k) ∧ Module.Finite R (L.X k) := by
  refine ⟨resolution K hK, toComplex K hK, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [quasiIso_iff]
    exact quasiIsoAt_toComplex K hK
  · exact inferInstanceAs (Module.Free R ((stage K hK k).ι → R))
  · exact inferInstanceAs (Module.Finite R ((stage K hK k).ι → R))

/-- Coherent-ring generalization of `CochainComplex.exists_quasiIso_finite_free`: over any
coherent commutative ring `R`, a bounded-above cochain complex of `R`-modules with coherent
cohomology receives a quasi-isomorphism from a cochain complex of finite free `R`-modules with the
same upper bound. -/
theorem exists_quasiIso_finite_free (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) [K.IsLE n] (hK : ∀ i, Module.IsCoherent R (K.homology i)) :
    ∃ (L : CochainComplex (ModuleCat.{u} R) ℤ) (φ : L ⟶ K), L.IsStrictlyLE n ∧ QuasiIso φ ∧
      ∀ i, Module.Free R (L.X i) ∧ Module.Finite R (L.X i) := by
  set e := ComplexShape.embeddingUpIntLE n
  have hK' (k : ℕ) : Module.IsCoherent R ((K.truncLE' e).homology k) :=
    have _ := hK (e.f k)
    Module.IsCoherent.of_equiv (((K.truncLE' e).extendHomologyIso e rfl).symm ≪≫
      homologyMapIso (K.truncLEIso e).symm _ ≪≫
      asIso (homologyMap (HomologicalComplex.ιTruncLE K e) (e.f k))).toLinearEquiv.symm
  obtain ⟨L, ψ, hψ, hL⟩ := exists_quasiIso_finite_free_chain _ hK'
  have : QuasiIso (HomologicalComplex.ιTruncLE K e) :=
    (quasiIso_ιTruncLE_iff_isSupported K e).2 inferInstance
  refine ⟨L.extend e,
    extendMap ψ e ≫ (K.truncLEIso e).inv ≫ HomologicalComplex.ιTruncLE K e,
    inferInstance, inferInstance, fun i ↦ ?_⟩
  by_cases hi : ∃ k, e.f k = i
  · obtain ⟨k, hk⟩ := hi
    obtain ⟨_, _⟩ := hL k
    let f := (L.extendXIso e hk).toLinearEquiv
    exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩
  · have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e i (by simpa using hi))
    exact ⟨inferInstance, inferInstance⟩

end CoherentChain

section ValuationMumford

/-- **Valuation-domain Mumford resolution**: over any commutative valuation domain `R`, every
bounded complex `K` of flat `R`-modules concentrated in degrees `[a, b]` with coherent cohomology
is quasi-isomorphic, compatibly with every base change `R →+* S`, to a bounded complex `P` of
finitely generated projective `R`-modules concentrated in `[a, b]`. -/
theorem exists_quasiIso_finite_projective {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hflat : ∀ i, Module.Flat R (K.X i)) (hK : ∀ i, Module.IsCoherent R (K.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (ψ : P ⟶ K), P.IsStrictlyGE a ∧
      P.IsStrictlyLE b ∧ (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      QuasiIso ψ ∧ ∀ (S : Type v) [CommRing S] (f : R →+* S),
        QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ) := by
  have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  have _ : IsLocalRing R := ValuationRing.isLocalRing R
  obtain ⟨L, g, _, _, hL⟩ := exists_quasiIso_finite_free K b hK
  let P := L.truncGE a
  let ψ : P ⟶ K := CochainComplex.truncGEMap g a ≫ inv (CochainComplex.πTruncGE K a)
  have _ : QuasiIso (CochainComplex.truncGEMap g a) :=
    (CochainComplex.quasiIso_truncGEMap_iff g a).2 fun i _ ↦ inferInstance
  have hfree (i : ℤ) (hi : a < i) : Module.Free R (P.X i) ∧ Module.Finite R (P.X i) :=
    have _ := (hL i).1
    have _ := (hL i).2
    let e := (L.truncGEXIso a i).toLinearEquiv
    ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  have hproj (i : ℤ) : Module.Finite R (P.X i) ∧ Module.Projective R (P.X i) := by
    rcases lt_trichotomy a i with h | rfl | h
    · obtain ⟨_, _⟩ := hfree i h
      exact ⟨inferInstance, inferInstance⟩
    · have _ := (hL a).2
      have _ : Module.Finite R (P.X a) := Module.Finite.of_surjective
        (L.pOpcycles a ≫ (L.truncGEXIsoOpcycles a).inv).hom
        ((ModuleCat.epi_iff_surjective _).1 inferInstance)
      have _ : Module.Flat R (P.X a) :=
        CochainComplex.flat_X_of_quasiIso ψ a b
          (fun i hi ↦ have _ := (hfree i hi).1; inferInstance) hflat
      have _ : Module.Free R (P.X a) := Module.free_of_flat_of_isLocalRing
      exact ⟨inferInstance, inferInstance⟩
    · have _ := ModuleCat.subsingleton_of_isZero (P.isZero_of_isStrictlyGE a i)
      exact ⟨inferInstance, inferInstance⟩
  refine ⟨P, ψ, inferInstance, inferInstance, hproj, inferInstance,
    fun S _ f ↦ CochainComplex.quasiIso_mapHomologicalComplex_extendScalars_map f ψ b
      (fun i ↦ have _ := (hproj i).2; inferInstance) hflat⟩

end ValuationMumford

end AlgebraicGeometry.CoherentMumford
