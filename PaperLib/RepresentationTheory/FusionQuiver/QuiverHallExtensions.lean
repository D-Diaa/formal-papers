module

public import PaperLib.RepresentationTheory.FusionQuiver.QuiverHallStability
public import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Basic

import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Classification

/-!
# Nontrivial $A_2$ Arrow Extensions and Simple Product Formulas in Hall Algebras

Develops the nontrivial $A_2$ extension representation `HallAlgebra.a2Ext`, its isomorphism class
`HallAlgebra.a2ExtIsoClass`, the product formulas `HallAlgebra.twistedHallBasis_simple_mul_unique`
and `HallAlgebra.twistedHallBasis_simple_mul_of_isEmpty`, and the direct-sum classes
`HallAlgebra.a2BiprodLeftZeroClass`, `HallAlgebra.a2BiprodLeftOneClass`,
`HallAlgebra.a2BiprodRightZeroClass`, and `HallAlgebra.a2BiprodRightOneClass`.

All declarations are proved under standard Lean axioms.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators ZeroObject

namespace HallAlgebra
universe u v w t

section ArrowExtensions
variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

/-- Arrow extensions of pointwise finite-dimensional representations remain pointwise
finite-dimensional. -/
theorem isFinDim_arrowExtension {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) (c : QuiverRep.HomArrow M N) :
    IsFinDim k Q (QuiverRep.arrowExtension M N c) :=
  (IsFinDim.isExtensionClosed k Q).prop_X₂
    ((ExactStructure.abelian_conflation _).mpr (QuiverRep.arrowExtensionComplex_shortExact M N c))
    hN hM

/-- Every nonzero Hall number `F^L_{M, N}` is realized by an arrow extension of `M₀` by `N₀`. -/
theorem exists_arrowExtension_of_quiverHallCount_pos
    {M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q} {M₀ N₀ : QuiverRep.{u, v, w, t} k Q}
    (hM₀ : IsFinDim k Q M₀) (hN₀ : IsFinDim k Q N₀) (hM : FinDimQuiverIsoClass.isoClassOf hM₀ = M)
    (hN : FinDimQuiverIsoClass.isoClassOf hN₀ = N) (h : 0 < quiverHallCount M N L) :
    ∃ c : QuiverRep.HomArrow M₀ N₀,
      L = FinDimQuiverIsoClass.isoClassOf (isFinDim_arrowExtension hM₀ hN₀ c) := by
  obtain ⟨eM⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hM₀).mp hM.symm
  obtain ⟨eN⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hN₀).mp hN.symm
  rw [quiverHallCount_def] at h
  obtain ⟨X, ⟨eQ⟩, ⟨eS⟩⟩ := (Nat.card_pos_iff.mp h).1
  let S := ShortComplex.mk ((eN.symm ≪≫ eS.symm).hom ≫ X.ι) (X.mkQ ≫ (eQ ≪≫ eM).hom) (by simp)
  have hS : S.ShortExact := (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
    (eN.symm ≪≫ eS.symm) (Iso.refl L.repOf) (eQ ≪≫ eM).symm (by simp [S]) (by simp [S]))).mpr
    X.shortExact_quotient
  obtain ⟨c, e, _, _⟩ := QuiverRep.exists_arrowExtension_iso_fixing_ends hS
  exact ⟨c, (FinDimQuiverIsoClass.eq_isoClassOf_iff _).mpr ⟨e.symm⟩⟩

private def splittingIsoBiprod {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {S : ShortComplex C} (s : S.Splitting) : S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
  ⟨biprod.lift s.r S.g, biprod.desc S.f s.s, by simp [s.id],
    by ext <;> simp [s.f_r, s.s_g, s.s_r, S.zero]⟩

private lemma repOf_iso {M : QuiverRep.{u, v, w, u} k Q} {hM : IsFinDim k Q M}
    {C : FinDimQuiverIsoClass.{u, v, w, u} k Q} (h : C = FinDimQuiverIsoClass.isoClassOf hM) :
    Nonempty (C.repOf ≅ M) :=
  h ▸ FinDimQuiverIsoClass.nonempty_repOf_isoClassOf_iso hM

private lemma subsingleton_of_isZero_module {M : ModuleCat.{t, u} k} (h : IsZero M) :
    Subsingleton M :=
  ⟨fun x y ↦ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 M) 0)) x).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 M) 0)) y).symm⟩

private lemma dimVector_toQuiverRep_apply {M : QuiverRep.{u, v, w, t} k Q} (X : QuiverSubrep M)
    (a : Q) : dimVector X.toQuiverRep a = Module.finrank k (X.toSubmodule a) :=
  (dimVector_apply _ a).trans (LinearEquiv.finrank_eq (eqToIso (X.toQuiverRep_obj a)).toLinearEquiv)

private lemma dimVector_quotientRep_apply {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M)
    (X : QuiverSubrep M) (a : Q) :
    dimVector X.quotientRep a = dimVector M a - Module.finrank k (X.toSubmodule a) := by
  have : FiniteDimensional k (M.obj ((Paths.of Q).obj a)) := isFinDim_iff.mp hM _
  have h := X.dimVector_eq_add_quotientRep a; rw [dimVector_toQuiverRep_apply] at h; omega

private lemma iso_of_map_eq_zero_of_dimVector_eq {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (hm : ∀ {a b : Q} (e : a ⟶ b), M.map e.toPath = 0)
    (hn : ∀ {a b : Q} (e : a ⟶ b), N.map e.toPath = 0)
    (hdim : ∀ a : Q, dimVector M a = dimVector N a) : Nonempty (M ≅ N) := by
  have _ (a : Q) : FiniteDimensional k (M.obj a) := isFinDim_iff.mp hM _
  have _ (a : Q) : FiniteDimensional k (N.obj a) := isFinDim_iff.mp hN _
  let φ (a : Q) : M.obj a ≃ₗ[k] N.obj a := LinearEquiv.ofFinrankEq _ _
    ((dimVector_apply M a).symm.trans ((hdim a).trans (dimVector_apply N a)))
  exact ⟨Paths.liftNatIso (fun a ↦ (φ a).toModuleIso) fun {a b} e ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      have h1 : (M.map e.toPath).hom x = 0 := by rw [hm e]; rfl
      have h2 : (N.map e.toPath).hom ((φ a) x) = 0 := by rw [hn e]; rfl
      change ((φ b).toModuleIso.hom).hom ((M.map e.toPath).hom x) =
        (N.map e.toPath).hom (((φ a).toModuleIso.hom).hom x)
      rw [h1, map_zero]; exact h2.symm⟩

private lemma quotientRep_map_toPath_eq_zero {L : QuiverRep.{u, v, w, t} k Q}
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0) (X : QuiverSubrep L)
    {a b : Q} (e : a ⟶ b) : X.quotientRep.map e.toPath = 0 := by
  rw [X.quotientRep_map_toPath]; refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hy : (L.map e.toPath).hom y = 0 := by rw [hzero e]; rfl
  change Submodule.Quotient.mk ((L.map e.toPath).hom y) = (0 : L.obj b ⧸ X.toSubmodule b)
  rw [hy]; exact Submodule.Quotient.mk_zero _

private lemma toQuiverRep_map_toPath_eq_zero {L : QuiverRep.{u, v, w, t} k Q}
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0) (X : QuiverSubrep L)
    {a b : Q} (e : a ⟶ b) : X.toQuiverRep.map e.toPath = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    (X.coe_toQuiverRep_map_apply e.toPath x).trans (by rw [hzero e]; rfl)

private lemma homArrow_subsingleton_of_dimVector {M N : QuiverRep.{u, v, w, u} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (h : ∀ {a b : Q}, (a ⟶ b) → dimVector M a = 0 ∨ dimVector N b = 0) :
    Subsingleton (M.HomArrow N) :=
  ⟨fun _ _ ↦ funext fun a ↦ funext fun b ↦ funext fun e ↦ LinearMap.ext fun x ↦ by
    have _ := isFinDim_iff.mp hM ((Paths.of Q).obj a)
    have _ := isFinDim_iff.mp hN ((Paths.of Q).obj b)
    rcases h e with ha | hb
    · have hs : Subsingleton (M.obj ((Paths.of Q).obj a)) :=
        (Module.finrank_zero_iff (R := k)).mp ((dimVector_apply M a).symm.trans ha)
      have hx : x = 0 := hs.elim x 0; rw [hx, map_zero, map_zero]
    · exact ((Module.finrank_zero_iff (R := k)).mp ((dimVector_apply N b).symm.trans hb)).elim _ _⟩

private lemma isEmpty_iso_of_map_eq_zero_of_ne_zero {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : ∀ {a b : Q} (e : a ⟶ b), M.map e.toPath = 0) {a b : Q} (e : a ⟶ b)
    (hN : N.map e.toPath ≠ 0) : IsEmpty (M ≅ N) :=
  ⟨fun iso ↦ hN <| by
    have hnat : iso.hom.app a ≫ N.map e.toPath = M.map e.toPath ≫ iso.hom.app b :=
      (iso.hom.naturality e.toPath).symm
    have hcomp : iso.inv.app a ≫ iso.hom.app a = 𝟙 (N.obj a) :=
      NatTrans.congr_app iso.inv_hom_id ((Paths.of Q).obj a)
    calc N.map e.toPath
        = 𝟙 (N.obj a) ≫ N.map e.toPath := (Category.id_comp _).symm
      _ = (iso.inv.app a ≫ iso.hom.app a) ≫ N.map e.toPath := by rw [hcomp]
      _ = iso.inv.app a ≫ (iso.hom.app a ≫ N.map e.toPath) := Category.assoc _ _ _
      _ = iso.inv.app a ≫ (M.map e.toPath ≫ iso.hom.app b) := by rw [hnat]
      _ = 0 := by rw [hM e, zero_comp, comp_zero]⟩

private lemma quiverHallCount_eq_zero_of_homArrow_subsingleton
    {M N : FinDimQuiverIsoClass.{u, v, w, u} k Q} (hs : Subsingleton (M.repOf.HomArrow N.repOf))
    {L : FinDimQuiverIsoClass.{u, v, w, u} k Q}
    (hL : L ≠ FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod N.repOf_isFinDim M.repOf_isFinDim)) : quiverHallCount M N L = 0 := by
  by_contra h0
  obtain ⟨c, rfl⟩ := exists_arrowExtension_of_quiverHallCount_pos M.repOf_isFinDim
    N.repOf_isFinDim M.isoClassOf_repOf N.isoClassOf_repOf (Nat.pos_of_ne_zero h0)
  rw [Subsingleton.elim c 0] at hL
  obtain ⟨sp⟩ := (M.repOf.nonempty_splitting_arrowExtensionComplex_iff N.repOf 0).mpr ⟨0, by simp⟩
  exact hL ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨splittingIsoBiprod sp⟩)

private lemma eulerForm_single_single_natCast [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] (i j : Q) :
    eulerForm Q (natCastDimVecHom Q (Pi.single i 1)) (natCastDimVecHom Q (Pi.single j 1)) =
      (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
  have cs (a : Q) : natCastDimVecHom Q (Pi.single a 1) = Pi.single a (1 : ℤ) := by
    ext x; rcases eq_or_ne x a with rfl | hx <;> simp [*]
  rw [cs i, cs j, eulerForm_single_single Q i j]

private def repApp {A B : QuiverRep.{u, v, w, u} k Q} (f : A ⟶ B) (a : Q) :
    QuiverRep.vertexSpace k Q A a →ₗ[k] QuiverRep.vertexSpace k Q B a := (f.app a).hom

private def srGen (i : Q) : QuiverRep.vertexSpace k Q (simpleRep k Q i) i := simpleRepGenerator k i

private def srCoord (i : Q) : QuiverRep.vertexSpace k Q (simpleRep k Q i) i ≃ₗ[k] k :=
  simpleRepSelfEquiv k i

@[simp] private lemma srCoord_srGen (i : Q) : srCoord (k := k) i (srGen i) = 1 :=
  simpleRepSelfEquiv_apply_generator k i

private lemma srGen_ne_zero (i : Q) : srGen (k := k) (Q := Q) i ≠ 0 :=
  simpleRepGenerator_ne_zero k i

private lemma exists_eq_smul_srGen {i : Q}
    (x : QuiverRep.vertexSpace k Q (simpleRep k Q i) i) : ∃ s : k, x = s • srGen i :=
  exists_eq_smul_simpleRepGenerator k x

private lemma sr_eq_zero_of_ne {a i : Q} (h : a ≠ i)
    (x : QuiverRep.vertexSpace k Q (simpleRep k Q i) a) : x = 0 :=
  (subsingleton_of_isZero_module (isZero_simpleRep_obj h)).elim x 0

private def arrowExtensionMapIso {M₁ M₂ N₁ N₂ : QuiverRep.{u, v, w, u} k Q}
    (eM : M₁ ≅ M₂) (eN : N₁ ≅ N₂) (c₁ : M₁.HomArrow N₁) (c₂ : M₂.HomArrow N₂)
    (hc : ∀ {a b : Q} (e : a ⟶ b), (repApp eN.hom b).comp (c₁ a b e) =
      (c₂ a b e).comp (repApp eM.hom a)) :
    QuiverRep.arrowExtension M₁ N₁ c₁ ≅ QuiverRep.arrowExtension M₂ N₂ c₂ :=
  let φ (a : Q) : (QuiverRep.arrowExtension M₁ N₁ c₁).obj a ≅
      (QuiverRep.arrowExtension M₂ N₂ c₂).obj a :=
    (eqToIso (QuiverRep.arrowExtension_obj M₁ N₁ c₁ a)).trans <|
      (LinearEquiv.prodCongr (eN.app a).toLinearEquiv
        (eM.app a).toLinearEquiv).toModuleIso.trans
        (eqToIso (QuiverRep.arrowExtension_obj M₂ N₂ c₂ a)).symm
  Paths.liftNatIso φ fun {a b} e ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    rcases (x : QuiverRep.vertexSpace k Q N₁ a × QuiverRep.vertexSpace k Q M₁ a) with ⟨y, z⟩
    have h1 : repApp eN.hom b (QuiverRep.mapₗ k Q N₁ e.toPath y) =
        QuiverRep.mapₗ k Q N₂ e.toPath (repApp eN.hom a y) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eN.hom.naturality e.toPath)) y
    have h2 : repApp eM.hom b (QuiverRep.mapₗ k Q M₁ e.toPath z) =
        QuiverRep.mapₗ k Q M₂ e.toPath (repApp eM.hom a z) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eM.hom.naturality e.toPath)) z
    have h3 : repApp eN.hom b (c₁ a b e z) = c₂ a b e (repApp eM.hom a z) :=
      LinearMap.congr_fun (hc e) z
    have hm1 := QuiverRep.arrowExtension_map_toPath M₁ N₁ c₁ e (y, z)
    have hm2 := QuiverRep.arrowExtension_map_toPath M₂ N₂ c₂ e
      (repApp eN.hom a y, repApp eM.hom a z)
    change (repApp eN.hom b (((QuiverRep.arrowExtension M₁ N₁ c₁).map e.toPath).hom (y, z)).1,
      repApp eM.hom b (((QuiverRep.arrowExtension M₁ N₁ c₁).map e.toPath).hom (y, z)).2) =
      (((QuiverRep.arrowExtension M₂ N₂ c₂).map e.toPath).hom
        (repApp eN.hom a y, repApp eM.hom a z))
    rw [hm1, hm2]
    exact Prod.ext (by rw [map_add, h1, h3]) h2

private lemma quiverHallCount_arrowExtension_of_disjoint
    {M N : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (hdisj : ∀ a : Q, dimVector M a = 0 ∨ dimVector N a = 0) (c : M.HomArrow N) :
    quiverHallCount (FinDimQuiverIsoClass.isoClassOf hM) (FinDimQuiverIsoClass.isoClassOf hN)
      (FinDimQuiverIsoClass.isoClassOf (isFinDim_arrowExtension hM hN c)) = 1 := by
  rw [quiverHallCount_eq_natCard hM hN (isFinDim_arrowExtension hM hN c) rfl rfl rfl]
  let f := QuiverRep.arrowExtensionInl M N c
  let g := QuiverRep.arrowExtensionSnd M N c
  let X₀ := QuiverRep.imSubrep f
  have hS := QuiverRep.arrowExtensionComplex_shortExact M N c
  have _ : Mono f := hS.mono_f; have _ : Epi g := hS.epi_g
  have hkerBot : QuiverRep.kerSubrep f = ⊥ := (QuiverRep.mono_iff_kerSubrep_eq_bot f).mp hS.mono_f
  have himTop : QuiverRep.imSubrep g = ⊤ := (QuiverRep.epi_iff_imSubrep_eq_top g).mp hS.epi_g
  have : IsIso (⊥ : QuiverSubrep N).mkQ :=
    (⊥ : QuiverSubrep N).shortExact_quotient.isIso_g_iff.mpr (QuiverSubrep.isZero_toQuiverRep rfl)
  have : IsIso (⊤ : QuiverSubrep M).ι := (QuiverSubrep.isIso_ι_iff _).mpr rfl
  have hxker : X₀ = QuiverRep.kerSubrep g := by
    ext a z
    rw [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker, QuiverRep.toSubmodule_imSubrep,
      LinearMap.mem_range]
    rcases (z : QuiverRep.vertexSpace k Q N a × QuiverRep.vertexSpace k Q M a) with ⟨z₁, z₂⟩
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hfg := congrArg (fun φ : N ⟶ M ↦ (φ.app ((Paths.of Q).obj a)).hom y)
        (M.arrowExtensionComplex N c).zero
      exact (congrArg (g.app ((Paths.of Q).obj a)).hom hy.symm).trans hfg
    · have hz2 : z₂ = 0 := (QuiverRep.arrowExtensionSnd_app_apply M N c a (z₁, z₂)).symm.trans hz
      exact ⟨z₁, (QuiverRep.arrowExtensionInl_app_apply M N c a z₁).trans (Prod.ext rfl hz2.symm)⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨subrep_unique_of_disjoint
    (isFinDim_arrowExtension hM hN c) hdisj, ⟨X₀,
    ⟨(by rw [hxker] : X₀.quotientRep ≅ (QuiverRep.kerSubrep g).quotientRep) ≪≫
      QuiverRep.quotientKerIsoIm g ≪≫ (by rw [himTop]) ≪≫ asIso (⊤ : QuiverSubrep M).ι⟩,
    ⟨(QuiverRep.quotientKerIsoIm f).symm ≪≫ (by rw [hkerBot]) ≪≫
      (asIso (⊥ : QuiverSubrep N).mkQ).symm⟩⟩⟩

private lemma quiverHallCount_disjoint_two_classes
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)]
    {M N E₁ : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (hE₁ : IsFinDim k Q E₁) (hdisj : ∀ a : Q, dimVector M a = 0 ∨ dimVector N a = 0)
    (c₁ : M.HomArrow N) (he₁ : QuiverRep.arrowExtension M N c₁ ≅ E₁)
    (hclass : ∀ c : M.HomArrow N, c ≠ 0 → Nonempty (QuiverRep.arrowExtension M N c ≅ E₁))
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (FinDimQuiverIsoClass.isoClassOf hM) (FinDimQuiverIsoClass.isoClassOf hN) L =
      if L = FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod hM hN) ∨
        L = FinDimQuiverIsoClass.isoClassOf hE₁ then 1 else 0 := by
  classical
  have h0iso : QuiverRep.arrowExtension M N 0 ≅ M ⊞ N :=
    (splittingIsoBiprod ((M.nonempty_splitting_arrowExtensionComplex_iff N 0).mpr
      ⟨0, by simp⟩).some).trans (biprod.braiding _ _)
  split_ifs with hL
  · rcases hL with rfl | rfl
    · rw [← quiverHallCount_arrowExtension_of_disjoint hM hN hdisj 0]
      exact congrArg _ ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨h0iso.symm⟩)
    · rw [← quiverHallCount_arrowExtension_of_disjoint hM hN hdisj c₁]
      exact congrArg _ ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨he₁.symm⟩)
  · by_contra h0
    obtain ⟨c, rfl⟩ := exists_arrowExtension_of_quiverHallCount_pos hM hN rfl rfl
      (Nat.pos_of_ne_zero h0)
    by_cases hc : c = 0
    · exact hL (.inl ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨hc ▸ h0iso⟩))
    · exact hL (.inr ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr (hclass c hc)))

/-- Canonical nonzero arrow-extension cocycle from `S_i` to `S_j` along a unique arrow `i ⟶ j`. -/
def a2ArrowCoeff (i j : Q) [Unique (i ⟶ j)] :
    (simpleRep k Q i).HomArrow (simpleRep k Q j) := by
  classical
  intro a b _
  by_cases ha : a = i
  · subst ha; by_cases hb : b = j
    · subst hb; exact (srCoord a).toLinearMap.smulRight (srGen b)
    · exact 0
  · exact 0

/-- Evaluation of `a2ArrowCoeff` on the unique arrow `i ⟶ j`. -/
@[simp] theorem a2ArrowCoeff_apply (i j : Q) [Unique (i ⟶ j)] (e : i ⟶ j)
    (x : QuiverRep.vertexSpace k Q (simpleRep k Q i) i) :
    a2ArrowCoeff i j i j e x = simpleRepSelfEquiv k i x • simpleRepGenerator k j := by
  classical
  simp [a2ArrowCoeff, srCoord, srGen]; rfl

private lemma a2ArrowCoeff_apply' (i j : Q) [Unique (i ⟶ j)] (e : i ⟶ j)
    (x : QuiverRep.vertexSpace k Q (simpleRep k Q i) i) :
    a2ArrowCoeff i j i j e x = srCoord i x • srGen j := a2ArrowCoeff_apply i j e x

/-- Canonical indecomposable extension `E_{ij}` of `S_i` by `S_j` along `i ⟶ j`. -/
@[expose] def a2Ext (i j : Q) [Unique (i ⟶ j)] : QuiverRep.{u, v, w, u} k Q :=
  QuiverRep.arrowExtension (simpleRep k Q i) (simpleRep k Q j) (a2ArrowCoeff i j)

/-- Definitional unfolding of `HallAlgebra.a2Ext`. -/
theorem a2Ext_def (i j : Q) [Unique (i ⟶ j)] : a2Ext (k := k) i j =
    QuiverRep.arrowExtension (simpleRep k Q i) (simpleRep k Q j) (a2ArrowCoeff i j) := (rfl)

/-- Finite-dimensionality of `a2Ext i j`. -/
theorem isFinDim_a2Ext (i j : Q) [Unique (i ⟶ j)] : IsFinDim k Q (a2Ext (k := k) i j) :=
  isFinDim_arrowExtension (isFinDim_simpleRep i) (isFinDim_simpleRep j) _

/-- Isomorphism class `[E_{ij}]` of the nontrivial extension `S_j ↪ E_{ij} ↠ S_i`. -/
def a2ExtIsoClass (i j : Q) [Unique (i ⟶ j)] : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf (isFinDim_a2Ext i j)

/-- Definitional unfolding of `HallAlgebra.a2ExtIsoClass`. -/
theorem a2ExtIsoClass_def (i j : Q) [Unique (i ⟶ j)] : a2ExtIsoClass (k := k) i j =
    FinDimQuiverIsoClass.isoClassOf (isFinDim_a2Ext i j) := (rfl)

/-- Dimension vector of `simpleBiprodIsoClass i j`. -/
@[simp] theorem dimVec_simpleBiprodIsoClass [DecidableEq Q] (i j : Q) :
    (simpleBiprodIsoClass (k := k) i j).dimVec = Pi.single i 1 + Pi.single j 1 := by
  rw [simpleBiprodIsoClass_def, FinDimQuiverIsoClass.dimVec_isoClassOf,
    dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i) (finiteDimensional_simpleRep_obj j),
    dimVector_simpleRep, dimVector_simpleRep]

/-- Dimension vector of `a2ExtIsoClass i j`. -/
@[simp] theorem dimVec_a2ExtIsoClass [DecidableEq Q] (i j : Q) [Unique (i ⟶ j)] :
    (a2ExtIsoClass (k := k) i j).dimVec = Pi.single i 1 + Pi.single j 1 := by
  rw [a2ExtIsoClass_def, FinDimQuiverIsoClass.dimVec_isoClassOf, a2Ext_def]
  have h := dimVector_add_of_shortExact
    (QuiverRep.arrowExtensionComplex_shortExact (simpleRep k Q i) (simpleRep k Q j)
      (a2ArrowCoeff i j)) (finiteDimensional_simpleRep_obj j) (finiteDimensional_simpleRep_obj i)
  rw [QuiverRep.arrowExtensionComplex_X₂, QuiverRep.arrowExtensionComplex_X₁,
    QuiverRep.arrowExtensionComplex_X₃, dimVector_simpleRep, dimVector_simpleRep, add_comm] at h
  exact h

private lemma a2Ext_map_default_ne_zero (i j : Q) [Unique (i ⟶ j)] :
    (a2Ext (k := k) i j).map (default : i ⟶ j).toPath ≠ 0 := fun h0 ↦ by
  let x₀ : QuiverRep.vertexSpace k Q (simpleRep k Q j) i ×
      QuiverRep.vertexSpace k Q (simpleRep k Q i) i := (0, srGen i)
  have h1 : ((QuiverRep.arrowExtension (simpleRep k Q i) (simpleRep k Q j)
      (a2ArrowCoeff i j)).map (default : i ⟶ j).toPath).hom x₀ = 0 := by
    change ((a2Ext (k := k) i j).map (default : i ⟶ j).toPath).hom x₀ = 0; rw [h0]; rfl
  rw [QuiverRep.arrowExtension_map_toPath] at h1
  have hfst : QuiverRep.mapₗ k Q (simpleRep k Q j) (default : i ⟶ j).toPath 0 +
      a2ArrowCoeff i j i j default (srGen i) = 0 := congrArg Prod.fst h1
  rw [map_zero, zero_add, a2ArrowCoeff_apply', srCoord_srGen, one_smul] at hfst
  exact srGen_ne_zero j hfst

/-- `a2ExtIsoClass i j` is distinct from `simpleBiprodIsoClass i j`. -/
theorem a2ExtIsoClass_ne_simpleBiprodIsoClass (i j : Q) [Unique (i ⟶ j)] :
    a2ExtIsoClass (k := k) i j ≠ simpleBiprodIsoClass (k := k) i j := fun h ↦ by
  rw [a2ExtIsoClass_def, simpleBiprodIsoClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff] at h
  exact (isEmpty_iso_of_map_eq_zero_of_ne_zero (fun e ↦ biprod_map_toPath_eq_zero e
    (simpleRep_map_toPath i e) (simpleRep_map_toPath j e)) (default : i ⟶ j)
    (a2Ext_map_default_ne_zero i j)).false h.some.symm

private lemma simple_homArrow_eq_smul (i j : Q) [Unique (i ⟶ j)]
    (c : (simpleRep k Q i).HomArrow (simpleRep k Q j)) :
    c = srCoord j (c i j default (srGen i)) • a2ArrowCoeff i j := by
  ext a b e x
  by_cases ha : a = i
  · subst ha; by_cases hb : b = j
    · subst hb; obtain rfl := Subsingleton.elim e default
      obtain ⟨s, rfl⟩ := exists_eq_smul_srGen x
      obtain ⟨r, hr⟩ := exists_eq_smul_srGen (c a b default (srGen a))
      have hrr : srCoord b (c a b default (srGen a)) = r := by simp [hr]
      have hl : c a b default (s • srGen a) = (s * r) • srGen b := by rw [map_smul, hr, smul_smul]
      change c a b default (s • srGen a) =
        srCoord b (c a b default (srGen a)) • a2ArrowCoeff a b a b default (s • srGen a)
      rw [hl, hrr, a2ArrowCoeff_apply', map_smul, srCoord_srGen, smul_eq_mul, mul_one,
        smul_smul, mul_comm]
    · exact (sr_eq_zero_of_ne hb _).trans (sr_eq_zero_of_ne hb _).symm
  · rw [sr_eq_zero_of_ne ha x, map_zero, map_zero]

private lemma exists_iso_a2Ext_of_ne_zero (i j : Q) [Unique (i ⟶ j)]
    {c : (simpleRep k Q i).HomArrow (simpleRep k Q j)} (hc : c ≠ 0) :
    Nonempty (QuiverRep.arrowExtension (simpleRep k Q i) (simpleRep k Q j) c ≅
      a2Ext (k := k) i j) := by
  let r := srCoord j (c i j default (srGen i))
  have hr : r ≠ 0 := fun h0 ↦ hc (by
    have hsm := simple_homArrow_eq_smul i j c
    change c = r • a2ArrowCoeff i j at hsm; rw [hsm, h0, zero_smul])
  let eN : simpleRep k Q j ≅ simpleRep k Q j := ⟨r⁻¹ • 𝟙 _, r • 𝟙 _,
    by ext a : 3; simp [smul_smul, mul_inv_cancel₀ hr],
    by ext a : 3; simp [smul_smul, inv_mul_cancel₀ hr]⟩
  refine ⟨arrowExtensionMapIso (Iso.refl _) eN c (a2ArrowCoeff i j) fun {a b} e ↦ ?_⟩
  ext x
  by_cases ha : a = i
  · subst ha; by_cases hb : b = j
    · subst hb; obtain rfl := Subsingleton.elim e default
      have hc0 : c = r • a2ArrowCoeff a b := simple_homArrow_eq_smul a b c
      change repApp eN.hom b (c a b default x) = a2ArrowCoeff a b a b default x
      rw [hc0]
      change r⁻¹ • (r • a2ArrowCoeff a b a b default x) = a2ArrowCoeff a b a b default x
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    · exact (sr_eq_zero_of_ne hb _).trans (sr_eq_zero_of_ne hb _).symm
  · rw [sr_eq_zero_of_ne ha x, map_zero, map_zero]

/-- Hall count `F^L_{S_i, S_j}` along a unique arrow `i ⟶ j`. -/
theorem quiverHallCount_simple_of_unique {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass i) (simpleIsoClass j) L =
      @ite _ (L = simpleBiprodIsoClass i j ∨ L = a2ExtIsoClass i j)
        (Classical.propDecidable _) 1 0 := by
  classical
  have hdisj : ∀ a : Q, dimVector (simpleRep k Q i) a = 0 ∨ dimVector (simpleRep k Q j) a = 0 :=
    fun a ↦ by
      rw [dimVector_simpleRep, dimVector_simpleRep]
      rcases eq_or_ne a i with rfl | hne
      · right; simp [hij]
      · left; simp [hne]
  rw [simpleIsoClass_def i, simpleIsoClass_def j, simpleBiprodIsoClass_def i j,
    a2ExtIsoClass_def i j]
  convert quiverHallCount_disjoint_two_classes (isFinDim_simpleRep i) (isFinDim_simpleRep j)
    (isFinDim_a2Ext i j) hdisj (a2ArrowCoeff i j) (Iso.refl _)
    (fun _ hc ↦ exists_iso_a2Ext_of_ne_zero i j hc) L

/-- Product `[S_i] * [S_j] = v⁻¹ • ([S_i ⊕ S_j] + [E_{ij}])` in `QuiverTwistedHallAlg`. -/
theorem twistedHallBasis_simple_mul_unique [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j) [Unique (i ⟶ j)] :
    twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) j) =
      (v⁻¹ : Rˣ).val • (twistedHallBasis R v (simpleBiprodIsoClass (k := k) i j) +
        twistedHallBasis R v (a2ExtIsoClass (k := k) i j)) := by
  classical
  ext L; have hne := a2ExtIsoClass_ne_simpleBiprodIsoClass (k := k) i j
  simp only [twistedHallBasis_mul, twistedHallCoeff_apply, dimVec_simpleIsoClass,
    eulerForm_single_single_natCast, hij, ↓reduceIte, Fintype.card_unique, Nat.cast_one, zero_sub,
    zpow_neg_one, quiverHallCount_simple_of_unique hij, RingelHallAlgebra.BridgelandAlg.coeff_smul,
    RingelHallAlgebra.BridgelandAlg.coeff_add, coeff_twistedHallBasis, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h1 : L = simpleBiprodIsoClass i j
  · subst h1; simp [hne]
  · by_cases h2 : L = a2ExtIsoClass i j
    · subst h2; simp [hne, hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Product `[S_j] * [S_i] = [S_i ⊕ S_j]` when `IsEmpty (j ⟶ i)`. -/
theorem twistedHallBasis_simple_mul_of_isEmpty [Finite k] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j)
    [IsEmpty (j ⟶ i)] :
    twistedHallBasis R v (simpleIsoClass (k := k) j) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) =
      twistedHallBasis R v (simpleBiprodIsoClass (k := k) i j) := by
  classical
  ext L
  simp only [twistedHallBasis_mul, twistedHallCoeff_apply, dimVec_simpleIsoClass,
    eulerForm_single_single_natCast, hij.symm, ↓reduceIte, Fintype.card_eq_zero, Nat.cast_zero,
    sub_self, zpow_zero, Units.val_one, one_mul, quiverHallCount_simple_of_isEmpty hij.symm,
    coeff_twistedHallBasis, Finsupp.single_apply]
  rw [simpleBiprodIsoClass_comm j i]
  by_cases h : L = simpleBiprodIsoClass i j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Isomorphism class `[S_i ⊕ S_i ⊕ S_j]` appearing in the left `A₂` Serre relation. -/
def a2BiprodLeftZeroClass (i j : Q) : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf
    (isFinDim_biprod (isFinDim_simpleBiprod i i) (isFinDim_simpleRep j))

/-- Definitional unfolding of `HallAlgebra.a2BiprodLeftZeroClass`. -/
theorem a2BiprodLeftZeroClass_def (i j : Q) : a2BiprodLeftZeroClass (k := k) i j =
    FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod (isFinDim_simpleBiprod i i) (isFinDim_simpleRep j)) := (rfl)

/-- Isomorphism class `[E_{ij} ⊕ S_i]` appearing in the left `A₂` Serre relation. -/
def a2BiprodLeftOneClass (i j : Q) [Unique (i ⟶ j)] : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf
    (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep i))

/-- Definitional unfolding of `HallAlgebra.a2BiprodLeftOneClass`. -/
theorem a2BiprodLeftOneClass_def (i j : Q) [Unique (i ⟶ j)] :
    a2BiprodLeftOneClass (k := k) i j = FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep i)) := (rfl)

/-- Isomorphism class `[S_i ⊕ S_j ⊕ S_j]` appearing in the right `A₂` Serre relation. -/
def a2BiprodRightZeroClass (i j : Q) : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf
    (isFinDim_biprod (isFinDim_simpleRep i) (isFinDim_simpleBiprod j j))

/-- Definitional unfolding of `HallAlgebra.a2BiprodRightZeroClass`. -/
theorem a2BiprodRightZeroClass_def (i j : Q) : a2BiprodRightZeroClass (k := k) i j =
    FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod (isFinDim_simpleRep i) (isFinDim_simpleBiprod j j)) := (rfl)

/-- Isomorphism class `[E_{ij} ⊕ S_j]` appearing in the right `A₂` Serre relation. -/
def a2BiprodRightOneClass (i j : Q) [Unique (i ⟶ j)] : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf
    (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep j))

/-- Definitional unfolding of `HallAlgebra.a2BiprodRightOneClass`. -/
theorem a2BiprodRightOneClass_def (i j : Q) [Unique (i ⟶ j)] :
    a2BiprodRightOneClass (k := k) i j = FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep j)) := (rfl)

private lemma a2Ext_biprod_map_ne_zero (i j : Q) [Unique (i ⟶ j)] (X : QuiverRep.{u, v, w, u} k Q) :
    (a2Ext (k := k) i j ⊞ X).map (default : i ⟶ j).toPath ≠ 0 := fun h0 ↦ by
  apply a2Ext_map_default_ne_zero (k := k) i j
  let ι : a2Ext (k := k) i j ⟶ a2Ext (k := k) i j ⊞ X := biprod.inl
  let π : a2Ext (k := k) i j ⊞ X ⟶ a2Ext (k := k) i j := biprod.fst
  have hid : ι.app j ≫ π.app j = 𝟙 ((a2Ext (k := k) i j).obj j) :=
    NatTrans.congr_app (biprod.inl_fst : ι ≫ π = 𝟙 _) ((Paths.of Q).obj j)
  have hnat : (a2Ext (k := k) i j).map (default : i ⟶ j).toPath ≫ ι.app j =
      ι.app i ≫ (a2Ext (k := k) i j ⊞ X).map (default : i ⟶ j).toPath :=
    ι.naturality (default : i ⟶ j).toPath
  calc (a2Ext (k := k) i j).map (default : i ⟶ j).toPath
      = (a2Ext (k := k) i j).map (default : i ⟶ j).toPath ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = (a2Ext (k := k) i j).map (default : i ⟶ j).toPath ≫ (ι.app j ≫ π.app j) := by rw [hid]
    _ = ((a2Ext (k := k) i j).map (default : i ⟶ j).toPath ≫ ι.app j) ≫ π.app j :=
        (Category.assoc _ _ _).symm
    _ = (ι.app i ≫ (a2Ext (k := k) i j ⊞ X).map (default : i ⟶ j).toPath) ≫ π.app j := by
        rw [hnat]
    _ = 0 := by rw [h0, comp_zero, zero_comp]

/-- `a2BiprodLeftOneClass i j` is distinct from `a2BiprodLeftZeroClass i j`. -/
theorem a2BiprodLeftOneClass_ne_a2BiprodLeftZeroClass (i j : Q) [Unique (i ⟶ j)] :
    a2BiprodLeftOneClass (k := k) i j ≠ a2BiprodLeftZeroClass (k := k) i j := fun h ↦ by
  rw [a2BiprodLeftOneClass_def, a2BiprodLeftZeroClass_def,
    FinDimQuiverIsoClass.isoClassOf_eq_iff] at h
  exact (isEmpty_iso_of_map_eq_zero_of_ne_zero (fun e ↦ biprod_map_toPath_eq_zero e
    (biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e) (simpleRep_map_toPath i e))
    (simpleRep_map_toPath j e)) (default : i ⟶ j)
    (a2Ext_biprod_map_ne_zero i j (simpleRep k Q i))).false h.some.symm

/-- `a2BiprodRightOneClass i j` is distinct from `a2BiprodRightZeroClass i j`. -/
theorem a2BiprodRightOneClass_ne_a2BiprodRightZeroClass (i j : Q) [Unique (i ⟶ j)] :
    a2BiprodRightOneClass (k := k) i j ≠ a2BiprodRightZeroClass (k := k) i j := fun h ↦ by
  rw [a2BiprodRightOneClass_def, a2BiprodRightZeroClass_def,
    FinDimQuiverIsoClass.isoClassOf_eq_iff] at h
  exact (isEmpty_iso_of_map_eq_zero_of_ne_zero (fun e ↦ biprod_map_toPath_eq_zero e
    (simpleRep_map_toPath i e) (biprod_map_toPath_eq_zero e (simpleRep_map_toPath j e)
    (simpleRep_map_toPath j e))) (default : i ⟶ j)
    (a2Ext_biprod_map_ne_zero i j (simpleRep k Q j))).false h.some.symm

end ArrowExtensions
end HallAlgebra
