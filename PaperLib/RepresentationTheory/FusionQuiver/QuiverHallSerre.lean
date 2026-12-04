module

public import PaperLib.RepresentationTheory.FusionQuiver.QuiverHallExtensions
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Classification

/-!
# Quantum Serre Relations for $A_2$ Quivers in Euler-Twisted Hall Algebras

Establishes the general $A_2$ quantum Serre difference identities
(`HallAlgebra.twistedHallBasis_a2_serre_left_diff` and
`HallAlgebra.twistedHallBasis_a2_serre_right_diff`) together with their vanishing at
`(v : R)^2 = Nat.card k` (`HallAlgebra.twistedHallBasis_a2_serre_left` and
`HallAlgebra.twistedHallBasis_a2_serre_right`), and a non-degenerate witness on
`TauCeti.Quiver.Kronecker Unit` over `GaloisField 2 2` and `ℚ`
(`HallAlgebra.twistedHallBasis_a2_serre_kronecker_vanish` and
`HallAlgebra.twistedHallBasis_a2_serre_kronecker_ne_zero`).

All declarations are proved under standard Lean axioms.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators ZeroObject

namespace HallAlgebra
universe u v w t

section ArrowSerre
variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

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

private lemma a2ArrowCoeff_apply' (i j : Q) [Unique (i ⟶ j)] (e : i ⟶ j)
    (x : QuiverRep.vertexSpace k Q (simpleRep k Q i) i) :
    a2ArrowCoeff i j i j e x = srCoord i x • srGen j := a2ArrowCoeff_apply i j e x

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

private lemma quiverHallCount_disjoint_single_biprod
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)]
    {M N : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (hdisj : ∀ a : Q, dimVector M a = 0 ∨ dimVector N a = 0)
    (hs : Subsingleton ((FinDimQuiverIsoClass.isoClassOf hM).repOf.HomArrow
      (FinDimQuiverIsoClass.isoClassOf hN).repOf))
    {C : FinDimQuiverIsoClass.{u, v, w, u} k Q}
    (hC : C = FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod hM hN))
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (FinDimQuiverIsoClass.isoClassOf hM) (FinDimQuiverIsoClass.isoClassOf hN) L =
      if L = C then 1 else 0 := by
  have hiso : FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod
      (FinDimQuiverIsoClass.isoClassOf hN).repOf_isFinDim
      (FinDimQuiverIsoClass.isoClassOf hM).repOf_isFinDim) = C := by
    rw [hC, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨biprod.mapIso (repOf_iso rfl).some (repOf_iso rfl).some ≪≫ biprod.braiding _ _⟩
  split_ifs with hL
  · subst hL
    rw [quiverHallCount_eq_natCard hM hN (isFinDim_biprod hM hN) rfl rfl hC.symm]
    obtain ⟨X, hX⟩ := exists_subrep_biprod M N
    exact Nat.card_eq_one_iff_unique.mpr ⟨subrep_unique_of_disjoint (isFinDim_biprod hM hN) hdisj,
      ⟨⟨X, hX⟩⟩⟩
  · exact quiverHallCount_eq_zero_of_homArrow_subsingleton hs (hiso.symm ▸ hL)

private def bpFst {A B : QuiverRep.{u, v, w, u} k Q} (a : Q) :
    QuiverRep.vertexSpace k Q (A ⊞ B) a →ₗ[k] QuiverRep.vertexSpace k Q A a := repApp biprod.fst a

private def bpSnd {A B : QuiverRep.{u, v, w, u} k Q} (a : Q) :
    QuiverRep.vertexSpace k Q (A ⊞ B) a →ₗ[k] QuiverRep.vertexSpace k Q B a := repApp biprod.snd a

private def bpInl {A B : QuiverRep.{u, v, w, u} k Q} (a : Q) :
    QuiverRep.vertexSpace k Q A a →ₗ[k] QuiverRep.vertexSpace k Q (A ⊞ B) a := repApp biprod.inl a

private def bpInr {A B : QuiverRep.{u, v, w, u} k Q} (a : Q) :
    QuiverRep.vertexSpace k Q B a →ₗ[k] QuiverRep.vertexSpace k Q (A ⊞ B) a := repApp biprod.inr a

@[simp] private lemma bpFst_bpInl {A B : QuiverRep.{u, v, w, u} k Q} (a : Q)
    (u : QuiverRep.vertexSpace k Q A a) : bpFst (B := B) a (bpInl a u) = u :=
  congrArg (fun f : A ⟶ A ↦ (f.app a).hom u)
    (biprod.inl_fst : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.fst = 𝟙 A)

@[simp] private lemma bpFst_bpInr {A B : QuiverRep.{u, v, w, u} k Q} (a : Q)
    (v : QuiverRep.vertexSpace k Q B a) : bpFst (A := A) a (bpInr a v) = 0 :=
  congrArg (fun f : B ⟶ A ↦ (f.app a).hom v)
    (biprod.inr_fst : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0)

@[simp] private lemma bpSnd_bpInl {A B : QuiverRep.{u, v, w, u} k Q} (a : Q)
    (u : QuiverRep.vertexSpace k Q A a) : bpSnd (B := B) a (bpInl a u) = 0 :=
  congrArg (fun f : A ⟶ B ↦ (f.app a).hom u)
    (biprod.inl_snd : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0)

@[simp] private lemma bpSnd_bpInr {A B : QuiverRep.{u, v, w, u} k Q} (a : Q)
    (v : QuiverRep.vertexSpace k Q B a) : bpSnd (A := A) a (bpInr a v) = v :=
  congrArg (fun f : B ⟶ B ↦ (f.app a).hom v)
    (biprod.inr_snd : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B)

private lemma bp_total {A B : QuiverRep.{u, v, w, u} k Q} (a : Q)
    (w : QuiverRep.vertexSpace k Q (A ⊞ B) a) : bpInl a (bpFst a w) + bpInr a (bpSnd a w) = w :=
  congrArg (fun f : A ⊞ B ⟶ A ⊞ B ↦ (f.app a).hom w)
    (biprod.total : (biprod.fst : A ⊞ B ⟶ A) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)

private lemma bp_eq_zero_of_isZero {A B : QuiverRep.{u, v, w, u} k Q} {a : Q}
    (hA : IsZero (A.obj ((Paths.of Q).obj a))) (hB : IsZero (B.obj ((Paths.of Q).obj a)))
    (w : QuiverRep.vertexSpace k Q (A ⊞ B) a) : w = 0 := by
  have h1 : bpFst a w = 0 := (subsingleton_of_isZero_module hA).elim _ _
  have h2 : bpSnd a w = 0 := (subsingleton_of_isZero_module hB).elim _ _
  rw [← bp_total a w, h1, h2, map_zero, map_zero, add_zero]

private def bpSwapScaleIso {A : QuiverRep.{u, v, w, u} k Q} {β : k} (hβ : β ≠ 0) :
    A ⊞ A ≅ A ⊞ A :=
  ⟨biprod.lift (β • biprod.snd) biprod.fst, biprod.lift biprod.snd (β⁻¹ • biprod.fst),
    by apply biprod.hom_ext <;> simp [Category.assoc, smul_smul, inv_mul_cancel₀ hβ],
    by apply biprod.hom_ext <;> simp [Category.assoc, smul_smul, mul_inv_cancel₀ hβ]⟩

private def bpLeftShearIso {A : QuiverRep.{u, v, w, u} k Q} {α : k} (β : k) (hα : α ≠ 0) :
    A ⊞ A ≅ A ⊞ A :=
  ⟨biprod.lift (α • biprod.fst + β • biprod.snd) biprod.snd,
    biprod.lift (α⁻¹ • biprod.fst - (α⁻¹ * β) • biprod.snd) biprod.snd,
    by apply biprod.hom_ext
       · simp only [Category.assoc, Category.id_comp, Preadditive.comp_sub, Linear.comp_smul,
           biprod.lift_fst, biprod.lift_snd, smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul,
           add_sub_cancel_right]
       · simp,
    by apply biprod.hom_ext
       · simp only [Category.assoc, Category.id_comp, Preadditive.comp_add, Linear.comp_smul,
           biprod.lift_fst, biprod.lift_snd, smul_sub, smul_smul, ← mul_assoc,
           mul_inv_cancel₀ hα, one_mul, one_smul, sub_add_cancel]
       · simp⟩

private def bpRightShearIso {A : QuiverRep.{u, v, w, u} k Q} {α : k} (β : k) (hα : α ≠ 0) :
    A ⊞ A ≅ A ⊞ A :=
  ⟨biprod.lift (α⁻¹ • biprod.fst) (β • biprod.fst - α • biprod.snd),
    biprod.lift (α • biprod.fst) (β • biprod.fst - α⁻¹ • biprod.snd),
    by apply biprod.hom_ext
       · simp only [Category.assoc, Category.id_comp, Linear.comp_smul, biprod.lift_fst, smul_smul,
           mul_inv_cancel₀ hα, one_smul]
       · simp only [Category.assoc, Category.id_comp, Preadditive.comp_sub, Linear.comp_smul,
           biprod.lift_fst, biprod.lift_snd, smul_sub, smul_smul, mul_comm β α⁻¹,
           inv_mul_cancel₀ hα, one_smul, sub_sub_cancel],
    by apply biprod.hom_ext
       · simp only [Category.assoc, Category.id_comp, Linear.comp_smul, biprod.lift_fst, smul_smul,
           inv_mul_cancel₀ hα, one_smul]
       · simp only [Category.assoc, Category.id_comp, Preadditive.comp_sub, Linear.comp_smul,
           biprod.lift_fst, biprod.lift_snd, smul_sub, smul_smul, mul_comm β α,
           mul_inv_cancel₀ hα, one_smul, sub_sub_cancel]⟩

private def a2LeftStdArrow (i j : Q) [Unique (i ⟶ j)] :
    (simpleRep k Q i ⊞ simpleRep k Q i).HomArrow (simpleRep k Q j) :=
  fun a b e ↦ (a2ArrowCoeff i j a b e).comp (bpFst a)

private def a2RightStdArrow (i j : Q) [Unique (i ⟶ j)] :
    (simpleRep k Q i).HomArrow (simpleRep k Q j ⊞ simpleRep k Q j) :=
  fun a b e ↦ (bpInl b).comp (a2ArrowCoeff i j a b e)

private def a2LeftStdIso (i j : Q) [Unique (i ⟶ j)] :
    QuiverRep.arrowExtension (simpleRep k Q i ⊞ simpleRep k Q i) (simpleRep k Q j)
      (a2LeftStdArrow i j) ≅ a2Ext (k := k) i j ⊞ simpleRep k Q i := by
  let Sᵢ := simpleRep k Q i; let Sⱼ := simpleRep k Q j
  let E := QuiverRep.arrowExtension (Sᵢ ⊞ Sᵢ) Sⱼ (a2LeftStdArrow i j)
  let mk (a : Q) (u : QuiverRep.vertexSpace k Q Sⱼ a) (v : QuiverRep.vertexSpace k Q Sᵢ a) :
      QuiverRep.vertexSpace k Q (a2Ext (k := k) i j) a := (u, v)
  let φ (a : Q) : QuiverRep.vertexSpace k Q E a →ₗ[k]
      QuiverRep.vertexSpace k Q (a2Ext (k := k) i j ⊞ Sᵢ) a :=
    { toFun := fun p ↦ bpInl (A := a2Ext (k := k) i j) (B := Sᵢ) a (mk a p.1 (bpFst a p.2)) +
        bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a (bpSnd a p.2)
      map_add' := fun x y ↦ by
        change bpInl (A := a2Ext (k := k) i j) (B :=
          Sᵢ) a (mk a (x.1 + y.1) (bpFst a (x.2 + y.2))) +
          bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a (bpSnd a (x.2 + y.2)) = _
        have hmk : mk a (x.1 + y.1) (bpFst a (x.2 + y.2)) =
            mk a x.1 (bpFst a x.2) + mk a y.1 (bpFst a y.2) := by rw [map_add]; rfl
        rw [hmk, map_add, map_add, map_add]; abel
      map_smul' := fun r x ↦ by
        change bpInl (A := a2Ext (k := k) i j) (B := Sᵢ) a (mk a (r • x.1) (bpFst a (r • x.2))) +
          bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a (bpSnd a (r • x.2)) = _
        have hmk : mk a (r • x.1) (bpFst a (r • x.2)) = r • mk a x.1 (bpFst a x.2) := by
          rw [map_smul]; rfl
        rw [hmk, map_smul, map_smul, map_smul, smul_add]; rfl }
  let f : E ⟶ a2Ext (k := k) i j ⊞ Sᵢ := Paths.liftNatTrans (fun a ↦ ModuleCat.ofHom (φ a))
    fun {a b} e ↦ ModuleCat.hom_ext <| LinearMap.ext fun p ↦ by
      rcases (p : QuiverRep.vertexSpace k Q Sⱼ a × QuiverRep.vertexSpace k Q (Sᵢ ⊞ Sᵢ) a) with
        ⟨p₁, p₂⟩
      have hinl := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((biprod.inl : a2Ext (k := k) i j ⟶ a2Ext (k := k) i j ⊞ Sᵢ).naturality e.toPath))
        (mk a p₁ (bpFst a p₂))
      have hinr := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((biprod.inr : Sᵢ ⟶ a2Ext (k := k) i j ⊞ Sᵢ).naturality e.toPath)) (bpSnd a p₂)
      have hS := biprod_map_toPath_eq_zero e (simpleRep_map_toPath (k := k) i e)
        (simpleRep_map_toPath (k := k) i e)
      have hn1 : QuiverRep.mapₗ k Q (Sᵢ ⊞ Sᵢ) e.toPath p₂ = 0 := by
        rw [QuiverRep.mapₗ_apply, hS]; rfl
      have hn2 : QuiverRep.mapₗ k Q Sⱼ e.toPath p₁ = 0 := by
        rw [QuiverRep.mapₗ_apply, simpleRep_map_toPath]; rfl
      have hn3 : (Sᵢ.map e.toPath).hom (bpSnd a p₂) = 0 := by rw [simpleRep_map_toPath]; rfl
      have hn4 : QuiverRep.mapₗ k Q Sᵢ e.toPath (bpFst a p₂) = 0 := by
        rw [QuiverRep.mapₗ_apply, simpleRep_map_toPath]; rfl
      have hmE := QuiverRep.arrowExtension_map_toPath (Sᵢ ⊞ Sᵢ) Sⱼ (a2LeftStdArrow i j) e (p₁, p₂)
      have hmA := QuiverRep.arrowExtension_map_toPath Sᵢ Sⱼ (a2ArrowCoeff i j) e (p₁, bpFst a p₂)
      change φ b ((E.map e.toPath).hom (p₁, p₂)) =
        ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (φ a (p₁, p₂))
      have hL : φ b ((E.map e.toPath).hom (p₁, p₂)) =
          bpInl b (mk b (a2ArrowCoeff i j a b e (bpFst a p₂)) 0) := by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hmE, hn1, hn2, zero_add, map_zero, map_zero, map_zero, add_zero]
        rfl
      have hR : ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (φ a (p₁, p₂)) =
          bpInl b (mk b (a2ArrowCoeff i j a b e (bpFst a p₂)) 0) := by
        have h1 : ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (φ a (p₁, p₂)) =
            ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (bpInl a (mk a p₁ (bpFst a p₂))) +
            ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (bpInr a (bpSnd a p₂)) := map_add _ _ _
        have h2 : ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (bpInl a (mk a p₁ (bpFst a p₂))) +
            ((a2Ext (k := k) i j ⊞ Sᵢ).map e.toPath).hom (bpInr a (bpSnd a p₂)) =
            bpInl b (((a2Ext (k := k) i j).map e.toPath).hom (mk a p₁ (bpFst a p₂))) +
            bpInr b ((Sᵢ.map e.toPath).hom (bpSnd a p₂)) := congrArg₂ (· + ·) hinl.symm hinr.symm
        have h3 : bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) b
            ((Sᵢ.map e.toPath).hom (bpSnd a p₂)) = 0 := (congrArg (bpInr b) hn3).trans (map_zero _)
        have h4 : ((a2Ext (k := k) i j).map e.toPath).hom (mk a p₁ (bpFst a p₂)) =
            mk b (a2ArrowCoeff i j a b e (bpFst a p₂)) 0 :=
          hmA.trans (Prod.ext (by dsimp only; rw [hn2, zero_add]) hn4)
        exact h1.trans (h2.trans (((congrArg (_ + ·) h3).trans (add_zero _)).trans
          (congrArg (bpInl b) h4)))
      exact hL.trans hR.symm
  have : IsIso f := QuiverRep.isIso_of_bijective f fun a ↦ ⟨fun x y hxy ↦ by
    let x' : QuiverRep.vertexSpace k Q Sⱼ a × QuiverRep.vertexSpace k Q (Sᵢ ⊞ Sᵢ) a := x
    let y' : QuiverRep.vertexSpace k Q Sⱼ a × QuiverRep.vertexSpace k Q (Sᵢ ⊞ Sᵢ) a := y
    have hc : bpInl (A := a2Ext (k := k) i j) (B := Sᵢ) a (mk a x'.1 (bpFst a x'.2)) +
        bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a (bpSnd a x'.2) =
        bpInl (A := a2Ext (k := k) i j) (B := Sᵢ) a (mk a y'.1 (bpFst a y'.2)) +
        bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a (bpSnd a y'.2) := hxy
    have h1 := congrArg (bpFst (A := a2Ext (k := k) i j) (B := Sᵢ) a) hc
    have h2 := congrArg (bpSnd (A := a2Ext (k := k) i j) (B := Sᵢ) a) hc
    simp only [map_add, bpFst_bpInl, bpFst_bpInr, bpSnd_bpInl, bpSnd_bpInr, add_zero,
      zero_add] at h1 h2
    have h1' : (x'.1, bpFst a x'.2) = (y'.1, bpFst a y'.2) := h1
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj h1'
    change x' = y'
    exact Prod.ext hx1 (by rw [← bp_total a x'.2, ← bp_total a y'.2, hx2, h2]), fun z ↦ by
    let z₁ : QuiverRep.vertexSpace k Q Sⱼ a × QuiverRep.vertexSpace k Q Sᵢ a :=
      bpFst (A := a2Ext (k := k) i j) (B := Sᵢ) a z
    refine ⟨(z₁.1, bpInl a z₁.2 + bpInr a (bpSnd a z)), ?_⟩
    change bpInl (A := a2Ext (k := k) i j) (B := Sᵢ) a
        (mk a z₁.1 (bpFst a (bpInl a z₁.2 + bpInr a (bpSnd a z)))) +
      bpInr (A := a2Ext (k := k) i j) (B := Sᵢ) a
        (bpSnd a (bpInl a z₁.2 + bpInr a (bpSnd a z))) = z
    simp only [map_add, bpFst_bpInl, bpFst_bpInr, bpSnd_bpInl, bpSnd_bpInr, add_zero, zero_add]
    exact bp_total a z⟩
  exact asIso f

private def a2RightStdIso (i j : Q) [Unique (i ⟶ j)] :
    QuiverRep.arrowExtension (simpleRep k Q i) (simpleRep k Q j ⊞ simpleRep k Q j)
      (a2RightStdArrow i j) ≅ a2Ext (k := k) i j ⊞ simpleRep k Q j := by
  let Sᵢ := simpleRep k Q i; let Sⱼ := simpleRep k Q j
  let E := QuiverRep.arrowExtension Sᵢ (Sⱼ ⊞ Sⱼ) (a2RightStdArrow i j)
  let mk (a : Q) (u : QuiverRep.vertexSpace k Q Sⱼ a) (v : QuiverRep.vertexSpace k Q Sᵢ a) :
      QuiverRep.vertexSpace k Q (a2Ext (k := k) i j) a := (u, v)
  let φ (a : Q) : QuiverRep.vertexSpace k Q E a →ₗ[k]
      QuiverRep.vertexSpace k Q (a2Ext (k := k) i j ⊞ Sⱼ) a :=
    { toFun := fun p ↦ bpInl (A := a2Ext (k := k) i j) (B := Sⱼ) a (mk a (bpFst a p.1) p.2) +
        bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a (bpSnd a p.1)
      map_add' := fun x y ↦ by
        change bpInl (A := a2Ext (k := k) i j) (B :=
          Sⱼ) a (mk a (bpFst a (x.1 + y.1)) (x.2 + y.2)) +
          bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a (bpSnd a (x.1 + y.1)) = _
        have hmk : mk a (bpFst a (x.1 + y.1)) (x.2 + y.2) =
            mk a (bpFst a x.1) x.2 + mk a (bpFst a y.1) y.2 := by rw [map_add]; rfl
        rw [hmk, map_add, map_add, map_add]; abel
      map_smul' := fun r x ↦ by
        change bpInl (A := a2Ext (k := k) i j) (B := Sⱼ) a (mk a (bpFst a (r • x.1)) (r • x.2)) +
          bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a (bpSnd a (r • x.1)) = _
        have hmk : mk a (bpFst a (r • x.1)) (r • x.2) = r • mk a (bpFst a x.1) x.2 := by
          rw [map_smul]; rfl
        rw [hmk, map_smul, map_smul, map_smul, smul_add]; rfl }
  let f : E ⟶ a2Ext (k := k) i j ⊞ Sⱼ := Paths.liftNatTrans (fun a ↦ ModuleCat.ofHom (φ a))
    fun {a b} e ↦ ModuleCat.hom_ext <| LinearMap.ext fun p ↦ by
      rcases (p : QuiverRep.vertexSpace k Q (Sⱼ ⊞ Sⱼ) a × QuiverRep.vertexSpace k Q Sᵢ a) with
        ⟨p₁, p₂⟩
      have hinl := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((biprod.inl : a2Ext (k := k) i j ⟶ a2Ext (k := k) i j ⊞ Sⱼ).naturality e.toPath))
        (mk a (bpFst a p₁) p₂)
      have hinr := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((biprod.inr : Sⱼ ⟶ a2Ext (k := k) i j ⊞ Sⱼ).naturality e.toPath)) (bpSnd a p₁)
      have hS := biprod_map_toPath_eq_zero e (simpleRep_map_toPath (k := k) j e)
        (simpleRep_map_toPath (k := k) j e)
      have hn1 : QuiverRep.mapₗ k Q (Sⱼ ⊞ Sⱼ) e.toPath p₁ = 0 := by
        rw [QuiverRep.mapₗ_apply, hS]; rfl
      have hn2 : QuiverRep.mapₗ k Q Sᵢ e.toPath p₂ = 0 := by
        rw [QuiverRep.mapₗ_apply, simpleRep_map_toPath]; rfl
      have hn3 : (Sⱼ.map e.toPath).hom (bpSnd a p₁) = 0 := by rw [simpleRep_map_toPath]; rfl
      have hn4 : QuiverRep.mapₗ k Q Sⱼ e.toPath (bpFst a p₁) = 0 := by
        rw [QuiverRep.mapₗ_apply, simpleRep_map_toPath]; rfl
      have hmE := QuiverRep.arrowExtension_map_toPath Sᵢ (Sⱼ ⊞ Sⱼ) (a2RightStdArrow i j) e (p₁, p₂)
      have hmA := QuiverRep.arrowExtension_map_toPath Sᵢ Sⱼ (a2ArrowCoeff i j) e (bpFst a p₁, p₂)
      change φ b ((E.map e.toPath).hom (p₁, p₂)) =
        ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (φ a (p₁, p₂))
      have hL : φ b ((E.map e.toPath).hom (p₁, p₂)) =
          bpInl b (mk b (a2ArrowCoeff i j a b e p₂) 0) := by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hmE, hn1, hn2, zero_add]
        change bpInl b (mk b (bpFst b (bpInl b (a2ArrowCoeff i j a b e p₂))) 0) +
          bpInr b (bpSnd b (bpInl b (a2ArrowCoeff i j a b e p₂))) = _
        rw [bpFst_bpInl, bpSnd_bpInl, map_zero, add_zero]
      have hR : ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (φ a (p₁, p₂)) =
          bpInl b (mk b (a2ArrowCoeff i j a b e p₂) 0) := by
        have h1 : ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (φ a (p₁, p₂)) =
            ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (bpInl a (mk a (bpFst a p₁) p₂)) +
            ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (bpInr a (bpSnd a p₁)) := map_add _ _ _
        have h2 : ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (bpInl a (mk a (bpFst a p₁) p₂)) +
            ((a2Ext (k := k) i j ⊞ Sⱼ).map e.toPath).hom (bpInr a (bpSnd a p₁)) =
            bpInl b (((a2Ext (k := k) i j).map e.toPath).hom (mk a (bpFst a p₁) p₂)) +
            bpInr b ((Sⱼ.map e.toPath).hom (bpSnd a p₁)) := congrArg₂ (· + ·) hinl.symm hinr.symm
        have h3 : bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) b
            ((Sⱼ.map e.toPath).hom (bpSnd a p₁)) = 0 := (congrArg (bpInr b) hn3).trans (map_zero _)
        have h4 : ((a2Ext (k := k) i j).map e.toPath).hom (mk a (bpFst a p₁) p₂) =
            mk b (a2ArrowCoeff i j a b e p₂) 0 :=
          hmA.trans (Prod.ext (by dsimp only; rw [hn4, zero_add]) hn2)
        exact h1.trans (h2.trans (((congrArg (_ + ·) h3).trans (add_zero _)).trans
          (congrArg (bpInl b) h4)))
      exact hL.trans hR.symm
  have : IsIso f := QuiverRep.isIso_of_bijective f fun a ↦ ⟨fun x y hxy ↦ by
    let x' : QuiverRep.vertexSpace k Q (Sⱼ ⊞ Sⱼ) a × QuiverRep.vertexSpace k Q Sᵢ a := x
    let y' : QuiverRep.vertexSpace k Q (Sⱼ ⊞ Sⱼ) a × QuiverRep.vertexSpace k Q Sᵢ a := y
    have hc : bpInl (A := a2Ext (k := k) i j) (B := Sⱼ) a (mk a (bpFst a x'.1) x'.2) +
        bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a (bpSnd a x'.1) =
        bpInl (A := a2Ext (k := k) i j) (B := Sⱼ) a (mk a (bpFst a y'.1) y'.2) +
        bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a (bpSnd a y'.1) := hxy
    have h1 := congrArg (bpFst (A := a2Ext (k := k) i j) (B := Sⱼ) a) hc
    have h2 := congrArg (bpSnd (A := a2Ext (k := k) i j) (B := Sⱼ) a) hc
    simp only [map_add, bpFst_bpInl, bpFst_bpInr, bpSnd_bpInl, bpSnd_bpInr, add_zero,
      zero_add] at h1 h2
    have h1' : (bpFst a x'.1, x'.2) = (bpFst a y'.1, y'.2) := h1
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj h1'
    change x' = y'
    exact Prod.ext (by rw [← bp_total a x'.1, ← bp_total a y'.1, hx1, h2]) hx2, fun z ↦ by
    let z₁ : QuiverRep.vertexSpace k Q Sⱼ a × QuiverRep.vertexSpace k Q Sᵢ a :=
      bpFst (A := a2Ext (k := k) i j) (B := Sⱼ) a z
    refine ⟨(bpInl a z₁.1 + bpInr a (bpSnd a z), z₁.2), ?_⟩
    change bpInl (A := a2Ext (k := k) i j) (B := Sⱼ) a
        (mk a (bpFst a (bpInl a z₁.1 + bpInr a (bpSnd a z))) z₁.2) +
      bpInr (A := a2Ext (k := k) i j) (B := Sⱼ) a
        (bpSnd a (bpInl a z₁.1 + bpInr a (bpSnd a z))) = z
    simp only [map_add, bpFst_bpInl, bpFst_bpInr, bpSnd_bpInl, bpSnd_bpInr, add_zero, zero_add]
    exact bp_total a z⟩
  exact asIso f

private lemma exists_iso_a2LeftOne_of_ne_zero (i j : Q) [Unique (i ⟶ j)]
    {c : (simpleRep k Q i ⊞ simpleRep k Q i).HomArrow (simpleRep k Q j)} (hc : c ≠ 0) :
    Nonempty (QuiverRep.arrowExtension (simpleRep k Q i ⊞ simpleRep k Q i)
      (simpleRep k Q j) c ≅ a2Ext (k := k) i j ⊞ simpleRep k Q i) := by
  let Sᵢ := simpleRep k Q i; let Sⱼ := simpleRep k Q j
  let f := c i j default
  let α := srCoord j (f (bpInl i (srGen i)))
  let β := srCoord j (f (bpInr i (srGen i)))
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0; push Not at h0; apply hc; ext a b e x
    by_cases ha : a = i
    · subst ha; by_cases hb : b = j
      · subst hb; obtain rfl := Subsingleton.elim e default
        obtain ⟨s₁, hs₁⟩ := exists_eq_smul_srGen (bpFst a x)
        obtain ⟨s₂, hs₂⟩ := exists_eq_smul_srGen (bpSnd a x)
        have hfa : f (bpInl a (srGen a)) = 0 := (srCoord b).injective (by rw [map_zero]; exact h0.1)
        have hfb : f (bpInr a (srGen a)) = 0 := (srCoord b).injective (by rw [map_zero]; exact h0.2)
        change f x = 0
        rw [← bp_total a x, hs₁, hs₂, map_smul, map_smul, map_add, map_smul, map_smul,
          hfa, hfb, smul_zero, smul_zero, add_zero]
      · exact (sr_eq_zero_of_ne hb _).trans (sr_eq_zero_of_ne hb _).symm
    · rw [bp_eq_zero_of_isZero (isZero_simpleRep_obj ha) (isZero_simpleRep_obj ha) x,
        map_zero, map_zero]
  have hf_val : ∀ x : QuiverRep.vertexSpace k Q (Sᵢ ⊞ Sᵢ) i,
      f x = (α * srCoord i (bpFst i x) + β * srCoord i (bpSnd i x)) • srGen j := by
    intro x
    obtain ⟨s₁, hs₁⟩ := exists_eq_smul_srGen (bpFst i x)
    obtain ⟨s₂, hs₂⟩ := exists_eq_smul_srGen (bpSnd i x)
    have ha1 : f (bpInl i (srGen i)) = α • srGen j := by
      obtain ⟨c₁, hc₁⟩ := exists_eq_smul_srGen (f (bpInl i (srGen i)))
      rw [hc₁, show α = c₁ by simp [α, hc₁]]
    have hb1 : f (bpInr i (srGen i)) = β • srGen j := by
      obtain ⟨c₂, hc₂⟩ := exists_eq_smul_srGen (f (bpInr i (srGen i)))
      rw [hc₂, show β = c₂ by simp [β, hc₂]]
    have hs1' : srCoord i (bpFst i x) = s₁ := by simp [hs₁]
    have hs2' : srCoord i (bpSnd i x) = s₂ := by simp [hs₂]
    have hx : x = s₁ • bpInl i (srGen i) + s₂ • bpInr i (srGen i) := by
      rw [← bp_total i x, hs₁, hs₂, map_smul, map_smul]
    rw [hs1', hs2', hx, map_add, map_smul, map_smul, ha1, hb1,
      smul_smul, smul_smul, add_smul, mul_comm α, mul_comm β]
  have hiso : ∃ eM : Sᵢ ⊞ Sᵢ ≅ Sᵢ ⊞ Sᵢ, ∀ x : QuiverRep.vertexSpace k Q (Sᵢ ⊞ Sᵢ) i,
      f x = srCoord i (bpFst i (repApp eM.hom i x)) • srGen j := by
    by_cases ha0 : α = 0
    · have hb0 : β ≠ 0 := hab.resolve_left (not_not.mpr ha0)
      refine ⟨bpSwapScaleIso hb0, fun x ↦ ?_⟩
      have h1 : bpFst i (repApp (bpSwapScaleIso hb0 : Sᵢ ⊞ Sᵢ ≅ _).hom i x) = β • bpSnd i x :=
        congrArg (fun g : Sᵢ ⊞ Sᵢ ⟶ Sᵢ ↦ (g.app i).hom x)
          (biprod.lift_fst (β • (biprod.snd : Sᵢ ⊞ Sᵢ ⟶ Sᵢ)) biprod.fst)
      rw [hf_val, h1, ha0, zero_mul, zero_add, map_smul, smul_eq_mul]
    · refine ⟨bpLeftShearIso β ha0, fun x ↦ ?_⟩
      have h1 : bpFst i (repApp (bpLeftShearIso β ha0 : Sᵢ ⊞ Sᵢ ≅ _).hom i x) =
          α • bpFst i x + β • bpSnd i x :=
        congrArg (fun g : Sᵢ ⊞ Sᵢ ⟶ Sᵢ ↦ (g.app i).hom x)
          (biprod.lift_fst (α • (biprod.fst : Sᵢ ⊞ Sᵢ ⟶ Sᵢ) + β • biprod.snd) biprod.snd)
      rw [hf_val, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨eM, heM⟩ := hiso
  refine ⟨(arrowExtensionMapIso eM (Iso.refl Sⱼ) c (a2LeftStdArrow i j) fun {a b} e ↦ ?_).trans
    (a2LeftStdIso i j)⟩
  ext x
  by_cases ha : a = i
  · subst ha; by_cases hb : b = j
    · subst hb; obtain rfl := Subsingleton.elim e default
      change f x = a2ArrowCoeff a b a b default (bpFst a (repApp eM.hom a x))
      rw [a2ArrowCoeff_apply']; exact heM x
    · exact (sr_eq_zero_of_ne hb _).trans (sr_eq_zero_of_ne hb _).symm
  · rw [bp_eq_zero_of_isZero (isZero_simpleRep_obj ha) (isZero_simpleRep_obj ha) x,
      map_zero, map_zero]

private lemma exists_iso_a2RightOne_of_ne_zero (i j : Q) [Unique (i ⟶ j)]
    {c : (simpleRep k Q i).HomArrow (simpleRep k Q j ⊞ simpleRep k Q j)} (hc : c ≠ 0) :
    Nonempty (QuiverRep.arrowExtension (simpleRep k Q i)
      (simpleRep k Q j ⊞ simpleRep k Q j) c ≅ a2Ext (k := k) i j ⊞ simpleRep k Q j) := by
  let Sᵢ := simpleRep k Q i; let Sⱼ := simpleRep k Q j
  let f := c i j default; let u := f (srGen i)
  let α := srCoord j (bpFst j u); let β := srCoord j (bpSnd j u)
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0; push Not at h0; apply hc; ext a b e x
    by_cases ha : a = i
    · subst ha; by_cases hb : b = j
      · subst hb; obtain rfl := Subsingleton.elim e default
        obtain ⟨s, rfl⟩ := exists_eq_smul_srGen x
        have hu1 : bpFst b u = 0 := (srCoord b).injective (by rw [map_zero]; exact h0.1)
        have hu2 : bpSnd b u = 0 := (srCoord b).injective (by rw [map_zero]; exact h0.2)
        have hu0 : u = 0 := by rw [← bp_total b u, hu1, hu2, map_zero, map_zero, add_zero]
        change f (s • srGen a) = 0; rw [map_smul]; change s • u = 0; rw [hu0, smul_zero]
      · exact (bp_eq_zero_of_isZero (isZero_simpleRep_obj hb) (isZero_simpleRep_obj hb) _).trans
          (bp_eq_zero_of_isZero (isZero_simpleRep_obj hb) (isZero_simpleRep_obj hb) _).symm
    · rw [sr_eq_zero_of_ne ha x, map_zero, map_zero]
  have hu_val : u = bpInl j (α • srGen j) + bpInr j (β • srGen j) := by
    obtain ⟨c₁, hc₁⟩ := exists_eq_smul_srGen (bpFst j u)
    obtain ⟨c₂, hc₂⟩ := exists_eq_smul_srGen (bpSnd j u)
    rw [← bp_total j u, hc₁, hc₂, show α = c₁ by simp [α, hc₁], show β = c₂ by simp [β, hc₂]]
  have hiso : ∃ eN : Sⱼ ⊞ Sⱼ ≅ Sⱼ ⊞ Sⱼ, repApp eN.hom j u = bpInl j (srGen j) := by
    by_cases ha0 : α = 0
    · have hb0 : β ≠ 0 := hab.resolve_left (not_not.mpr ha0)
      let eN : Sⱼ ⊞ Sⱼ ≅ Sⱼ ⊞ Sⱼ := bpSwapScaleIso (inv_ne_zero hb0)
      refine ⟨eN, ?_⟩
      have h1 : bpFst j (repApp eN.hom j u) = srGen j := by
        have h' : bpFst j (repApp eN.hom j u) = β⁻¹ • bpSnd j u :=
          congrArg (fun g : Sⱼ ⊞ Sⱼ ⟶ Sⱼ ↦ (g.app j).hom u)
            (biprod.lift_fst (β⁻¹ • (biprod.snd : Sⱼ ⊞ Sⱼ ⟶ Sⱼ)) biprod.fst)
        rw [h', hu_val, ha0, zero_smul, map_zero, zero_add, bpSnd_bpInr, smul_smul,
          inv_mul_cancel₀ hb0, one_smul]
      have h2 : bpSnd j (repApp eN.hom j u) = 0 := by
        have h' : bpSnd j (repApp eN.hom j u) = bpFst j u :=
          congrArg (fun g : Sⱼ ⊞ Sⱼ ⟶ Sⱼ ↦ (g.app j).hom u)
            (biprod.lift_snd (β⁻¹ • (biprod.snd : Sⱼ ⊞ Sⱼ ⟶ Sⱼ)) biprod.fst)
        rw [h', hu_val, ha0, zero_smul, map_zero, zero_add, bpFst_bpInr]
      rw [← bp_total j (repApp eN.hom j u), h1, h2, map_zero, add_zero]
    · let eN : Sⱼ ⊞ Sⱼ ≅ Sⱼ ⊞ Sⱼ := bpRightShearIso β ha0
      refine ⟨eN, ?_⟩
      have h1 : bpFst j (repApp eN.hom j u) = srGen j := by
        have h' : bpFst j (repApp eN.hom j u) = α⁻¹ • bpFst j u :=
          congrArg (fun g : Sⱼ ⊞ Sⱼ ⟶ Sⱼ ↦ (g.app j).hom u)
            (biprod.lift_fst (α⁻¹ • (biprod.fst : Sⱼ ⊞ Sⱼ ⟶ Sⱼ)) (β • biprod.fst - α • biprod.snd))
        rw [h', hu_val, map_add, bpFst_bpInl, bpFst_bpInr, add_zero, smul_smul,
          inv_mul_cancel₀ ha0, one_smul]
      have h2 : bpSnd j (repApp eN.hom j u) = 0 := by
        have h' : bpSnd j (repApp eN.hom j u) = β • bpFst j u - α • bpSnd j u :=
          congrArg (fun g : Sⱼ ⊞ Sⱼ ⟶ Sⱼ ↦ (g.app j).hom u)
            (biprod.lift_snd (α⁻¹ • (biprod.fst : Sⱼ ⊞ Sⱼ ⟶ Sⱼ)) (β • biprod.fst - α • biprod.snd))
        rw [h', hu_val, map_add, map_add, bpFst_bpInl, bpFst_bpInr, bpSnd_bpInl, bpSnd_bpInr,
          add_zero, zero_add, smul_smul, smul_smul, mul_comm β α, sub_self]
      rw [← bp_total j (repApp eN.hom j u), h1, h2, map_zero, add_zero]
  obtain ⟨eN, heN⟩ := hiso
  refine ⟨(arrowExtensionMapIso (Iso.refl Sᵢ) eN c (a2RightStdArrow i j) fun {a b} e ↦ ?_).trans
    (a2RightStdIso i j)⟩
  ext x
  by_cases ha : a = i
  · subst ha; by_cases hb : b = j
    · subst hb; obtain rfl := Subsingleton.elim e default
      obtain ⟨s, rfl⟩ := exists_eq_smul_srGen x
      change repApp eN.hom b (f (s • srGen a)) =
        bpInl b (a2ArrowCoeff a b a b default (s • srGen a))
      rw [map_smul, map_smul, heN, a2ArrowCoeff_apply', map_smul, map_smul, srCoord_srGen,
        smul_eq_mul, mul_one]
    · exact (bp_eq_zero_of_isZero (isZero_simpleRep_obj hb) (isZero_simpleRep_obj hb) _).trans
        (bp_eq_zero_of_isZero (isZero_simpleRep_obj hb) (isZero_simpleRep_obj hb) _).symm
  · rw [sr_eq_zero_of_ne ha x, map_zero, map_zero]

private lemma quiverHallCount_simpleBiprod_simple_left [Finite k]
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [IsEmpty (i ⟶ i)] [IsEmpty (j ⟶ i)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleBiprodIsoClass i j) (simpleIsoClass i) L =
      if L = a2BiprodLeftZeroClass i j then Nat.card k + 1 else 0 := by
  classical
  have hS : Subsingleton ((simpleBiprodIsoClass (k := k) i j).repOf.HomArrow
      (simpleIsoClass (k := k) i).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def]
    simp only [dimVec_simpleBiprodIsoClass, dimVec_simpleIsoClass, Pi.add_apply]
    by_cases hb : b = i
    · subst hb; left
      have hai : a ≠ b := fun h ↦ IsEmpty.false (h ▸ e)
      have haj : a ≠ j := fun h ↦ IsEmpty.false (h ▸ e); simp [hai, haj]
    · right; simp [hb]
  have hiso : FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod
      (simpleIsoClass (k := k) i).repOf_isFinDim
      (simpleBiprodIsoClass (k := k) i j).repOf_isFinDim) = a2BiprodLeftZeroClass (k := k) i j := by
    rw [a2BiprodLeftZeroClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨biprod.mapIso (repOf_iso (simpleIsoClass_def i)).some
      (repOf_iso (simpleBiprodIsoClass_def i j)).some ≪≫ (biprod.associator _ _ _).symm⟩
  split_ifs with hL
  · subst hL; let L₀ := (simpleRep k Q i ⊞ simpleRep k Q i) ⊞ simpleRep k Q j
    have hL₀ : IsFinDim k Q L₀ := isFinDim_biprod (isFinDim_simpleBiprod i i) (isFinDim_simpleRep j)
    have _ (a : Q) : FiniteDimensional k (L₀.obj a) := isFinDim_iff.mp hL₀ ((Paths.of Q).obj a)
    rw [quiverHallCount_eq_natCard (isFinDim_simpleBiprod i j) (isFinDim_simpleRep i) hL₀
      (simpleBiprodIsoClass_def i j).symm (simpleIsoClass_def i).symm
      (a2BiprodLeftZeroClass_def i j).symm]
    have hzero : ∀ {a b : Q} (e : a ⟶ b), L₀.map e.toPath = 0 := fun e ↦
      biprod_map_toPath_eq_zero e (biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e)
        (simpleRep_map_toPath i e)) (simpleRep_map_toPath j e)
    have hdv (a : Q) : dimVector L₀ a =
        ((Pi.single i 1 : Q → ℕ) a + (Pi.single i 1 : Q → ℕ) a) + (Pi.single j 1 : Q → ℕ) a := by
      rw [dimVector_biprod _ _ (fun b ↦ isFinDim_iff.mp (isFinDim_simpleBiprod i i)
        ((Paths.of Q).obj b)) (finiteDimensional_simpleRep_obj j), Pi.add_apply,
        dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
        (finiteDimensional_simpleRep_obj i), Pi.add_apply, dimVector_simpleRep, dimVector_simpleRep]
    have hdim2 : Module.finrank k (L₀.obj i) = 2 := by
      change Module.finrank k (L₀.obj ((Paths.of Q).obj i)) = 2
      rw [← dimVector_apply, hdv i, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      rfl
    rw [← card_subrep_rank_two_at L₀ i hzero hdim2 (fun _ _ ↦ ⊥)]
    refine Nat.card_congr ⟨fun X ↦ ⟨X.1, ?_, fun a ha ↦ (Submodule.eq_bot_iff _).mpr
        fun x hx ↦ ?_⟩, fun X ↦ ⟨X.1, ?_, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hc := congr_fun (dimVector_eq_of_iso X.2.2.some) i
      rwa [dimVector_toQuiverRep_apply, dimVector_simpleRep, Pi.single_eq_same] at hc
    · have hz : Module.finrank k (X.1.toSubmodule a) = 0 := by
        rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso X.2.2.some) a,
          dimVector_simpleRep, Pi.single_eq_of_ne ha]
      exact (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp hz) x hx
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_quotientRep hL₀)
        (isFinDim_simpleBiprod i j) (quotientRep_map_toPath_eq_zero hzero X.1)
        (fun e ↦ biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e) (simpleRep_map_toPath j e))
        fun a ↦ ?_
      rw [dimVector_quotientRep_apply hL₀, hdv a,
        dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
          (finiteDimensional_simpleRep_obj j),
        Pi.add_apply, dimVector_simpleRep, dimVector_simpleRep]
      rcases eq_or_ne a i with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep L₀).toSubmodule a) = 1 := X.2.1
        rw [hx, Pi.single_eq_same, Pi.single_eq_of_ne hij]; rfl
      · have hx : (↑X : QuiverSubrep L₀).toSubmodule a = ⊥ := X.2.2 a ha
        rw [hx, finrank_bot, Nat.sub_zero, Pi.single_eq_of_ne ha, add_zero, zero_add]
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_toQuiverRep hL₀)
        (isFinDim_simpleRep i) (toQuiverRep_map_toPath_eq_zero hzero X.1)
        (simpleRep_map_toPath i) fun a ↦ ?_
      rw [dimVector_toQuiverRep_apply, dimVector_simpleRep]
      rcases eq_or_ne a i with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep L₀).toSubmodule a) = 1 := X.2.1
        rw [hx]; simp
      · have hx : (↑X : QuiverSubrep L₀).toSubmodule a = ⊥ := X.2.2 a ha
        rw [hx]; simp [ha]
  · exact quiverHallCount_eq_zero_of_homArrow_subsingleton hS (hiso.symm ▸ hL)

private lemma quiverHallCount_a2Ext_simple_left
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] [IsEmpty (i ⟶ i)] [IsEmpty (j ⟶ i)]
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (a2ExtIsoClass i j) (simpleIsoClass i) L =
      if L = a2BiprodLeftOneClass i j then 1 else 0 := by
  classical
  have hS : Subsingleton ((a2ExtIsoClass (k := k) i j).repOf.HomArrow
      (simpleIsoClass (k := k) i).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def]
    simp only [dimVec_a2ExtIsoClass, dimVec_simpleIsoClass, Pi.add_apply]
    by_cases hb : b = i
    · subst hb; left
      have hai : a ≠ b := fun h ↦ IsEmpty.false (h ▸ e)
      have haj : a ≠ j := fun h ↦ IsEmpty.false (h ▸ e); simp [hai, haj]
    · right; simp [hb]
  have hiso : FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod
      (simpleIsoClass (k := k) i).repOf_isFinDim
      (a2ExtIsoClass (k := k) i j).repOf_isFinDim) = a2BiprodLeftOneClass (k := k) i j := by
    rw [a2BiprodLeftOneClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨biprod.mapIso (repOf_iso (simpleIsoClass_def i)).some
      (repOf_iso (a2ExtIsoClass_def i j)).some ≪≫ biprod.braiding _ _⟩
  split_ifs with hL
  · subst hL; let L₀ := a2Ext (k := k) i j ⊞ simpleRep k Q i
    have hL₀ : IsFinDim k Q L₀ := isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep i)
    have _ (a : Q) : FiniteDimensional k (L₀.obj a) := isFinDim_iff.mp hL₀ ((Paths.of Q).obj a)
    rw [quiverHallCount_eq_natCard (isFinDim_a2Ext i j) (isFinDim_simpleRep i) hL₀
      (a2ExtIsoClass_def i j).symm (simpleIsoClass_def i).symm (a2BiprodLeftOneClass_def i j).symm]
    obtain ⟨X₀, hX₀⟩ := exists_subrep_biprod (a2Ext (k := k) i j) (simpleRep k Q i)
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun X Y ↦ Subtype.ext (QuiverSubrep.ext fun a ↦ ?_)⟩,
      ⟨⟨X₀, hX₀⟩⟩⟩
    let K : Submodule k (L₀.obj i) :=
      LinearMap.ker (bpFst (A := a2Ext (k := k) i j) (B := simpleRep k Q i) i)
    have hunique (Z : QuiverSubrep L₀) (hZ : Nonempty (Z.toQuiverRep ≅ simpleRep k Q i)) :
        Z.toSubmodule a = if h : a = i then h ▸ K else ⊥ := by
      split_ifs with ha
      · subst ha; dsimp only
        have hle : Z.toSubmodule a ≤ K := fun z hz ↦ by
          change bpFst (A := a2Ext (k := k) a j) (B := simpleRep k Q a) a z = 0
          have hzj : Z.toSubmodule j = ⊥ := Submodule.finrank_eq_zero.mp <| by
            rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso hZ.some) j,
              dimVector_simpleRep, Pi.single_eq_of_ne hij.symm]
          have hmap : (L₀.map (default : a ⟶ j).toPath).hom z = 0 := by
            have hm := Z.map_mem (default : a ⟶ j).toPath hz
            rwa [hzj, Submodule.mem_bot] at hm
          have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            ((biprod.fst : L₀ ⟶ a2Ext (k := k) a j).naturality (default : a ⟶ j).toPath)) z
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
          rw [hmap, map_zero] at hnat
          let w : QuiverRep.vertexSpace k Q (simpleRep k Q j) a ×
              QuiverRep.vertexSpace k Q (simpleRep k Q a) a :=
            bpFst (A := a2Ext (k := k) a j) (B := simpleRep k Q a) a z
          have hw : ((QuiverRep.arrowExtension (simpleRep k Q a) (simpleRep k Q j)
              (a2ArrowCoeff a j)).map (default : a ⟶ j).toPath).hom w = 0 := hnat.symm
          rw [QuiverRep.arrowExtension_map_toPath] at hw
          have hw1 : w.1 = 0 := sr_eq_zero_of_ne (i := j) hij w.1
          have hw2 : srCoord a w.2 = 0 := by
            have hfst : QuiverRep.mapₗ k Q (simpleRep k Q j) (default : a ⟶ j).toPath w.1 +
                a2ArrowCoeff a j a j default w.2 = 0 := congrArg Prod.fst hw
            rw [hw1, map_zero, zero_add, a2ArrowCoeff_apply'] at hfst
            by_contra hs0
            exact absurd (smul_eq_zero.mp hfst) (not_or.mpr ⟨hs0, srGen_ne_zero j⟩)
          change w = (0, 0)
          exact Prod.ext hw1 ((srCoord a).injective (by rw [map_zero]; exact hw2))
        refine Submodule.eq_of_le_of_finrank_eq hle ?_
        have hfz : Module.finrank k (Z.toSubmodule a) = 1 := by
          rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso hZ.some) a,
            dimVector_simpleRep, Pi.single_eq_same]
        have hker : Module.finrank k K = 1 := by
          have : FiniteDimensional k (QuiverRep.vertexSpace k Q L₀ a) := isFinDim_iff.mp hL₀ _
          have h1 : Module.finrank k (QuiverRep.vertexSpace k Q L₀ a) = 2 := by
            have hdv := dimVector_biprod (a2Ext (k := k) a j) (simpleRep k Q a)
              (fun b ↦ isFinDim_iff.mp (isFinDim_a2Ext a j) ((Paths.of Q).obj b))
              (finiteDimensional_simpleRep_obj a)
            have hi := congr_fun hdv a
            rw [Pi.add_apply, ← FinDimQuiverIsoClass.dimVec_isoClassOf (isFinDim_a2Ext a j),
              ← a2ExtIsoClass_def, dimVec_a2ExtIsoClass, Pi.add_apply, dimVector_simpleRep,
              Pi.single_eq_same, Pi.single_eq_of_ne hij, dimVector_apply] at hi
            exact hi
          have h2 : Module.finrank k (QuiverRep.vertexSpace k Q (a2Ext (k := k) a j) a) = 1 := by
            have hd := congr_fun (dimVec_a2ExtIsoClass (k := k) a j) a
            rw [a2ExtIsoClass_def, FinDimQuiverIsoClass.dimVec_isoClassOf, dimVector_apply] at hd
            change Module.finrank k ((a2Ext (k := k) a j).obj ((Paths.of Q).obj a)) = 1
            simpa [hij] using hd
          have hsurj : Function.Surjective
              (bpFst (A := a2Ext (k := k) a j) (B := simpleRep k Q a) a) :=
            fun y ↦ ⟨bpInl a y, bpFst_bpInl a y⟩
          have hrk := LinearMap.finrank_range_add_finrank_ker
            (bpFst (A := a2Ext (k := k) a j) (B := simpleRep k Q a) a)
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
          change Module.finrank k (QuiverRep.vertexSpace k Q (a2Ext (k := k) a j) a) +
              Module.finrank k K = Module.finrank k (QuiverRep.vertexSpace k Q L₀ a) at hrk
          omega
        omega
      · exact Submodule.finrank_eq_zero.mp <| by
          rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso hZ.some) a,
            dimVector_simpleRep, Pi.single_eq_of_ne ha]
    rw [hunique X.1 X.2.2, hunique Y.1 Y.2.2]
  · exact quiverHallCount_eq_zero_of_homArrow_subsingleton hS (hiso.symm ▸ hL)

private lemma quiverHallCount_simpleBiprodSelf_simple_left
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleBiprodIsoClass i i) (simpleIsoClass j) L =
      if L = a2BiprodLeftZeroClass i j ∨ L = a2BiprodLeftOneClass i j then 1 else 0 := by
  classical
  have hS : ∀ a : Q, dimVector (simpleRep k Q i ⊞ simpleRep k Q i) a = 0 ∨
      dimVector (simpleRep k Q j) a = 0 := fun a ↦ by
    rw [dimVector_simpleRep]; rcases eq_or_ne a j with rfl | hne
    · left; rw [dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
        (finiteDimensional_simpleRep_obj i)]; simp [dimVector_simpleRep, hij]
    · right; simp [hne]
  rw [simpleBiprodIsoClass_def, simpleIsoClass_def, a2BiprodLeftZeroClass_def,
    a2BiprodLeftOneClass_def]
  exact quiverHallCount_disjoint_two_classes (isFinDim_simpleBiprod i i) (isFinDim_simpleRep j)
    (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep i))
    hS (a2LeftStdArrow i j) (a2LeftStdIso i j)
    (fun _ hc ↦ exists_iso_a2LeftOne_of_ne_zero i j hc) L

private lemma quiverHallCount_simple_simpleBiprodSelf_left
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [IsEmpty (j ⟶ i)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass j) (simpleBiprodIsoClass i i) L =
      if L = a2BiprodLeftZeroClass i j then 1 else 0 := by
  classical
  have hS : Subsingleton ((simpleIsoClass (k := k) j).repOf.HomArrow
      (simpleBiprodIsoClass (k := k) i i).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def,
      dimVec_simpleIsoClass, dimVec_simpleBiprodIsoClass]
    by_cases ha : a = j
    · subst ha; right; exact by simp [show b ≠ i from fun h ↦ IsEmpty.false (h ▸ e)]
    · left; simp [ha]
  rw [simpleIsoClass_def, simpleBiprodIsoClass_def] at hS ⊢
  refine quiverHallCount_disjoint_single_biprod (isFinDim_simpleRep j) (isFinDim_simpleBiprod i i)
    (fun a ↦ by
      rw [dimVector_simpleRep]; rcases eq_or_ne a j with rfl | hne
      · right; rw [dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
          (finiteDimensional_simpleRep_obj i)]; simp [dimVector_simpleRep, hij]
      · left; simp [hne]) hS ?_ L
  rw [a2BiprodLeftZeroClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
  exact ⟨biprod.braiding _ _⟩

private lemma quiverHallCount_simple_simpleBiprodSelf_right
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass i) (simpleBiprodIsoClass j j) L =
      if L = a2BiprodRightZeroClass i j ∨ L = a2BiprodRightOneClass i j then 1 else 0 := by
  classical
  have hS : ∀ a : Q, dimVector (simpleRep k Q i) a = 0 ∨
      dimVector (simpleRep k Q j ⊞ simpleRep k Q j) a = 0 := fun a ↦ by
    rw [dimVector_simpleRep]; rcases eq_or_ne a i with rfl | hne
    · right; rw [dimVector_biprod _ _ (finiteDimensional_simpleRep_obj j)
        (finiteDimensional_simpleRep_obj j)]; simp [dimVector_simpleRep, hij.symm]
    · left; simp [hne]
  rw [simpleIsoClass_def, simpleBiprodIsoClass_def, a2BiprodRightZeroClass_def,
    a2BiprodRightOneClass_def]
  exact quiverHallCount_disjoint_two_classes (isFinDim_simpleRep i) (isFinDim_simpleBiprod j j)
    (isFinDim_biprod (isFinDim_a2Ext i j) (isFinDim_simpleRep j))
    hS (a2RightStdArrow i j) (a2RightStdIso i j)
    (fun _ hc ↦ exists_iso_a2RightOne_of_ne_zero i j hc) L

private lemma quiverHallCount_simpleBiprodSelf_simple_right
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [IsEmpty (j ⟶ i)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleBiprodIsoClass j j) (simpleIsoClass i) L =
      if L = a2BiprodRightZeroClass i j then 1 else 0 := by
  classical
  have hS : Subsingleton ((simpleBiprodIsoClass (k := k) j j).repOf.HomArrow
      (simpleIsoClass (k := k) i).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def,
      dimVec_simpleBiprodIsoClass, dimVec_simpleIsoClass]
    by_cases hb : b = i
    · subst hb; left; exact by simp [show a ≠ j from fun h ↦ IsEmpty.false (h ▸ e)]
    · right; simp [hb]
  rw [simpleBiprodIsoClass_def, simpleIsoClass_def] at hS ⊢
  refine quiverHallCount_disjoint_single_biprod (isFinDim_simpleBiprod j j) (isFinDim_simpleRep i)
    (fun a ↦ by
      rw [dimVector_simpleRep]; rcases eq_or_ne a i with rfl | hne
      · left; rw [dimVector_biprod _ _ (finiteDimensional_simpleRep_obj j)
          (finiteDimensional_simpleRep_obj j)]; simp [dimVector_simpleRep, hij.symm]
      · right; simp [hne]) hS ?_ L
  rw [a2BiprodRightZeroClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
  exact ⟨biprod.braiding _ _⟩

private lemma quiverHallCount_simple_simpleBiprod_right [Finite k]
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [IsEmpty (j ⟶ i)] [IsEmpty (j ⟶ j)] (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass j) (simpleBiprodIsoClass i j) L =
      if L = a2BiprodRightZeroClass i j then Nat.card k + 1 else 0 := by
  classical
  have hS : Subsingleton ((simpleIsoClass (k := k) j).repOf.HomArrow
      (simpleBiprodIsoClass (k := k) i j).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def,
      dimVec_simpleIsoClass, dimVec_simpleBiprodIsoClass]
    by_cases ha : a = j
    · subst ha; right
      have hbi : b ≠ i := fun h ↦ IsEmpty.false (h ▸ e)
      have hbj : b ≠ a := fun h ↦ IsEmpty.false (h ▸ e); simp [hbi, hbj]
    · left; simp [ha]
  have hiso : FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod
      (simpleBiprodIsoClass (k := k) i j).repOf_isFinDim
      (simpleIsoClass (k := k) j).repOf_isFinDim) = a2BiprodRightZeroClass (k := k) i j := by
    rw [a2BiprodRightZeroClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨biprod.mapIso (repOf_iso (simpleBiprodIsoClass_def i j)).some
      (repOf_iso (simpleIsoClass_def j)).some ≪≫ biprod.associator _ _ _⟩
  split_ifs with hL
  · subst hL; let L₀ := simpleRep k Q i ⊞ (simpleRep k Q j ⊞ simpleRep k Q j)
    have hL₀ : IsFinDim k Q L₀ := isFinDim_biprod (isFinDim_simpleRep i) (isFinDim_simpleBiprod j j)
    have _ (a : Q) : FiniteDimensional k (L₀.obj a) := isFinDim_iff.mp hL₀ ((Paths.of Q).obj a)
    rw [quiverHallCount_eq_natCard (isFinDim_simpleRep j) (isFinDim_simpleBiprod i j) hL₀
      (simpleIsoClass_def j).symm (simpleBiprodIsoClass_def i j).symm
      (a2BiprodRightZeroClass_def i j).symm]
    have hzero : ∀ {a b : Q} (e : a ⟶ b), L₀.map e.toPath = 0 := fun e ↦
      biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e)
        (biprod_map_toPath_eq_zero e (simpleRep_map_toPath j e) (simpleRep_map_toPath j e))
    have hdv (a : Q) : dimVector L₀ a =
        (Pi.single i 1 : Q → ℕ) a + ((Pi.single j 1 : Q → ℕ) a + (Pi.single j 1 : Q → ℕ) a) := by
      rw [dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
        (fun b ↦ isFinDim_iff.mp (isFinDim_simpleBiprod j j) ((Paths.of Q).obj b)), Pi.add_apply,
        dimVector_biprod _ _ (finiteDimensional_simpleRep_obj j)
        (finiteDimensional_simpleRep_obj j), Pi.add_apply, dimVector_simpleRep, dimVector_simpleRep]
    have hdim2 : Module.finrank k (L₀.obj j) = 2 := by
      change Module.finrank k (L₀.obj ((Paths.of Q).obj j)) = 2
      rw [← dimVector_apply, hdv j, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same]
    rw [← card_subrep_rank_two_at L₀ j hzero hdim2 (fun _ _ ↦ ⊤)]
    refine Nat.card_congr ⟨fun X ↦ ⟨X.1, ?_, fun a ha ↦ ?_⟩, fun X ↦ ⟨X.1, ?_, ?_⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hqj : dimVector X.1.quotientRep j = 1 := by
        rw [congr_fun (dimVector_eq_of_iso X.2.1.some) j, dimVector_simpleRep, Pi.single_eq_same]
      have hj := dimVector_quotientRep_apply hL₀ X.1 j
      rw [hqj, hdv j, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same] at hj; omega
    · have hqa : dimVector X.1.quotientRep a = 0 := by
        rw [congr_fun (dimVector_eq_of_iso X.2.1.some) a, dimVector_simpleRep,
          Pi.single_eq_of_ne ha]
      have hq := dimVector_quotientRep_apply hL₀ X.1 a; rw [hqa, dimVector_apply] at hq
      change 0 = Module.finrank k (L₀.obj a) - Module.finrank k (X.1.toSubmodule a) at hq
      have hle : Module.finrank k (X.1.toSubmodule a) ≤ Module.finrank k (L₀.obj a) :=
        Submodule.finrank_le _
      exact Submodule.eq_top_of_finrank_eq (by omega)
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_quotientRep hL₀)
        (isFinDim_simpleRep j) (quotientRep_map_toPath_eq_zero hzero X.1)
        (simpleRep_map_toPath j) fun a ↦ ?_
      rw [dimVector_quotientRep_apply hL₀, dimVector_simpleRep]
      rcases eq_or_ne a j with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep L₀).toSubmodule a) = 1 := X.2.1
        rw [hdv a, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, hx]; simp
      · have hx : (↑X : QuiverSubrep L₀).toSubmodule a = ⊤ := X.2.2 a ha
        rw [hx, finrank_top, dimVector_apply]
        change Module.finrank k (L₀.obj a) - Module.finrank k (L₀.obj a) = _
        rw [Nat.sub_self]; simp [ha]
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_toQuiverRep hL₀)
        (isFinDim_simpleBiprod i j) (toQuiverRep_map_toPath_eq_zero hzero X.1)
        (fun e ↦ biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e) (simpleRep_map_toPath j e))
        fun a ↦ ?_
      rw [dimVector_toQuiverRep_apply, dimVector_biprod _ _ (finiteDimensional_simpleRep_obj i)
        (finiteDimensional_simpleRep_obj j), Pi.add_apply, dimVector_simpleRep, dimVector_simpleRep]
      rcases eq_or_ne a j with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep L₀).toSubmodule a) = 1 := X.2.1
        rw [hx]; simp [hij]
      · have hx : (↑X : QuiverSubrep L₀).toSubmodule a = ⊤ := X.2.2 a ha
        rw [hx, finrank_top]
        change Module.finrank k (L₀.obj ((Paths.of Q).obj a)) = _
        rw [← dimVector_apply, hdv a, Pi.single_eq_of_ne ha, add_zero]
  · exact quiverHallCount_eq_zero_of_homArrow_subsingleton hS (hiso.symm ▸ hL)

private lemma quiverHallCount_simple_a2Ext_right
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)] {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] [IsEmpty (j ⟶ i)] [IsEmpty (j ⟶ j)]
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass j) (a2ExtIsoClass i j) L =
      if L = a2BiprodRightOneClass i j then 1 else 0 := by
  classical
  have hS : Subsingleton ((simpleIsoClass (k := k) j).repOf.HomArrow
      (a2ExtIsoClass (k := k) i j).repOf) := by
    refine homArrow_subsingleton_of_dimVector (FinDimQuiverIsoClass.repOf_isFinDim _)
      (FinDimQuiverIsoClass.repOf_isFinDim _) fun {a b} e ↦ ?_
    rw [← FinDimQuiverIsoClass.dimVec_def, ← FinDimQuiverIsoClass.dimVec_def,
      dimVec_simpleIsoClass, dimVec_a2ExtIsoClass]
    by_cases ha : a = j
    · subst ha; right
      have hbi : b ≠ i := fun h ↦ IsEmpty.false (h ▸ e)
      have hbj : b ≠ a := fun h ↦ IsEmpty.false (h ▸ e); simp [hbi, hbj]
    · left; simp [ha]
  have hiso : FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod
      (a2ExtIsoClass (k := k) i j).repOf_isFinDim
      (simpleIsoClass (k := k) j).repOf_isFinDim) = a2BiprodRightOneClass (k := k) i j := by
    rw [a2BiprodRightOneClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨biprod.mapIso (repOf_iso (a2ExtIsoClass_def i j)).some
      (repOf_iso (simpleIsoClass_def j)).some⟩
  split_ifs with hL
  · subst hL; let L₀ := simpleRep k Q j ⊞ a2Ext (k := k) i j
    have hL₀ : IsFinDim k Q L₀ := isFinDim_biprod (isFinDim_simpleRep j) (isFinDim_a2Ext i j)
    have _ (a : Q) : FiniteDimensional k (L₀.obj a) := isFinDim_iff.mp hL₀ ((Paths.of Q).obj a)
    have hLiso : FinDimQuiverIsoClass.isoClassOf hL₀ = a2BiprodRightOneClass (k := k) i j := by
      rw [a2BiprodRightOneClass_def, FinDimQuiverIsoClass.isoClassOf_eq_iff]
      exact ⟨biprod.braiding _ _⟩
    rw [quiverHallCount_eq_natCard (isFinDim_simpleRep j) (isFinDim_a2Ext i j) hL₀
      (simpleIsoClass_def j).symm (a2ExtIsoClass_def i j).symm hLiso]
    obtain ⟨X₀, hX₀⟩ := exists_subrep_biprod (simpleRep k Q j) (a2Ext (k := k) i j)
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun X Y ↦ Subtype.ext (QuiverSubrep.ext fun a ↦ ?_)⟩,
      ⟨⟨X₀, hX₀⟩⟩⟩
    let w₀ : QuiverRep.vertexSpace k Q (a2Ext (k := k) i j) j :=
      (srGen j, (0 : QuiverRep.vertexSpace k Q (simpleRep k Q i) j))
    let v₀ : L₀.obj j :=
      bpInr (A := simpleRep k Q j) (B := a2Ext (k := k) i j) j w₀
    have hunique (Z : QuiverSubrep L₀) (hZq : Nonempty (Z.quotientRep ≅ simpleRep k Q j))
        (hZt : Nonempty (Z.toQuiverRep ≅ a2Ext (k := k) i j)) :
        Z.toSubmodule a = if h : a = j then h ▸ Submodule.span k {v₀} else ⊤ := by
      split_ifs with ha
      · subst ha; dsimp only
        have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
          have h0' : bpInr (A := simpleRep k Q a) (B := a2Ext (k := k) i a) a w₀ = 0 := h0
          have hs : w₀ = 0 := (bpSnd_bpInr a w₀).symm.trans
            ((congrArg (bpSnd (A := simpleRep k Q a) (B := a2Ext (k := k) i a) a) h0').trans
              (map_zero _))
          exact srGen_ne_zero a (congrArg Prod.fst hs)
        have hmem : v₀ ∈ Z.toSubmodule a := by
          let u₁ : QuiverRep.vertexSpace k Q (a2Ext (k := k) i a) i :=
            ((0 : QuiverRep.vertexSpace k Q (simpleRep k Q a) i), srGen i)
          let u₀ : L₀.obj i :=
            bpInr (A := simpleRep k Q a) (B := a2Ext (k := k) i a) i u₁
          have htop_i : Z.toSubmodule i = ⊤ := by
            have hqi : dimVector Z.quotientRep i = 0 := by
              rw [congr_fun (dimVector_eq_of_iso hZq.some) i, dimVector_simpleRep,
                Pi.single_eq_of_ne hij]
            have hq := dimVector_quotientRep_apply hL₀ Z i; rw [hqi, dimVector_apply] at hq
            change 0 = Module.finrank k (L₀.obj i) - Module.finrank k (Z.toSubmodule i) at hq
            have hle : Module.finrank k (Z.toSubmodule i) ≤ Module.finrank k (L₀.obj i) :=
              Submodule.finrank_le _
            exact Submodule.eq_top_of_finrank_eq (by omega)
          have hm := Z.map_mem (default : i ⟶ a).toPath (htop_i ▸ Submodule.mem_top : u₀ ∈ _)
          have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            ((biprod.inr : a2Ext (k := k) i a ⟶ L₀).naturality (default : i ⟶ a).toPath)) u₁
          change ((L₀.map (default : i ⟶ a).toPath).hom u₀) ∈ Z.toSubmodule a at hm
          rw [show ((L₀.map (default : i ⟶ a).toPath).hom u₀) =
            bpInr a (((a2Ext (k := k) i a).map (default : i ⟶ a).toPath).hom u₁) from
            hnat.symm] at hm
          have ha2 : ((a2Ext (k := k) i a).map (default : i ⟶ a).toPath).hom u₁ = w₀ := by
            have hmA := QuiverRep.arrowExtension_map_toPath (simpleRep k Q i) (simpleRep k Q a)
              (a2ArrowCoeff i a) (default : i ⟶ a) u₁
            have hz2 : QuiverRep.mapₗ k Q (simpleRep k Q i) (default : i ⟶ a).toPath (srGen i) =
                0 := by rw [QuiverRep.mapₗ_apply (k := k), simpleRep_map_toPath]; rfl
            refine hmA.trans (Prod.ext ?_ hz2)
            change QuiverRep.mapₗ k Q (simpleRep k Q a) (default : i ⟶ a).toPath 0 +
              a2ArrowCoeff i a i a default (srGen i) = srGen a
            rw [map_zero, zero_add, a2ArrowCoeff_apply', srCoord_srGen, one_smul]
          rwa [ha2] at hm
        refine (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) ?_).symm
        have hfz : Module.finrank k (Z.toSubmodule a) = 1 := by
          have hd := congr_fun (dimVec_a2ExtIsoClass (k := k) i a) a
          rw [a2ExtIsoClass_def, FinDimQuiverIsoClass.dimVec_isoClassOf] at hd
          rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso hZt.some) a]
          simpa [hij.symm] using hd
        exact (finrank_span_singleton hv₀_ne).trans hfz.symm
      · have hqa : dimVector Z.quotientRep a = 0 := by
          rw [congr_fun (dimVector_eq_of_iso hZq.some) a, dimVector_simpleRep,
            Pi.single_eq_of_ne ha]
        have hq := dimVector_quotientRep_apply hL₀ Z a; rw [hqa, dimVector_apply] at hq
        change 0 = Module.finrank k (L₀.obj a) - Module.finrank k (Z.toSubmodule a) at hq
        have hle : Module.finrank k (Z.toSubmodule a) ≤ Module.finrank k (L₀.obj a) :=
          Submodule.finrank_le _
        exact Submodule.eq_top_of_finrank_eq (by omega)
    rw [hunique X.1 X.2.1 X.2.2, hunique Y.1 Y.2.1 Y.2.2]
  · exact quiverHallCount_eq_zero_of_homArrow_subsingleton hS (hiso.symm ▸ hL)

private lemma twistedHallBasis_mul_single [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)]
    (R : Type*) [CommRing R] (v : Rˣ) (A B C : FinDimQuiverIsoClass.{u, v, w, u} k Q)
    (e : ℤ) (c : ℕ)
    (he : eulerForm Q (natCastDimVecHom Q A.dimVec) (natCastDimVecHom Q B.dimVec) = e)
    (hcnt : ∀ L, quiverHallCount A B L = if L = C then c else 0) :
    twistedHallBasis R v A * twistedHallBasis R v B =
      ((v ^ e : Rˣ).val * (c : R)) • twistedHallBasis R v C := by
  classical
  ext L
  simp only [twistedHallBasis_mul, twistedHallCoeff_apply, he, hcnt,
    RingelHallAlgebra.BridgelandAlg.coeff_smul, coeff_twistedHallBasis, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases h : L = C <;> simp [h, Ne.symm]

private lemma twistedHallBasis_mul_pair [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq (FinDimQuiverIsoClass.{u, v, w, u} k Q)]
    (R : Type*) [CommRing R] (v : Rˣ) (A B C₀ C₁ : FinDimQuiverIsoClass.{u, v, w, u} k Q)
    (hne : C₁ ≠ C₀) (e : ℤ)
    (he : eulerForm Q (natCastDimVecHom Q A.dimVec) (natCastDimVecHom Q B.dimVec) = e)
    (hcnt : ∀ L, quiverHallCount A B L = if L = C₀ ∨ L = C₁ then 1 else 0) :
    twistedHallBasis R v A * twistedHallBasis R v B =
      (v ^ e : Rˣ).val • (twistedHallBasis R v C₀ + twistedHallBasis R v C₁) := by
  classical
  ext L
  simp only [twistedHallBasis_mul, twistedHallCoeff_apply, he, hcnt,
    RingelHallAlgebra.BridgelandAlg.coeff_smul, RingelHallAlgebra.BridgelandAlg.coeff_add,
    coeff_twistedHallBasis, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases h1 : L = C₀
  · subst h1; simp [hne]
  · by_cases h2 : L = C₁
    · subst h2; simp [hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma twistedHallBasis_a2_left_triples [Finite k] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] [IsEmpty (i ⟶ i)] [IsEmpty (j ⟶ i)] :
    (twistedHallBasis R v (simpleIsoClass (k := k) i) ^ 2 *
        twistedHallBasis R v (simpleIsoClass (k := k) j) =
      ((v⁻¹ : Rˣ).val * (Nat.card k + 1 : R)) •
        (twistedHallBasis R v (a2BiprodLeftZeroClass (k := k) i j) +
          twistedHallBasis R v (a2BiprodLeftOneClass (k := k) i j))) ∧
    (twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) j) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) =
      (Nat.card k + 1 : R) • twistedHallBasis R v (a2BiprodLeftZeroClass (k := k) i j) +
        twistedHallBasis R v (a2BiprodLeftOneClass (k := k) i j)) ∧
    (twistedHallBasis R v (simpleIsoClass (k := k) j) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) ^ 2 =
      ((v : R) * (Nat.card k + 1 : R)) •
        twistedHallBasis R v (a2BiprodLeftZeroClass (k := k) i j)) := by
  classical
  have hne := a2BiprodLeftOneClass_ne_a2BiprodLeftZeroClass (k := k) i j
  have hv : (v : R) * (v⁻¹ : Rˣ).val = 1 := by simp
  have he1 : eulerForm Q (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) i i).dimVec)
      (natCastDimVecHom Q (simpleIsoClass (k := k) j).dimVec) = -2 := by
    rw [dimVec_simpleBiprodIsoClass, dimVec_simpleIsoClass, map_add, map_add,
      LinearMap.add_apply, eulerForm_single_single_natCast]
    simp [hij]
  have he2 : eulerForm Q (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) i j).dimVec)
      (natCastDimVecHom Q (simpleIsoClass (k := k) i).dimVec) = 1 := by
    rw [dimVec_simpleBiprodIsoClass, dimVec_simpleIsoClass, map_add, map_add,
      LinearMap.add_apply, eulerForm_single_single_natCast, eulerForm_single_single_natCast]
    simp [hij.symm]
  have he3 : eulerForm Q (natCastDimVecHom Q (a2ExtIsoClass (k := k) i j).dimVec)
      (natCastDimVecHom Q (simpleIsoClass (k := k) i).dimVec) = 1 := by
    rw [dimVec_a2ExtIsoClass, dimVec_simpleIsoClass, map_add, map_add,
      LinearMap.add_apply, eulerForm_single_single_natCast, eulerForm_single_single_natCast]
    simp [hij.symm]
  have he4 : eulerForm Q (natCastDimVecHom Q (simpleIsoClass (k := k) j).dimVec)
      (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) i i).dimVec) = 0 := by
    rw [dimVec_simpleIsoClass, dimVec_simpleBiprodIsoClass, map_add, map_add,
      eulerForm_single_single_natCast]
    simp [hij.symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, twistedHallBasis_simple_mul_sq, smul_mul_assoc,
      twistedHallBasis_mul_pair R v _ _ _ _ hne (-2) he1
        (fun L ↦ quiverHallCount_simpleBiprodSelf_simple_left hij L), smul_smul]
    congr 1; simp only [zpow_neg, zpow_two, mul_inv_rev, Units.val_mul]
    calc (v : R) * (Nat.card k + 1 : R) * ((v⁻¹ : Rˣ).val * (v⁻¹ : Rˣ).val)
        = ((v : R) * (v⁻¹ : Rˣ).val) * ((v⁻¹ : Rˣ).val * (Nat.card k + 1 : R)) := by ring
      _ = (v⁻¹ : Rˣ).val * (Nat.card k + 1 : R) := by rw [hv, one_mul]
  · rw [twistedHallBasis_simple_mul_unique R v hij, smul_mul_assoc, add_mul,
      twistedHallBasis_mul_single R v _ _ _ 1 (Nat.card k + 1) he2
        (fun L ↦ quiverHallCount_simpleBiprod_simple_left hij L),
      twistedHallBasis_mul_single R v _ _ _ 1 1 he3
        (fun L ↦ quiverHallCount_a2Ext_simple_left hij L)]
    simp only [zpow_one, Nat.cast_add, Nat.cast_one, mul_one, smul_add, smul_smul, ← mul_assoc,
      Units.inv_mul, one_mul, one_smul]
  · rw [pow_two, twistedHallBasis_simple_mul_sq, mul_smul_comm,
      twistedHallBasis_mul_single R v _ _ _ 0 1 he4
        (fun L ↦ quiverHallCount_simple_simpleBiprodSelf_left hij L)]
    simp

private lemma twistedHallBasis_a2_right_triples [Finite k] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j)
    [Unique (i ⟶ j)] [IsEmpty (j ⟶ i)] [IsEmpty (j ⟶ j)] :
    (twistedHallBasis R v (simpleIsoClass (k := k) j) ^ 2 *
        twistedHallBasis R v (simpleIsoClass (k := k) i) =
      ((v : R) * (Nat.card k + 1 : R)) •
        twistedHallBasis R v (a2BiprodRightZeroClass (k := k) i j)) ∧
    (twistedHallBasis R v (simpleIsoClass (k := k) j) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) j) =
      (Nat.card k + 1 : R) • twistedHallBasis R v (a2BiprodRightZeroClass (k := k) i j) +
        twistedHallBasis R v (a2BiprodRightOneClass (k := k) i j)) ∧
    (twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) j) ^ 2 =
      ((v⁻¹ : Rˣ).val * (Nat.card k + 1 : R)) •
        (twistedHallBasis R v (a2BiprodRightZeroClass (k := k) i j) +
          twistedHallBasis R v (a2BiprodRightOneClass (k := k) i j))) := by
  classical
  have hne := a2BiprodRightOneClass_ne_a2BiprodRightZeroClass (k := k) i j
  have hv : (v : R) * (v⁻¹ : Rˣ).val = 1 := by simp
  have he1 : eulerForm Q (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) j j).dimVec)
      (natCastDimVecHom Q (simpleIsoClass (k := k) i).dimVec) = 0 := by
    rw [dimVec_simpleBiprodIsoClass, dimVec_simpleIsoClass, map_add, map_add,
      LinearMap.add_apply, eulerForm_single_single_natCast]
    simp [hij.symm]
  have he2 : eulerForm Q (natCastDimVecHom Q (simpleIsoClass (k := k) j).dimVec)
      (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) i j).dimVec) = 1 := by
    rw [dimVec_simpleIsoClass, dimVec_simpleBiprodIsoClass, map_add, map_add,
      eulerForm_single_single_natCast, eulerForm_single_single_natCast]
    simp [hij.symm]
  have he3 : eulerForm Q (natCastDimVecHom Q (simpleIsoClass (k := k) j).dimVec)
      (natCastDimVecHom Q (a2ExtIsoClass (k := k) i j).dimVec) = 1 := by
    rw [dimVec_simpleIsoClass, dimVec_a2ExtIsoClass, map_add, map_add,
      eulerForm_single_single_natCast, eulerForm_single_single_natCast]
    simp [hij.symm]
  have he4 : eulerForm Q (natCastDimVecHom Q (simpleIsoClass (k := k) i).dimVec)
      (natCastDimVecHom Q (simpleBiprodIsoClass (k := k) j j).dimVec) = -2 := by
    rw [dimVec_simpleIsoClass, dimVec_simpleBiprodIsoClass, map_add, map_add,
      eulerForm_single_single_natCast]
    simp [hij]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, twistedHallBasis_simple_mul_sq, smul_mul_assoc,
      twistedHallBasis_mul_single R v _ _ _ 0 1 he1
        (fun L ↦ quiverHallCount_simpleBiprodSelf_simple_right hij L)]
    simp
  · rw [mul_assoc, twistedHallBasis_simple_mul_unique R v hij, mul_smul_comm, mul_add,
      twistedHallBasis_mul_single R v _ _ _ 1 (Nat.card k + 1) he2
        (fun L ↦ quiverHallCount_simple_simpleBiprod_right hij L),
      twistedHallBasis_mul_single R v _ _ _ 1 1 he3
        (fun L ↦ quiverHallCount_simple_a2Ext_right hij L)]
    simp only [zpow_one, Nat.cast_add, Nat.cast_one, mul_one, smul_add, smul_smul, ← mul_assoc,
      Units.inv_mul, one_mul, one_smul]
  · rw [pow_two, twistedHallBasis_simple_mul_sq, mul_smul_comm,
      twistedHallBasis_mul_pair R v _ _ _ _ hne (-2) he4
        (fun L ↦ quiverHallCount_simple_simpleBiprodSelf_right hij L), smul_smul]
    congr 1; simp only [zpow_neg, zpow_two, mul_inv_rev, Units.val_mul]
    calc (v : R) * (Nat.card k + 1 : R) * ((v⁻¹ : Rˣ).val * (v⁻¹ : Rˣ).val)
        = ((v : R) * (v⁻¹ : Rˣ).val) * ((v⁻¹ : Rˣ).val * (Nat.card k + 1 : R)) := by ring
      _ = (v⁻¹ : Rˣ).val * (Nat.card k + 1 : R) := by rw [hv, one_mul]

private lemma a2_serre_combine {M : Type*} [AddCommGroup M] (R : Type*) [CommRing R] [Module R M]
    (v : Rˣ) (q : R) (B₀ B₁ : M) :
    ((v⁻¹ : Rˣ).val * (q + 1)) • (B₀ + B₁) - ((v : R) + (v⁻¹ : Rˣ).val) • ((q + 1) • B₀ + B₁) +
        ((v : R) * (q + 1)) • B₀ =
      ((v⁻¹ : Rˣ).val * (q - (v : R) ^ 2)) • B₁ := by
  have hv : (v⁻¹ : Rˣ).val * (v : R) = 1 := by simp
  have hc0 : (v⁻¹ : Rˣ).val * (q + 1) - ((v : R) + (v⁻¹ : Rˣ).val) * (q + 1) +
      (v : R) * (q + 1) = 0 := by ring
  have hc1 : (v⁻¹ : Rˣ).val * (q + 1) - ((v : R) + (v⁻¹ : Rˣ).val) =
      (v⁻¹ : Rˣ).val * (q - (v : R) ^ 2) := by
    calc (v⁻¹ : Rˣ).val * (q + 1) - ((v : R) + (v⁻¹ : Rˣ).val)
        = (v⁻¹ : Rˣ).val * q - (v : R) := by ring
      _ = (v⁻¹ : Rˣ).val * q - ((v⁻¹ : Rˣ).val * (v : R)) * (v : R) := by rw [hv, one_mul]
      _ = (v⁻¹ : Rˣ).val * (q - (v : R) ^ 2) := by ring
  calc ((v⁻¹ : Rˣ).val * (q + 1)) • (B₀ + B₁) - ((v : R) + (v⁻¹ : Rˣ).val) • ((q + 1) • B₀ + B₁) +
        ((v : R) * (q + 1)) • B₀
      = ((v⁻¹ : Rˣ).val * (q + 1) - ((v : R) + (v⁻¹ : Rˣ).val) * (q + 1) +
          (v : R) * (q + 1)) • B₀ +
        ((v⁻¹ : Rˣ).val * (q + 1) - ((v : R) + (v⁻¹ : Rˣ).val)) • B₁ := by
        simp only [smul_add, add_smul, sub_smul, smul_smul, mul_add, add_mul, mul_one]
        abel
    _ = ((v⁻¹ : Rˣ).val * (q - (v : R) ^ 2)) • B₁ := by rw [hc0, zero_smul, zero_add, hc1]

/-- General left `A₂` quantum Serre difference in `QuiverTwistedHallAlg`. -/
theorem twistedHallBasis_a2_serre_left_diff [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j) [Unique (i ⟶ j)]
    [IsEmpty (i ⟶ i)] [IsEmpty (j ⟶ i)] :
    let x := twistedHallBasis R v (simpleIsoClass (k := k) i)
    let y := twistedHallBasis R v (simpleIsoClass (k := k) j)
    x ^ 2 * y - ((v : R) + (v⁻¹ : Rˣ).val) • (x * y * x) + y * x ^ 2 =
      ((v⁻¹ : Rˣ).val * ((Nat.card k : R) - (v : R) ^ 2)) •
        twistedHallBasis R v (a2BiprodLeftOneClass (k := k) i j) := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := twistedHallBasis_a2_left_triples (k := k) R v hij
  rw [h1, h2, h3]; exact a2_serre_combine R v (Nat.card k : R) _ _

/-- Left `A₂` quantum Serre relation `[S_i]^2 [S_j] - (v + v⁻¹) [S_i][S_j][S_i] + [S_j][S_i]^2 = 0`
when `v^2 = |k|`. -/
theorem twistedHallBasis_a2_serre_left [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) (hv : (v : R) ^ 2 = (Nat.card k : R)) {i j : Q}
    (hij : i ≠ j) [Unique (i ⟶ j)] [IsEmpty (i ⟶ i)] [IsEmpty (j ⟶ i)] :
    let x := twistedHallBasis R v (simpleIsoClass (k := k) i)
    let y := twistedHallBasis R v (simpleIsoClass (k := k) j)
    x ^ 2 * y - ((v : R) + (v⁻¹ : Rˣ).val) • (x * y * x) + y * x ^ 2 = 0 := by
  dsimp only
  rw [twistedHallBasis_a2_serre_left_diff (k := k) R v hij, hv, sub_self, mul_zero, zero_smul]

/-- General right `A₂` quantum Serre difference in `QuiverTwistedHallAlg`. -/
theorem twistedHallBasis_a2_serre_right_diff [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j) [Unique (i ⟶ j)]
    [IsEmpty (j ⟶ i)] [IsEmpty (j ⟶ j)] :
    let x := twistedHallBasis R v (simpleIsoClass (k := k) i)
    let y := twistedHallBasis R v (simpleIsoClass (k := k) j)
    y ^ 2 * x - ((v : R) + (v⁻¹ : Rˣ).val) • (y * x * y) + x * y ^ 2 =
      ((v⁻¹ : Rˣ).val * ((Nat.card k : R) - (v : R) ^ 2)) •
        twistedHallBasis R v (a2BiprodRightOneClass (k := k) i j) := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := twistedHallBasis_a2_right_triples (k := k) R v hij
  rw [h1, h2, h3]
  have hre : ∀ a b c : QuiverTwistedHallAlg R v k Q, a - b + c = c - b + a := fun _ _ _ ↦ by abel
  rw [hre]; exact a2_serre_combine R v (Nat.card k : R) _ _

/-- Right `A₂` quantum Serre relation `[S_j]^2 [S_i] - (v + v⁻¹) [S_j][S_i][S_j] + [S_i][S_j]^2 = 0`
when `v^2 = |k|`. -/
theorem twistedHallBasis_a2_serre_right [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) (hv : (v : R) ^ 2 = (Nat.card k : R)) {i j : Q}
    (hij : i ≠ j) [Unique (i ⟶ j)] [IsEmpty (j ⟶ i)] [IsEmpty (j ⟶ j)] :
    let x := twistedHallBasis R v (simpleIsoClass (k := k) i)
    let y := twistedHallBasis R v (simpleIsoClass (k := k) j)
    y ^ 2 * x - ((v : R) + (v⁻¹ : Rˣ).val) • (y * x * y) + x * y ^ 2 = 0 := by
  dsimp only
  rw [twistedHallBasis_a2_serre_right_diff (k := k) R v hij, hv, sub_self, mul_zero, zero_smul]

/-- Concrete witness: on `Kronecker Unit` over `GaloisField 2 2`, both `A₂` Serre combinations
vanish at `v = 2`. -/
theorem twistedHallBasis_a2_serre_kronecker_vanish :
    let v : ℚˣ := Units.mk0 2 (by norm_num)
    let x := twistedHallBasis (k := GaloisField 2 2) (Q := TauCeti.Quiver.Kronecker Unit) ℚ v
      (simpleIsoClass .src)
    let y := twistedHallBasis (k := GaloisField 2 2) (Q := TauCeti.Quiver.Kronecker Unit) ℚ v
      (simpleIsoClass .tgt)
    (x ^ 2 * y - ((v : ℚ) + (v⁻¹ : ℚˣ).val) • (x * y * x) + y * x ^ 2 = 0) ∧
    (y ^ 2 * x - ((v : ℚ) + (v⁻¹ : ℚˣ).val) • (y * x * y) + x * y ^ 2 = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Unique ((TauCeti.Quiver.Kronecker.src : TauCeti.Quiver.Kronecker Unit) ⟶ .tgt) :=
    ⟨⟨TauCeti.Quiver.Kronecker.arrow ()⟩, fun _ ↦ rfl⟩
  have hcard : (Nat.card (GaloisField 2 2) : ℚ) = 4 := by
    rw [GaloisField.card 2 2 (by decide)]; norm_num
  have hv : ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) ^ 2 =
      (Nat.card (GaloisField 2 2) : ℚ) := by rw [hcard]; norm_num
  exact ⟨twistedHallBasis_a2_serre_left ℚ _ hv TauCeti.Quiver.Kronecker.src_ne_tgt,
    twistedHallBasis_a2_serre_right ℚ _ hv TauCeti.Quiver.Kronecker.src_ne_tgt⟩

/-- Sharpness witness: on `Kronecker Unit` over `GaloisField 2 2`, both `A₂` Serre combinations
are nonzero at `v = 1`. -/
theorem twistedHallBasis_a2_serre_kronecker_ne_zero :
    let x := twistedHallBasis (k := GaloisField 2 2) (Q := TauCeti.Quiver.Kronecker Unit) ℚ 1
      (simpleIsoClass .src)
    let y := twistedHallBasis (k := GaloisField 2 2) (Q := TauCeti.Quiver.Kronecker Unit) ℚ 1
      (simpleIsoClass .tgt)
    (x ^ 2 * y - ((1 : ℚ) + ((1⁻¹ : ℚˣ).val)) • (x * y * x) + y * x ^ 2 ≠ 0) ∧
    (y ^ 2 * x - ((1 : ℚ) + ((1⁻¹ : ℚˣ).val)) • (y * x * y) + x * y ^ 2 ≠ 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Unique ((TauCeti.Quiver.Kronecker.src : TauCeti.Quiver.Kronecker Unit) ⟶ .tgt) :=
    ⟨⟨TauCeti.Quiver.Kronecker.arrow ()⟩, fun _ ↦ rfl⟩
  have hcard : (Nat.card (GaloisField 2 2) : ℚ) = 4 := by
    rw [GaloisField.card 2 2 (by decide)]; norm_num
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hL := twistedHallBasis_a2_serre_left_diff (k := GaloisField 2 2)
      (Q := TauCeti.Quiver.Kronecker Unit) ℚ (1 : ℚˣ) TauCeti.Quiver.Kronecker.src_ne_tgt
    dsimp only at hL; simp only [Units.val_one] at hL; rw [h0] at hL
    have hc := congrArg (fun f : QuiverTwistedHallAlg ℚ (1 : ℚˣ) (GaloisField 2 2)
        (TauCeti.Quiver.Kronecker Unit) ↦ f.coeff (a2BiprodLeftOneClass .src .tgt)) hL.symm
    simp [hcard] at hc; norm_num at hc
  · have hR := twistedHallBasis_a2_serre_right_diff (k := GaloisField 2 2)
      (Q := TauCeti.Quiver.Kronecker Unit) ℚ (1 : ℚˣ) TauCeti.Quiver.Kronecker.src_ne_tgt
    dsimp only at hR; simp only [Units.val_one] at hR; rw [h0] at hR
    have hc := congrArg (fun f : QuiverTwistedHallAlg ℚ (1 : ℚˣ) (GaloisField 2 2)
        (TauCeti.Quiver.Kronecker Unit) ↦ f.coeff (a2BiprodRightOneClass .src .tgt)) hR.symm
    simp [hcard] at hc; norm_num at hc

end ArrowSerre
end HallAlgebra
