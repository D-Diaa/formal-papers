/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComul

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone
import TauCeti.Topology.Homotopy.Extension.Sphere

/-!
# Odd-Prime Moore Smash Homotopy Products, Exact Hurewicz Compatibility, and Sharpness

Following J. A. Neisendorfer (*Algebraic Methods in Unstable Homotopy Theory*, Ch. 1–2),
W. Browder (LNM **657**, Springer, 1978), and A. Hatcher (*Algebraic Topology*, §§2.2, 3.B), this
module builds on `MooreSmashComul` under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems, `0` `import all`):

1. **Sign-Normalized Homotopy Pairings & Exact `+1`-Sign Hurewicz Laws**:
   constructs sign-normalized pairings `mooreSuspSmashProd22` (degrees `(2, 2) → 4`),
   `mooreSuspSmashProdRight2` (degrees `(a + 3, 2) → a + 5`, `AddMonoidHom` in argument 1), and
   the general bilinear pairing `mooreSuspSmashProd` (degrees `(a + 3, b + 3) → a + b + 6`,
   `AddMonoidHom` in both arguments via Eckmann–Hilton `mul_reducedSuspension_eq_loopMul`),
   together with transported pairings on `MooreModHomotopy.ModHomotopyGroup`, all satisfying
   **exact `+1`-sign** compatibility with `mooreSuspHurewiczHom` and `TopCat.singularHomologyCross`.
2. **Ground Witness & Sharpness Counterexample**:
   certifies `witness_mooreSuspSmashProd_sphere3_ne_zero` on `S³ ∧ S³` at `d = 3`, and proves
   `sharpness_no_cross_lift_sphere3_prod`: on the Cartesian product `S³ × S³`, EVERY continuous
   map `f : MooreSusp 3 3 → S³ × S³` induces `0` on `H_6(·; ℤ/3)` while `[S³]_3 × [S³]_3 ≠ 0`,
   showing that landing in `X ∧ Y` (or composing with a wedge-nullhomotopic map `X × Y → Z`) is
   mathematically forced.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory Function Metric Set
  TauCeti Topology Topology.Homotopy Topology.RelCWComplex
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereSmashCross
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSuspHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComul
open scoped TensorProduct Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashProduct

private abbrev singH (M : ModuleCat.{0} ℤ) (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

private abbrev MS (k d : ℕ) : Type := MooreSusp k d

private abbrev msBase (k d : ℕ) : MS k d := mooreSuspBase k d

private abbrev MC (k d : ℕ) : Type := MooreCone k d

private abbrev mcBase (k d : ℕ) : MC k d := mooreConeBase k d

/-! ### 1. General Comultiplication, Sign-Normalized Pairings, and Exact Hurewicz Laws -/

section SignNormalizedPairings

/-- General suspension-level odd-prime Moore smash comultiplication
`MooreSusp (a + b + 3) d → MooreSusp a d ∧ MooreSusp b d` (`\label{def:sct-msp-comul-gen}`). -/
def comulSuspGeneral (a b : ℕ) {d : ℕ} (hd : Odd d) :
    C(MooreSusp (a + b + 3) d,
      SmashProduct (MooreSusp a d) (mooreSuspBase a d) (MooreSusp b d) (mooreSuspBase b d)) :=
  (toCMap (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm).comp
    (ReducedSuspension.map
      ((comulSuspIter a b hd).comp (toCMap (reducedSuspensionMooreConeHomeo (a + b + 2) d).symm))
      (by
        change comulSuspIter a b hd
          ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm (mcBase (a + b + 2 + 1) d)) = _
        rw [(reducedSuspensionMooreConeHomeo (a + b + 2) d).symm_apply_eq.2
            (reducedSuspensionMooreConeHomeo_basepoint (a + b + 2) d).symm,
          comulSuspIter_basepoint]))

@[simp]
theorem comulSuspGeneral_basepoint (a b : ℕ) {d : ℕ} (hd : Odd d) :
    comulSuspGeneral a b hd (mooreSuspBase (a + b + 3) d) =
      SmashProduct.basepoint (mooreSuspBase a d) (mooreSuspBase b d) := by
  change (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
    (ReducedSuspension.map _ _ _) = _
  rw [ReducedSuspension.map_basepoint]
  exact (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm_apply_eq.2
    (SmashProduct.reducedSuspensionRightHomeomorph_basepoint _ _).symm

/-- Universal unit sign `comulSuspGeneralSign a b ∈ {1, -1}` of `comulSuspGeneral a b hd`
(`\label{thm:sct-msp-comul-gen}`). -/
def comulSuspGeneralSign (a b : ℕ) : ℤ :=
  comulSuspIterSign a (b + 1)

theorem comulSuspGeneralSign_eq_one_or_neg_one (a b : ℕ) :
    comulSuspGeneralSign a b = 1 ∨ comulSuspGeneralSign a b = -1 :=
  comulSuspIterSign_eq_one_or_neg_one a (b + 1)

theorem comulSuspGeneral_fundClass (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (a b d : ℕ) (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + b + 3 + 3)).obj M).map
        (TopCat.ofHom (comulSuspGeneral a b hd))).hom
      (mooreSuspFundClassCoeff M q (a + b + 3) d hdM) =
      comulSuspGeneralSign a b •
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + b + 3 + 3)).obj M).map
            (TopCat.ofHom (SmashProduct.mk (mooreSuspBase a d) (mooreSuspBase b d)))).hom
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
              (TopCat.of (MooreSusp a d)) (TopCat.of (MooreSusp b d)) M M
              (a + 3) (b + 3) (a + b + 3 + 3) (by omega) ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + b + 3 + 3)).map μ).app
              (TopCat.of (MooreSusp a d) ⊗ TopCat.of (MooreSusp b d))).hom
            (mooreSuspFundClassCoeff M q a d hdM ⊗ₜ[ℤ] mooreSuspFundClassCoeff M q b d hdM))) := by
  let eR := SmashProduct.congrHomeomorph (Homeomorph.refl (MS a d))
    (show Homeomorph.refl (MS a d) (msBase a d) = msBase a d from rfl)
    (reducedSuspensionMooreConeHomeo b d) (reducedSuspensionMooreConeHomeo_basepoint b d)
  have _ : IsIso ((singH M (a + b + 3 + 3)).map (TopCat.ofHom (toCMap eR))) :=
    (singH M (a + b + 3 + 3)).map_isIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eR).hom
  apply eq_of_isIso_homologyMap (TopCat.ofHom (toCMap eR))
  have hL : (toCMap eR).comp (comulSuspGeneral a b hd) = comulSuspIter a (b + 1) hd := by
    refine ContinuousMap.ext fun u ↦ ?_
    rw [ContinuousMap.comp_apply, comulSuspIter_succ_apply]
    change eR ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
      (ReducedSuspension.map _ _ u)) =
      SmashProduct.map (ContinuousMap.id (MS a d)) _
        (toCMap (reducedSuspensionMooreConeHomeo b d)) _
        ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
          (ReducedSuspension.map _ _ u))
    generalize ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
      (ReducedSuspension.map _ _ u)) = w
    induction w with | hmk p =>
    rcases p with ⟨x, y⟩
    change eR (SmashProduct.mk (msBase a d) (msBase b d) (x, y)) = _
    dsimp only [eR]
    rw [SmashProduct.congrHomeomorph_mk, SmashProduct.map_mk]
    rfl
  have hR_map : (toCMap eR).comp (SmashProduct.mk (msBase a d) (msBase b d)) =
      (SmashProduct.mk (msBase a d) (mcBase (b + 1) d)).comp
        ((ContinuousMap.id (MS a d)).prodMap (toCMap (reducedSuspensionMooreConeHomeo b d))) := by
    refine ContinuousMap.ext fun ⟨x, y⟩ ↦ ?_
    change eR (SmashProduct.mk (msBase a d) (msBase b d) (x, y)) = _
    dsimp only [eR]
    rw [SmashProduct.congrHomeomorph_mk]
    rfl
  have hLHS : ((singH M (a + b + 3 + 3)).map (TopCat.ofHom (toCMap eR))).hom
        (((singH M (a + b + 3 + 3)).map (TopCat.ofHom (comulSuspGeneral a b hd))).hom
          (mooreSuspFundClassCoeff M q (a + b + 3) d hdM)) =
      ((singH M (a + b + 3 + 3)).map (TopCat.ofHom (comulSuspIter a (b + 1) hd))).hom
        (mooreSuspFundClassCoeff M q (a + b + 3) d hdM) := by
    change ((singH M _).map (TopCat.ofHom (comulSuspGeneral a b hd)) ≫
      (singH M _).map (TopCat.ofHom (toCMap eR))).hom _ = _
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, hL]
  refine hLHS.trans ((comulSuspIter_fundClass M q μ hqμ a (b + 1) d hd hdM).trans ?_)
  rw [map_zsmul]
  refine congrArg (comulSuspGeneralSign a b • ·) ?_
  change _ = ((singH M _).map (TopCat.ofHom (SmashProduct.mk (msBase a d) (msBase b d))) ≫
    (singH M _).map (TopCat.ofHom (toCMap eR))).hom _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hR_map, TopCat.ofHom_comp, Functor.map_comp]
  change _ = ((singH M (a + b + 3 + 3)).map
      (TopCat.ofHom (SmashProduct.mk (msBase a d) (mcBase (b + 1) d)))).hom
    (((singH M (a + b + 3 + 3)).map (TopCat.ofHom ((ContinuousMap.id (MS a d)).prodMap
      (toCMap (reducedSuspensionMooreConeHomeo b d))))).hom _)
  rw [cross_mu_naturality_apply (ContinuousMap.id (MS a d))
      (toCMap (reducedSuspensionMooreConeHomeo b d)) M μ (a + 3) (b + 3) (a + b + 3 + 3) (by omega),
    show TopCat.ofHom (ContinuousMap.id (MS a d)) = 𝟙 (TopCat.of (MS a d)) from rfl,
    CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    reducedSuspensionMooreConeHomeo_mooreSuspFundClassCoeff M q b d hdM]
  rfl

private lemma inner_wedgeMul_eq_outer_mul {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {a₀ : A} {z₀ : Z}
    (G₁ G₂ : BasedMap (ReducedSuspension (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀))
      Z (ReducedSuspension.basepoint (ReducedSuspension.basepoint a₀)) z₀)
    (G : BasedMap (ReducedSuspension (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀))
      Z (ReducedSuspension.basepoint (ReducedSuspension.basepoint a₀)) z₀)
    (hG_le : ∀ (t s : I) (a : A), (s : ℝ) ≤ 1 / 2 →
      G.1 (ReducedSuspension.mk _ (t, ReducedSuspension.mk a₀ (s, a))) =
        G₁.1 (ReducedSuspension.mk _
          (t, ReducedSuspension.mk a₀ (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), a))))
    (hG_gt : ∀ (t s : I) (a : A), 1 / 2 < (s : ℝ) →
      G.1 (ReducedSuspension.mk _ (t, ReducedSuspension.mk a₀ (s, a))) =
        G₂.1 (ReducedSuspension.mk _
          (t, ReducedSuspension.mk a₀ (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), a)))) :
    PointedHomotopySet.mk G = PointedHomotopySet.mk G₁ * PointedHomotopySet.mk G₂ := by
  let e := ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension A a₀)
    (ReducedSuspension.basepoint a₀) Z z₀
  apply e.injective
  have hmul : e (PointedHomotopySet.mk G₁ * PointedHomotopySet.mk G₂) =
      PointedHomotopySet.loopMul (e (PointedHomotopySet.mk G₁)) (e (PointedHomotopySet.mk G₂)) :=
    Equiv.apply_symm_apply e _
  rw [hmul, ← PointedHomotopySet.mul_reducedSuspension_eq_loopMul (e (PointedHomotopySet.mk G₁))
    (e (PointedHomotopySet.mk G₂))]
  simp only [e, ReducedSuspension.loopAdjunctionEquiv_mk]
  rw [show PointedHomotopySet.instMulReducedSuspension.mul
      (PointedHomotopySet.mk (ReducedSuspension.curry G₁))
      (PointedHomotopySet.mk (ReducedSuspension.curry G₂)) =
      PointedHomotopySet.mk (ReducedSuspension.wedgeMul (ReducedSuspension.curry G₁)
        (ReducedSuspension.curry G₂)) from
    PointedHomotopySet.mk_mul_mk_reducedSuspension (ReducedSuspension.curry G₁)
      (ReducedSuspension.curry G₂)]
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
    ReducedSuspension.hom_ext fun ⟨s, a⟩ ↦ Path.ext <| funext fun t ↦ ?_
  rw [ReducedSuspension.curry_apply]
  change G.1 (ReducedSuspension.mk _ (t, ReducedSuspension.mk a₀ (s, a))) =
    ((ReducedSuspension.wedgeMul (ReducedSuspension.curry G₁)
      (ReducedSuspension.curry G₂)).1 (ReducedSuspension.mk a₀ (s, a))) t
  rw [ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · rw [ReducedSuspension.comul_mk_of_le hs, WedgeSum.lift_incl]
    exact (hG_le t s a hs).trans (ReducedSuspension.curry_apply G₁ _ t).symm
  · rw [ReducedSuspension.comul_mk_of_not_le (not_le.2 hs), WedgeSum.lift_incl]
    exact (hG_gt t s a hs).trans (ReducedSuspension.curry_apply G₂ _ t).symm

private def smashRightSuspRaw {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (b₀ : B) (p : I × SmashProduct X x₀ B b₀) :
    SmashProduct X x₀ (ReducedSuspension B b₀) (ReducedSuspension.basepoint b₀) :=
  let hq := SmashProduct.isQuotientMap_mk x₀ b₀
  SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀)
    ((Function.surjInv hq.surjective p.2).1,
     ReducedSuspension.mk b₀ (p.1, (Function.surjInv hq.surjective p.2).2))

private lemma smashRightSuspRaw_mk {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (b₀ : B) (t : I) (x : X) (b : B) :
    smashRightSuspRaw x₀ b₀ (t, SmashProduct.mk x₀ b₀ (x, b)) =
      SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀) (x, ReducedSuspension.mk b₀ (t, b)) := by
  dsimp only [smashRightSuspRaw]
  have hq := SmashProduct.isQuotientMap_mk x₀ b₀
  have heq := Function.surjInv_eq hq.surjective (SmashProduct.mk x₀ b₀ (x, b))
  rcases SmashProduct.mk_eq_mk_iff.1 heq with h | ⟨h1, h2⟩
  · rw [h]
  · have hL : SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀)
        ((Function.surjInv hq.surjective (SmashProduct.mk x₀ b₀ (x, b))).1,
         ReducedSuspension.mk b₀ (t,
          (Function.surjInv hq.surjective (SmashProduct.mk x₀ b₀ (x, b))).2)) =
        SmashProduct.basepoint x₀ (ReducedSuspension.basepoint b₀) := by
      rcases h1 with hx | hb
      · rw [hx, SmashProduct.mk_basepoint_left]
      · rw [hb, ReducedSuspension.mk_basepoint, SmashProduct.mk_basepoint_right]
    have hR : SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀)
        (x, ReducedSuspension.mk b₀ (t, b)) =
        SmashProduct.basepoint x₀ (ReducedSuspension.basepoint b₀) := by
      rcases h2 with (hx : x = x₀) | (hb : b = b₀)
      · rw [hx, SmashProduct.mk_basepoint_left]
      · rw [hb, ReducedSuspension.mk_basepoint, SmashProduct.mk_basepoint_right]
    exact hL.trans hR.symm

private def smashRightSuspMap {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (b₀ : B) :
    C(ReducedSuspension (SmashProduct X x₀ B b₀) (SmashProduct.basepoint x₀ b₀),
      SmashProduct X x₀ (ReducedSuspension B b₀) (ReducedSuspension.basepoint b₀)) := by
  have hcont : Continuous (smashRightSuspRaw x₀ b₀) := by
    refine (SmashProduct.isQuotientMap_mk x₀ b₀).continuous_lift_prod_right ?_
    have hcongr : (fun p : I × (X × B) ↦ smashRightSuspRaw x₀ b₀ (p.1, SmashProduct.mk x₀ b₀ p.2)) =
        fun p ↦ SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀)
          (p.2.1, ReducedSuspension.mk b₀ (p.1, p.2.2)) :=
      funext fun ⟨t, x, b⟩ ↦ smashRightSuspRaw_mk x₀ b₀ t x b
    rw [hcongr]
    exact (SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀)).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((ReducedSuspension.mk b₀).continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  exact ReducedSuspension.lift ⟨smashRightSuspRaw x₀ b₀, hcont⟩
    (SmashProduct.basepoint x₀ (ReducedSuspension.basepoint b₀))
    (fun w ↦ by
      induction w with | hmk p =>
      rcases p with ⟨x, b⟩
      exact (smashRightSuspRaw_mk x₀ b₀ 0 x b).trans
        (by rw [ReducedSuspension.mk_zero, SmashProduct.mk_basepoint_right]))
    (fun w ↦ by
      induction w with | hmk p =>
      rcases p with ⟨x, b⟩
      exact (smashRightSuspRaw_mk x₀ b₀ 1 x b).trans
        (by rw [ReducedSuspension.mk_one, SmashProduct.mk_basepoint_right]))
    (fun t ↦ by
      change smashRightSuspRaw x₀ b₀ (t, SmashProduct.basepoint x₀ b₀) = _
      rw [← SmashProduct.mk_basepoint_left x₀ b₀ b₀]
      exact (smashRightSuspRaw_mk x₀ b₀ t x₀ b₀).trans (SmashProduct.mk_basepoint_left _ _ _))

private lemma smashRightSuspMap_mk {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (b₀ : B) (t : I) (x : X) (b : B) :
    smashRightSuspMap x₀ b₀
        (ReducedSuspension.mk (SmashProduct.basepoint x₀ b₀) (t, SmashProduct.mk x₀ b₀ (x, b))) =
      SmashProduct.mk x₀ (ReducedSuspension.basepoint b₀) (x, ReducedSuspension.mk b₀ (t, b)) :=
  (ReducedSuspension.lift_mk _ _ _ _ _ _).trans (smashRightSuspRaw_mk x₀ b₀ t x b)

private lemma smashRightSuspMap_basepoint {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (b₀ : B) :
    smashRightSuspMap x₀ b₀ (ReducedSuspension.basepoint (SmashProduct.basepoint x₀ b₀)) =
      SmashProduct.basepoint x₀ (ReducedSuspension.basepoint b₀) :=
  ReducedSuspension.lift_basepoint _ _ _ _ _

private def smashLeftComulId {a : ℕ} {d : ℕ} (hd : Odd d) {X : Type*} [TopologicalSpace X]
    {x₀ : X} (m : ℕ) (f : BasedMap (MS a d) X (msBase a d) x₀) :
    BasedMap (MS (a + m + 2) d) (SmashProduct X x₀ (MC m d) (mcBase m d))
      (msBase (a + m + 2) d) (SmashProduct.basepoint x₀ (mcBase m d)) :=
  ⟨(SmashProduct.map f.1 f.2 (ContinuousMap.id (MC m d))
      (ContinuousMap.id_apply (mcBase m d))).comp (comulSuspIter a m hd), by
    change SmashProduct.map f.1 f.2 _ _ (comulSuspIter a m hd (msBase (a + m + 2) d)) = _
    rw [comulSuspIter_basepoint, SmashProduct.map_basepoint]⟩

private lemma smash_wedgeMul_right_comulIter_zero {a : ℕ} {d : ℕ} (hd : Odd d)
    {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f₁ f₂ : BasedMap (MS a d) X (msBase a d) x₀) :
    PointedHomotopySet.mk (smashLeftComulId hd 0 (ReducedSuspension.wedgeMul f₁ f₂)) =
      PointedHomotopySet.mk (smashLeftComulId hd 0 f₁) *
        PointedHomotopySet.mk (smashLeftComulId hd 0 f₂) := by
  rw [PointedHomotopySet.mk_mul_mk_reducedSuspension]
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
    ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
  change SmashProduct.map (ReducedSuspension.wedgeMul f₁ f₂).1
      (ReducedSuspension.wedgeMul f₁ f₂).2 (ContinuousMap.id (MC 0 d))
      (ContinuousMap.id_apply (mcBase 0 d))
      (comulSuspIter a 0 hd (ReducedSuspension.mk (mcBase (a + 2) d) (τ, c))) =
    (ReducedSuspension.wedgeMul (smashLeftComulId hd 0 f₁) (smashLeftComulId hd 0 f₂)).1
      (ReducedSuspension.mk (mcBase (a + 2) d) (τ, c))
  conv_lhs => rw [comulSuspIter_zero, comulSuspRight_apply]
  rw [ReducedSuspension.map_mk]
  have hrep : ∃ q, SmashProduct.mk (mcBase a d) (mcBase 0 d) q =
      mooreSmashComulRight a hd c := by
    generalize mooreSmashComulRight a hd c = w
    induction w with | hmk q => exact ⟨q, rfl⟩
  rcases hrep with ⟨⟨c1, c2⟩, hw⟩
  rw [← hw]
  have hsymm (s : I) :
      (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm
        (ReducedSuspension.mk _ (s, SmashProduct.mk (mcBase a d) (mcBase 0 d) (c1, c2))) =
      SmashProduct.mk (msBase a d) (mcBase 0 d)
        (ReducedSuspension.mk (mcBase a d) (s, c1), c2) :=
    (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm_apply_eq.2
      (SmashProduct.reducedSuspensionLeftHomeomorph_mk (mcBase a d) (mcBase 0 d) s c1 c2).symm
  rw [hsymm τ, SmashProduct.map_mk, ReducedSuspension.wedgeMul_def,
    ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  rcases le_or_gt (τ : ℝ) (1 / 2) with hτ | hτ
  · rw [ReducedSuspension.comul_mk_of_le hτ, ReducedSuspension.comul_mk_of_le hτ,
      WedgeSum.lift_incl, WedgeSum.lift_incl]
    change SmashProduct.mk x₀ (mcBase 0 d) _ =
      SmashProduct.map f₁.1 f₁.2 (ContinuousMap.id (MC 0 d))
        (ContinuousMap.id_apply (mcBase 0 d))
        (comulSuspIter a 0 hd (ReducedSuspension.mk (mcBase (a + 2) d) _))
    rw [comulSuspIter_zero, comulSuspRight_apply, ReducedSuspension.map_mk, ← hw, hsymm,
      SmashProduct.map_mk]
  · have hτ' : ¬ (τ : ℝ) ≤ 1 / 2 := not_le.2 hτ
    rw [ReducedSuspension.comul_mk_of_not_le hτ', ReducedSuspension.comul_mk_of_not_le hτ',
      WedgeSum.lift_incl, WedgeSum.lift_incl]
    change SmashProduct.mk x₀ (mcBase 0 d) _ =
      SmashProduct.map f₂.1 f₂.2 (ContinuousMap.id (MC 0 d))
        (ContinuousMap.id_apply (mcBase 0 d))
        (comulSuspIter a 0 hd (ReducedSuspension.mk (mcBase (a + 2) d) _))
    rw [comulSuspIter_zero, comulSuspRight_apply, ReducedSuspension.map_mk, ← hw, hsymm,
      SmashProduct.map_mk]

private lemma smash_wedgeMul_right_comulIter_succ {a : ℕ} {d : ℕ} (hd : Odd d)
    {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f₁ f₂ : BasedMap (MS a d) X (msBase a d) x₀) (m : ℕ)
    (hmulIH : PointedHomotopySet.mk (smashLeftComulId hd m (ReducedSuspension.wedgeMul f₁ f₂)) =
      PointedHomotopySet.mk (smashLeftComulId hd m f₁) *
        PointedHomotopySet.mk (smashLeftComulId hd m f₂)) :
    PointedHomotopySet.mk (smashLeftComulId hd (m + 1) (ReducedSuspension.wedgeMul f₁ f₂)) =
      PointedHomotopySet.mk (smashLeftComulId hd (m + 1) f₁) *
        PointedHomotopySet.mk (smashLeftComulId hd (m + 1) f₂) := by
  let Y := MC (m + 1) d
  let y₀ : Y := mcBase (m + 1) d
  let h : BasedMap (MC (m + 1) d) Y (mcBase (m + 1) d) y₀ := ⟨ContinuousMap.id Y, rfl⟩
  let Φ := reducedSuspensionMooreConeHomeo (a + m + 2) d
  let eR := SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)
  have heR_symm (t : I) (x : MS a d) (c0 : MC m d) :
      eR.symm (ReducedSuspension.mk _ (t, SmashProduct.mk (msBase a d) (mcBase m d) (x, c0))) =
        SmashProduct.mk (msBase a d) (ReducedSuspension.basepoint (mcBase m d))
          (x, ReducedSuspension.mk (mcBase m d) (t, c0)) :=
    eR.symm_apply_eq.2
      (SmashProduct.reducedSuspensionRightHomeomorph_mk (msBase a d) (mcBase m d) x t c0).symm
  let h' : BasedMap (ReducedSuspension (MC m d) (mcBase m d)) Y
      (ReducedSuspension.basepoint (mcBase m d)) y₀ :=
    ⟨h.1.comp (toCMap (reducedSuspensionMooreConeHomeo m d)), by
      change h.1 (reducedSuspensionMooreConeHomeo m d _) = y₀
      rw [reducedSuspensionMooreConeHomeo_basepoint, h.2]⟩
  let mkBase (g : BasedMap (MS a d) X (msBase a d) x₀) :
      BasedMap (ReducedSuspension (MS (a + m + 2) d) (msBase (a + m + 2) d))
        (SmashProduct X x₀ Y y₀)
        (ReducedSuspension.basepoint (msBase (a + m + 2) d)) (SmashProduct.basepoint x₀ y₀) :=
    ⟨(SmashProduct.map g.1 g.2 h'.1 h'.2).comp
        ((toCMap eR.symm).comp (ReducedSuspension.map (comulSuspIter a m hd)
          (comulSuspIter_basepoint a m hd))), by
      change SmashProduct.map g.1 g.2 h'.1 h'.2 (eR.symm (ReducedSuspension.map _ _ _)) = _
      rw [ReducedSuspension.map_basepoint,
        eR.symm_apply_eq.2 (SmashProduct.reducedSuspensionRightHomeomorph_basepoint _ _).symm,
        SmashProduct.map_basepoint]⟩
  have hpre (g : BasedMap (MS a d) X (msBase a d) x₀) :
      PointedHomotopySet.mk (smashLeftComulId hd (m + 1) g) =
      PointedHomotopySet.suspensionMapLeftHom (toCMap Φ.symm)
        (Φ.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm)
        (PointedHomotopySet.mk (mkBase g)) := by
    rw [PointedHomotopySet.suspensionMapLeftHom_apply, PointedHomotopySet.mapLeft_mk]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
      ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
    change SmashProduct.map g.1 g.2 h.1 h.2
        (comulSuspIter a (m + 1) hd (ReducedSuspension.mk (mcBase (a + (m + 1) + 2) d) (τ, c))) =
      SmashProduct.map g.1 g.2 h'.1 h'.2 (eR.symm (ReducedSuspension.map (comulSuspIter a m hd)
        (comulSuspIter_basepoint a m hd)
        (ReducedSuspension.map (toCMap Φ.symm)
          (Φ.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm)
          (ReducedSuspension.mk (mcBase (a + m + 2 + 1) d) (τ, c)))))
    rw [comulSuspIter_succ_apply, ReducedSuspension.map_mk, ReducedSuspension.map_mk,
      ReducedSuspension.map_mk]
    change SmashProduct.map g.1 g.2 h.1 h.2
        (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
          (toCMap (reducedSuspensionMooreConeHomeo m d))
          (reducedSuspensionMooreConeHomeo_basepoint m d)
          (eR.symm (ReducedSuspension.mk _ (τ, comulSuspIter a m hd (Φ.symm c))))) =
      SmashProduct.map g.1 g.2 h'.1 h'.2
        (eR.symm (ReducedSuspension.mk _ (τ, comulSuspIter a m hd (Φ.symm c))))
    generalize comulSuspIter a m hd (Φ.symm c) = w
    induction w with | hmk q =>
    rcases q with ⟨x, c0⟩
    rw [heR_symm, SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk,
      SmashProduct.map_mk]
    rfl
  rw [hpre (ReducedSuspension.wedgeMul f₁ f₂), hpre f₁, hpre f₂, ← map_mul]
  congr 1
  rw [PointedHomotopySet.mk_mul_mk_reducedSuspension] at hmulIH
  let H := Classical.choice <| PointedHomotopySet.mk_eq_mk_iff.1 hmulIH
  let b1 := smashLeftComulId hd m f₁
  let b2 := smashLeftComulId hd m f₂
  let G0 : BasedMap (ReducedSuspension (MS (a + m + 2) d) (msBase (a + m + 2) d))
      (SmashProduct X x₀ Y y₀)
      (ReducedSuspension.basepoint (msBase (a + m + 2) d)) (SmashProduct.basepoint x₀ y₀) :=
    ⟨(SmashProduct.map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) h'.1 h'.2).comp
      ((smashRightSuspMap x₀ (mcBase m d)).comp
        (ReducedSuspension.map (ReducedSuspension.wedgeMul b1 b2).1
          (ReducedSuspension.wedgeMul b1 b2).2)), by
      change SmashProduct.map _ _ h'.1 h'.2
        (smashRightSuspMap x₀ (mcBase m d) (ReducedSuspension.map _ _ _)) = _
      rw [ReducedSuspension.map_basepoint, smashRightSuspMap_basepoint,
        SmashProduct.map_basepoint]⟩
  have hEq1 : PointedHomotopySet.mk (mkBase (ReducedSuspension.wedgeMul f₁ f₂)) =
      PointedHomotopySet.mk G0 := by
    refine PointedHomotopySet.mk_eq_mk_iff.2 ?_
    have hH := homotopicRel_comp_left
      (homotopicRel_reducedSuspension_map
        (smashLeftComulId hd m (ReducedSuspension.wedgeMul f₁ f₂)).2
        (ReducedSuspension.wedgeMul b1 b2).2 ⟨H⟩)
      ((SmashProduct.map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) h'.1 h'.2).comp
        (smashRightSuspMap x₀ (mcBase m d)))
    have hL : ((SmashProduct.map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) h'.1 h'.2).comp
          (smashRightSuspMap x₀ (mcBase m d))).comp
          (ReducedSuspension.map (smashLeftComulId hd m (ReducedSuspension.wedgeMul f₁ f₂)).1
            (smashLeftComulId hd m (ReducedSuspension.wedgeMul f₁ f₂)).2) =
        (mkBase (ReducedSuspension.wedgeMul f₁ f₂)).1 := by
      refine ReducedSuspension.hom_ext fun ⟨τ, u⟩ ↦ ?_
      change SmashProduct.map _ _ h'.1 h'.2
        (smashRightSuspMap x₀ (mcBase m d) (ReducedSuspension.map _ _ _)) =
        SmashProduct.map _ _ h'.1 h'.2 (eR.symm (ReducedSuspension.map _ _ _))
      rw [ReducedSuspension.map_mk, ReducedSuspension.map_mk]
      change SmashProduct.map _ _ h'.1 h'.2
        (smashRightSuspMap x₀ (mcBase m d)
          (ReducedSuspension.mk _ (τ, SmashProduct.map _ _ _ _ (comulSuspIter a m hd u)))) =
        SmashProduct.map _ _ h'.1 h'.2
          (eR.symm (ReducedSuspension.mk _ (τ, comulSuspIter a m hd u)))
      generalize comulSuspIter a m hd u = w
      induction w with | hmk q =>
      rcases q with ⟨x, c0⟩
      rw [SmashProduct.map_mk, ContinuousMap.id_apply, smashRightSuspMap_mk, heR_symm,
        SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk]
    have hR : ((SmashProduct.map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) h'.1 h'.2).comp
          (smashRightSuspMap x₀ (mcBase m d))).comp
          (ReducedSuspension.map (ReducedSuspension.wedgeMul b1 b2).1
            (ReducedSuspension.wedgeMul b1 b2).2) = G0.1 := rfl
    rw [← hL, ← hR]
    exact hH
  refine hEq1.trans (inner_wedgeMul_eq_outer_mul (mkBase f₁) (mkBase f₂) G0 ?_ ?_)
  · intro t s c hs
    change SmashProduct.map _ _ h'.1 h'.2
      (smashRightSuspMap x₀ (mcBase m d) (ReducedSuspension.map _ _ _)) =
      SmashProduct.map f₁.1 f₁.2 h'.1 h'.2 (eR.symm (ReducedSuspension.map _ _ _))
    rw [ReducedSuspension.map_mk, ReducedSuspension.map_mk, ReducedSuspension.wedgeMul_def,
      ContinuousMap.comp_apply, ReducedSuspension.comul_mk_of_le hs, WedgeSum.lift_incl]
    change SmashProduct.map _ _ h'.1 h'.2
      (smashRightSuspMap x₀ (mcBase m d)
        (ReducedSuspension.mk _ (t, SmashProduct.map f₁.1 f₁.2 (ContinuousMap.id (MC m d)) _
          (comulSuspIter a m hd (ReducedSuspension.mk (mcBase (a + m + 2) d)
            (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), c)))))) =
      SmashProduct.map f₁.1 f₁.2 h'.1 h'.2
        (eR.symm (ReducedSuspension.mk _ (t, comulSuspIter a m hd
          (ReducedSuspension.mk (mcBase (a + m + 2) d)
            (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), c)))))
    generalize comulSuspIter a m hd (ReducedSuspension.mk (mcBase (a + m + 2) d)
      (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), c)) = w
    induction w with | hmk q =>
    rcases q with ⟨x, c0⟩
    rw [SmashProduct.map_mk, ContinuousMap.id_apply, smashRightSuspMap_mk, heR_symm,
      SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk]
  · intro t s c hs
    change SmashProduct.map _ _ h'.1 h'.2
      (smashRightSuspMap x₀ (mcBase m d) (ReducedSuspension.map _ _ _)) =
      SmashProduct.map f₂.1 f₂.2 h'.1 h'.2 (eR.symm (ReducedSuspension.map _ _ _))
    rw [ReducedSuspension.map_mk, ReducedSuspension.map_mk, ReducedSuspension.wedgeMul_def,
      ContinuousMap.comp_apply, ReducedSuspension.comul_mk_of_not_le (not_le.2 hs),
      WedgeSum.lift_incl]
    change SmashProduct.map _ _ h'.1 h'.2
      (smashRightSuspMap x₀ (mcBase m d)
        (ReducedSuspension.mk _ (t, SmashProduct.map f₂.1 f₂.2 (ContinuousMap.id (MC m d)) _
          (comulSuspIter a m hd (ReducedSuspension.mk (mcBase (a + m + 2) d)
            (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), c)))))) =
      SmashProduct.map f₂.1 f₂.2 h'.1 h'.2
        (eR.symm (ReducedSuspension.mk _ (t, comulSuspIter a m hd
          (ReducedSuspension.mk (mcBase (a + m + 2) d)
            (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), c)))))
    generalize comulSuspIter a m hd (ReducedSuspension.mk (mcBase (a + m + 2) d)
      (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), c)) = w
    induction w with | hmk q =>
    rcases q with ⟨x, c0⟩
    rw [SmashProduct.map_mk, ContinuousMap.id_apply, smashRightSuspMap_mk, heR_symm,
      SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk]

private lemma smash_wedgeMul_right_comulIter_id {a : ℕ} {d : ℕ} (hd : Odd d)
    {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f₁ f₂ : BasedMap (MS a d) X (msBase a d) x₀) :
    ∀ (m : ℕ),
      PointedHomotopySet.mk (smashLeftComulId hd m (ReducedSuspension.wedgeMul f₁ f₂)) =
        PointedHomotopySet.mk (smashLeftComulId hd m f₁) *
          PointedHomotopySet.mk (smashLeftComulId hd m f₂)
  | 0 => smash_wedgeMul_right_comulIter_zero hd f₁ f₂
  | m + 1 => smash_wedgeMul_right_comulIter_succ hd f₁ f₂ m
      (smash_wedgeMul_right_comulIter_id hd f₁ f₂ m)

private lemma smash_wedgeMul_right_comulIter {a : ℕ} {d : ℕ} (hd : Odd d)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f₁ f₂ : BasedMap (MS a d) X (msBase a d) x₀) (m : ℕ)
    (h : BasedMap (MC m d) Y (mcBase m d) y₀) :
    PointedHomotopySet.mk
      (⟨(SmashProduct.map (ReducedSuspension.wedgeMul f₁ f₂).1
            (ReducedSuspension.wedgeMul f₁ f₂).2 h.1 h.2).comp (comulSuspIter a m hd), by
        simp [comulSuspIter_basepoint]⟩ :
        BasedMap (MS (a + m + 2) d) (SmashProduct X x₀ Y y₀)
          (msBase (a + m + 2) d) (SmashProduct.basepoint x₀ y₀)) =
    PointedHomotopySet.mk
      (⟨(SmashProduct.map f₁.1 f₁.2 h.1 h.2).comp (comulSuspIter a m hd), by
        simp [comulSuspIter_basepoint]⟩ :
        BasedMap (MS (a + m + 2) d) (SmashProduct X x₀ Y y₀)
          (msBase (a + m + 2) d) (SmashProduct.basepoint x₀ y₀)) *
    PointedHomotopySet.mk
      (⟨(SmashProduct.map f₂.1 f₂.2 h.1 h.2).comp (comulSuspIter a m hd), by
        simp [comulSuspIter_basepoint]⟩ :
        BasedMap (MS (a + m + 2) d) (SmashProduct X x₀ Y y₀)
          (msBase (a + m + 2) d) (SmashProduct.basepoint x₀ y₀)) := by
  let ψ := PointedHomotopySet.suspensionMapRightHom
    (X := MC (a + m + 2) d) (x₀ := mcBase (a + m + 2) d)
    (SmashProduct.map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) h.1 h.2)
    (SmashProduct.map_basepoint _ _ _ _)
  have h1 := congrArg ψ (smash_wedgeMul_right_comulIter_id hd f₁ f₂ m)
  rw [map_mul] at h1
  have hpush (g : BasedMap (MS a d) X (msBase a d) x₀) :
      ψ (PointedHomotopySet.mk (smashLeftComulId hd m g)) =
      PointedHomotopySet.mk
        (⟨(SmashProduct.map g.1 g.2 h.1 h.2).comp (comulSuspIter a m hd), by
          simp [comulSuspIter_basepoint]⟩ :
          BasedMap (MS (a + m + 2) d) (SmashProduct X x₀ Y y₀)
            (msBase (a + m + 2) d) (SmashProduct.basepoint x₀ y₀)) := by
    rw [PointedHomotopySet.suspensionMapRightHom_apply, PointedHomotopySet.mapRight_mk]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
    rw [BasedMap.map_apply]
    change SmashProduct.map (ContinuousMap.id X) _ h.1 h.2
      (SmashProduct.map g.1 g.2 (ContinuousMap.id (MC m d)) _ (comulSuspIter a m hd p)) =
      SmashProduct.map g.1 g.2 h.1 h.2 (comulSuspIter a m hd p)
    set w := comulSuspIter a m hd p
    induction w with | hmk q =>
    rcases q with ⟨u1, u2⟩
    rw [SmashProduct.map_mk, SmashProduct.map_mk, SmashProduct.map_mk]
    rfl
  rwa [hpush (ReducedSuspension.wedgeMul f₁ f₂), hpush f₁, hpush f₂] at h1

/-- **Sign-Normalized Weight-`(2, 2) → 4` Moore Smash Homotopy Pairing**
(`\label{def:sct-msp-prod}`): sends `(α, β) ∈ [MC 0 d, X]_* × [MC 0 d, Y]_*` to
`MooreSuspGroup 1 d (X ∧ Y) _` with exact `+1`-sign Hurewicz compatibility. -/
def mooreSuspSmashProd22 {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} :
    PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀ →
      PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀ →
        MooreSuspGroup 1 d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  fun α β ↦
    let raw : MooreSuspGroup 1 d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
      Quotient.lift₂
        (s₁ := pointedHomotopySetoid (mcBase 0 d) x₀)
        (s₂ := pointedHomotopySetoid (mcBase 0 d) y₀)
        (fun f g ↦ Additive.ofMul (PointedHomotopySet.mk
          ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSusp22 hd), by
            simp [comulSusp22_basepoint]⟩))
        (fun f₁ g₁ f₂ g₂ hf hg ↦ by
          refine congrArg Additive.ofMul (PointedHomotopySet.mk_eq_mk_iff.2 ?_)
          have hsm := SmashProduct.map_homotopicRel f₁.2 f₂.2 (pointedHomotopySetoid_iff.1 hf)
            g₁.2 g₂.2 (pointedHomotopySetoid_iff.1 hg)
          exact homotopicRel_comp_right hsm (comulSusp22 hd) (comulSusp22_basepoint hd)) α β
    comulSusp22Sign • raw

theorem mooreSuspSmashProd22_mk {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : BasedMap (MooreCone 0 d) X (mooreConeBase 0 d) x₀)
    (g : BasedMap (MooreCone 0 d) Y (mooreConeBase 0 d) y₀) :
    mooreSuspSmashProd22 hd (PointedHomotopySet.mk f) (PointedHomotopySet.mk g) =
      comulSusp22Sign • Additive.ofMul (PointedHomotopySet.mk
        ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSusp22 hd), by
          simp [comulSusp22_basepoint]⟩) := by
  rw [mooreSuspSmashProd22, PointedHomotopySet.mk_def, PointedHomotopySet.mk_def]
  rfl

theorem mooreSuspSmashProd22_natural {d : ℕ} (hd : Odd d) {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    (u : C(X, X')) (hu : u x₀ = x₀') (v : C(Y, Y')) (hv : v y₀ = y₀')
    (α : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    mooreSuspMap 1 d (SmashProduct.map u hu v hv) (SmashProduct.map_basepoint u hu v hv)
        (mooreSuspSmashProd22 hd α β) =
      mooreSuspSmashProd22 hd (PointedHomotopySet.mapRight u hu α)
        (PointedHomotopySet.mapRight v hv β) := by
  induction α with | hmk f =>
  induction β with | hmk g =>
  rw [PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk, mooreSuspSmashProd22_mk,
    mooreSuspSmashProd22_mk, map_zsmul, mooreSuspMap_apply_mk]
  congr 2
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
  change SmashProduct.map u hu v hv (SmashProduct.map f.1 f.2 g.1 g.2 (comulSusp22 hd p)) =
    SmashProduct.map (BasedMap.map u hu f).1 _ (BasedMap.map v hv g).1 _ (comulSusp22 hd p)
  set w := comulSusp22 hd p
  induction w with | hmk q =>
  rcases q with ⟨c1, c2⟩
  rw [SmashProduct.map_mk, SmashProduct.map_mk, SmashProduct.map_mk]
  simp [BasedMap.map_apply]

/-- **Exact `+1`-Sign Hurewicz Compatibility for `mooreSuspSmashProd22`**
(`\label{thm:sct-msp-hurewicz}`): for every odd `d` and coefficient pairing `(M, q, μ)` with
`d • 𝟙 M = 0`, `mooreSuspHurewiczHom` maps `mooreSuspSmashProd22 hd α β` to
`(SmashProduct.mk)_* (mooreCone0Hurewicz α ×_μ mooreCone0Hurewicz β)`. -/
theorem mooreSuspHurewiczHom_smashProd22 (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    {d : ℕ} (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (α : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    mooreSuspHurewiczHom M q 1 d hdM (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
        (mooreSuspSmashProd22 hd α β) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj M).map
          (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
            (TopCat.of X) (TopCat.of Y) M M 2 2 4 rfl ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map μ).app
            (TopCat.of X ⊗ TopCat.of Y)).hom
          (mooreCone0Hurewicz M q d hdM X x₀ α ⊗ₜ[ℤ] mooreCone0Hurewicz M q d hdM Y y₀ β)) := by
  induction α with | hmk f =>
  induction β with | hmk g =>
  rw [mooreSuspSmashProd22_mk, map_zsmul, mooreSuspHurewiczHom_apply_mk, mooreCone0Hurewicz_mk,
    mooreCone0Hurewicz_mk]
  change comulSusp22Sign • ((singH M 4).map (TopCat.ofHom
      ((SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSusp22 hd)))).hom
    (mooreSuspFundClassCoeff M q 1 d hdM) = _
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    comulSusp22_fundClass M q μ hqμ d hd hdM, map_zsmul, smul_smul]
  have hsq1 : comulSusp22Sign * comulSusp22Sign = 1 := by
    rcases comulSusp22Sign_eq_one_or_neg_one with h | h <;> simp [h]
  rw [hsq1, one_smul]
  have hfac : (SmashProduct.map f.1 f.2 g.1 g.2).comp (SmashProduct.mk (mcBase 0 d) (mcBase 0 d)) =
      (SmashProduct.mk x₀ y₀).comp (f.1.prodMap g.1) :=
    ContinuousMap.ext fun ⟨u1, u2⟩ ↦ SmashProduct.map_mk f.1 f.2 g.1 g.2 u1 u2
  change ((singH M 4).map (TopCat.ofHom (SmashProduct.mk (mcBase 0 d) (mcBase 0 d))) ≫
    (singH M 4).map (TopCat.ofHom (SmashProduct.map f.1 f.2 g.1 g.2))).hom _ = _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, Functor.map_comp]
  change ((singH M 4).map (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
    (((singH M 4).map (TopCat.ofHom (f.1.prodMap g.1))).hom _) = _
  rw [cross_mu_naturality_apply f.1 g.1 M μ 2 2 4 rfl]

private def mooreSuspSmashProdRight2Raw (a : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀)
    (α : MooreSuspGroup a d X x₀) :
    MooreSuspGroup (a + 2) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  Quotient.lift₂
    (s₁ := pointedHomotopySetoid (msBase a d) x₀)
    (s₂ := pointedHomotopySetoid (mcBase 0 d) y₀)
    (fun f g ↦ Additive.ofMul (PointedHomotopySet.mk
      ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspRight a hd), by
        simp [comulSuspRight_basepoint]⟩))
    (fun f₁ g₁ f₂ g₂ hf hg ↦ by
      refine congrArg Additive.ofMul (PointedHomotopySet.mk_eq_mk_iff.2 ?_)
      have hsm := SmashProduct.map_homotopicRel f₁.2 f₂.2 (pointedHomotopySetoid_iff.1 hf)
        g₁.2 g₂.2 (pointedHomotopySetoid_iff.1 hg)
      exact homotopicRel_comp_right hsm (comulSuspRight a hd) (comulSuspRight_basepoint a hd))
    α.toMul β

/-- Scoped abelian group instance on `MooreSuspGroup n d X x₀` (`n ≥ 1`, i.e., degree `≥ 4`),
sharing the underlying `AddGroup` definitionally (`\label{thm:sct-msp-prod}`). -/
scoped instance instAddCommGroupMooreSuspGroupOfNeZero (n d : ℕ) [hn : NeZero n] (X : Type*)
    [TopologicalSpace X] (x₀ : X) : AddCommGroup (MooreSuspGroup n d X x₀) :=
  { (inferInstance : AddGroup (MooreSuspGroup n d X x₀)) with
    add_comm := fun a b ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      exact mooreSusp_add_comm_of_succ k d a b }

private lemma mooreSusp_ind {k d : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    {P : MooreSuspGroup k d X x₀ → Prop}
    (h : ∀ f : BasedMap (MS k d) X (msBase k d) x₀,
      P (Additive.ofMul (PointedHomotopySet.mk f)))
    (x : MooreSuspGroup k d X x₀) : P x := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
  induction a with | hmk f => exact h f

private lemma mooreSuspGroup_add_mk {k d : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f₁ f₂ : BasedMap (MS k d) X (msBase k d) x₀) :
    (Additive.ofMul (PointedHomotopySet.mk f₁) : MooreSuspGroup k d X x₀) +
      Additive.ofMul (PointedHomotopySet.mk f₂) =
      Additive.ofMul (PointedHomotopySet.mk (ReducedSuspension.wedgeMul f₁ f₂)) := by
  apply Additive.toMul.injective
  rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul,
    PointedHomotopySet.mk_mul_mk_reducedSuspension]

private lemma mooreSuspGroup_zero_eq_const (k d : ℕ) {X : Type*} [TopologicalSpace X] (x₀ : X) :
    (0 : MooreSuspGroup k d X x₀) =
      Additive.ofMul (PointedHomotopySet.mk
        (⟨ContinuousMap.const (MS k d) x₀, rfl⟩ : BasedMap (MS k d) X (msBase k d) x₀)) := by
  rw [← ofMul_one, PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def]

private lemma mooreSuspSmashProdRight2Raw_mk (a : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : BasedMap (MooreSusp a d) X (mooreSuspBase a d) x₀)
    (g : BasedMap (MooreCone 0 d) Y (mooreConeBase 0 d) y₀) :
    mooreSuspSmashProdRight2Raw a hd (PointedHomotopySet.mk g)
        (Additive.ofMul (PointedHomotopySet.mk f)) =
      Additive.ofMul (PointedHomotopySet.mk
        ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspRight a hd), by
          simp [comulSuspRight_basepoint]⟩) := by
  rw [mooreSuspSmashProdRight2Raw, toMul_ofMul, PointedHomotopySet.mk_def,
    PointedHomotopySet.mk_def, Quotient.lift₂_mk]

/-- **Sign-Normalized Weight-`(a + 3, 2) → a + 5` Moore Smash Homotopy Pairing**
(`\label{def:sct-msp-prod}`): an `AddMonoidHom` in argument 1 for every
`β ∈ [MC 0 d, Y]_*`, with exact `+1`-sign Hurewicz compatibility. -/
def mooreSuspSmashProdRight2 (a : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    MooreSuspGroup a d X x₀ →+
      MooreSuspGroup (a + 2) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  let raw : MooreSuspGroup a d X x₀ →+
      MooreSuspGroup (a + 2) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
    { toFun := mooreSuspSmashProdRight2Raw a hd β
      map_zero' := by
        induction β with | hmk g =>
        rw [mooreSuspGroup_zero_eq_const a d x₀,
          mooreSuspGroup_zero_eq_const (a + 2) d (SmashProduct.basepoint x₀ y₀),
          mooreSuspSmashProdRight2Raw_mk]
        refine congrArg (fun w ↦ Additive.ofMul (PointedHomotopySet.mk w)) <|
          Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
        change SmashProduct.map (ContinuousMap.const (MS a d) x₀) rfl g.1 g.2
          (comulSuspRight a hd p) = SmashProduct.basepoint x₀ y₀
        set w := comulSuspRight a hd p
        induction w with | hmk q =>
        rcases q with ⟨u, c⟩
        exact (SmashProduct.map_mk _ rfl g.1 g.2 u c).trans
          (SmashProduct.mk_basepoint_left x₀ y₀ (g.1 c))
      map_add' := fun α₁ α₂ ↦ by
        induction α₁ using mooreSusp_ind with | _ f₁ =>
        induction α₂ using mooreSusp_ind with | _ f₂ =>
        induction β with | hmk g =>
        rw [mooreSuspGroup_add_mk, mooreSuspSmashProdRight2Raw_mk, mooreSuspSmashProdRight2Raw_mk,
          mooreSuspSmashProdRight2Raw_mk]
        apply Additive.toMul.injective
        rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul]
        simpa only [comulSuspIter_zero] using smash_wedgeMul_right_comulIter hd f₁ f₂ 0 g }
  (zsmulAddGroupHom (comulSuspIterSign a 0)).comp raw

theorem mooreSuspSmashProdRight2_mk (a : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : BasedMap (MooreSusp a d) X (mooreSuspBase a d) x₀)
    (g : BasedMap (MooreCone 0 d) Y (mooreConeBase 0 d) y₀) :
    mooreSuspSmashProdRight2 a hd (PointedHomotopySet.mk g)
        (Additive.ofMul (PointedHomotopySet.mk f)) =
      comulSuspIterSign a 0 • Additive.ofMul (PointedHomotopySet.mk
        ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspRight a hd), by
          simp [comulSuspRight_basepoint]⟩) := by
  rw [mooreSuspSmashProdRight2, AddMonoidHom.comp_apply, zsmulAddGroupHom_apply]
  exact congrArg (comulSuspIterSign a 0 • ·) (mooreSuspSmashProdRight2Raw_mk a hd f g)

theorem mooreSuspSmashProdRight2_natural (a : ℕ) {d : ℕ} (hd : Odd d) {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    (u : C(X, X')) (hu : u x₀ = x₀') (v : C(Y, Y')) (hv : v y₀ = y₀')
    (α : MooreSuspGroup a d X x₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    mooreSuspMap (a + 2) d (SmashProduct.map u hu v hv) (SmashProduct.map_basepoint u hu v hv)
        (mooreSuspSmashProdRight2 a hd β α) =
      mooreSuspSmashProdRight2 a hd (PointedHomotopySet.mapRight v hv β)
        (mooreSuspMap a d u hu α) := by
  induction α using mooreSusp_ind with | _ f =>
  induction β with | hmk g =>
  rw [PointedHomotopySet.mapRight_mk, mooreSuspMap_apply_mk, mooreSuspSmashProdRight2_mk,
    mooreSuspSmashProdRight2_mk, map_zsmul, mooreSuspMap_apply_mk]
  congr 2
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
  change SmashProduct.map u hu v hv (SmashProduct.map f.1 f.2 g.1 g.2 (comulSuspRight a hd p)) =
    SmashProduct.map _ _ (BasedMap.map v hv g).1 _ (comulSuspRight a hd p)
  set w := comulSuspRight a hd p
  induction w with | hmk q =>
  rcases q with ⟨c1, c2⟩
  rw [SmashProduct.map_mk, SmashProduct.map_mk, SmashProduct.map_mk]
  simp [BasedMap.map_apply]

/-- **Exact `+1`-Sign Hurewicz Compatibility for `mooreSuspSmashProdRight2`**
(`\label{thm:sct-msp-hurewicz}`): for every odd `d`, `a : ℕ`, and `(M, q, μ)` with `d • 𝟙 M = 0`,
`mooreSuspHurewiczHom` maps `mooreSuspSmashProdRight2 a hd β α` to
`(SmashProduct.mk)_* (mooreSuspHurewiczHom α ×_μ mooreCone0Hurewicz β)`. -/
theorem mooreSuspHurewiczHom_smashProdRight2 (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (a : ℕ) {d : ℕ} (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (α : MooreSuspGroup a d X x₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    mooreSuspHurewiczHom M q (a + 2) d hdM (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
        (mooreSuspSmashProdRight2 a hd β α) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + 2 + 3)).obj M).map
          (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
            (TopCat.of X) (TopCat.of Y) M M (a + 3) 2 (a + 2 + 3) (by omega) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + 2 + 3)).map μ).app
            (TopCat.of X ⊗ TopCat.of Y)).hom
          (mooreSuspHurewiczHom M q a d hdM X x₀ α ⊗ₜ[ℤ] mooreCone0Hurewicz M q d hdM Y y₀ β)) := by
  induction α using mooreSusp_ind with | _ f =>
  induction β with | hmk g =>
  rw [mooreSuspSmashProdRight2_mk, map_zsmul, mooreSuspHurewiczHom_apply_mk,
    mooreSuspHurewiczHom_apply_mk, mooreCone0Hurewicz_mk]
  change comulSuspIterSign a 0 • ((singH M (a + 2 + 3)).map
      (TopCat.ofHom ((SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspRight a hd)))).hom
    (mooreSuspFundClassCoeff M q (a + 2) d hdM) = _
  rw [← comulSuspIter_zero a hd, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, comulSuspIter_fundClass M q μ hqμ a 0 d hd hdM, map_zsmul,
    smul_smul, comulSuspIterSign_mul_self, one_smul]
  have hfac : (SmashProduct.map f.1 f.2 g.1 g.2).comp (SmashProduct.mk (msBase a d) (mcBase 0 d)) =
      (SmashProduct.mk x₀ y₀).comp (f.1.prodMap g.1) :=
    ContinuousMap.ext fun ⟨u, c⟩ ↦ SmashProduct.map_mk f.1 f.2 g.1 g.2 u c
  change ((singH M _).map (TopCat.ofHom (SmashProduct.mk (msBase a d) (mcBase 0 d))) ≫
    (singH M _).map (TopCat.ofHom (SmashProduct.map f.1 f.2 g.1 g.2))).hom _ = _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, Functor.map_comp]
  change ((singH M _).map (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
    (((singH M _).map (TopCat.ofHom (f.1.prodMap g.1))).hom _) = _
  rw [cross_mu_naturality_apply f.1 g.1 M μ (a + 3) 2 (a + 2 + 3) (by omega)]

private def mooreSuspSmashProdRaw (a b : ℕ) {d : ℕ} (hd : Odd d) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y)
    (α : MooreSuspGroup a d X x₀) (β : MooreSuspGroup b d Y y₀) :
    MooreSuspGroup (a + b + 3) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  Quotient.lift₂
    (s₁ := pointedHomotopySetoid (msBase a d) x₀)
    (s₂ := pointedHomotopySetoid (msBase b d) y₀)
    (fun f g ↦ Additive.ofMul (PointedHomotopySet.mk
      ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspGeneral a b hd), by
        simp [comulSuspGeneral_basepoint]⟩))
    (fun f₁ g₁ f₂ g₂ hf hg ↦ by
      refine congrArg Additive.ofMul (PointedHomotopySet.mk_eq_mk_iff.2 ?_)
      have hsm := SmashProduct.map_homotopicRel f₁.2 f₂.2 (pointedHomotopySetoid_iff.1 hf)
        g₁.2 g₂.2 (pointedHomotopySetoid_iff.1 hg)
      exact homotopicRel_comp_right hsm (comulSuspGeneral a b hd)
        (comulSuspGeneral_basepoint a b hd))
    α.toMul β.toMul

private lemma mooreSuspSmashProdRaw_mk (a b : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : BasedMap (MooreSusp a d) X (mooreSuspBase a d) x₀)
    (g : BasedMap (MooreSusp b d) Y (mooreSuspBase b d) y₀) :
    mooreSuspSmashProdRaw a b hd X Y x₀ y₀
        (Additive.ofMul (PointedHomotopySet.mk f))
        (Additive.ofMul (PointedHomotopySet.mk g)) =
      Additive.ofMul (PointedHomotopySet.mk
        ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspGeneral a b hd), by
          simp [comulSuspGeneral_basepoint]⟩) := by
  rw [mooreSuspSmashProdRaw, toMul_ofMul, toMul_ofMul, PointedHomotopySet.mk_def,
    PointedHomotopySet.mk_def, Quotient.lift₂_mk]

/-- **Sign-Normalized Bilinear Odd-Prime Moore Smash Homotopy Pairing**
(`\label{thm:sct-msp-prod}`): bilinear `AddMonoidHom`
`MooreSuspGroup a d X x₀ →+ MooreSuspGroup b d Y y₀ →+ MooreSuspGroup (a + b + 3) d (X ∧ Y) _`
for every odd `d` and every `a, b : ℕ`, strictly compatible (**exact `+1` sign**) with
`mooreSuspHurewiczHom` and the homology cross product. -/
def mooreSuspSmashProd (a b : ℕ) {d : ℕ} (hd : Odd d) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    MooreSuspGroup a d X x₀ →+
      MooreSuspGroup b d Y y₀ →+
        MooreSuspGroup (a + b + 3) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) where
  toFun α :=
    (zsmulAddGroupHom (comulSuspGeneralSign a b)).comp
      { toFun := fun β ↦ mooreSuspSmashProdRaw a b hd X Y x₀ y₀ α β
        map_zero' := by
          induction α using Additive.rec with | ofMul α =>
          induction α with | hmk f =>
          rw [mooreSuspGroup_zero_eq_const b d y₀,
            mooreSuspGroup_zero_eq_const (a + b + 3) d (SmashProduct.basepoint x₀ y₀),
            mooreSuspSmashProdRaw_mk]
          refine congrArg (fun w ↦ Additive.ofMul (PointedHomotopySet.mk w)) <|
            Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
          change SmashProduct.map f.1 f.2 (ContinuousMap.const (MS b d) y₀) rfl
            (comulSuspGeneral a b hd p) = SmashProduct.basepoint x₀ y₀
          set w := comulSuspGeneral a b hd p
          induction w with | hmk q =>
          rcases q with ⟨u1, u2⟩
          exact (SmashProduct.map_mk f.1 f.2 _ rfl u1 u2).trans
            (SmashProduct.mk_basepoint_right x₀ y₀ (f.1 u1))
        map_add' := fun β₁ β₂ ↦ by
          induction α using mooreSusp_ind with | _ f =>
          induction β₁ using mooreSusp_ind with | _ g₁ =>
          induction β₂ using mooreSusp_ind with | _ g₂ =>
          rw [mooreSuspGroup_add_mk, mooreSuspSmashProdRaw_mk, mooreSuspSmashProdRaw_mk,
            mooreSuspSmashProdRaw_mk]
          apply Additive.toMul.injective
          rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul,
            PointedHomotopySet.mk_mul_mk_reducedSuspension]
          refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
            ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
          change SmashProduct.map f.1 f.2 (ReducedSuspension.wedgeMul g₁ g₂).1
              (ReducedSuspension.wedgeMul g₁ g₂).2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.map _ _ _)) =
            (ReducedSuspension.wedgeMul
              (⟨(SmashProduct.map f.1 f.2 g₁.1 g₁.2).comp (comulSuspGeneral a b hd), by
                simp [comulSuspGeneral_basepoint]⟩ : BasedMap (MS (a + b + 3) d)
                  (SmashProduct X x₀ Y y₀) (msBase (a + b + 3) d) (SmashProduct.basepoint x₀ y₀))
              (⟨(SmashProduct.map f.1 f.2 g₂.1 g₂.2).comp (comulSuspGeneral a b hd), by
                simp [comulSuspGeneral_basepoint]⟩ : BasedMap (MS (a + b + 3) d)
                  (SmashProduct X x₀ Y y₀) (msBase (a + b + 3) d) (SmashProduct.basepoint x₀ y₀))).1
              _
          rw [ReducedSuspension.map_mk]
          change SmashProduct.map f.1 f.2 (ReducedSuspension.wedgeMul g₁ g₂).1
              (ReducedSuspension.wedgeMul g₁ g₂).2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.mk _ (τ, comulSuspIter a b hd
                  ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm c)))) = _
          rw [ReducedSuspension.wedgeMul_def (X := MC (a + b + 3) d), ContinuousMap.comp_apply]
          have hsymm (x : MS a d) (c0 : MC b d) (s : I) :
              (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.mk _ (s, SmashProduct.mk (msBase a d) (mcBase b d) (x, c0))) =
              SmashProduct.mk (msBase a d) (msBase b d)
                (x, ReducedSuspension.mk (mcBase b d) (s, c0)) :=
            (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d)
                (mcBase b d)).symm_apply_eq.2
              (SmashProduct.reducedSuspensionRightHomeomorph_mk
                (msBase a d) (mcBase b d) x s c0).symm
          rcases le_or_gt (τ : ℝ) (1 / 2) with hτ | hτ
          · rw [ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl]
            change _ = SmashProduct.map f.1 f.2 g₁.1 g₁.2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.map _ _ _))
            rw [ReducedSuspension.map_mk]
            change _ = SmashProduct.map f.1 f.2 g₁.1 g₁.2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.mk _ (_, comulSuspIter a b hd
                  ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm c))))
            generalize comulSuspIter a b hd
              ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm c) = w
            induction w with | hmk q =>
            rcases q with ⟨x, c0⟩
            rw [hsymm, hsymm, SmashProduct.map_mk, SmashProduct.map_mk,
              ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply,
              ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl]
          · have hτ' : ¬ (τ : ℝ) ≤ 1 / 2 := not_le.2 hτ
            rw [ReducedSuspension.comul_mk_of_not_le hτ', WedgeSum.lift_incl]
            change _ = SmashProduct.map f.1 f.2 g₂.1 g₂.2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.map _ _ _))
            rw [ReducedSuspension.map_mk]
            change _ = SmashProduct.map f.1 f.2 g₂.1 g₂.2
              ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase b d)).symm
                (ReducedSuspension.mk _ (_, comulSuspIter a b hd
                  ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm c))))
            generalize comulSuspIter a b hd
              ((reducedSuspensionMooreConeHomeo (a + b + 2) d).symm c) = w
            induction w with | hmk q =>
            rcases q with ⟨x, c0⟩
            rw [hsymm, hsymm, SmashProduct.map_mk, SmashProduct.map_mk,
              ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply,
              ReducedSuspension.comul_mk_of_not_le hτ', WedgeSum.lift_incl] }
  map_zero' := by
    ext β
    change comulSuspGeneralSign a b • mooreSuspSmashProdRaw a b hd X Y x₀ y₀ 0 β = 0
    have h0 : mooreSuspSmashProdRaw a b hd X Y x₀ y₀ 0 β = 0 := by
      induction β using mooreSusp_ind with | _ g =>
      rw [mooreSuspGroup_zero_eq_const a d x₀,
        mooreSuspGroup_zero_eq_const (a + b + 3) d (SmashProduct.basepoint x₀ y₀),
        mooreSuspSmashProdRaw_mk]
      refine congrArg (fun w ↦ Additive.ofMul (PointedHomotopySet.mk w)) <|
        Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
      change SmashProduct.map (ContinuousMap.const (MS a d) x₀) rfl g.1 g.2
        (comulSuspGeneral a b hd p) = SmashProduct.basepoint x₀ y₀
      set w := comulSuspGeneral a b hd p
      induction w with | hmk q =>
      rcases q with ⟨u1, u2⟩
      exact (SmashProduct.map_mk _ rfl g.1 g.2 u1 u2).trans
        (SmashProduct.mk_basepoint_left x₀ y₀ (g.1 u2))
    rw [h0, smul_zero]
  map_add' α₁ α₂ := by
    ext β
    change comulSuspGeneralSign a b • mooreSuspSmashProdRaw a b hd X Y x₀ y₀ (α₁ + α₂) β =
      comulSuspGeneralSign a b • mooreSuspSmashProdRaw a b hd X Y x₀ y₀ α₁ β +
        comulSuspGeneralSign a b • mooreSuspSmashProdRaw a b hd X Y x₀ y₀ α₂ β
    rw [← smul_add]
    congr 1
    induction α₁ using mooreSusp_ind with | _ f₁ =>
    induction α₂ using mooreSusp_ind with | _ f₂ =>
    induction β using mooreSusp_ind with | _ g =>
    rw [mooreSuspGroup_add_mk, mooreSuspSmashProdRaw_mk, mooreSuspSmashProdRaw_mk,
      mooreSuspSmashProdRaw_mk]
    apply Additive.toMul.injective
    rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul]
    let h : BasedMap (MC (b + 1) d) Y (mcBase (b + 1) d) y₀ :=
      ⟨g.1.comp (toCMap (reducedSuspensionMooreConeHomeo b d).symm), by
        change g.1 ((reducedSuspensionMooreConeHomeo b d).symm _) = y₀
        rw [(reducedSuspensionMooreConeHomeo b d).symm_apply_eq.2
          (reducedSuspensionMooreConeHomeo_basepoint b d).symm, g.2]⟩
    have hEq (f : BasedMap (MS a d) X (msBase a d) x₀) :
        (⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspGeneral a b hd), by
          simp [comulSuspGeneral_basepoint]⟩ :
          BasedMap (MS (a + b + 3) d) (SmashProduct X x₀ Y y₀)
            (msBase (a + b + 3) d) (SmashProduct.basepoint x₀ y₀)) =
        ⟨(SmashProduct.map f.1 f.2 h.1 h.2).comp (comulSuspIter a (b + 1) hd), by
          change SmashProduct.map f.1 f.2 h.1 h.2
            (comulSuspIter a (b + 1) hd (msBase (a + (b + 1) + 2) d)) = _
          rw [comulSuspIter_basepoint, SmashProduct.map_basepoint]⟩ := by
      apply Subtype.ext
      refine ContinuousMap.ext fun p ↦ ?_
      change SmashProduct.map f.1 f.2 g.1 g.2 (comulSuspGeneral a b hd p) =
        SmashProduct.map f.1 f.2 h.1 h.2 (comulSuspIter a (b + 1) hd p)
      rw [comulSuspIter_succ_apply]
      change SmashProduct.map f.1 f.2 g.1 g.2 (comulSuspGeneral a b hd p) =
        SmashProduct.map f.1 f.2 h.1 h.2
          (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
            (toCMap (reducedSuspensionMooreConeHomeo b d))
            (reducedSuspensionMooreConeHomeo_basepoint b d) (comulSuspGeneral a b hd p))
      set w := comulSuspGeneral a b hd p
      induction w with | hmk q =>
      rcases q with ⟨u1, u2⟩
      rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk]
      change SmashProduct.mk x₀ y₀ (f.1 u1, g.1 u2) =
        SmashProduct.mk x₀ y₀ (f.1 u1, g.1 ((reducedSuspensionMooreConeHomeo b d).symm
          (reducedSuspensionMooreConeHomeo b d u2)))
      rw [Homeomorph.symm_apply_apply]
    rw [hEq (ReducedSuspension.wedgeMul f₁ f₂), hEq f₁, hEq f₂]
    exact smash_wedgeMul_right_comulIter hd f₁ f₂ (b + 1) h

theorem mooreSuspSmashProd_mk (a b : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : BasedMap (MooreSusp a d) X (mooreSuspBase a d) x₀)
    (g : BasedMap (MooreSusp b d) Y (mooreSuspBase b d) y₀) :
    mooreSuspSmashProd a b hd X Y x₀ y₀ (Additive.ofMul (PointedHomotopySet.mk f))
        (Additive.ofMul (PointedHomotopySet.mk g)) =
      comulSuspGeneralSign a b • Additive.ofMul (PointedHomotopySet.mk
        ⟨(SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspGeneral a b hd), by
          simp [comulSuspGeneral_basepoint]⟩) := by
  change comulSuspGeneralSign a b • mooreSuspSmashProdRaw a b hd X Y x₀ y₀
    (Additive.ofMul (PointedHomotopySet.mk f)) (Additive.ofMul (PointedHomotopySet.mk g)) = _
  exact congrArg (comulSuspGeneralSign a b • ·) (mooreSuspSmashProdRaw_mk a b hd f g)

theorem mooreSuspSmashProd_natural (a b : ℕ) {d : ℕ} (hd : Odd d) {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    (u : C(X, X')) (hu : u x₀ = x₀') (v : C(Y, Y')) (hv : v y₀ = y₀')
    (α : MooreSuspGroup a d X x₀) (β : MooreSuspGroup b d Y y₀) :
    mooreSuspMap (a + b + 3) d (SmashProduct.map u hu v hv) (SmashProduct.map_basepoint u hu v hv)
        (mooreSuspSmashProd a b hd X Y x₀ y₀ α β) =
      mooreSuspSmashProd a b hd X' Y' x₀' y₀' (mooreSuspMap a d u hu α)
        (mooreSuspMap b d v hv β) := by
  induction α using mooreSusp_ind with | _ f =>
  induction β using mooreSusp_ind with | _ g =>
  rw [mooreSuspMap_apply_mk, mooreSuspMap_apply_mk, mooreSuspSmashProd_mk, mooreSuspSmashProd_mk,
    map_zsmul, mooreSuspMap_apply_mk]
  congr 2
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun p ↦ ?_
  change SmashProduct.map u hu v hv (SmashProduct.map f.1 f.2 g.1 g.2 (comulSuspGeneral a b hd p)) =
    SmashProduct.map _ _ _ _ (comulSuspGeneral a b hd p)
  set w := comulSuspGeneral a b hd p
  induction w with | hmk q =>
  rcases q with ⟨u1, u2⟩
  rw [SmashProduct.map_mk, SmashProduct.map_mk, SmashProduct.map_mk]
  rfl

/-- **Exact `+1`-Sign Hurewicz Compatibility for `mooreSuspSmashProd`**
(`\label{thm:sct-msp-hurewicz}`): for every odd `d`, every `a, b : ℕ`, and any coefficient pairing
`(M, q, μ)` with `d • 𝟙 M = 0`, `mooreSuspHurewiczHom` maps `mooreSuspSmashProd a b hd α β` to
`(SmashProduct.mk)_* (mooreSuspHurewiczHom α ×_μ mooreSuspHurewiczHom β)`. -/
theorem mooreSuspHurewiczHom_smashProd (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (a b : ℕ) {d : ℕ} (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (α : MooreSuspGroup a d X x₀) (β : MooreSuspGroup b d Y y₀) :
    mooreSuspHurewiczHom M q (a + b + 3) d hdM
        (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
        (mooreSuspSmashProd a b hd X Y x₀ y₀ α β) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + b + 3 + 3)).obj M).map
          (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
            (TopCat.of X) (TopCat.of Y) M M (a + 3) (b + 3) (a + b + 3 + 3) (by omega) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + b + 3 + 3)).map μ).app
            (TopCat.of X ⊗ TopCat.of Y)).hom
          (mooreSuspHurewiczHom M q a d hdM X x₀ α ⊗ₜ[ℤ]
            mooreSuspHurewiczHom M q b d hdM Y y₀ β)) := by
  induction α using mooreSusp_ind with | _ f =>
  induction β using mooreSusp_ind with | _ g =>
  rw [mooreSuspSmashProd_mk, map_zsmul, mooreSuspHurewiczHom_apply_mk,
    mooreSuspHurewiczHom_apply_mk, mooreSuspHurewiczHom_apply_mk]
  change comulSuspGeneralSign a b • ((singH M (a + b + 3 + 3)).map
      (TopCat.ofHom ((SmashProduct.map f.1 f.2 g.1 g.2).comp (comulSuspGeneral a b hd)))).hom
    (mooreSuspFundClassCoeff M q (a + b + 3) d hdM) = _
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    comulSuspGeneral_fundClass M q μ hqμ a b d hd hdM, map_zsmul, smul_smul]
  have hsq1 : comulSuspGeneralSign a b * comulSuspGeneralSign a b = 1 :=
    comulSuspIterSign_mul_self a (b + 1)
  rw [hsq1, one_smul]
  have hfac : (SmashProduct.map f.1 f.2 g.1 g.2).comp (SmashProduct.mk (msBase a d) (msBase b d)) =
      (SmashProduct.mk x₀ y₀).comp (f.1.prodMap g.1) :=
    ContinuousMap.ext fun ⟨u1, u2⟩ ↦ SmashProduct.map_mk f.1 f.2 g.1 g.2 u1 u2
  change ((singH M _).map (TopCat.ofHom (SmashProduct.mk (msBase a d) (msBase b d))) ≫
    (singH M _).map (TopCat.ofHom (SmashProduct.map f.1 f.2 g.1 g.2))).hom _ = _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, Functor.map_comp]
  change ((singH M _).map (TopCat.ofHom (SmashProduct.mk x₀ y₀))).hom
    (((singH M _).map (TopCat.ofHom (f.1.prodMap g.1))).hom _) = _
  rw [cross_mu_naturality_apply f.1 g.1 M μ (a + 3) (b + 3) (a + b + 3 + 3) (by omega)]

/-- Transported odd-prime smash pairing on `MooreModHomotopy.ModHomotopyGroup`
(`\label{thm:sct-msp-prod}`). -/
def modHomotopySmashProd (a b : ℕ) {d : ℕ} (hd : Odd d) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (y₀ : Y)
    (α : ModHomotopyGroup (a + 3) d X x₀) (β : ModHomotopyGroup (b + 3) d Y y₀) :
    ModHomotopyGroup (a + b + 3 + 3) d
      (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  mooreSuspEquivModHomotopy (a + b + 3) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
    (mooreSuspSmashProd a b hd X Y x₀ y₀
      ((mooreSuspEquivModHomotopy a d X x₀).symm α)
      ((mooreSuspEquivModHomotopy b d Y y₀).symm β))

/-- Transported weight-`(a + 3, 2) → a + 5` smash pairing on `MooreModHomotopy.ModHomotopyGroup`
(`\label{thm:sct-msp-prod}`). -/
def modHomotopySmashProdRight2 (a : ℕ) {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀)
    (α : ModHomotopyGroup (a + 3) d X x₀) :
    ModHomotopyGroup (a + 2 + 3) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  mooreSuspEquivModHomotopy (a + 2) d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
    (mooreSuspSmashProdRight2 a hd β ((mooreSuspEquivModHomotopy a d X x₀).symm α))

/-- Transported weight-`(2, 2) → 4` smash pairing on `MooreModHomotopy.ModHomotopyGroup`
(`\label{thm:sct-msp-prod}`). -/
def modHomotopySmashProd22 {d : ℕ} (hd : Odd d) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (α : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) Y y₀) :
    ModHomotopyGroup 4 d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀) :=
  mooreSuspEquivModHomotopy 1 d (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
    (mooreSuspSmashProd22 hd α β)

/-- Bilinear pairing into a target space `Z` induced by a pointed smash pairing `μ : X ∧ Y → Z`
(`\label{thm:sct-msp-prod}`). -/
def mooreSuspPairingOfSmash (a b : ℕ) {d : ℕ} (hd : Odd d) {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (μ : C(SmashProduct X x₀ Y y₀, Z)) (hμ : μ (SmashProduct.basepoint x₀ y₀) = z₀) :
    MooreSuspGroup a d X x₀ →+ MooreSuspGroup b d Y y₀ →+ MooreSuspGroup (a + b + 3) d Z z₀ where
  toFun α := (mooreSuspMap (a + b + 3) d μ hμ).comp (mooreSuspSmashProd a b hd X Y x₀ y₀ α)
  map_zero' := by
    ext β
    simp
  map_add' α₁ α₂ := by
    ext β
    simp

end SignNormalizedPairings

/-! ### 2. Ground Witness (`S³ ∧ S³`, `d = 3`) & Sharpness Counterexample (`S³ × S³`) -/

section WitnessAndSharpness

/-- **Non-Vacuous Ground Witness** (`\label{prop:sct-msp-witness}`):
on `S³ ∧ S³` at odd modulus `d = 3`, the smash product `mooreSuspSmashProd 0 0` of the two mod-`3`
fundamental homotopy classes is nonzero in `MooreSuspGroup 3 3 (S³ ∧ S³) _`. -/
theorem mooreSuspSmashProd_sphere3_ne_zero :
    let α : MooreSuspGroup 0 3 (MooreSphere 3) (sphereNorthPole 3) :=
      suspUccIncl 0 3 (MooreSphere 3) (sphereNorthPole 3)
        (modQuotMk 3 _ (Additive.ofMul (⟦sphereGenLoop 3⟧ : π_ 3 (MooreSphere 3)
          (sphereNorthPole 3))))
    mooreSuspSmashProd 0 0 (by decide : Odd 3) (MooreSphere 3) (MooreSphere 3)
      (sphereNorthPole 3) (sphereNorthPole 3) α α ≠ 0 := by
  intro α hzero
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} (ZMod 3))
  let q : ModuleCat.of ℤ ℤ ⟶ M := ModuleCat.ofHom
    { toFun := fun n ↦ ULift.up (n : ZMod 3)
      map_add' := fun a b ↦ ULift.ext (Int.cast_add a b)
      map_smul' := fun k a ↦ ULift.ext (by simp [zsmul_eq_mul]) }
  let μ : (M ⊗ M : ModuleCat.{0} ℤ) ⟶ M := ModuleCat.ofHom <| TensorProduct.lift
    { toFun := fun (a : ULift.{0} (ZMod 3)) ↦
        { toFun := fun (b : ULift.{0} (ZMod 3)) ↦ ULift.up (a.down * b.down)
          map_add' := fun b₁ b₂ ↦ ULift.ext (mul_add a.down b₁.down b₂.down)
          map_smul' := fun k b ↦ ULift.ext (by
            change a.down * ((k : ℤ) • b.down) = (k : ℤ) • (a.down * b.down)
            rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ ULift.ext (add_mul a₁.down a₂.down b.down)
      map_smul' := fun k a ↦ LinearMap.ext fun b ↦ ULift.ext (by
        change ((k : ℤ) • a.down) * b.down = (k : ℤ) • (a.down * b.down)
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc]) }
  have hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    apply ULift.ext
    change ((a * b : ℤ) : ZMod 3) = (a : ZMod 3) * (b : ZMod 3)
    exact Int.cast_mul a b
  have hdM : (3 : ℤ) • 𝟙 M = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change (3 : ℤ) • x.down = (0 : ZMod 3)
    rw [zsmul_eq_mul]
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [h3, zero_mul]
  have h1 := congrArg (fun u ↦
    ((singH M 6).map (TopCat.ofHom (toCMap (sphereSmashHomeo 2 2)))).hom
      (mooreSuspHurewiczHom M q 3 3 hdM _ _ u)) hzero
  rw [map_zero, map_zero, mooreSuspHurewiczHom_smashProd M q μ hqμ 0 0 (by decide) hdM] at h1
  have hα : mooreSuspHurewiczHom M q 0 3 hdM (MooreSphere 3) (sphereNorthPole 3) α =
      sphereFundClassGenCoeff M q 2 :=
    mooreSuspHurewiczHom_suspUccIncl M q 0 3 hdM (sphereGenLoop 3)
  rw [hα] at h1
  have hcomp : (toCMap (sphereSmashHomeo 2 2)).comp
      (SmashProduct.mk (sphereNorthPole 3) (sphereNorthPole 3)) = sphereSmashMap 2 2 :=
    ContinuousMap.ext fun ⟨x, y⟩ ↦ sphereSmashHomeo_mk 2 2 x y
  change ((singH M 6).map (TopCat.ofHom (SmashProduct.mk (sphereNorthPole 3) (sphereNorthPole 3))) ≫
    (singH M 6).map (TopCat.ofHom (toCMap (sphereSmashHomeo 2 2)))).hom _ = 0 at h1
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hcomp,
    sphereSmashMap_coeffCross_eq_sign_smul M q μ hqμ 2 2] at h1
  have hne : sphereFundClassGenCoeff M q 5 ≠ 0 := by
    intro hs0
    let eU : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso
    have hq_eq : q = eU.hom ≫ (TauCeti.zmodCoefficientSequence.{0} 3).g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro n
      rfl
    have hex2 := TopCat.singularHomology_exact_coefficient₂ (TopCat.of (MooreSphere 6))
      (TauCeti.zmodCoefficientSequence_shortExact.{0} 3) 6
    let xU := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map eU.hom).app
      (TopCat.of (MooreSphere 6))).hom
      ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 6)).hom 1)
    have hxU_ker : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map
        (TauCeti.zmodCoefficientSequence.{0} 3).g).app (TopCat.of (MooreSphere 6))).hom xU = 0 := by
      have hc := congrArg (fun ψ ↦ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map ψ).app
        (TopCat.of (MooreSphere 6))).hom
        ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 6)).hom 1)) hq_eq
      rw [Functor.map_comp, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
      exact hc.symm.trans hs0
    have hrange : LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map
        (TauCeti.zmodCoefficientSequence.{0} 3).f).app (TopCat.of (MooreSphere 6))).hom =
        LinearMap.ker (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map
          (TauCeti.zmodCoefficientSequence.{0} 3).g).app (TopCat.of (MooreSphere 6))).hom :=
      hex2.moduleCat_range_eq_ker
    obtain ⟨yU, hyU⟩ : xU ∈ LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).map
        (TauCeti.zmodCoefficientSequence.{0} 3).f).app (TopCat.of (MooreSphere 6))).hom :=
      hrange.symm ▸ hxU_ker
    rw [TopCat.singularHomologyFunctor_map_zmodCoefficientSequence_f_app,
      LinearMap.lsmul_apply] at hyU
    let eH6 := asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 6))
    let eU6 := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 6).mapIso eU).app
      (TopCat.of (MooreSphere 6))
    have h1 := congrArg (fun v ↦ (eU6.inv ≫ eH6.inv).hom v) hyU
    rw [LinearMap.map_smul ((eU6.inv ≫ eH6.inv).hom) ((3 : ℕ) : ℤ) yU] at h1
    have h1' : (eU6.inv ≫ eH6.inv).hom xU = (1 : ℤ) := by
      have hA := congrArg (fun ψ ↦ ψ.hom (eH6.hom.hom (1 : ℤ))) eU6.hom_inv_id
      have hB := congrArg (fun ψ ↦ ψ.hom (1 : ℤ)) eH6.hom_inv_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_coe, id_eq] at hA hB
      change eH6.inv.hom (eU6.inv.hom (eU6.hom.hom (eH6.hom.hom (1 : ℤ)))) = 1
      rw [hA, hB]
    rw [h1'] at h1
    change (3 : ℤ) * ((eU6.inv ≫ eH6.inv).hom yU) = 1 at h1
    omega
  rcases sphereSmashSign_eq_one_or_neg_one 2 2 with hs | hs
  · rw [hs, one_smul] at h1
    exact hne h1
  · rw [hs, neg_one_zsmul, neg_eq_zero] at h1
    exact hne h1

/-- **Sharpness Counterexample on `S³ × S³`** (`\label{prop:sct-msp-sharpness}`):
over the field `ZMod 3`, EVERY continuous map `f : MooreSusp 3 3 → S³ × S³` induces the zero map
on `H_6(·; ℤ/3)`, whereas the homology cross product `[S³]_3 × [S³]_3` is nonzero in
`H_6(S³ × S³; ℤ/3)`. Hence no odd-prime Moore homotopy pairing can land directly in `X × Y` and
realize the cross product on general spaces; landing in `X ∧ Y` is mathematically sharp. -/
theorem sharpness_no_cross_lift_sphere3_prod :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let k : ModuleCat.{0} (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)
    (∀ f : C(MooreSusp 3 3, MooreSphere 3 × MooreSphere 3),
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).obj k).map (TopCat.ofHom f) = 0) ∧
    (TopCat.singularHomologyCross (C := ModuleCat.{0} (ZMod 3))
        (TopCat.of (MooreSphere 3)) (TopCat.of (MooreSphere 3)) k k 3 3 6 rfl ≫
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).map (λ_ k).hom).app
        (TopCat.of (MooreSphere 3) ⊗ TopCat.of (MooreSphere 3))).hom
      ((GenLoop.hurewicz k (sphereGenLoop 3)).hom (1 : ZMod 3) ⊗ₜ[ZMod 3]
       (GenLoop.hurewicz k (sphereGenLoop 3)).hom (1 : ZMod 3)) ≠ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k : ModuleCat.{0} (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)
  let H (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) n).obj k
  have hS3_zero (n : ℕ) (hn0 : n ≠ 0) (hn3 : n ≠ 3) :
      IsZero ((H n).obj (TopCat.of (MooreSphere 3))) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne k (n := 3) (by simp)
      (by omega)).of_iso ((reducedSingularHomologySuccIso k m).app _).symm
  have hM3_zero : IsZero ((H 3).obj (TopCat.of (MooreSusp 3 3))) := by
    have hMC4 : IsZero ((H 3).obj (TopCat.of (MooreCone 4 3))) := by
      let h6 : Fintype.card (Fin 6) = 4 + 1 + 1 := Fintype.card_fin 6
      let _ := sphereMappingConeCWComplex h6 (sphereDegreeMap 4 3)
      have _ := finite_sphereMappingConeCWComplex h6 (sphereDegreeMap 4 3)
      let C := sphereMappingCone (sphereDegreeMap 4 3)
      have _ : IsEmpty (cell C 3) := by
        have _ := FiniteType.finite_cell (C := C) (D := ∅) 3
        have h0 : Nat.card (cell C 3) = 0 := by
          simpa using nat_card_cell_sphereMappingConeCWComplex h6 (sphereDegreeMap 4 3) 3
        exact (Nat.card_eq_zero.1 h0).resolve_right (not_infinite_iff_finite.2 inferInstance)
      have hSingC : IsZero ((H 3).obj (TopCat.of C)) :=
        (isZero_singularHomology_complexBasePair_of_isEmpty_cell C k 3).of_iso
          ((cellularSingularHomologyIsoOfCWComplex C k 3).symm ≪≫ cellularSingularHomologyIso C k 3)
      let eHE : ContinuousMap.HomotopyEquiv C (MooreCone 4 3) :=
        (mooreSpaceHomeoSphereMappingCone 6 3).symm.toHomotopyEquiv.trans
          (mooreEquivReducedMappingCone 6 3).toHomotopyEquiv
      exact hSingC.of_iso (eHE.singularHomologyIso k 3).symm
    exact hMC4.of_iso ((H 3).mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (reducedSuspensionMooreConeHomeo 3 3)))
  refine ⟨fun f ↦ ?_, ?_⟩
  · let f₁ : C(MooreSusp 3 3, MooreSphere 3) := ContinuousMap.fst.comp f
    let f₂ : C(MooreSusp 3 3, MooreSphere 3) := ContinuousMap.snd.comp f
    let diag : TopCat.of (MooreSusp 3 3) ⟶
        TopCat.of (MooreSusp 3 3) ⊗ TopCat.of (MooreSusp 3 3) :=
      CartesianMonoidalCategory.lift (𝟙 (TopCat.of (MooreSusp 3 3)))
        (𝟙 (TopCat.of (MooreSusp 3 3)))
    let toProd : TopCat.of (MooreSphere 3) ⊗ TopCat.of (MooreSphere 3) ⟶
        TopCat.of (MooreSphere 3 × MooreSphere 3) :=
      ConcreteCategory.ofHom (C := TopCat)
        ((CartesianMonoidalCategory.fst (TopCat.of (MooreSphere 3))
            (TopCat.of (MooreSphere 3))).hom.prodMk
          (CartesianMonoidalCategory.snd (TopCat.of (MooreSphere 3))
            (TopCat.of (MooreSphere 3))).hom)
    have hfac : TopCat.ofHom f = diag ≫ (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) ≫ toProd := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro u
      apply Prod.ext
      · have h1 := congrArg (fun φ : TopCat.of (MooreSusp 3 3) ⟶ TopCat.of (MooreSphere 3) ↦
            φ u) (show diag ≫ (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) ≫
              CartesianMonoidalCategory.fst _ _ = TopCat.ofHom f₁ by
            rw [CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
              CartesianMonoidalCategory.lift_fst, Category.id_comp])
        exact h1.symm
      · have h2 := congrArg (fun φ : TopCat.of (MooreSusp 3 3) ⟶ TopCat.of (MooreSphere 3) ↦
            φ u) (show diag ≫ (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) ≫
              CartesianMonoidalCategory.snd _ _ = TopCat.ofHom f₂ by
            rw [CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
              CartesianMonoidalCategory.lift_snd, Category.id_comp])
        exact h2.symm
    rw [hfac, Functor.map_comp, Functor.map_comp]
    suffices hprod0 : (H 6).map (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) = 0 by
      rw [hprod0, zero_comp, comp_zero]
    let eM := TopCat.singularHomologyKunnethIso (TopCat.of (MooreSusp 3 3))
      (TopCat.of (MooreSusp 3 3)) k k 6
    have hnat := TopCat.singularHomologyKunneth_naturality
      (TopCat.ofHom f₁) (TopCat.ofHom f₂) k k 6
    have hten0 : GradedObject.Monoidal.tensorHom (fun p ↦ (H p).map (TopCat.ofHom f₁))
        (fun q ↦ (H q).map (TopCat.ofHom f₂)) 6 = 0 := by
      refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
      rw [GradedObject.Monoidal.ι_tensorHom, comp_zero]
      have hterm0 : (H p).map (TopCat.ofHom f₁) ⊗ₘ (H q).map (TopCat.ofHom f₂) = 0 := by
        have hzeroL (h0 : (H p).map (TopCat.ofHom f₁) = 0) :
            (H p).map (TopCat.ofHom f₁) ⊗ₘ (H q).map (TopCat.ofHom f₂) = 0 :=
          ModuleCat.hom_ext <| TensorProduct.ext' fun a b ↦ by
            rw [ModuleCat.MonoidalCategory.tensorHom_tmul, h0]
            simp
        have hzeroR (h0 : (H q).map (TopCat.ofHom f₂) = 0) :
            (H p).map (TopCat.ofHom f₁) ⊗ₘ (H q).map (TopCat.ofHom f₂) = 0 :=
          ModuleCat.hom_ext <| TensorProduct.ext' fun a b ↦ by
            rw [ModuleCat.MonoidalCategory.tensorHom_tmul, h0]
            simp
        by_cases hp : p = 0 ∨ p = 3
        · rcases hp with rfl | rfl
          · exact hzeroR ((hS3_zero q (by omega) (by omega)).eq_of_tgt _ 0)
          · exact hzeroL (hM3_zero.eq_of_src _ 0)
        · push Not at hp
          exact hzeroL ((hS3_zero p hp.1 hp.2).eq_of_tgt _ 0)
      rw [hterm0, zero_comp]
    have hkmul0 : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).obj (k ⊗ k)).map
        (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) = 0 := by
      rw [← cancel_epi eM.hom, comp_zero, TopCat.singularHomologyKunnethIso_hom, ← hnat,
        hten0, zero_comp]
    have hnatU := ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).map (λ_ k).hom).naturality
      (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂)
    have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).map (λ_ k).hom).app
        (TopCat.of (MooreSusp 3 3) ⊗ TopCat.of (MooreSusp 3 3))) :=
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).mapIso (λ_ k)).app _).isIso_hom
    rw [← cancel_epi (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).map (λ_ k).hom).app _),
      comp_zero, ← hnatU]
    change ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 6).obj (k ⊗ k)).map
        (TopCat.ofHom f₁ ⊗ₘ TopCat.ofHom f₂) ≫ _ = 0
    rw [hkmul0, zero_comp]
  · intro hc0
    have _ : IsIso (GenLoop.hurewicz k (sphereGenLoop 3)) := isIso_hurewicz_sphereGenLoop 2 k
    let eH := asIso (GenLoop.hurewicz k (sphereGenLoop 3))
    let eK := TopCat.singularHomologyKunnethUnitIso (k := ZMod 3)
      (TopCat.of (MooreSphere 3)) (TopCat.of (MooreSphere 3)) 6
    have hι := TopCat.ι_singularHomologyKunnethUnitIso_hom (k := ZMod 3)
      (TopCat.of (MooreSphere 3)) (TopCat.of (MooreSphere 3)) 3 3 6 rfl
    have hev := congrArg (fun ψ ↦ ψ.hom (eH.hom.hom (1 : ZMod 3) ⊗ₜ[ZMod 3] eH.hom.hom 1)) hι
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
    have h1 : eK.hom.hom ((GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (H p).obj (TopCat.of (MooreSphere 3)))
        (fun q ↦ (H q).obj (TopCat.of (MooreSphere 3))) 3 3 6 rfl).hom
        (eH.hom.hom 1 ⊗ₜ[ZMod 3] eH.hom.hom 1)) = 0 := hev.trans hc0
    have h2 : (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (H p).obj (TopCat.of (MooreSphere 3)))
        (fun q ↦ (H q).obj (TopCat.of (MooreSphere 3))) 3 3 6 rfl).hom
        (eH.hom.hom 1 ⊗ₜ[ZMod 3] eH.hom.hom 1) = 0 :=
      (ModuleCat.mono_iff_injective eK.hom).1 inferInstance (h1.trans (map_zero _).symm)
    have hmono : Mono (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (H p).obj (TopCat.of (MooreSphere 3)))
        (fun q ↦ (H q).obj (TopCat.of (MooreSphere 3))) 3 3 6 rfl) := inferInstance
    have h3 : eH.hom.hom (1 : ZMod 3) ⊗ₜ[ZMod 3] eH.hom.hom (1 : ZMod 3) = 0 :=
      (ModuleCat.mono_iff_injective _).1 hmono (h2.trans (map_zero _).symm)
    have h4 : (1 : ZMod 3) ⊗ₜ[ZMod 3] (1 : ZMod 3) = 0 := by
      have _ : IsIso (eH.hom ⊗ₘ eH.hom) := inferInstance
      apply (ModuleCat.mono_iff_injective (eH.hom ⊗ₘ eH.hom)).1 inferInstance
      rw [map_zero]
      exact (ModuleCat.MonoidalCategory.tensorHom_tmul eH.hom eH.hom 1 1).trans h3
    have h5 : ((λ_ k).hom.hom ((1 : ZMod 3) ⊗ₜ[ZMod 3] (1 : ZMod 3))) = (0 : ZMod 3) := by
      rw [h4, map_zero]
    have h6 : (1 : ZMod 3) = 0 := by
      change (1 : ZMod 3) • (1 : ZMod 3) = 0 at h5
      rw [one_smul] at h5
      exact h5
    exact absurd h6 (by decide)

end WitnessAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashProduct
