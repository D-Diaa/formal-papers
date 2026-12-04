module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NormalSheafSections
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalDerivationLift
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth

/-!
# Tangent-to-Normal Map and Global Nodal Smoothing First-Order Sections

This module completes Pillar 1 of the Hartshorne–Hirschowitz unobstructed nodal smoothing proof:

1. **Sheaf-theoretic tangent-to-normal morphism**: constructs the conormal map
   `conormalMap : i^* ℐ ⟶ i^* Ω_{Y/k}`, the pullback tangent identification
   `pullbackTangentIso : i^* T_{Y/k} ≅ ℋom(i^* Ω_{Y/k}, 𝒪_X)`, the morphism
   `tangentToNormal : i^* T_{Y/k} ⟶ 𝒩_{X/Y}`, and its cokernel
   `tangentNormalCoker := cokernel (image.ι tangentToNormal)`.
2. **Chart derivation correspondence**: constructs `chartTangentToDer` and `chartDerToTangent` on
   any affine chart `(V, U, eV, π)` and proves exact compatibility with `chartNormalEquiv` and
   `tangentToNormal`.
3. **Pure-algebraic local lifting and node vanishing**:
   - At smooth points (`¬ (Fitt₁(Ω[B/k]) ≤ q)`), any `ξ : I.Cotangent →ₗ[B] B` lifts up
     to a denominator `s ∉ q` to a derivation `D : Derivation k P B`
     (`exists_derivation_smul_eq_of_smooth_prime`).
   - At singular maximal ideals `m`, any derivation `D : Derivation k P B` sends every `g' ∈ I`
     with `g' ∈ 𝔪_Q²` into `mB` (`derivation_mem_maximalIdeal_of_mem_sq`).
   - Existence of a local smoothing section `ζ : I₀.Cotangent →ₗ[B₀] B₀` across finitely
     many nodes (`exists_local_nodal_smoothing_section`) and invariance of the non-vanishing
     smoothing condition across any local LCI nodal presentation
     (`nodal_smoothing_invariant_of_local_node_presentation`).
4. **Global smoothing normal section**: proves that `tangentNormalCoker` vanishes on the smooth
   locus, lifts `ζ` to a global section `ξ : Γ(i.normalSheaf, ⊤)` using `H¹(X, i^* T_Y) = 0`
   and Mayer–Vietoris `H² = 0`, and exports `exists_global_smoothing_normal_section`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open MonoidalCategory MonoidalClosed IsLocalRing
open scoped _root_.AlgebraicGeometry TensorProduct ChangeOfRings

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.BrillNoetherModuli

universe u

/-! ### Section 1: Conormal Map and Tangent-to-Normal Morphism -/

section TangentToNormal

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  (i : X ⟶ Y) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]

/-- Adjoint form of the conormal map `ℐ ⟶ i_* (i^* Ω_{Y/k})`: sends a section `s` of
`i.ker.sheaf` over `V` to the pullback of `d(ι(s))` along `i`. -/
def conormalAdj :
    i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) :=
  let M_pb := (Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)
  let N := (Scheme.Modules.pushforward i).obj M_pb
  let mkLin (V : Y.Opens) : Γ(i.ker.sheaf, V) →ₗ[Γ(Y, V)] Γ(N, V) :=
    let pb := i.pullbackSections (Y.relativeDifferentials k) V
    { toFun := fun s => pb ((Y.universalDerivation k).d (i.ker.sheafι.app V s))
      map_add' := fun s₁ s₂ => by
        have hι : (i.ker.sheafι.app V (s₁ + s₂) : Γ(Y, V)) =
            (i.ker.sheafι.app V s₁ : Γ(Y, V)) + (i.ker.sheafι.app V s₂ : Γ(Y, V)) :=
          (i.ker.sheafι.val.app (op V)).hom.map_add s₁ s₂
        have h1 : (Y.universalDerivation k).d (i.ker.sheafι.app V (s₁ + s₂)) =
            (Y.universalDerivation k).d (i.ker.sheafι.app V s₁) +
              (Y.universalDerivation k).d (i.ker.sheafι.app V s₂) :=
          (congrArg (Y.universalDerivation k).d hι).trans
            (((Y.universalDerivation k).d).map_add _ _)
        change pb ((Y.universalDerivation k).d (i.ker.sheafι.app V (s₁ + s₂))) = _
        exact (congrArg pb h1).trans (pb.map_add _ _)
      map_smul' := fun r s => by
        let r' : Γ(Y, V) := r
        let a : Γ(Y, V) := i.ker.sheafι.app V s
        have hι_smul : (i.ker.sheafι.app V (r' • s) : Γ(Y, V)) = r' * a :=
          (i.ker.sheafι.val.app (op V)).hom.map_smul r' s
        have hmem : a ∈ i.ker.sections V := i.ker.sheafι_app_mem V s
        have hzero : i.app V a = 0 := (Scheme.Hom.mem_ker_sections_iff i).mp hmem
        have h1 : (Y.universalDerivation k).d (i.ker.sheafι.app V (r' • s)) =
            r' • (Y.universalDerivation k).d a + a • (Y.universalDerivation k).d r' :=
          (congrArg (Y.universalDerivation k).d hι_smul).trans
            ((Y.universalDerivation k).d_mul r' a)
        change pb ((Y.universalDerivation k).d (i.ker.sheafι.app V (r' • s))) =
          (i.app V r') • pb ((Y.universalDerivation k).d a)
        refine ((congrArg pb h1).trans (pb.map_add _ _)).trans ?_
        refine (congrArg₂ (· + ·) (pb.map_smulₛₗ r' _) (pb.map_smulₛₗ a _)).trans ?_
        rw [hzero, zero_smul, add_zero] }
  let mkApp (V : Y.Opens) : i.ker.sheaf.val.obj (op V) ⟶ N.val.obj (op V) :=
    ModuleCat.ofHom (R := Γ(Y, V)) (X := Γ(i.ker.sheaf, V)) (Y := Γ(N, V)) (mkLin V)
  { val :=
      { app := fun V => mkApp V.unop
        naturality := fun {U V} f => by
          ext s
          change i.pullbackSections (Y.relativeDifferentials k) V.unop
              ((Y.universalDerivation k).d
                (i.ker.sheafι.app V.unop (i.ker.sheaf.presheaf.map f s))) =
            M_pb.presheaf.map ((TopologicalSpace.Opens.map i.base).map f.unop).op
              (i.pullbackSections (Y.relativeDifferentials k) U.unop
                ((Y.universalDerivation k).d (i.ker.sheafι.app U.unop s)))
          have hnat := PresheafOfModules.naturality_apply i.ker.sheafι.val f s
          have hd := (Y.universalDerivation k).d_map f (i.ker.sheafι.app U.unop s)
          have hpb := i.pullbackSections_restrict (Y.relativeDifferentials k) U.unop f.unop
            ((Y.universalDerivation k).d (i.ker.sheafι.app U.unop s))
          exact (congrArg (fun a => i.pullbackSections (Y.relativeDifferentials k) V.unop
              ((Y.universalDerivation k).d a)) hnat).trans
            ((congrArg (i.pullbackSections (Y.relativeDifferentials k) V.unop) hd).trans
              hpb.symm) } }

omit [X.Over (Spec (.of k))] [i.IsOver (Spec (.of k))] in
lemma conormalAdj_app (V : Y.Opens) (s : Γ(i.ker.sheaf, V)) :
    (conormalAdj k i).app V s =
      i.pullbackSections (Y.relativeDifferentials k) V
        ((Y.universalDerivation k).d (i.ker.sheafι.app V s)) := rfl

/-- The conormal morphism `i^* ℐ ⟶ i^* Ω_{Y/k}` obtained by transposing `conormalAdj k i`
under `i^* ⊣ i_*`. -/
def conormalMap :
    (Scheme.Modules.pullback i).obj i.ker.sheaf ⟶
      (Scheme.Modules.pullback i).obj (Y.relativeDifferentials k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm (conormalAdj k i)

omit [X.Over (Spec (.of k))] [i.IsOver (Spec (.of k))] in
@[simp]
lemma conormalMap_app_pullbackSections (V : Y.Opens) (s : Γ(i.ker.sheaf, V)) :
    (conormalMap k i).app (i ⁻¹ᵁ V) (i.pullbackSections i.ker.sheaf V s) =
      i.pullbackSections (Y.relativeDifferentials k) V
        ((Y.universalDerivation k).d (i.ker.sheafι.app V s)) := by
  have hadj := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_unit
    i.ker.sheaf ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) (conormalMap k i)
  rw [conormalMap, Equiv.apply_symm_apply] at hadj
  have h := congrArg (fun f => f.app V s) hadj.symm
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply] at h
  exact h.trans (conormalAdj_app k i V s)

/-- For smooth `Y / k`, pulls back the tangent sheaf `T_{Y/k} = ℋom(Ω_{Y/k}, 𝒪_Y)` to
`ℋom(i^* Ω_{Y/k}, 𝒪_X)` via `FiniteLocallyFreeSheaf.pullbackIhomIso`. -/
def pullbackTangentIso [Smooth (Y ↘ Spec (.of k))] :
    (Scheme.Modules.pullback i).obj (Y.tangentSheaf k) ≅
      (ihom ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k))).obj (𝟙_ X.Modules) :=
  let E := FiniteLocallyFreeSheaf.relativeDifferentials k Y
  have hE : E.obj = Y.relativeDifferentials k :=
    FiniteLocallyFreeSheaf.relativeDifferentials_obj k Y
  have hT : (ihom E.obj).obj (𝟙_ Y.Modules) = Y.tangentSheaf k := by
    rw [hE, Scheme.tangentSheaf_def]
  eqToIso (congrArg (Scheme.Modules.pullback i).obj hT.symm) ≪≫
    (FiniteLocallyFreeSheaf.pullbackIhomIso E i).app (𝟙_ Y.Modules) ≪≫
    (ihom ((Scheme.Modules.pullback i).obj E.obj)).mapIso
      (Scheme.Modules.pullbackObjUnitIso i) ≪≫
    eqToIso (congrArg (fun M : X.Modules => (ihom M).obj (𝟙_ X.Modules))
      (congrArg (Scheme.Modules.pullback i).obj hE))

/-- The canonical tangent-to-normal morphism `i^* T_{Y/k} ⟶ 𝒩_{X/Y}` induced by dualizing
`conormalMap k i`. -/
def tangentToNormal [Smooth (Y ↘ Spec (.of k))] :
    (Scheme.Modules.pullback i).obj (Y.tangentSheaf k) ⟶ i.normalSheaf :=
  (pullbackTangentIso k i).hom ≫ (MonoidalClosed.pre (conormalMap k i)).app (𝟙_ X.Modules)

/-- The cokernel of the image inclusion `im(tangentToNormal) ↪ 𝒩_{X/Y}` (the obstruction sheaf
supported on the singular locus of `X`). -/
def tangentNormalCoker [Smooth (Y ↘ Spec (.of k))] : X.Modules :=
  cokernel (image.ι (tangentToNormal k i))

instance isQuasicoherent_pullback_tangentSheaf [Smooth (Y ↘ Spec (.of k))] :
    ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k)).IsQuasicoherent := by
  let E := FiniteLocallyFreeSheaf.relativeDifferentials k Y
  have hT : ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj (FiniteLocallyFreeSheaf.dual E)).obj =
      Y.tangentSheaf k := by
    change (ihom E.obj).obj (𝟙_ Y.Modules) = Y.tangentSheaf k
    rw [FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.tangentSheaf_def]
  have _ : (Y.tangentSheaf k).IsQuasicoherent := by
    rw [← hT]
    exact ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj (FiniteLocallyFreeSheaf.dual E)).property
  infer_instance

end TangentToNormal

/-! ### Section 2: Chart Tangent–Derivation Correspondence -/

section ChartTangent

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]
  (i : X ⟶ Y) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
  {V : Y.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
  (hpre : i ⁻¹ᵁ V = U)
  {P : Type u} [CommRing P] [Algebra k P]
  (eV : P ≃+* Γ(Y, V))
  (heV_alg : ∀ c : k, eV (algebraMap k P c) = (Y.baseRingToStructurePresheaf k).app (op V) c)
  (π : P →+* Γ(X, U))
  (hπ : ∀ p, π p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV p)))
  (hπ_surj : Function.Surjective π)

omit [Smooth (Y ↘ Spec (.of k))] [IsClosedImmersion i] in
/-- Auxiliary lemma: `i.app V` intertwines the base-ring maps of `Y` and `X` over `k`. -/
lemma baseRingToStructurePresheaf_compat (c : k) :
    X.presheaf.map (eqToHom hpre.symm).op
        (i.app V ((Y.baseRingToStructurePresheaf k).app (op V) c)) =
      (X.baseRingToStructurePresheaf k).app (op U) c := by
  have h1 : i.app V ((Y.baseRingToStructurePresheaf k).app (op V) c) =
      (X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ V)) c := by
    rw [Scheme.baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app]
    simp only [CommRingCat.comp_apply]
    have hnat := ConcreteCategory.congr_hom
      (i.naturality (op (Opens.leTop V)))
      (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections k Y) c)
    simp only [CommRingCat.comp_apply] at hnat
    have htop_c : i.appTop (Scheme.Modules.baseRingToGlobalSections k Y c) =
        Scheme.Modules.baseRingToGlobalSections k X c := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply,
        Scheme.Modules.baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        HomIsOver.comp_over]
    refine hnat.trans ?_
    change X.presheaf.map ((Opens.map i.base).map (Opens.leTop V)).op
        (i.appTop (Scheme.Modules.baseRingToGlobalSections k Y c)) = _
    rw [htop_c]
    rfl
  rw [h1]
  have hnatX := ConcreteCategory.congr_hom
    ((X.baseRingToStructurePresheaf k).naturality (eqToHom hpre.symm).op) c
  simpa [CommRingCat.comp_apply] using hnatX.symm

/-- Sends a local section of `i^* T_{Y/k}` over `U` to the corresponding `k`-derivation
`P → (P ⧸ ker π)`. -/
def chartTangentToDer (t : Γ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k), U)) :
    Derivation k P (P ⧸ RingHom.ker π) :=
  let I := RingHom.ker π
  let eB : (P ⧸ I) ≃+* Γ(X, U) := RingHom.quotientKerEquivOfSurjective hπ_surj
  let φ : Γ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k), U) →ₗ[Γ(X, U)]
      Γ(X, U) :=
    evalIhomApp ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) (𝟙_ X.Modules) U
      ((pullbackTangentIso k i).hom.app U t)
  let M_pb := (Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)
  let pb := i.pullbackSections (Y.relativeDifferentials k) V
  let res : Γ(M_pb, i ⁻¹ᵁ V) → Γ(M_pb, U) := M_pb.presheaf.map (eqToHom hpre.symm).op
  let δ : P → Γ(M_pb, U) := fun p => res (pb ((Y.universalDerivation k).d (eV p)))
  have hδ_add : ∀ p q, δ (p + q) = δ p + δ q := fun p q => by
    have h1 : (Y.universalDerivation k).d (eV (p + q)) =
        (Y.universalDerivation k).d (eV p) + (Y.universalDerivation k).d (eV q) := by
      rw [map_add eV, map_add ((Y.universalDerivation k).d)]
    have h2 : pb ((Y.universalDerivation k).d (eV (p + q))) =
        pb ((Y.universalDerivation k).d (eV p)) + pb ((Y.universalDerivation k).d (eV q)) := by
      rw [h1]
      exact pb.map_add _ _
    change res (pb ((Y.universalDerivation k).d (eV (p + q)))) = _
    rw [h2]
    exact (M_pb.presheaf.map (eqToHom hpre.symm).op).hom.map_add _ _
  have hδ_mul : ∀ p q, δ (p * q) = π p • δ q + π q • δ p := fun p q => by
    have h1 : (Y.universalDerivation k).d (eV (p * q)) =
        eV p • (Y.universalDerivation k).d (eV q) +
          eV q • (Y.universalDerivation k).d (eV p) := by
      rw [map_mul eV, (Y.universalDerivation k).d_mul]
    have h2 : pb ((Y.universalDerivation k).d (eV (p * q))) =
        i.app V (eV p) • pb ((Y.universalDerivation k).d (eV q)) +
          i.app V (eV q) • pb ((Y.universalDerivation k).d (eV p)) := by
      rw [h1]
      exact (pb.map_add _ _).trans
        (congrArg₂ (· + ·) (pb.map_smulₛₗ _ _) (pb.map_smulₛₗ _ _))
    change res (pb ((Y.universalDerivation k).d (eV (p * q)))) = _
    rw [h2]
    refine ((M_pb.presheaf.map (eqToHom hpre.symm).op).hom.map_add _ _).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [M_pb.map_smul (eqToHom hpre.symm), ← hπ p]
    · rw [M_pb.map_smul (eqToHom hpre.symm), ← hπ q]
  have hδ_alg : ∀ c : k, δ (algebraMap k P c) = 0 := fun c => by
    have h1 : (Y.universalDerivation k).d (eV (algebraMap k P c)) = 0 := by
      rw [heV_alg c, (Y.universalDerivation k).d_app]
    have h2 : pb ((Y.universalDerivation k).d (eV (algebraMap k P c))) = 0 := by
      rw [h1]
      exact pb.map_zero
    change res (pb ((Y.universalDerivation k).d (eV (algebraMap k P c)))) = 0
    rw [h2]
    exact (M_pb.presheaf.map (eqToHom hpre.symm).op).hom.map_zero
  have hleib : ∀ p q, eB.symm (φ (δ (p * q))) =
      p • eB.symm (φ (δ q)) + q • eB.symm (φ (δ p)) := fun p q => by
    rw [hδ_mul, φ.map_add, φ.map_smul, φ.map_smul, map_add eB.symm]
    have hsm : ∀ (a : P) (z : Γ(X, U)), eB.symm (π a * z) = a • eB.symm z := fun a z => by
      have ha : eB.symm (π a) = Ideal.Quotient.mk I a :=
        eB.injective (by rw [eB.apply_symm_apply]; rfl)
      rw [map_mul eB.symm, ha]; rfl
    exact congrArg₂ (· + ·) (hsm p (φ (δ q))) (hsm q (φ (δ p)))
  { toFun := fun p => eB.symm (φ (δ p))
    map_add' := fun p q => by rw [hδ_add, φ.map_add, map_add eB.symm]
    map_smul' := fun c p => by
      rw [RingHom.id_apply, Algebra.smul_def, hleib, hδ_alg, φ.map_zero, map_zero, smul_zero,
        add_zero, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k P (P ⧸ I),
        Algebra.smul_def]
    map_one_eq_zero' := by
      change eB.symm (φ (δ 1)) = 0
      have h1 : (1 : P) = algebraMap k P 1 := (map_one _).symm
      rw [h1, hδ_alg, φ.map_zero, map_zero]
    leibniz' := hleib }

omit [X.Over (Spec (.of k))] [IsClosedImmersion i] [i.IsOver (Spec (.of k))] in
@[simp]
lemma chartTangentToDer_apply
    (t : Γ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k), U)) (p : P) :
    chartTangentToDer k i hpre eV heV_alg π hπ hπ_surj t p =
      (RingHom.quotientKerEquivOfSurjective hπ_surj).symm
        (evalIhomApp ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k))
          (𝟙_ X.Modules) U ((pullbackTangentIso k i).hom.app U t)
          (((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map
            (eqToHom hpre.symm).op
            (i.pullbackSections (Y.relativeDifferentials k) V
              ((Y.universalDerivation k).d (eV p))))) := rfl

omit [X.Over (Spec (.of k))] [i.IsOver (Spec (.of k))] in
/-- Compatibility of `chartNormalEquiv`, `tangentToNormal`, and `chartTangentToDer`. -/
lemma chartNormalEquiv_tangentToNormal_apply
    (t : Γ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k), U))
    (p : P) (hp : p ∈ RingHom.ker π) :
    chartNormalEquiv i hV hU hpre eV π hπ hπ_surj ((tangentToNormal k i).app U t)
        ((RingHom.ker π).toCotangent ⟨p, hp⟩) =
      chartTangentToDer k i hpre eV heV_alg π hπ hπ_surj t p := by
  let eB := RingHom.quotientKerEquivOfSurjective hπ_surj
  apply eB.injective
  have h1 := chartNormalEquiv_apply_toCotangent i hV hU hpre eV π hπ hπ_surj
    ((tangentToNormal k i).app U t) p hp
  refine h1.trans ?_
  have hp_ker : eV p ∈ i.ker.sections V :=
    (Scheme.Hom.mem_ker_sections_iff i).mpr <|
      (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
        (X.presheaf.map (eqToHom hpre.symm).op)).1).mp (by rw [← hπ p]; exact hp)
  let sec : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U) :=
    ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
      (i.pullbackSections i.ker.sheaf V (i.ker.sectionMk (eV p) hp_ker))
  have h2 : evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U
      ((tangentToNormal k i).app U t) sec =
      evalIhomApp ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) (𝟙_ X.Modules) U
        ((pullbackTangentIso k i).hom.app U t) ((conormalMap k i).app U sec) :=
    evalIhomApp_pre (𝟙_ X.Modules) (conormalMap k i) U
      ((pullbackTangentIso k i).hom.app U t) sec
  refine h2.trans ?_
  have hnat := PresheafOfModules.naturality_apply (conormalMap k i).val (eqToHom hpre.symm).op
    (i.pullbackSections i.ker.sheaf V (i.ker.sectionMk (eV p) hp_ker))
  rw [chartTangentToDer_apply]
  refine (?_ : _ = _).trans
    ((RingHom.quotientKerEquivOfSurjective hπ_surj).apply_symm_apply _).symm
  congr 1
  refine hnat.trans ?_
  exact congrArg
    (((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map
      (eqToHom hpre.symm).op)
    ((conormalMap_app_pullbackSections k i V (i.ker.sectionMk (eV p) hp_ker)).trans
      (by rw [i.ker.sheafι_app_sectionMk]))

omit [Smooth (Y ↘ Spec (.of k))] [IsClosedImmersion i] in
/-- Helper linear map `Γ(Ω_{Y/k}, V) →ₗ[Γ(Y, V)] Γ(X, U)` induced by a chart derivation `D`. -/
def chartDerToPsi (D : Derivation k P (P ⧸ RingHom.ker π)) :
    let _ : Algebra Γ(Y, V) Γ(X, U) :=
      ((X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv.toRingHom.comp
        (i.app V).hom).toAlgebra
    Γ(Y.relativeDifferentials k, V) →ₗ[Γ(Y, V)] Γ(X, U) := by
  let I := RingHom.ker π
  let eB : (P ⧸ I) ≃+* Γ(X, U) := RingHom.quotientKerEquivOfSurjective hπ_surj
  let eU_pre : Γ(X, i ⁻¹ᵁ V) ≃+* Γ(X, U) :=
    (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let _ : Algebra k Γ(Y, V) := ((Y.baseRingToStructurePresheaf k).app (op V)).hom.toAlgebra
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(Y, V) Γ(X, U) := (eU_pre.toRingHom.comp (i.app V).hom).toAlgebra
  have hcomp_alg : ∀ p : P, algebraMap Γ(Y, V) Γ(X, U) (eV p) = π p := fun p => (hπ p).symm
  have _ : IsScalarTower k Γ(Y, V) Γ(X, U) := .of_algebraMap_eq fun c => by
    change (X.baseRingToStructurePresheaf k).app (op U) c =
      X.presheaf.map (eqToHom hpre.symm).op
        (i.app V ((Y.baseRingToStructurePresheaf k).app (op V) c))
    exact (baseRingToStructurePresheaf_compat k i hpre c).symm
  let D_V : Derivation k Γ(Y, V) Γ(X, U) :=
    { toFun := fun a => eB (D (eV.symm a))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply]
        have hc : eV.symm (c • a) = c • eV.symm a := by
          apply eV.injective
          rw [eV.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul, heV_alg c,
            eV.apply_symm_apply]
          rfl
        rw [hc, D.map_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have hπc : π (algebraMap k P c) = (X.baseRingToStructurePresheaf k).app (op U) c := by
          rw [hπ, heV_alg c]
          exact baseRingToStructurePresheaf_compat k i hpre c
        exact hπc
      map_one_eq_zero' := by
        change eB (D (eV.symm 1)) = 0
        rw [map_one, D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change eB (D (eV.symm (a * b))) = a • eB (D (eV.symm b)) + b • eB (D (eV.symm a))
        rw [map_mul eV.symm, D.leibniz, map_add eB]
        have hsm : ∀ (x : Γ(Y, V)) (y : P ⧸ I),
            eB (eV.symm x • y) = x • eB y := fun x y => by
          have hx : eB (Ideal.Quotient.mk I (eV.symm x)) = algebraMap Γ(Y, V) Γ(X, U) x := by
            change π (eV.symm x) = _
            rw [← hcomp_alg, eV.apply_symm_apply]
          change eB (Ideal.Quotient.mk I (eV.symm x) * y) = algebraMap Γ(Y, V) Γ(X, U) x * eB y
          rw [map_mul, hx]
        exact congrArg₂ (· + ·) (hsm a _) (hsm b _) }
  have hV' : V ∈ Y.affineOpens := hV
  exact D_V.liftKaehlerDifferential.comp
    (relativeDifferentialsSectionsEquiv k Y ⟨V, hV'⟩).symm.toLinearMap

omit [Smooth (Y ↘ Spec (.of k))] [IsClosedImmersion i] in
@[simp]
lemma chartDerToPsi_d (D : Derivation k P (P ⧸ RingHom.ker π)) (p : P) :
    chartDerToPsi k i hV hpre eV heV_alg π hπ hπ_surj D
        ((Y.universalDerivation k).d (eV p)) =
      RingHom.quotientKerEquivOfSurjective hπ_surj (D p) := by
  let eU_pre : Γ(X, i ⁻¹ᵁ V) ≃+* Γ(X, U) :=
    (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let _ : Algebra k Γ(Y, V) := ((Y.baseRingToStructurePresheaf k).app (op V)).hom.toAlgebra
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(Y, V) Γ(X, U) := (eU_pre.toRingHom.comp (i.app V).hom).toAlgebra
  have _ : IsScalarTower k Γ(Y, V) Γ(X, U) := .of_algebraMap_eq fun c => by
    change (X.baseRingToStructurePresheaf k).app (op U) c =
      X.presheaf.map (eqToHom hpre.symm).op
        (i.app V ((Y.baseRingToStructurePresheaf k).app (op V) c))
    exact (baseRingToStructurePresheaf_compat k i hpre c).symm
  have hV' : V ∈ Y.affineOpens := hV
  have hD := relativeDifferentialsSectionsEquiv_D k Y ⟨V, hV'⟩ (eV p)
  change Derivation.liftKaehlerDifferential _
      ((relativeDifferentialsSectionsEquiv k Y ⟨V, hV'⟩).symm
        ((Y.universalDerivation k).d (eV p))) = _
  rw [← hD, LinearEquiv.symm_apply_apply, Derivation.liftKaehlerDifferential_comp_D]
  change RingHom.quotientKerEquivOfSurjective hπ_surj (D (eV.symm (eV p))) = _
  rw [eV.symm_apply_apply]

/-- Inverse direction: lifts any `k`-derivation `D : Derivation k P (P ⧸ ker π)` to a local
section of `i^* T_{Y/k}` over `U`. -/
def chartDerToTangent (D : Derivation k P (P ⧸ RingHom.ker π)) :
    Γ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k), U) := by
  let eU_pre : Γ(X, i ⁻¹ᵁ V) ≃+* Γ(X, U) :=
    (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let _ : Algebra Γ(Y, V) Γ(X, i ⁻¹ᵁ V) := (i.app V).hom.toAlgebra
  let _ : Algebra Γ(Y, V) Γ(X, U) := (eU_pre.toRingHom.comp (i.app V).hom).toAlgebra
  let ψ_V : Γ(Y.relativeDifferentials k, V) →ₗ[Γ(Y, V)] Γ(X, U) :=
    chartDerToPsi k i hV hpre eV heV_alg π hπ hπ_surj D
  let bil : Γ(X, i ⁻¹ᵁ V) →ₗ[Γ(Y, V)]
      (Γ(Y.relativeDifferentials k, V) →ₗ[Γ(Y, V)] Γ(X, U)) :=
    { toFun := fun r =>
        { toFun := fun ω => eU_pre r * ψ_V ω
          map_add' := fun ω₁ ω₂ => by rw [map_add, mul_add]
          map_smul' := fun a ω => by
            rw [RingHom.id_apply, ψ_V.map_smul]
            change eU_pre r * (eU_pre (i.app V a) * ψ_V ω) =
              eU_pre (i.app V a) * (eU_pre r * ψ_V ω)
            ring }
      map_add' := fun r₁ r₂ => LinearMap.ext fun ω => by
        change eU_pre (r₁ + r₂) * ψ_V ω = eU_pre r₁ * ψ_V ω + eU_pre r₂ * ψ_V ω
        rw [map_add, add_mul]
      map_smul' := fun a r => LinearMap.ext fun ω => by
        change eU_pre (i.app V a * r) * ψ_V ω = eU_pre (i.app V a) * (eU_pre r * ψ_V ω)
        rw [map_mul, mul_assoc] }
  let ψ_ext :
      (Γ(X, i ⁻¹ᵁ V) ⊗[Γ(Y, V)] Γ(Y.relativeDifferentials k, V)) →ₗ[Γ(Y, V)]
        Γ(X, U) :=
    TensorProduct.lift bil
  let ePull := i.pullbackSectionsEquiv (Y.relativeDifferentials k) hV (hpre.symm ▸ hU)
  let φ : Γ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k), U) →ₗ[Γ(X, U)]
      Γ(X, U) :=
    { toFun := fun s =>
        ψ_ext (ePull.symm (((Scheme.Modules.pullback i).obj
          (Y.relativeDifferentials k)).presheaf.map (eqToHom hpre).op s))
      map_add' := fun s₁ s₂ => by
        rw [(((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map
          (eqToHom hpre).op).hom.map_add, ePull.symm.map_add]
        exact ψ_ext.map_add _ _
      map_smul' := fun r s => by
        rw [RingHom.id_apply,
          ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).map_smul (eqToHom hpre),
          ePull.symm.map_smul]
        let r' : Γ(X, i ⁻¹ᵁ V) := X.presheaf.map (eqToHom hpre).op r
        let z : Γ(X, i ⁻¹ᵁ V) ⊗[Γ(Y, V)] Γ(Y.relativeDifferentials k, V) :=
          ePull.symm (((Scheme.Modules.pullback i).obj
            (Y.relativeDifferentials k)).presheaf.map (eqToHom hpre).op s)
        have hmul : ∀ w : Γ(X, i ⁻¹ᵁ V) ⊗[Γ(Y, V)] Γ(Y.relativeDifferentials k, V),
            ψ_ext (r' • w) = eU_pre r' * ψ_ext w := fun w => by
          refine TensorProduct.inductionOn
            (motive := fun w => ψ_ext (r' • w) = eU_pre r' * ψ_ext w) w ?_ ?_
          · intro c ω
            change ψ_ext ((r' * c) ⊗ₜ[Γ(Y, V), (i.app V).hom] ω) =
              eU_pre r' * ψ_ext (c ⊗ₜ[Γ(Y, V), (i.app V).hom] ω)
            change eU_pre (r' * c) * ψ_V ω = eU_pre r' * (eU_pre c * ψ_V ω)
            rw [map_mul, mul_assoc]
          · intro w₁ w₂ h₁ h₂
            rw [smul_add, map_add, map_add, h₁, h₂, mul_add]
        refine (hmul z).trans ?_
        have hr' : eU_pre r' = r := eU_pre.apply_symm_apply r
        change eU_pre r' * _ = r * _
        rw [hr'] }
  exact (pullbackTangentIso k i).inv.app U
    ((evalIhomEquivOfIsAffineOpen ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k))
      (𝟙_ X.Modules) hU).symm φ)

/-- Applying `tangentToNormal` to `chartDerToTangent D` recovers the restriction of `D` to `I`. -/
lemma chartNormalEquiv_tangentToNormal_chartDerToTangent
    (D : Derivation k P (P ⧸ RingHom.ker π)) (p : P) (hp : p ∈ RingHom.ker π) :
    chartNormalEquiv i hV hU hpre eV π hπ hπ_surj
        ((tangentToNormal k i).app U
          (chartDerToTangent k i hV hU hpre eV heV_alg π hπ hπ_surj D))
        ((RingHom.ker π).toCotangent ⟨p, hp⟩) = D p := by
  rw [chartNormalEquiv_tangentToNormal_apply k i hV hU hpre eV heV_alg π hπ hπ_surj,
    chartTangentToDer_apply]
  let eB := RingHom.quotientKerEquivOfSurjective hπ_surj
  apply eB.injective
  refine ((RingHom.quotientKerEquivOfSurjective hπ_surj).apply_symm_apply _).trans ?_
  dsimp only [chartDerToTangent]
  have hcancel : ∀ x : Γ((ihom ((Scheme.Modules.pullback i).obj
        (Y.relativeDifferentials k))).obj (𝟙_ X.Modules), U),
      (pullbackTangentIso k i).hom.app U ((pullbackTangentIso k i).inv.app U x) = x := fun x => by
    change ((pullbackTangentIso k i).inv ≫ (pullbackTangentIso k i).hom).app U x = x
    rw [(pullbackTangentIso k i).inv_hom_id]
    rfl
  rw [hcancel]
  have hev : ∀ f : Γ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k), U) →ₗ[Γ(X, U)]
      Γ(X, U),
      evalIhomApp ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) (𝟙_ X.Modules) U
        ((evalIhomEquivOfIsAffineOpen ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k))
          (𝟙_ X.Modules) hU).symm f) = f :=
    (evalIhomEquivOfIsAffineOpen ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k))
      (𝟙_ X.Modules) hU).apply_symm_apply
  rw [hev]
  have hcomp_res :
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map (eqToHom hpre).op
        (((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map
          (eqToHom hpre.symm).op (i.pullbackSections (Y.relativeDifferentials k) V
            ((Y.universalDerivation k).d (eV p)))) =
      i.pullbackSections (Y.relativeDifferentials k) V ((Y.universalDerivation k).d (eV p)) := by
    rw [← ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map_comp_apply,
      ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map_id]
    rfl
  let eU_pre : Γ(X, i ⁻¹ᵁ V) ≃+* Γ(X, U) :=
    (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let _ : Algebra Γ(Y, V) Γ(X, i ⁻¹ᵁ V) := (i.app V).hom.toAlgebra
  let ePull := i.pullbackSectionsEquiv (Y.relativeDifferentials k) hV (hpre.symm ▸ hU)
  have htmul : ePull.symm
      (((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map (eqToHom hpre).op
        (((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)).presheaf.map
          (eqToHom hpre.symm).op
            (i.pullbackSections (Y.relativeDifferentials k) V
              ((Y.universalDerivation k).d (eV p))))) =
      (1 : Γ(X, i ⁻¹ᵁ V)) ⊗ₜ[Γ(Y, V), (i.app V).hom] ((Y.universalDerivation k).d (eV p)) := by
    exact (congrArg ePull.symm hcomp_res).trans <|
      ePull.symm_apply_eq.mpr <|
        (i.pullbackSectionsEquiv_one_tmul (Y.relativeDifferentials k) hV (hpre.symm ▸ hU)
          ((Y.universalDerivation k).d (eV p))).symm
  refine (congrArg _ htmul).trans ?_
  change eU_pre 1 * chartDerToPsi k i hV hpre eV heV_alg π hπ hπ_surj D
      ((Y.universalDerivation k).d (eV p)) = eB (D p)
  rw [map_one, one_mul]
  exact chartDerToPsi_d k i hV hpre eV heV_alg π hπ hπ_surj D p

end ChartTangent


/-! ### Section 4: Global Lifting of Nodal Smoothing Normal Sections -/

section GlobalLifting

/-- On a standard chart `j` of `projectiveSpace k r`, `projSpaceChartRingEquiv k r j` respects
the `k`-algebra structure of `Γ(ℙʳ_k, D₊(Z_j))`. -/
lemma projSpaceChartRingEquiv_algebraMap
    (k : Type u) [Field k] (r : ℕ) (j : Fin (r + 1)) (c : k) :
    projSpaceChartRingEquiv k r j (algebraMap k (MvPolynomial (Fin r) k) c) =
      ((projectiveSpace k r).baseRingToStructurePresheaf k).app
        (op (projectiveSpaceBasicOpen k r j)) c := by
  let Y := projectiveSpace k r
  let V := projectiveSpaceBasicOpen k r j
  have h1 := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv (k := k) (r := r) (𝟙 Y) j
    (MvPolynomial.C c)
  let Sf := (projectiveSpaceUniversalFamily k r).pullback (𝟙 Y)
  have hC := InvertibleSheaf.projectiveSpaceChartHom_C Sf.lineBundle Sf.sections j c
  rw [hC] at h1
  have hV_eq : Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) = V := by
    have := (projectiveSpaceUniversalFamily k r).pullback (𝟙 Y) |>.lineBundle
      |>.toProjectiveSpace_preimage_basicOpen (R := k) Sf.sections Sf.isGeneratingSectionFamily j
    rw [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (𝟙 Y)] at this
    exact this.symm
  have hpre_id :
      𝟙 Y ⁻¹ᵁ V = Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) := hV_eq.symm
  have hnat := ConcreteCategory.congr_hom
    ((Y.baseRingToStructurePresheaf k).naturality (eqToHom hV_eq.symm).op) c
  have h2 := congrArg (Y.presheaf.map (eqToHom hV_eq.symm).op) h1
  have hrhs : Y.presheaf.map (eqToHom hV_eq.symm).op
      (Y.presheaf.map (eqToHom hpre_id.symm).op
        ((Scheme.Hom.app (𝟙 Y) V) (projSpaceChartRingEquiv k r j (MvPolynomial.C c)))) =
      projSpaceChartRingEquiv k r j (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp, ← op_comp, eqToHom_trans]
    have heq : (eqToHom (hV_eq.symm.trans hpre_id.symm) : V ⟶ 𝟙 Y ⁻¹ᵁ V) = 𝟙 V :=
      Subsingleton.elim _ _
    rw [heq]
    change Y.presheaf.map (𝟙 (op V))
      ((Scheme.Hom.app (𝟙 Y) V) (projSpaceChartRingEquiv k r j (MvPolynomial.C c))) = _
    simp
    rfl
  rw [hrhs] at h2
  exact h2.symm.trans (by simpa [CommRingCat.comp_apply] using hnat.symm)

/-- Steps 1–2 of global smoothing: the obstruction cokernel `tangentNormalCoker k i` has trivial
stalks on the smooth locus of `X`, so `Γ(Q, ⊤) → Γ(Q, U₀)` is surjective whenever `U₀`
contains the singular locus. -/
private theorem tangentNormalCoker_res_surj
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    [Smooth (projectiveSpace k r ↘ Spec (.of k))]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hsing_sub :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ((X.singularLocus k).support : Set X) ⊆
        (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) : Set X)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let U₀ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)
    Function.Surjective ((tangentNormalCoker k i).presheaf.map U₀.leTop.op) := by
  classical
  have _ : i.normalSheaf.IsQuasicoherent := isQuasicoherent_normalSheaf i
  have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic
  let Y := projectiveSpace k r
  let Sf := (projectiveSpaceUniversalFamily k r).pullback i
  let U₀ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)
  let U₁ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1)
  have hpre : ∀ j : Fin (r + 1),
      i ⁻¹ᵁ projectiveSpaceBasicOpen k r j =
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) := fun j => by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k) Sf.sections
      Sf.isGeneratingSectionFamily j
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily i] at h
  let φ := tangentToNormal k i
  let Q := tangentNormalCoker k i
  have _ : (image φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image φ
  have _ : Q.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel (image.ι φ)
  have hstalk_zero :
      ∀ x ∈ (X ↘ Spec (.of k)).smoothLocus, Subsingleton (Q.presheaf.stalk x) := by
    intro x hx_sm
    have hxj : ∃ j : Fin (r + 1), x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) := by
      have hx_top : x ∈ U₀ ⊔ U₁ := hcov.symm ▸ trivial
      rcases hx_top with hx₀ | hx₁
      · exact ⟨0, hx₀⟩
      · exact ⟨1, hx₁⟩
    obtain ⟨j, hxj⟩ := hxj
    let Uj := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)
    let Vj := projectiveSpaceBasicOpen k r j
    have hVj : IsAffineOpen Vj := isAffineOpen_projectiveSpaceBasicOpen k r j
    obtain ⟨hUj, hπj_surj⟩ := surjective_projectiveSpaceChartHom_of_isClosedImmersion i j
    let πj := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j
    let Ij := RingHom.ker πj
    let Bj := MvPolynomial (Fin r) k ⧸ Ij
    let _ : Algebra k Γ(X, Uj) := ((X.baseRingToStructurePresheaf k).app (op Uj)).hom.toAlgebra
    let πjAlg : MvPolynomial (Fin r) k →ₐ[k] Γ(X, Uj) :=
      { πj with commutes' := fun c => InvertibleSheaf.projectiveSpaceChartHom_C _ _ j c }
    let eBj_alg : Bj ≃ₐ[k] Γ(X, Uj) := Ideal.quotientKerAlgEquivOfSurjective hπj_surj
    let eBj : Bj ≃+* Γ(X, Uj) := RingHom.quotientKerEquivOfSurjective hπj_surj
    have _ : Algebra.FiniteType k Bj :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Ij) Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k Γ(X, Uj) :=
      Algebra.FiniteType.of_surjective eBj_alg.toAlgHom eBj_alg.surjective
    have _ : Module.Finite Γ(X, Uj) Ω[Γ(X, Uj)⁄k] := inferInstance
    have heBj_eq : ∀ b : Bj, eBj_alg b = eBj b := fun b => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b; rfl
    let qU := hUj.primeIdealOf ⟨x, hxj⟩
    let q : Ideal Bj := qU.asIdeal.comap eBj_alg.toRingHom
    have _ : q.IsPrime := Ideal.IsPrime.comap eBj_alg.toRingHom
    have hq_sm : ¬ (fittingIdeal Bj Ω[Bj⁄k] 1 ≤ q) := by
      intro hle
      have hfitU : fittingIdeal Γ(X, Uj) Ω[Γ(X, Uj)⁄k] 1 ≤ qU.asIdeal := by
        rw [TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv eBj_alg 1,
          Ideal.map_le_iff_le_comap]
        exact hle
      have hx_sing : x ∈ (X.singularLocus k).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨Uj, hUj⟩) hxj,
          X.singularLocus_ideal (R := k) ⟨Uj, hUj⟩]
        have hq_from : hUj.fromSpec qU = x := hUj.fromSpec_primeIdealOf ⟨x, hxj⟩
        have hZ := congrArg (qU ∈ ·)
          (hUj.fromSpec_preimage_zeroLocus
            (fittingIdeal Γ(X, Uj) Ω[Γ(X, Uj)⁄k] 1 : Set Γ(X, Uj)))
        have hpreZ := (Set.mem_preimage (f := hUj.fromSpec) (a := qU)
          (s := X.zeroLocus (U := Uj)
            (fittingIdeal Γ(X, Uj) Ω[Γ(X, Uj)⁄k] 1 : Set Γ(X, Uj)))).symm.trans
          (hZ.to_iff.trans (PrimeSpectrum.mem_zeroLocus qU _))
        rw [hq_from] at hpreZ
        exact hpreZ.mpr hfitU
      exact (X.mem_support_singularLocus_iff_notMem_smoothLocus (R := k) x).mp hx_sing hx_sm
    let _ : Module Γ(X, Uj) (Q.presheaf.stalk x) :=
      Module.compHom (Q.presheaf.stalk x) (X.presheaf.germ Uj x hxj).hom
    have hlocQ := Q.isLocalizedModule_germₗ ⟨x, hxj⟩ hUj
    refine Subsingleton.intro fun z₁ z₂ => ?_
    suffices h0 : ∀ z : Q.presheaf.stalk x, z = 0 by rw [h0 z₁, h0 z₂]
    intro z
    obtain ⟨⟨w, u⟩, hwu⟩ := hlocQ.surj z
    have hπ_surj_Uj : Function.Surjective ((cokernel.π (image.ι φ)).app Uj) :=
      Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (cokernel.π (image.ι φ)) Uj hUj
    obtain ⟨sN, hsN⟩ := hπ_surj_Uj w
    let eNj := chartNormalEquiv i hVj hUj (hpre j) (projSpaceChartRingEquiv k r j) πj
      (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i j) hπj_surj
    obtain ⟨hsyn_j, -, -⟩ := nodal_chart_hypotheses_and_lci hr i j
    obtain ⟨c, D, hc_not, hD_eq⟩ := exists_derivation_smul_eq_of_smooth_prime (by omega) Ij
      hsyn_j q hq_sm (eNj sN)
    let t := chartDerToTangent k i hVj hUj (hpre j) (projSpaceChartRingEquiv k r j)
      (projSpaceChartRingEquiv_algebraMap k r j) πj
      (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i j) hπj_surj D
    have hφt : φ.app Uj t = eBj c • sN := by
      apply eNj.injective
      rw [chartNormalEquiv_smul, eBj.symm_apply_apply]
      ext v
      obtain ⟨⟨p, hp⟩, rfl⟩ := Ij.toCotangent_surjective v
      rw [LinearMap.smul_apply, smul_eq_mul, ← hD_eq p hp]
      exact chartNormalEquiv_tangentToNormal_chartDerToTangent k i hVj hUj (hpre j)
        (projSpaceChartRingEquiv k r j) (projSpaceChartRingEquiv_algebraMap k r j) πj
        (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i j) hπj_surj D p hp
    have hcomp0 : φ ≫ cokernel.π (image.ι φ) = 0 := by
      calc φ ≫ cokernel.π (image.ι φ)
          = (factorThruImage φ ≫ image.ι φ) ≫ cokernel.π (image.ι φ) := by
            rw [image.fac]
        _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
    have hcw0 : eBj c • w = 0 := by
      rw [← hsN]
      change eBj c • (cokernel.π (image.ι φ)).app Uj sN = 0
      rw [← (cokernel.π (image.ι φ)).app_smul, ← hφt]
      have h0 := congrArg
        (fun f : (Scheme.Modules.pullback i).obj (Y.tangentSheaf k) ⟶ cokernel (image.ι φ) =>
          f.app Uj t) hcomp0
      simpa [Scheme.Modules.Hom.comp_app] using h0
    have hc_notU : eBj c ∉ qU.asIdeal := by
      rw [← heBj_eq c]; exact hc_not
    have hgerm0 : Q.germₗ ⟨x, hxj⟩ w = 0 := by
      have h1 := congrArg (Q.germₗ ⟨x, hxj⟩) hcw0
      rw [map_zero, map_smul] at h1
      obtain ⟨eU, heU⟩ := hlocQ.map_units ⟨eBj c, hc_notU⟩
      have h2 := congrArg (fun f : Module.End Γ(X, Uj) (Q.presheaf.stalk x) =>
        (eU⁻¹).val (f (Q.germₗ ⟨x, hxj⟩ w))) heU
      have h3 : (eU⁻¹).val (eU.val (Q.germₗ ⟨x, hxj⟩ w)) = Q.germₗ ⟨x, hxj⟩ w := by
        change (eU⁻¹ * eU).val (Q.germₗ ⟨x, hxj⟩ w) = _
        rw [inv_mul_cancel]; rfl
      rw [h3] at h2
      have h4 : (Module.toModuleEnd Γ(X, Uj) (Q.presheaf.stalk x) (eBj c))
          (Q.germₗ ⟨x, hxj⟩ w) = 0 := h1
      rw [h2]
      exact (congrArg (eU⁻¹).val h4).trans (map_zero _)
    rw [hgerm0] at hwu
    obtain ⟨eU, heU⟩ := hlocQ.map_units u
    have h2 := congrArg (fun f : Module.End Γ(X, Uj) (Q.presheaf.stalk x) =>
      (eU⁻¹).val (f z)) heU
    have h3 : (eU⁻¹).val (eU.val z) = z := by
      change (eU⁻¹ * eU).val z = _
      rw [inv_mul_cancel]; rfl
    rw [h3] at h2
    rw [h2]
    exact (congrArg (eU⁻¹).val hwu).trans (map_zero _)
  let Vsm : X.Opens := (X ↘ Spec (.of k)).smoothLocus
  have hU₀Vsm : U₀ ⊔ Vsm = ⊤ := by
    apply Opens.ext
    ext x
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ Vsm
    · exact Or.inr hx
    · exact Or.inl (hsing_sub
        ((X.mem_support_singularLocus_iff_notMem_smoothLocus (R := k) x).mpr hx))
  have hQ_sub : ∀ W : X.Opens, W ≤ Vsm → Subsingleton Γ(Q, W) := fun W hW => by
    refine Subsingleton.intro fun a b => ?_
    refine TopCat.Presheaf.section_ext ⟨Q.presheaf, Q.isSheaf⟩ W a b fun x hx => ?_
    have _ := hstalk_zero x (hW hx)
    exact Subsingleton.elim _ _
  dsimp only
  intro w₀
  let cov : Bool → X.Opens := fun b => if b then U₀ else Vsm
  let sec : ∀ b : Bool, Γ(Q, cov b) := fun b =>
    match b with
    | true => w₀
    | false => 0
  have hcov_top : ⊤ ≤ iSup cov := by
    rw [← hU₀Vsm]
    exact sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)
  obtain ⟨w, hw, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨Q.presheaf, Q.isSheaf⟩ cov ⊤
    (fun b => (cov b).leTop) hcov_top sec fun b₁ b₂ => by
      cases b₁ <;> cases b₂
      · rfl
      · have _ := hQ_sub (cov false ⊓ cov true) inf_le_left
        exact Subsingleton.elim _ _
      · have _ := hQ_sub (cov true ⊓ cov false) inf_le_right
        exact Subsingleton.elim _ _
      · rfl
  exact ⟨w, hw true⟩

/-- **Main Pillar 1 theorem**: given an unobstructed prestable curve `i : X ↪ ℙʳ_k` (`2 ≤ r`,
`k = k̄`) positioned so that `U₀ ⊔ U₁ = ⊤` and `U₀` contains the singular locus support,
there exists a global normal section `s : Γ(i.normalSheaf, ⊤)` whose two chart images
`(ξ₀, ξ₁)` glue (`NormalPairGlued`) and are non-vanishing on a local quadratic nodal equation
`g' ∈ 𝔪_Q²` at every singular maximal ideal `m ≥ I₀` of chart 0. -/
theorem exists_global_smoothing_normal_section
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hunob : IsUnobstructedInProjectiveSpace k r i)
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hsing_sub :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ((X.singularLocus k).support : Set X) ⊆
        (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) : Set X)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let π₀ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0
    let π₁ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 1
    let I₀ := RingHom.ker π₀
    let I₁ := RingHom.ker π₁
    let hglue := (twoChartOverlap_ker_eq i).2.2
    ∃ (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀]
          (MvPolynomial (Fin r) k ⧸ I₀))
      (ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁]
          (MvPolynomial (Fin r) k ⧸ I₁)),
      NormalPairGlued I₀ I₁ hglue ξ₀ ξ₁ ∧
      ∀ (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal], I₀ ≤ m →
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
            Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1 ≤
            m.map (Ideal.Quotient.mk I₀) →
          ∃ (g' : MvPolynomial (Fin r) k) (hg' : g' ∈ I₀),
            algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' ∈
              maximalIdeal (Localization.AtPrime m) ^ 2 ∧
            ξ₀ (I₀.toCotangent ⟨g', hg'⟩) ∉ m.map (Ideal.Quotient.mk I₀) := by
  classical
  have _ : Smooth (projectiveSpace k r ↘ Spec (.of k)) := smooth_projectiveSpace k r
  have _ : i.normalSheaf.IsQuasicoherent := isQuasicoherent_normalSheaf i
  have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic
  let Y := projectiveSpace k r
  let Sf := (projectiveSpaceUniversalFamily k r).pullback i
  let U₀ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)
  let U₁ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1)
  let π₀ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0
  let π₁ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 1
  let I₀ := RingHom.ker π₀
  let I₁ := RingHom.ker π₁
  have haff₀ : IsAffineOpen U₀ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).1
  have hsurj₀ : Function.Surjective π₀ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).2
  have haff₁ : IsAffineOpen U₁ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).1
  have hsurj₁ : Function.Surjective π₁ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).2
  have hpre : ∀ j : Fin (r + 1),
      i ⁻¹ᵁ projectiveSpaceBasicOpen k r j =
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) := fun j => by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k) Sf.sections
      Sf.isGeneratingSectionFamily j
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily i] at h
  let φ := tangentToNormal k i
  let Q := tangentNormalCoker k i
  have _ : (image φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image φ
  have _ : (kernel (factorThruImage φ)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_kernel (factorThruImage φ)
  have _ : Q.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel (image.ι φ)
  have hQ_res_surj : Function.Surjective (Q.presheaf.map U₀.leTop.op) :=
    tangentNormalCoker_res_surj hr i hcov hsing_sub
  -- Step 3: `Γ(i.normalSheaf, ⊤) ↠ Γ(Q, ⊤)` using `H¹(i^* T_Y) = 0` and `H²(ker) = 0`.
  have hH2_ker : Subsingleton (Scheme.Modules.Cohomology (kernel (factorThruImage φ)) 2) :=
    Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen
      (kernel (factorThruImage φ)) haff₀ haff₁
      ((twoChartOverlap_ker_eq i).1 ▸ haff₀.basicOpen _) hcov 2 le_rfl
  have hH1_im : Subsingleton (Scheme.Modules.Cohomology (image φ) 1) := by
    have hS1 : (ShortComplex.kernelSequence (factorThruImage φ)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (factorThruImage φ))
        inferInstance inferInstance
    rw [← ShortComplex.kernelSequence_X₃ (factorThruImage φ)]
    exact Scheme.Modules.subsingleton_cohomology_X₃ hS1 1 2 rfl hunob.2 hH2_ker
  have hN_to_Q_surj : Function.Surjective ((cokernel.π (image.ι φ)).app ⊤) := by
    have hS2 : (ShortComplex.cokernelSequence (image.ι φ)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (image.ι φ))
        inferInstance inferInstance
    exact Scheme.Modules.sections_surjective hS2 hH1_im
  -- Step 4: Construct local smoothing `ζ` on chart 0, lift to global `s : Γ(i.normalSheaf, ⊤)`.
  obtain ⟨hsyn₀, hUnram₀, hloc₀⟩ := nodal_chart_hypotheses_and_lci hr i 0
  obtain ⟨ζ, hζ⟩ := exists_local_nodal_smoothing_section hr I₀ hsyn₀ hloc₀
  let eN₀ := chartNormalEquiv i (isAffineOpen_projectiveSpaceBasicOpen k r 0) haff₀ (hpre 0)
    (projSpaceChartRingEquiv k r 0) π₀
    (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0) hsurj₀
  let eN₁ := chartNormalEquiv i (isAffineOpen_projectiveSpaceBasicOpen k r 1) haff₁ (hpre 1)
    (projSpaceChartRingEquiv k r 1) π₁
    (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 1) hsurj₁
  let sζ : Γ(i.normalSheaf, U₀) := eN₀.symm ζ
  obtain ⟨w_glob, hw_glob⟩ := hQ_res_surj ((cokernel.π (image.ι φ)).app U₀ sζ)
  obtain ⟨s_glob, hs_glob⟩ := hN_to_Q_surj w_glob
  -- Check that `s_glob|_{U₀} - sζ` lies in the image of `φ.app U₀`.
  have hdiff_kill : (cokernel.π (image.ι φ)).app U₀
      (i.normalSheaf.presheaf.map U₀.leTop.op s_glob - sζ) = 0 := by
    rw [map_sub]
    have hnat :
        (cokernel.π (image.ι φ)).app U₀ (i.normalSheaf.presheaf.map U₀.leTop.op s_glob) =
          Q.presheaf.map U₀.leTop.op ((cokernel.π (image.ι φ)).app ⊤ s_glob) :=
      PresheafOfModules.naturality_apply (cokernel.π (image.ι φ)).val U₀.leTop.op s_glob
    rw [hnat, hs_glob, hw_glob, sub_self]
  -- Left exactness on `U₀` via `restrictFunctor haff₀.fromSpec`.
  have ⟨t₀, ht₀⟩ : ∃ t₀ : Γ((Scheme.Modules.pullback i).obj (Y.tangentSheaf k), U₀),
      φ.app U₀ t₀ = i.normalSheaf.presheaf.map U₀.leTop.op s_glob - sζ := by
    have _ : IsOpenImmersion haff₀.fromSpec := haff₀.isOpenImmersion_fromSpec
    let S2 := ShortComplex.cokernelSequence (image.ι φ)
    have hS2 : S2.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (image.ι φ))
        inferInstance inferInstance
    let S2_res := S2.map (Scheme.Modules.restrictFunctor haff₀.fromSpec)
    have hS2_res : S2_res.ShortExact := hS2.map (Scheme.Modules.restrictFunctor haff₀.fromSpec)
    have _ : S2_res.X₂.IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor haff₀.fromSpec i.normalSheaf
    have _ : S2_res.X₃.IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor haff₀.fromSpec Q
    have hS2_Γ := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS2_res
    let diff := i.normalSheaf.presheaf.map U₀.leTop.op s_glob - sζ
    have hkill_spec :
        ((S2_res.map moduleSpecΓFunctor).g) (i.normalSheaf.fromSpecSectionsEquiv haff₀ diff) =
          0 := by
      change
        ((Scheme.Modules.restrictFunctor haff₀.fromSpec).map (cokernel.π (image.ι φ))).app ⊤
          (i.normalSheaf.fromSpecSectionsEquiv haff₀ diff) = 0
      rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hdiff_kill, map_zero]
    obtain ⟨u_spec, hu_spec⟩ :=
      (ShortComplex.moduleCat_exact_iff _).mp hS2_Γ.exact _ hkill_spec
    let u_spec' : Γ((image φ).restrict haff₀.fromSpec, ⊤) := u_spec
    let u₀ : Γ(image φ, U₀) := ((image φ).fromSpecSectionsEquiv haff₀).symm u_spec'
    have hu₀ : (image.ι φ).app U₀ u₀ = diff := by
      apply (i.normalSheaf.fromSpecSectionsEquiv haff₀).injective
      rw [← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality]
      change ((Scheme.Modules.restrictFunctor haff₀.fromSpec).map (image.ι φ)).app ⊤
          (((image φ).fromSpecSectionsEquiv haff₀)
            (((image φ).fromSpecSectionsEquiv haff₀).symm u_spec')) = _
      rw [((image φ).fromSpecSectionsEquiv haff₀).apply_symm_apply]
      exact hu_spec
    have hfac_surj : Function.Surjective ((factorThruImage φ).app U₀) :=
      Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
        (factorThruImage φ) U₀ haff₀
    obtain ⟨t₀, ht₀_eq⟩ := hfac_surj u₀
    refine ⟨t₀, ?_⟩
    have hfac := congrArg
      (fun f : (Scheme.Modules.pullback i).obj (Y.tangentSheaf k) ⟶ i.normalSheaf =>
        f.app U₀ t₀)
      (image.fac φ)
    rw [Scheme.Modules.Hom.comp_app] at hfac
    exact hfac.symm.trans ((congrArg ((image.ι φ).app U₀) ht₀_eq).trans hu₀)
  -- Step 5: Assemble `(ξ₀, ξ₁)` from `s_glob` and verify gluing + node non-vanishing.
  let ξ₀ := eN₀ (i.normalSheaf.presheaf.map U₀.leTop.op s_glob)
  let ξ₁ := eN₁ (i.normalSheaf.presheaf.map U₁.leTop.op s_glob)
  refine ⟨ξ₀, ξ₁, (twoChartNormal_gluing_and_cech i hcov).1 s_glob, ?_⟩
  intro m hm_max hIm hJmB
  obtain ⟨g', hg', hsq, hζ_not⟩ := hζ m hIm hJmB
  refine ⟨g', hg', hsq, ?_⟩
  let D := chartTangentToDer k i (hpre 0) (projSpaceChartRingEquiv k r 0)
    (projSpaceChartRingEquiv_algebraMap k r 0) π₀
    (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0) hsurj₀ t₀
  have hD_mem : D g' ∈ m.map (Ideal.Quotient.mk I₀) :=
    derivation_mem_maximalIdeal_of_mem_sq I₀ m hIm hg' hsq D
  have hdiff_eq :
      ξ₀ (I₀.toCotangent ⟨g', hg'⟩) - ζ (I₀.toCotangent ⟨g', hg'⟩) = D g' := by
    have h1 := congrArg (fun s => eN₀ s (I₀.toCotangent ⟨g', hg'⟩)) ht₀
    rw [map_sub, LinearMap.sub_apply, eN₀.apply_symm_apply] at h1
    rw [← h1]
    exact chartNormalEquiv_tangentToNormal_apply k i (isAffineOpen_projectiveSpaceBasicOpen k r 0)
      haff₀ (hpre 0) (projSpaceChartRingEquiv k r 0) (projSpaceChartRingEquiv_algebraMap k r 0)
      π₀ (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0) hsurj₀ t₀ g' hg'
  intro hξ_mem
  have hζ_mem : ζ (I₀.toCotangent ⟨g', hg'⟩) ∈ m.map (Ideal.Quotient.mk I₀) := by
    have hsub := Ideal.sub_mem _ hξ_mem hD_mem
    have : ξ₀ (I₀.toCotangent ⟨g', hg'⟩) - D g' = ζ (I₀.toCotangent ⟨g', hg'⟩) := by
      rw [← hdiff_eq]; abel
    rwa [this] at hsub
  exact hζ_not hζ_mem

end GlobalLifting

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
