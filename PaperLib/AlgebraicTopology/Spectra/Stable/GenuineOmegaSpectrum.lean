/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.Stable.GenuineEquivariantSpectrum
public import PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction
public import PaperLib.AlgebraicTopology.Spectra.StableHomotopyGroup
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility Criteria, Pullbacks, and Trivial-Action No-Go Theorems for Genuine `G`-`Ω`-Spectra

Under standard Lean axioms, this module develops positive criteria, canonical constructions,
pullback functors, and trivial-action obstruction theorems for genuine `G`-equivariant orthogonal
`Ω`-spectra (`PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.IsGenuineOmegaSpectrum`):

1. **Equivariant contractibility criteria**: general criteria deducing `IsGenuineOmegaSpectrum`,
   contractible fixed-point spaces `(E.eval V)^H`, `(repLoopSpace W (E(V ⊕ W)))^H`, and
   `(E_n)^H`, trivial fixed-point homotopy groups `π_k((E_n)^H, *)`, and vanishing categorical
   fixed-point stable homotopy groups `π_*^{st}(E^H) = 0` from contractible fixed-point spaces or
   levelwise pointed `(G × O(n))`-equivariant nullhomotopies.
2. **Canonical genuine `G`-`Ω`-spectra and pullbacks**: the terminal genuine `G`-`Ω`-spectrum
   `trivialGenuineOmegaSpectrum`, the representation-twisted nontrivial contractible spectrum
   `contractibleRepSpectrum U` for any orthogonal `G`-representation `U`, the canonical nontrivial
   witness `trivialEquivariantContractibleSpectrum`, and restriction `pullbackSpectrum φ E` along
   any group homomorphism `φ : G →* H` (preserving genuine `Ω`-spectra when `φ` is bijective, and
   for arbitrary `φ` whenever `E` is equivariantly contractible).
3. **Trivial-action no-go criterion and discrete witnesses**: classification of `O(1)` (`1` or
   `-1`), general trivial-action obstruction theorem over any group `G` admitting a nontrivial
   `1`-dimensional orthogonal representation (and in particular a surjective character onto the
   two-element group), and the nontrivial discrete degree-`0` separation witness
   `trivialDiscreteZeroSpectrum`.

## Main definitions

* `PaperLib.AlgebraicTopology.trivialGenuineOmegaSpectrum`
* `PaperLib.AlgebraicTopology.contractibleRepSpectrum`
* `PaperLib.AlgebraicTopology.trivialEquivariantContractibleSpectrum`
* `PaperLib.AlgebraicTopology.pullbackSpectrum`
* `PaperLib.AlgebraicTopology.trivialDiscreteZeroSpectrum`

## Main results

* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_of_contractibleFixedPoints`
* `PaperLib.AlgebraicTopology.contractibleSpace_eval_fixedPoints_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.contractibleSpace_repLoopSpace_fixedPoints_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.contractibleSpace_level_fixedPoints_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.subsingleton_homotopyGroup_fixedPoints_of_equivariantContractible`
* `subsingleton_stableHomotopyGroup_categoricalFixedSpectrum_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_trivial`
* `PaperLib.AlgebraicTopology.nontrivial_level_contractibleRepSpectrum`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_contractibleRepSpectrum`
* `PaperLib.AlgebraicTopology.nontrivial_level_trivialEquivariantContractibleSpectrum`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_trivialEquivariantContractibleSpectrum`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_pullbackSpectrum_of_isGenuineOmegaSpectrum`
* `PaperLib.AlgebraicTopology.isGenuineOmegaSpectrum_pullbackSpectrum_of_equivariantContractible`
* `PaperLib.AlgebraicTopology.linearIsometryEquiv_finOne_eq_one_or_neg`
* `PaperLib.AlgebraicTopology.not_isGenuineOmegaSpectrum_of_trivialAction`
* `PaperLib.AlgebraicTopology.not_isGenuineOmegaSpectrum_of_trivialAction_sign`
* `PaperLib.AlgebraicTopology.not_isGenuineOmegaSpectrum_trivialDiscrete`
* `PaperLib.AlgebraicTopology.not_isGenuineOmegaSpectrum_trivialDiscrete_of_surj`

## References

* L. G. Lewis, J. P. May, and M. Steinberger, *Equivariant Stable Homotopy Theory*, Lecture Notes
  in Mathematics 1213, Springer, 1986, doi:10.1007/bfb0075778.
* M. A. Mandell and J. P. May, *Equivariant orthogonal spectra and $S$-modules*,
  Mem. Amer. Math. Soc. 159 (2002), no. 755.
* S. Schwede, *Global Homotopy Theory*, New Mathematical Monographs 34, Cambridge Univ. Press,
  2018, doi:10.1017/9781108349161.
-/

public section

open CategoryTheory TauCeti
open scoped InnerProductSpace Matrix OnePoint Topology Topology.Homotopy

universe u v w

namespace PaperLib.AlgebraicTopology

/-! ### 1. Contractibility Criteria for Genuine `G`-`Ω`-Spectra -/

private lemma eval_smul_homotopy_comm
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (hO : ∀ (n : ℕ) (t : unitInterval) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
        (x : (E.level n).toBased.carrier),
      hcontr n (t, ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom x) =
        ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom (hcontr n (t, x)))
    (V : OrthogonalRep G) (t : unitInterval) (g : G) (x : (E.eval V).toBased.carrier) :
    (E.eval V).mulAction.smul g (hcontr V.dim (t, x)) =
      hcontr V.dim (t, (E.eval V).mulAction.smul g x) := by
  have hL : (E.eval V).mulAction.smul g (hcontr V.dim (t, x)) =
      ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom).toBasedHom
        ((E.level V.dim).mulAction.smul g (hcontr V.dim (t, x))) :=
    E.eval_smul V g (hcontr V.dim (t, x))
  have hR : (E.eval V).mulAction.smul g x =
      ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom).toBasedHom
        ((E.level V.dim).mulAction.smul g x) :=
    E.eval_smul V g x
  have hG' : (E.level V.dim).mulAction.smul g (hcontr V.dim (t, x)) =
      hcontr V.dim (t, (E.level V.dim).mulAction.smul g x) := (hG V.dim t g x).symm
  rw [hL, hR, hG', ← hO V.dim t (V.toOrthogonalGroup g) _]

/-- **Fixed-point contractibility criterion**: if `(E.eval V)^H` and
`(repLoopSpace W (E.eval (V.add W)))^H` are contractible for all `H : Subgroup G` and
`V, W : OrthogonalRep G`, then `E` is a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_of_contractibleFixedPoints
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hEval : ∀ (H : Subgroup G) (V : OrthogonalRep G),
      ContractibleSpace ((E.eval V).fixedPoints H).carrier)
    (hLoop : ∀ (H : Subgroup G) (V W : OrthogonalRep G),
      ContractibleSpace
        ((BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints H).carrier) :
    E.IsGenuineOmegaSpectrum :=
  ⟨fun H V W ↦ by
    have hCE : ContractibleSpace ((E.eval V).fixedPoints H).carrier := hEval H V
    have hCL : ContractibleSpace
        ((BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints H).carrier := hLoop H V W
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace
      (BasedGSpace.fixedPointsMap H (E.repAdjointStructureMap V W)).toContinuousMap⟩

/-- Given levelwise `(G × O(n))`-equivariant nullhomotopies on `E`, every evaluation fixed-point
space `((E.eval V).fixedPoints H).carrier` is contractible. -/
theorem contractibleSpace_eval_fixedPoints_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (hO : ∀ (n : ℕ) (t : unitInterval) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
        (x : (E.level n).toBased.carrier),
      hcontr n (t, ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom x) =
        ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom (hcontr n (t, x)))
    (H : Subgroup G) (V : OrthogonalRep G) :
    ContractibleSpace ((E.eval V).fixedPoints H).carrier := by
  let Xsp := (E.eval V).fixedPoints H
  let x₀ : Xsp.carrier := Xsp.basepoint
  have hvalX : Continuous (fun q : Xsp.carrier ↦ q.1) :=
    @continuous_subtype_val (E.eval V).toBased.carrier (E.eval V).toBased.topologicalSpace _
  let homX : ContinuousMap.Homotopy (ContinuousMap.const Xsp.carrier x₀)
      (ContinuousMap.id Xsp.carrier) :=
    { toContinuousMap :=
        ⟨fun p ↦ ⟨hcontr V.dim (p.1, p.2.1), fun h ↦ by
            have hfix : (E.eval V).mulAction.smul h.1 p.2.1 = p.2.1 := p.2.2 h
            have hEq : (h • (show (E.eval V).toBased.carrier from hcontr V.dim (p.1, p.2.1))) =
                (E.eval V).mulAction.smul h.1 (hcontr V.dim (p.1, p.2.1)) := rfl
            exact hEq.trans ((eval_smul_homotopy_comm E hcontr hG hO V p.1 h.1 p.2.1).trans
              (congrArg (fun q ↦ hcontr V.dim (p.1, q)) hfix))⟩,
          Continuous.subtype_mk
            ((hcontr V.dim).continuous.comp (continuous_fst.prodMk (hvalX.comp continuous_snd)))
            _⟩
      map_zero_left x := Subtype.ext ((hcontr V.dim).apply_zero x.1)
      map_one_left x := Subtype.ext ((hcontr V.dim).apply_one x.1) }
  exact (contractible_iff_id_nullhomotopic Xsp.carrier).2 ⟨x₀, ⟨homX.symm⟩⟩

/-- Given levelwise pointed `(G × O(n))`-equivariant nullhomotopies on `E`, every
representation-loop fixed-point space `((BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints
H).carrier` is contractible. -/
theorem contractibleSpace_repLoopSpace_fixedPoints_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hbase : ∀ (n : ℕ) (t : unitInterval),
      hcontr n (t, (E.level n).toBased.basepoint) = (E.level n).toBased.basepoint)
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (hO : ∀ (n : ℕ) (t : unitInterval) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
        (x : (E.level n).toBased.carrier),
      hcontr n (t, ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom x) =
        ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom (hcontr n (t, x)))
    (H : Subgroup G) (V W : OrthogonalRep G) :
    ContractibleSpace
      ((BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints H).carrier := by
  let Ysp := (BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints H
  let y₀ : Ysp.carrier := Ysp.basepoint
  have hvalY : Continuous (fun q : Ysp.carrier ↦ q.1) :=
    @continuous_subtype_val (BasedGSpace.repLoopSpace W (E.eval (V.add W))).toBased.carrier
      (BasedGSpace.repLoopSpace W (E.eval (V.add W))).toBased.topologicalSpace _
  let homY : ContinuousMap.Homotopy (ContinuousMap.const Ysp.carrier y₀)
      (ContinuousMap.id Ysp.carrier) :=
    { toContinuousMap :=
        ⟨fun p ↦
          let fMap : C(OnePoint (EuclideanSpace ℝ (Fin W.dim)),
              (E.eval (V.add W)).toBased.carrier) :=
            ⟨fun z ↦ hcontr (V.add W).dim (p.1, p.2.1.1 z),
              (hcontr (V.add W).dim).continuous.comp
                (continuous_const.prodMk p.2.1.1.continuous)⟩
          have hfBase : fMap ∞ = (E.eval (V.add W)).toBased.basepoint := by
            change hcontr (V.add W).dim (p.1, p.2.1.1 ∞) =
              (E.level (V.add W).dim).toBased.basepoint
            rw [p.2.1.2]
            exact hbase (V.add W).dim p.1
          let fBase : (BasedGSpace.repLoopSpace W (E.eval (V.add W))).toBased.carrier :=
            ⟨fMap, hfBase⟩
          ⟨fBase, fun h ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ by
            have hfix := congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z) (p.2.2 h)
            rw [Subgroup.smul_def, BasedGSpace.repLoopSpace_smul_apply] at hfix
            rw [Subgroup.smul_def, BasedGSpace.repLoopSpace_smul_apply]
            exact (eval_smul_homotopy_comm E hcontr hG hO (V.add W) p.1 h.1 _).trans
              (congrArg (fun q ↦ hcontr (V.add W).dim (p.1, q)) hfix)⟩,
          by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            have hev : Continuous (fun q : (unitInterval × Ysp.carrier) ×
                OnePoint (EuclideanSpace ℝ (Fin W.dim)) ↦ q.1.2.1.1 q.2) :=
              continuous_eval.comp ((continuous_subtype_val.comp
                (hvalY.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
            exact (hcontr (V.add W).dim).continuous.comp
              ((continuous_fst.comp continuous_fst).prodMk hev)⟩
      map_zero_left f := Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦
        (hcontr (V.add W).dim).apply_zero (f.1.1 z)
      map_one_left f := Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦
        (hcontr (V.add W).dim).apply_one (f.1.1 z) }
  exact (contractible_iff_id_nullhomotopic Ysp.carrier).2 ⟨y₀, ⟨homY.symm⟩⟩

/-- Given levelwise `G`-equivariant nullhomotopies on `E`, every level fixed-point space
`((E.level n).fixedPoints H).carrier` is contractible. -/
theorem contractibleSpace_level_fixedPoints_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (H : Subgroup G) (n : ℕ) :
    ContractibleSpace ((E.level n).fixedPoints H).carrier := by
  let Xsp := (E.level n).fixedPoints H
  let x₀ : Xsp.carrier := Xsp.basepoint
  have hvalX : Continuous (fun q : Xsp.carrier ↦ q.1) :=
    @continuous_subtype_val (E.level n).toBased.carrier (E.level n).toBased.topologicalSpace _
  let homX : ContinuousMap.Homotopy (ContinuousMap.const Xsp.carrier x₀)
      (ContinuousMap.id Xsp.carrier) :=
    { toContinuousMap :=
        ⟨fun p ↦ ⟨hcontr n (p.1, p.2.1), fun h ↦ by
            have hfix : ((h : G) • p.2.1 : (E.level n).toBased.carrier) = p.2.1 := p.2.2 h
            change ((h : G) • hcontr n (p.1, p.2.1) : (E.level n).toBased.carrier) =
              hcontr n (p.1, p.2.1)
            rw [← hG n p.1 h.1 p.2.1, hfix]⟩,
          Continuous.subtype_mk
            ((hcontr n).continuous.comp (continuous_fst.prodMk (hvalX.comp continuous_snd))) _⟩
      map_zero_left x := Subtype.ext ((hcontr n).apply_zero x.1)
      map_one_left x := Subtype.ext ((hcontr n).apply_one x.1) }
  exact (contractible_iff_id_nullhomotopic Xsp.carrier).2 ⟨x₀, ⟨homX.symm⟩⟩

/-- Every `G`-equivariant orthogonal spectrum admitting levelwise pointed
`(G × O(n))`-equivariant nullhomotopies is a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hbase : ∀ (n : ℕ) (t : unitInterval),
      hcontr n (t, (E.level n).toBased.basepoint) = (E.level n).toBased.basepoint)
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (hO : ∀ (n : ℕ) (t : unitInterval) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
        (x : (E.level n).toBased.carrier),
      hcontr n (t, ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom x) =
        ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom (hcontr n (t, x))) :
    E.IsGenuineOmegaSpectrum :=
  isGenuineOmegaSpectrum_of_contractibleFixedPoints E
    (fun H V ↦ contractibleSpace_eval_fixedPoints_of_equivariantContractible
      E hcontr hG hO H V)
    (fun H V W ↦ contractibleSpace_repLoopSpace_fixedPoints_of_equivariantContractible
      E hcontr hbase hG hO H V W)

/-- Given levelwise `G`-equivariant nullhomotopies on `E`, every fixed-point homotopy group
`π_k((E_n)^H, *)` (`k : ℕ`) is a subsingleton. -/
theorem subsingleton_homotopyGroup_fixedPoints_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (H : Subgroup G) (n k : ℕ) :
    Subsingleton
      (HomotopyGroup (Fin k) ((E.level n).fixedPoints H).carrier
        ((E.level n).fixedPoints H).basepoint) := by
  have hC : ContractibleSpace ((E.level n).fixedPoints H).carrier :=
    contractibleSpace_level_fixedPoints_of_equivariantContractible E hcontr hG H n
  exact inferInstance

/-- Given levelwise `G`-equivariant nullhomotopies on `E`, every categorical fixed-point stable
homotopy group `(E.categoricalFixedSpectrum H).stableHomotopyGroup k` (`k : ℤ`) is a subsingleton.
-/
theorem subsingleton_stableHomotopyGroup_categoricalFixedSpectrum_of_equivariantContractible
    {G : Type u} [Group G] (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hG : ∀ (n : ℕ) (t : unitInterval) (g : G) (x : (E.level n).toBased.carrier),
      hcontr n (t, g • x) = g • hcontr n (t, x))
    (H : Subgroup G) (k : ℤ) :
    Subsingleton ((E.categoricalFixedSpectrum H).stableHomotopyGroup k) := by
  let F := E.categoricalFixedSpectrum H
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using Quotient.inductionOn with | h p =>
  obtain ⟨r, a⟩ := p
  have hC : ContractibleSpace
      (F.level (PaperLib.TopSequentialSpectrum.stemSpaceStart k + r)).carrier :=
    contractibleSpace_level_fixedPoints_of_equivariantContractible E hcontr hG H _
  have hsubPi : Subsingleton (HomotopyGroup
      (Fin (PaperLib.TopSequentialSpectrum.stemDegOffset k + r + 2))
      (F.level (PaperLib.TopSequentialSpectrum.stemSpaceStart k + r)).carrier
      (F.level (PaperLib.TopSequentialSpectrum.stemSpaceStart k + r)).basepoint) :=
    inferInstance
  have hsubStage : Subsingleton (F.stemStageGroup k r) :=
    Additive.toMul.injective.subsingleton
  have ha0 : a = 0 := @Subsingleton.elim _ hsubStage a 0
  change F.stableHomotopyGroupOf k r a = 0
  rw [ha0, map_zero]

/-! ### 2. Canonical Genuine `G`-`Ω`-Spectra and Pullback Spectra -/

/-- Canonical terminal/point genuine `G`-`Ω`-spectrum with `ULift.{w} PUnit` levels, trivial `G`-
and `O(n)`-actions, and constant adjoint maps. -/
@[expose] noncomputable def trivialGenuineOmegaSpectrum (G : Type u) [Group G] :
    EquivariantOrthogonalSpectrum.{u, w} G :=
  let lvl : ℕ → BasedGSpace.{u, w} G := fun _ ↦
    let act : MulAction G (ULift.{w} PUnit) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    @BasedGSpace.mk G _ { carrier := ULift.{w} PUnit, basepoint := ULift.up PUnit.unit }
      act ⟨fun _ ↦ continuous_id⟩ (fun _ ↦ rfl)
  { level := lvl
    orthAct := fun _ ↦
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (one_mul 1).symm }
    continuous_orthAct := fun n ↦ by
      have hid : ((1 : Aut (lvl n)).asIso.hom : lvl n ⟶ lvl n).toBasedHom =
          BasedTopologicalSpace.Hom.id _ := rfl
      refine (continuous_snd : Continuous (fun p :
          ↥(Matrix.orthogonalGroup (Fin n) ℝ) × (lvl n).toBased.carrier ↦ p.2)).congr
        fun p ↦ ?_
      change p.2 = ((1 : Aut (lvl n)).asIso.hom : lvl n ⟶ lvl n).toBasedHom p.2
      rw [hid, BasedTopologicalSpace.Hom.id_apply]
    iteratedAdjointMap := fun n m ↦
      { toBasedHom :=
          { toContinuousMap :=
              ⟨fun _ ↦ ⟨ContinuousMap.const _ (lvl (n + m)).toBased.basepoint, rfl⟩,
                continuous_const⟩
            map_basepoint := rfl }
        map_smul := fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _ }
    iteratedAdjointMap_unit := fun _ _ ↦ Subsingleton.elim _ _
    iteratedAdjointMap_orth := fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _
    iteratedAdjointMap_assoc := fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _ }

/-- Every level of `trivialGenuineOmegaSpectrum G` is a subsingleton. -/
theorem subsingleton_level_trivialGenuineOmegaSpectrum (G : Type u) [Group G] (n : ℕ) :
    Subsingleton ((trivialGenuineOmegaSpectrum.{u, w} G).level n).toBased.carrier :=
  inferInstanceAs (Subsingleton (ULift.{w} PUnit))

/-- `trivialGenuineOmegaSpectrum G` is a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_trivial (G : Type u) [Group G] :
    (trivialGenuineOmegaSpectrum.{u, w} G).IsGenuineOmegaSpectrum := by
  refine isGenuineOmegaSpectrum_of_contractibleFixedPoints _ (fun H V ↦ ?_) (fun H V W ↦ ?_)
  · have : Nonempty (((trivialGenuineOmegaSpectrum.{u, w} G).eval V).fixedPoints H).carrier :=
      ⟨(((trivialGenuineOmegaSpectrum.{u, w} G).eval V).fixedPoints H).basepoint⟩
    have hsubL := subsingleton_level_trivialGenuineOmegaSpectrum.{u, w} G V.dim
    have : Subsingleton (((trivialGenuineOmegaSpectrum.{u, w} G).eval V).fixedPoints H).carrier :=
      ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ hsubL a.1 b.1)⟩
    exact inferInstance
  · have : Nonempty ((BasedGSpace.repLoopSpace W
        ((trivialGenuineOmegaSpectrum.{u, w} G).eval (V.add W))).fixedPoints H).carrier :=
      ⟨((BasedGSpace.repLoopSpace W
        ((trivialGenuineOmegaSpectrum.{u, w} G).eval (V.add W))).fixedPoints H).basepoint⟩
    have hsubL := subsingleton_level_trivialGenuineOmegaSpectrum.{u, w} G (V.add W).dim
    have : Subsingleton ((BasedGSpace.repLoopSpace W
        ((trivialGenuineOmegaSpectrum.{u, w} G).eval (V.add W))).fixedPoints H).carrier :=
      ⟨fun a b ↦ Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun _ ↦
        @Subsingleton.elim _ hsubL _ _⟩
    exact inferInstance

/-- Canonical equivariant, contractible orthogonal spectrum over any group `G` and any
orthogonal `G`-representation `U`, with level `n` given by `ULift.{w} (ℝ^{U.dim} × ℝ^n)` where
`G` acts via `U.ρ` on the first coordinate and `O(n)` acts on the second coordinate. -/
@[expose] noncomputable def contractibleRepSpectrum {G : Type u} [Group G]
    (U : OrthogonalRep G) : EquivariantOrthogonalSpectrum.{u, w} G :=
  let lvl : ℕ → BasedGSpace.{u, w} G := fun n ↦
    let X := ULift.{w} (EuclideanSpace ℝ (Fin U.dim) × EuclideanSpace ℝ (Fin n))
    let act : MulAction G X :=
      { smul := fun g x ↦ ULift.up (U.ρ g x.down.1, x.down.2)
        one_smul := fun ⟨⟨u, v⟩⟩ ↦ congrArg ULift.up (Prod.ext (by
          change U.ρ 1 u = u; rw [map_one]; rfl) rfl)
        mul_smul := fun g₁ g₂ ⟨⟨u, v⟩⟩ ↦ congrArg ULift.up (Prod.ext (by
          change U.ρ (g₁ * g₂) u = U.ρ g₁ (U.ρ g₂ u); rw [map_mul]; rfl) rfl) }
    let cAct : @ContinuousConstSMul G X _ act.toSMul :=
      ⟨fun g ↦ continuous_uliftUp.comp
        ((((U.ρ g).continuous.comp continuous_fst).prodMk continuous_snd).comp
          continuous_uliftDown)⟩
    @BasedGSpace.mk G _ { carrier := X, basepoint := ULift.up (0, 0) } act cAct
      (fun g ↦ congrArg ULift.up (Prod.ext (map_zero _) rfl))
  let adj : ∀ n m : ℕ, lvl n ⟶ BasedGSpace.basedLoopN m (lvl (n + m)) := fun n m ↦
    match m with
    | 0 =>
        let X := ULift.{w} (EuclideanSpace ℝ (Fin U.dim) × EuclideanSpace ℝ (Fin n))
        let zeroC : C(X × OnePoint (EuclideanSpace ℝ (Fin 0)), X) :=
          ⟨fun p ↦ match p.2 with | ∞ => ULift.up (0, 0) | OnePoint.some _ => p.1, by
            have hInf : ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0)))) =
                (OnePoint.some '' Set.univ)ᶜ := by ext z; rcases z with _ | _ <;> simp
            have hU : IsOpen ((Set.univ : Set X) ×ˢ
                ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0))))) :=
              isOpen_univ.prod (hInf ▸ OnePoint.isOpen_compl_image_coe.mpr
                ⟨isClosed_univ, Set.Subsingleton.isCompact fun a _ b _ ↦ Subsingleton.elim a b⟩)
            have hV : IsOpen ((Set.univ : Set X) ×ˢ
                Set.range (OnePoint.some : EuclideanSpace ℝ (Fin 0) → _)) :=
              isOpen_univ.prod OnePoint.isOpen_range_coe
            refine continuous_iff_continuousAt.mpr fun ⟨a, z⟩ ↦ ?_
            induction z using OnePoint.rec with
            | infty =>
              exact (continuousAt_const (y := (ULift.up (0, 0) : X))).congr_of_eventuallyEq
                (Filter.mem_of_superset (hU.mem_nhds ⟨trivial, rfl⟩)
                  fun ⟨_, q⟩ hq ↦ by obtain rfl : q = ∞ := hq.2; rfl)
            | coe v =>
              exact continuousAt_fst.congr_of_eventuallyEq
                (Filter.mem_of_superset (hV.mem_nhds ⟨trivial, ⟨v, rfl⟩⟩)
                  fun ⟨_, q⟩ hq ↦ by obtain ⟨_, rfl⟩ := hq.2; rfl)⟩
        { toBasedHom :=
            { toContinuousMap :=
                ⟨fun x ↦ ⟨zeroC.curry x, rfl⟩,
                  Continuous.subtype_mk zeroC.curry.continuous fun _ ↦ rfl⟩
              map_basepoint := Subtype.ext <| ContinuousMap.ext fun v ↦ by
                rcases v with _ | _ <;> rfl }
          map_smul := fun g x ↦ Subtype.ext <| ContinuousMap.ext fun v ↦ by
            rw [BasedGSpace.basedLoopN_smul_apply]
            rcases v with _ | _
            · exact ((lvl n).smul_basepoint g).symm
            · rfl }
    | _ + 1 =>
        { toBasedHom :=
            { toContinuousMap :=
                ⟨fun _ ↦ ⟨ContinuousMap.const _ (lvl (n + (_ + 1))).toBased.basepoint, rfl⟩,
                  continuous_const⟩
              map_basepoint := rfl }
          map_smul := fun g _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ by
            rw [BasedGSpace.basedLoopN_smul_apply]
            exact ((lvl (n + (_ + 1))).smul_basepoint g).symm }
  { level := lvl
    orthAct := fun n ↦
      { toFun := fun A ↦
          let L := lvl n
          let mkH : ↥(Matrix.orthogonalGroup (Fin n) ℝ) → (L ⟶ L) := fun B ↦
            { toBasedHom :=
                { toContinuousMap :=
                    ⟨fun x ↦ ULift.up (x.down.1, orthGroupToLinearIsometryEquiv B x.down.2),
                      continuous_uliftUp.comp ((continuous_fst.prodMk
                        ((orthGroupToLinearIsometryEquiv B).continuous.comp continuous_snd)).comp
                          continuous_uliftDown)⟩
                  map_basepoint := congrArg ULift.up (Prod.ext rfl (map_zero _)) }
              map_smul := fun _ _ ↦ rfl }
          Aut.of
            { hom := mkH A, inv := mkH A⁻¹
              hom_inv_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun ⟨⟨u, v⟩⟩ ↦ by
                  have hL : (mkH A ≫ mkH A⁻¹).toBasedHom.toContinuousMap ⟨(u, v)⟩ =
                      (mkH A⁻¹).toBasedHom.toContinuousMap
                        ((mkH A).toBasedHom.toContinuousMap ⟨(u, v)⟩) :=
                    BasedTopologicalSpace.Hom.comp_apply _ _ _
                  have hR : (𝟙 L : L ⟶ L).toBasedHom.toContinuousMap ⟨(u, v)⟩ = ⟨(u, v)⟩ :=
                    BasedTopologicalSpace.Hom.id_apply _
                  rw [hL, hR]; refine congrArg ULift.up (Prod.ext rfl ?_)
                  change (orthGroupToLinearIsometryEquiv A⁻¹ *
                    orthGroupToLinearIsometryEquiv A) v = v
                  rw [← map_mul, inv_mul_cancel, map_one]; rfl
              inv_hom_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun ⟨⟨u, v⟩⟩ ↦ by
                  have hL : (mkH A⁻¹ ≫ mkH A).toBasedHom.toContinuousMap ⟨(u, v)⟩ =
                      (mkH A).toBasedHom.toContinuousMap
                        ((mkH A⁻¹).toBasedHom.toContinuousMap ⟨(u, v)⟩) :=
                    BasedTopologicalSpace.Hom.comp_apply _ _ _
                  have hR : (𝟙 L : L ⟶ L).toBasedHom.toContinuousMap ⟨(u, v)⟩ = ⟨(u, v)⟩ :=
                    BasedTopologicalSpace.Hom.id_apply _
                  rw [hL, hR]; refine congrArg ULift.up (Prod.ext rfl ?_)
                  change (orthGroupToLinearIsometryEquiv A *
                    orthGroupToLinearIsometryEquiv A⁻¹) v = v
                  rw [← map_mul, mul_inv_cancel, map_one]; rfl }
        map_one' := Aut.ext <| Iso.ext <| BasedGSpace.Hom.ext <|
            BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun ⟨⟨u, v⟩⟩ ↦ by
          have hR : ∀ {X : BasedGSpace.{u, w} G} (y : X.toBased.carrier),
              ((1 : Aut X).asIso.hom).toBasedHom.toContinuousMap y = y := fun y ↦ by
            rw [Aut.one_asIso, Iso.refl_hom]; exact BasedTopologicalSpace.Hom.id_apply y
          rw [hR]; refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv 1 v = v; rw [map_one]; rfl
        map_mul' := fun A B ↦ Aut.ext <| Iso.ext <| BasedGSpace.Hom.ext <|
            BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun ⟨⟨u, v⟩⟩ ↦ by
          have hcomp : ∀ {X : BasedGSpace.{u, w} G} (f g : Aut X) (y : X.toBased.carrier),
              ((f * g).asIso.hom).toBasedHom.toContinuousMap y =
                f.asIso.hom.toBasedHom.toContinuousMap (g.asIso.hom.toBasedHom.toContinuousMap y) :=
            fun f g y ↦ by
              rw [Aut.mul_asIso, Iso.trans_hom]; exact BasedTopologicalSpace.Hom.comp_apply _ _ y
          rw [hcomp]; refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv (A * B) v =
            (orthGroupToLinearIsometryEquiv A * orthGroupToLinearIsometryEquiv B) v
          rw [map_mul] }
    continuous_orthAct := fun n ↦
      continuous_uliftUp.comp
        ((continuous_fst.comp (continuous_uliftDown.comp continuous_snd)).prodMk
          ((continuous_orthEuclideanSmul n).comp
            (continuous_fst.prodMk
              (continuous_snd.comp (continuous_uliftDown.comp continuous_snd)))))
    iteratedAdjointMap := adj
    iteratedAdjointMap_unit := fun _ _ ↦ rfl
    iteratedAdjointMap_orth := fun n m A B x v ↦ by
      rcases m with _ | m'
      · rcases v with _ | u
        · exact congrArg ULift.up (Prod.ext rfl (map_zero _).symm)
        · refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv A x.down.2 =
            orthGroupToLinearIsometryEquiv (orthBlockDiag A B) x.down.2
          have hL := appendEuclidean_zero_right (orthGroupToLinearIsometryEquiv A x.down.2)
            (orthGroupToLinearIsometryEquiv B 0)
          have hR := appendEuclidean_orthBlockDiag A B x.down.2 (0 : EuclideanSpace ℝ (Fin 0))
          have hA : appendEuclidean x.down.2 (0 : EuclideanSpace ℝ (Fin 0)) = x.down.2 :=
            appendEuclidean_zero_right x.down.2 0
          rw [← hL, hR, hA]
      · exact congrArg ULift.up (Prod.ext rfl (map_zero _).symm)
    iteratedAdjointMap_assoc := fun n m₁ m₂ x v₁ v₂ ↦ by
      have hcast : ∀ {a b : ℕ} (h : a = b),
          cast (congrArg (fun k ↦ ULift.{w}
              (EuclideanSpace ℝ (Fin U.dim) × EuclideanSpace ℝ (Fin k))) h)
            (ULift.up ((0 : EuclideanSpace ℝ (Fin U.dim)), (0 : EuclideanSpace ℝ (Fin a)))) =
          ULift.up ((0 : EuclideanSpace ℝ (Fin U.dim)), (0 : EuclideanSpace ℝ (Fin b))) :=
        fun h ↦ by subst h; rfl
      rcases m₁ with _ | m₁' <;> rcases m₂ with _ | m₂'
      · rw [cast_eq]; rcases v₁ with _ | u₁ <;> rcases v₂ with _ | u₂ <;> rfl
      · exact hcast (Nat.add_assoc n 0 (m₂' + 1))
      · rcases v₂ with _ | _ <;> exact hcast (Nat.add_assoc n (m₁' + 1) 0)
      · exact hcast (Nat.add_assoc n (m₁' + 1) (m₂' + 1)) }

/-- Evaluation of the `G`-action on `contractibleRepSpectrum U`. -/
@[simp]
theorem contractibleRepSpectrum_smul {G : Type u} [Group G] (U : OrthogonalRep G)
    (n : ℕ) (g : G) (x : ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier) :
    g • x = ULift.up (U.ρ g x.down.1, x.down.2) := rfl

/-- Action of `A ∈ O(n)` on level `n` of `contractibleRepSpectrum U`. -/
@[simp]
theorem contractibleRepSpectrum_orthAct_apply {G : Type u} [Group G] (U : OrthogonalRep G)
    (n : ℕ) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier) :
    ((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom x =
      ULift.up (x.down.1, orthGroupToLinearIsometryEquiv A x.down.2) := rfl

/-- Level `n` of `contractibleRepSpectrum U` is `Nontrivial` whenever `0 < U.dim ∨ 0 < n`. -/
theorem nontrivial_level_contractibleRepSpectrum {G : Type u} [Group G] (U : OrthogonalRep G)
    (n : ℕ) (h : 0 < U.dim ∨ 0 < n) :
    Nontrivial ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier := by
  rcases h with hU | hn
  · refine ⟨⟨ULift.up (0, 0),
        ULift.up (WithLp.toLp 2 (fun _ : Fin U.dim ↦ (1 : ℝ)), 0), fun heq ↦ ?_⟩⟩
    have hval := congrArg (fun q ↦ (q.down.1 : EuclideanSpace ℝ (Fin U.dim)).ofLp ⟨0, hU⟩) heq
    exact zero_ne_one hval
  · refine ⟨⟨ULift.up (0, 0),
        ULift.up (0, WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))), fun heq ↦ ?_⟩⟩
    have hval := congrArg (fun q ↦ (q.down.2 : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, hn⟩) heq
    exact zero_ne_one hval

private noncomputable def contractibleRepSpectrumHomotopy {G : Type u} [Group G]
    (U : OrthogonalRep G) (n : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.const ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier
        ((contractibleRepSpectrum.{u, w} U).level n).toBased.basepoint)
      (ContinuousMap.id ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier) where
  toFun p := ULift.up ((p.1 : ℝ) • p.2.down.1, (p.1 : ℝ) • p.2.down.2)
  continuous_toFun :=
    continuous_uliftUp.comp
      (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_fst.comp (continuous_uliftDown.comp continuous_snd))).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp (continuous_uliftDown.comp continuous_snd))))
  map_zero_left _ := congrArg ULift.up (Prod.ext (zero_smul ℝ _) (zero_smul ℝ _))
  map_one_left _ := congrArg ULift.up (Prod.ext (one_smul ℝ _) (one_smul ℝ _))

private lemma contractibleRepSpectrumHomotopy_base {G : Type u} [Group G]
    (U : OrthogonalRep G) (n : ℕ) (t : unitInterval) :
    contractibleRepSpectrumHomotopy.{u, w} U n
        (t, ((contractibleRepSpectrum.{u, w} U).level n).toBased.basepoint) =
      ((contractibleRepSpectrum.{u, w} U).level n).toBased.basepoint :=
  congrArg ULift.up (Prod.ext (smul_zero _) (smul_zero _))

private lemma contractibleRepSpectrumHomotopy_smul {G : Type u} [Group G]
    (U : OrthogonalRep G) (n : ℕ) (t : unitInterval) (g : G)
    (x : ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier) :
    contractibleRepSpectrumHomotopy.{u, w} U n (t, g • x) =
      g • contractibleRepSpectrumHomotopy.{u, w} U n (t, x) := by
  have hs := contractibleRepSpectrum_smul U n g x
  have hL : contractibleRepSpectrumHomotopy.{u, w} U n (t, g • x) =
      ULift.up ((t : ℝ) • (g • x).down.1, (t : ℝ) • (g • x).down.2) := rfl
  have hR := contractibleRepSpectrum_smul U n g (contractibleRepSpectrumHomotopy.{u, w} U n (t, x))
  rw [hL, hR, hs]
  exact congrArg ULift.up (Prod.ext (map_smul (U.ρ g) (t : ℝ) x.down.1).symm rfl)

private lemma contractibleRepSpectrumHomotopy_orth {G : Type u} [Group G]
    (U : OrthogonalRep G) (n : ℕ) (t : unitInterval)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : ((contractibleRepSpectrum.{u, w} U).level n).toBased.carrier) :
    contractibleRepSpectrumHomotopy.{u, w} U n
        (t, ((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom x) =
      ((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom
        (contractibleRepSpectrumHomotopy.{u, w} U n (t, x)) := by
  have ho := contractibleRepSpectrum_orthAct_apply U n A x
  have hL : contractibleRepSpectrumHomotopy.{u, w} U n
      (t, ((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom x) =
      ULift.up
        ((t : ℝ) •
          (((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom x).down.1,
         (t : ℝ) •
          (((contractibleRepSpectrum.{u, w} U).orthAct n A).asIso.hom.toBasedHom x).down.2) :=
    rfl
  have hR := contractibleRepSpectrum_orthAct_apply U n A
    (contractibleRepSpectrumHomotopy.{u, w} U n (t, x))
  rw [hL, hR, ho]
  exact congrArg ULift.up
    (Prod.ext rfl (map_smul (orthGroupToLinearIsometryEquiv A) (t : ℝ) x.down.2).symm)

/-- Every evaluation fixed-point space of `contractibleRepSpectrum U` is contractible. -/
theorem contractibleSpace_eval_fixedPoints_contractibleRepSpectrum
    {G : Type u} [Group G] (U : OrthogonalRep G) (H : Subgroup G) (V : OrthogonalRep G) :
    ContractibleSpace (((contractibleRepSpectrum.{u, w} U).eval V).fixedPoints H).carrier :=
  contractibleSpace_eval_fixedPoints_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U)
    (contractibleRepSpectrumHomotopy_orth.{u, w} U) H V

/-- Every representation-loop fixed-point space of `contractibleRepSpectrum U` is contractible. -/
theorem contractibleSpace_repLoopSpace_fixedPoints_contractibleRepSpectrum
    {G : Type u} [Group G] (U : OrthogonalRep G) (H : Subgroup G) (V W : OrthogonalRep G) :
    ContractibleSpace
      ((BasedGSpace.repLoopSpace W
        ((contractibleRepSpectrum.{u, w} U).eval (V.add W))).fixedPoints H).carrier :=
  contractibleSpace_repLoopSpace_fixedPoints_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_base.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U)
    (contractibleRepSpectrumHomotopy_orth.{u, w} U) H V W

/-- Every level fixed-point space of `contractibleRepSpectrum U` is contractible. -/
theorem contractibleSpace_level_fixedPoints_contractibleRepSpectrum
    {G : Type u} [Group G] (U : OrthogonalRep G) (H : Subgroup G) (n : ℕ) :
    ContractibleSpace (((contractibleRepSpectrum.{u, w} U).level n).fixedPoints H).carrier :=
  contractibleSpace_level_fixedPoints_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U) H n

/-- `contractibleRepSpectrum U` is a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_contractibleRepSpectrum {G : Type u} [Group G]
    (U : OrthogonalRep G) :
    (contractibleRepSpectrum.{u, w} U).IsGenuineOmegaSpectrum :=
  isGenuineOmegaSpectrum_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_base.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U)
    (contractibleRepSpectrumHomotopy_orth.{u, w} U)

/-- All fixed-point homotopy groups of `contractibleRepSpectrum U` are subsingletons. -/
theorem subsingleton_homotopyGroup_fixedPoints_contractibleRepSpectrum
    {G : Type u} [Group G] (U : OrthogonalRep G) (H : Subgroup G) (n k : ℕ) :
    Subsingleton
      (HomotopyGroup (Fin k) (((contractibleRepSpectrum.{u, w} U).level n).fixedPoints H).carrier
        (((contractibleRepSpectrum.{u, w} U).level n).fixedPoints H).basepoint) :=
  subsingleton_homotopyGroup_fixedPoints_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U) H n k

/-- All stable homotopy groups of `(contractibleRepSpectrum U).categoricalFixedSpectrum H` are
subsingletons. -/
theorem subsingleton_stableHomotopyGroup_categoricalFixedSpectrum_contractibleRepSpectrum
    {G : Type u} [Group G] (U : OrthogonalRep G) (H : Subgroup G) (k : ℤ) :
    Subsingleton
      (((contractibleRepSpectrum.{u, w} U).categoricalFixedSpectrum H).stableHomotopyGroup k) :=
  subsingleton_stableHomotopyGroup_categoricalFixedSpectrum_of_equivariantContractible
    (contractibleRepSpectrum.{u, w} U) (contractibleRepSpectrumHomotopy.{u, w} U)
    (contractibleRepSpectrumHomotopy_smul.{u, w} U) H k

/-- Canonical `Nontrivial`-level, equivariant, contractible genuine `G`-`Ω`-spectrum over any
group `G`, instantiated at the `1`-dimensional trivial representation `OrthogonalRep.trivial G 1`.
-/
@[expose] noncomputable def trivialEquivariantContractibleSpectrum (G : Type u) [Group G] :
    EquivariantOrthogonalSpectrum.{u, w} G :=
  contractibleRepSpectrum.{u, w} (OrthogonalRep.trivial G 1)

/-- Every level of `trivialEquivariantContractibleSpectrum G` is `Nontrivial`. -/
theorem nontrivial_level_trivialEquivariantContractibleSpectrum (G : Type u) [Group G] (n : ℕ) :
    Nontrivial ((trivialEquivariantContractibleSpectrum.{u, w} G).level n).toBased.carrier :=
  nontrivial_level_contractibleRepSpectrum (OrthogonalRep.trivial G 1) n (Or.inl Nat.zero_lt_one)

/-- `trivialEquivariantContractibleSpectrum G` is a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_trivialEquivariantContractibleSpectrum (G : Type u) [Group G] :
    (trivialEquivariantContractibleSpectrum.{u, w} G).IsGenuineOmegaSpectrum :=
  isGenuineOmegaSpectrum_contractibleRepSpectrum (OrthogonalRep.trivial G 1)

/-- All fixed-point homotopy groups of `trivialEquivariantContractibleSpectrum G` are
subsingletons. -/
theorem subsingleton_homotopyGroup_fixedPoints_trivialEquivariantContractibleSpectrum
    (G : Type u) [Group G] (H : Subgroup G) (n k : ℕ) :
    Subsingleton
      (HomotopyGroup (Fin k)
        (((trivialEquivariantContractibleSpectrum.{u, w} G).level n).fixedPoints H).carrier
        (((trivialEquivariantContractibleSpectrum.{u, w} G).level n).fixedPoints H).basepoint) :=
  subsingleton_homotopyGroup_fixedPoints_contractibleRepSpectrum (OrthogonalRep.trivial G 1) H n k

/-- All stable homotopy groups of
`(trivialEquivariantContractibleSpectrum G).categoricalFixedSpectrum H` are subsingletons. -/
theorem subsingleton_stableHomotopyGroup_fixed_trivialEquivariantContractibleSpectrum
    (G : Type u) [Group G] (H : Subgroup G) (k : ℤ) :
    Subsingleton
      (PaperLib.TopSequentialSpectrum.stableHomotopyGroup
        ((trivialEquivariantContractibleSpectrum.{u, w} G).categoricalFixedSpectrum H) k) :=
  subsingleton_stableHomotopyGroup_categoricalFixedSpectrum_contractibleRepSpectrum
    (OrthogonalRep.trivial G 1) H k

/-- Pullback `φ^* E` of an `H`-equivariant orthogonal spectrum `E` along a group homomorphism
`φ : G →* H`. -/
@[expose] noncomputable def pullbackSpectrum {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (E : EquivariantOrthogonalSpectrum.{v, w} H) :
    EquivariantOrthogonalSpectrum.{u, w} G :=
  let lvl : ℕ → BasedGSpace.{u, w} G := fun n ↦
    let act : MulAction G (E.level n).toBased.carrier :=
      { smul := fun g x ↦ (φ g) • x
        one_smul := fun x ↦ by change (φ 1) • x = x; rw [map_one, one_smul]
        mul_smul := fun g₁ g₂ x ↦ by
          change (φ (g₁ * g₂)) • x = (φ g₁) • ((φ g₂) • x); rw [map_mul, mul_smul] }
    let cAct : @ContinuousConstSMul G (E.level n).toBased.carrier _ act.toSMul :=
      @ContinuousConstSMul.mk G (E.level n).toBased.carrier _ act.toSMul fun g ↦
        continuous_const_smul (φ g)
    @BasedGSpace.mk G _ (E.level n).toBased act cAct fun g ↦ (E.level n).smul_basepoint (φ g)
  { level := lvl
    orthAct := fun n ↦
      { toFun := fun A ↦
          let aut := E.orthAct n A
          let homG : lvl n ⟶ lvl n :=
            { toBasedHom := aut.asIso.hom.toBasedHom
              map_smul := fun g x ↦ aut.asIso.hom.map_smul (φ g) x }
          let invG : lvl n ⟶ lvl n :=
            { toBasedHom := aut.asIso.inv.toBasedHom
              map_smul := fun g x ↦ aut.asIso.inv.map_smul (φ g) x }
          Aut.of
            { hom := homG
              inv := invG
              hom_inv_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun x ↦
                  congrArg
                    (fun ψ : E.level n ⟶ E.level n ↦ ψ.toBasedHom.toContinuousMap x)
                    aut.asIso.hom_inv_id
              inv_hom_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun x ↦
                  congrArg
                    (fun ψ : E.level n ⟶ E.level n ↦ ψ.toBasedHom.toContinuousMap x)
                    aut.asIso.inv_hom_id }
        map_one' := Aut.ext <| Iso.ext <| BasedGSpace.Hom.ext <|
            BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
          have h1 : (((E.orthAct n 1).asIso.hom : E.level n ⟶ E.level n).toBasedHom).toContinuousMap
              x = x := by
            rw [map_one, Aut.one_asIso, Iso.refl_hom]; exact BasedTopologicalSpace.Hom.id_apply x
          have h2 : (((1 : Aut (lvl n)).asIso.hom : lvl n ⟶ lvl n).toBasedHom).toContinuousMap
              x = x := by
            rw [Aut.one_asIso, Iso.refl_hom]; exact BasedTopologicalSpace.Hom.id_apply x
          exact h1.trans h2.symm
        map_mul' := fun A B ↦ Aut.ext <| Iso.ext <| BasedGSpace.Hom.ext <|
            BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
          have hm := congrArg
            (fun (α : Aut (E.level n)) ↦ α.asIso.hom.toBasedHom.toContinuousMap x)
            ((E.orthAct n).map_mul A B)
          rw [Aut.mul_asIso, Iso.trans_hom] at hm
          refine hm.trans ?_
          rw [Aut.mul_asIso, Iso.trans_hom]; rfl }
    continuous_orthAct := fun n ↦ E.continuous_orthAct n
    iteratedAdjointMap := fun n m ↦
      { toBasedHom := (E.iteratedAdjointMap n m).toBasedHom
        map_smul := fun g x ↦ Subtype.ext <| ContinuousMap.ext fun v ↦ by
          have hL := congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 v)
            ((E.iteratedAdjointMap n m).map_smul (φ g) x)
          rw [BasedGSpace.basedLoopN_smul_apply] at hL ⊢; exact hL }
    iteratedAdjointMap_unit := fun n x ↦ E.iteratedAdjointMap_unit n x
    iteratedAdjointMap_orth := fun n m A B x v ↦ E.iteratedAdjointMap_orth n m A B x v
    iteratedAdjointMap_assoc := fun n m₁ m₂ x v₁ v₂ ↦ E.iteratedAdjointMap_assoc n m₁ m₂ x v₁ v₂ }

/-- Levelwise `G`-action on `pullbackSpectrum φ E` restricts along `φ`. -/
@[simp]
theorem pullbackSpectrum_level_smul {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (E : EquivariantOrthogonalSpectrum.{v, w} H) (n : ℕ) (g : G)
    (x : ((pullbackSpectrum.{u, v, w} φ E).level n).toBased.carrier) :
    g • x = @HSMul.hSMul H (E.level n).toBased.carrier (E.level n).toBased.carrier
      instHSMul (φ g) x := rfl

/-- Evaluation of `pullbackSpectrum φ E` at a pullback representation `W.pullback φ` restricts the
twisted `H`-action on `E.eval W` along `φ`. -/
theorem pullbackSpectrum_eval_pullback {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (E : EquivariantOrthogonalSpectrum.{v, w} H) (W : OrthogonalRep H)
    (g : G) (x : ((pullbackSpectrum.{u, v, w} φ E).eval (W.pullback φ)).toBased.carrier) :
    g • x = @HSMul.hSMul H (E.eval W).toBased.carrier (E.eval W).toBased.carrier
      instHSMul (φ g) x := rfl

/-- Pulling back a genuine `H`-`Ω`-spectrum along a bijective group homomorphism `φ : G →* H`
yields a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_pullbackSpectrum_of_isGenuineOmegaSpectrum
    {G : Type u} {H : Type v} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Bijective φ)
    (E : EquivariantOrthogonalSpectrum.{v, w} H) [hE : E.IsGenuineOmegaSpectrum] :
    (pullbackSpectrum.{u, v, w} φ E).IsGenuineOmegaSpectrum := by
  let e : G ≃* H := MulEquiv.ofBijective φ hφ
  refine ⟨fun K V W ↦ ?_⟩
  let K' : Subgroup H :=
    { carrier := {h : H | e.symm h ∈ K}
      mul_mem' := fun ha hb ↦ by change e.symm (_ * _) ∈ K; rw [map_mul]; exact K.mul_mem ha hb
      one_mem' := by change e.symm 1 ∈ K; rw [map_one]; exact K.one_mem
      inv_mem' := fun ha ↦ by change e.symm (_⁻¹) ∈ K; rw [map_inv]; exact K.inv_mem ha }
  let V' : OrthogonalRep H := V.pullback e.symm.toMonoidHom
  let W' : OrthogonalRep H := W.pullback e.symm.toMonoidHom
  have he_symm : ∀ h' : H, φ (e.symm h') = h' := e.apply_symm_apply
  have hVeq : ∀ k : G, V'.toOrthogonalGroup (φ k) = V.toOrthogonalGroup k := fun k ↦ by
    change V.toOrthogonalGroup (e.symm (e k)) = V.toOrthogonalGroup k; rw [e.symm_apply_apply]
  have hWeq : ∀ k : G, W'.toOrthogonalGroup (φ k) = W.toOrthogonalGroup k := fun k ↦ by
    change W.toOrthogonalGroup (e.symm (e k)) = W.toOrthogonalGroup k; rw [e.symm_apply_apply]
  have hV_smul : ∀ (k : G) (x : (E.eval V').toBased.carrier),
      ((pullbackSpectrum.{u, v, w} φ E).eval V).mulAction.smul k x =
      (E.eval V').mulAction.smul (φ k) x := fun k x ↦ by
    have hL : ((pullbackSpectrum.{u, v, w} φ E).eval V).mulAction.smul k x =
        ((E.orthAct V.dim (V.toOrthogonalGroup k)).asIso.hom).toBasedHom
          ((E.level V.dim).mulAction.smul (φ k) x) :=
      EquivariantOrthogonalSpectrum.eval_smul (pullbackSpectrum.{u, v, w} φ E) V k x
    have hR : (E.eval V').mulAction.smul (φ k) x =
        ((E.orthAct V'.dim (V'.toOrthogonalGroup (φ k))).asIso.hom).toBasedHom
          ((E.level V'.dim).mulAction.smul (φ k) x) :=
      EquivariantOrthogonalSpectrum.eval_smul E V' (φ k) x
    rw [hL, hR, hVeq k]; rfl
  have hVW_smul : ∀ (k : G) (y : (E.eval (V'.add W')).toBased.carrier),
      ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W)).mulAction.smul k y =
      (E.eval (V'.add W')).mulAction.smul (φ k) y := fun k y ↦ by
    have hL : ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W)).mulAction.smul k y =
        ((E.orthAct (V.add W).dim ((V.add W).toOrthogonalGroup k)).asIso.hom).toBasedHom
          ((E.level (V.add W).dim).mulAction.smul (φ k) y) :=
      EquivariantOrthogonalSpectrum.eval_smul (pullbackSpectrum.{u, v, w} φ E) (V.add W) k y
    have hR : (E.eval (V'.add W')).mulAction.smul (φ k) y =
        ((E.orthAct (V'.add W').dim ((V'.add W').toOrthogonalGroup (φ k))).asIso.hom).toBasedHom
          ((E.level (V'.add W').dim).mulAction.smul (φ k) y) :=
      EquivariantOrthogonalSpectrum.eval_smul E (V'.add W') (φ k) y
    have hVWeq : (V'.add W').toOrthogonalGroup (φ k) = (V.add W).toOrthogonalGroup k := by
      apply orthGroupToLinearIsometryEquiv_injective
      have hL1 := OrthogonalRep.toOrthogonalGroup_add_apply V' W' (φ k)
      have hR1 := OrthogonalRep.toOrthogonalGroup_add_apply V W k
      change orthGroupToLinearIsometryEquiv ((V'.add W').toOrthogonalGroup (φ k)) =
        orthGroupToLinearIsometryEquiv ((V.add W).toOrthogonalGroup k)
      rw [hL1, hR1, hVeq k, hWeq k]; rfl
    rw [hL, hR, hVWeq]; rfl
  have hMem : ∀ {k : G}, k ∈ K → φ k ∈ K' := fun {k} hk ↦ by
    change e.symm (e k) ∈ K; rw [e.symm_apply_apply]; exact hk
  let hV : (((pullbackSpectrum.{u, v, w} φ E).eval V).fixedPoints K).carrier ≃ₜ
      ((E.eval V').fixedPoints K').carrier :=
    { toFun := fun x ↦ ⟨x.1, fun h' ↦ by
        have hfix : ((pullbackSpectrum.{u, v, w} φ E).eval V).mulAction.smul
            (e.symm h'.1) x.1 = x.1 := x.2 ⟨e.symm h'.1, h'.2⟩
        let x' : (E.eval V').toBased.carrier := x.1
        change (E.eval V').mulAction.smul h'.1 x' = x'
        rw [← he_symm h'.1]
        exact (hV_smul (e.symm h'.1) x').symm.trans hfix⟩
      invFun := fun x ↦ ⟨x.1, fun k ↦ by
        have hfix : (E.eval V').mulAction.smul (φ k.1) x.1 = x.1 := x.2 ⟨φ k.1, hMem k.2⟩
        let x' : ((pullbackSpectrum.{u, v, w} φ E).eval V).toBased.carrier := x.1
        change ((pullbackSpectrum.{u, v, w} φ E).eval V).mulAction.smul k.1 x' = x'
        exact (hV_smul k.1 x.1).trans hfix⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hW_smul : ∀ (k : G)
      (f : (BasedGSpace.repLoopSpace W
        ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).toBased.carrier)
      (z : OnePoint (EuclideanSpace ℝ (Fin W.dim))),
      ((BasedGSpace.repLoopSpace W
        ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).mulAction.smul k f).1 z =
      ((BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).mulAction.smul (φ k) f).1 z :=
    fun k f z ↦ by
      let f' : (BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).toBased.carrier := f
      have hL : ((BasedGSpace.repLoopSpace W
          ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).mulAction.smul k f).1 z =
          ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W)).mulAction.smul k
            (f.1 (OnePoint.map (W.ρ k⁻¹) z)) :=
        BasedGSpace.repLoopSpace_smul_apply W
          ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W)) k f z
      have hR : ((BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).mulAction.smul (φ k) f').1 z =
          (E.eval (V'.add W')).mulAction.smul (φ k) (f'.1 (OnePoint.map (W'.ρ (φ k)⁻¹) z)) :=
        BasedGSpace.repLoopSpace_smul_apply W' (E.eval (V'.add W')) (φ k) f' z
      have hWrho : W'.ρ (φ k)⁻¹ = W.ρ k⁻¹ := by
        change W.ρ (e.symm (e k)⁻¹) = W.ρ k⁻¹; rw [map_inv, e.symm_apply_apply]
      have hArg : (f.1 (OnePoint.map (W.ρ k⁻¹) z) : (E.eval (V'.add W')).toBased.carrier) =
          f'.1 (OnePoint.map (W'.ρ (φ k)⁻¹) z) := by
        rw [hWrho]; rfl
      have hmid : ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W)).mulAction.smul k
            (f.1 (OnePoint.map (W.ρ k⁻¹) z)) =
          (E.eval (V'.add W')).mulAction.smul (φ k) (f'.1 (OnePoint.map (W'.ρ (φ k)⁻¹) z)) :=
        (hVW_smul k _).trans (congrArg ((E.eval (V'.add W')).mulAction.smul (φ k)) hArg)
      exact hL.trans (hmid.trans hR.symm)
  let hW : ((BasedGSpace.repLoopSpace W
        ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).fixedPoints K).carrier ≃ₜ
      ((BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).fixedPoints K').carrier :=
    { toFun := fun f ↦ ⟨f.1, fun h' ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ by
        have hfix := congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z) (f.2 ⟨e.symm h'.1, h'.2⟩)
        let f' : (BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).toBased.carrier := f.1
        change ((BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).mulAction.smul
          h'.1 f').1 z = f'.1.1 z
        have hEq : ((BasedGSpace.repLoopSpace W' (E.eval (V'.add W'))).mulAction.smul
            h'.1 f').1 z =
            ((BasedGSpace.repLoopSpace W
              ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).mulAction.smul
              (e.symm h'.1) f.1).1 z := by
          have hStep := (hW_smul (e.symm h'.1) f.1 z).symm
          rwa [he_symm h'.1] at hStep
        exact hEq.trans hfix⟩
      invFun := fun f ↦ ⟨f.1, fun k ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ by
        have hfix := congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z) (f.2 ⟨φ k.1, hMem k.2⟩)
        let f' : (BasedGSpace.repLoopSpace W
            ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).toBased.carrier := f.1
        change ((BasedGSpace.repLoopSpace W
          ((pullbackSpectrum.{u, v, w} φ E).eval (V.add W))).mulAction.smul k.1 f').1 z = f'.1.1 z
        exact (hW_smul k.1 f' z).trans hfix⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hadj : (BasedGSpace.fixedPointsMap K
        ((pullbackSpectrum.{u, v, w} φ E).repAdjointStructureMap V W)).toContinuousMap =
      hW.symm.toHomotopyEquiv.toFun.comp
        ((BasedGSpace.fixedPointsMap K' (E.repAdjointStructureMap V' W')).toContinuousMap.comp
          hV.toHomotopyEquiv.toFun) :=
    ContinuousMap.ext fun _ ↦ Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  rw [hadj]
  exact hW.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
    ((hE.isWeakHomotopyEquivalence_repFixed K' V' W').comp
      hV.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- Pulling back any equivariantly contractible orthogonal `H`-spectrum along an arbitrary group
homomorphism `φ : G →* H` yields a genuine `G`-`Ω`-spectrum. -/
theorem isGenuineOmegaSpectrum_pullbackSpectrum_of_equivariantContractible
    {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (E : EquivariantOrthogonalSpectrum.{v, w} H)
    (hcontr : ∀ n : ℕ, ContinuousMap.Homotopy
      (ContinuousMap.const ((E.level n).toBased.carrier) (E.level n).toBased.basepoint)
      (ContinuousMap.id (E.level n).toBased.carrier))
    (hbase : ∀ (n : ℕ) (t : unitInterval),
      hcontr n (t, (E.level n).toBased.basepoint) = (E.level n).toBased.basepoint)
    (hH : ∀ (n : ℕ) (t : unitInterval) (h : H) (x : (E.level n).toBased.carrier),
      hcontr n (t, h • x) = h • hcontr n (t, x))
    (hO : ∀ (n : ℕ) (t : unitInterval) (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
        (x : (E.level n).toBased.carrier),
      hcontr n (t, ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom x) =
        ((E.orthAct n A).asIso.hom : E.level n ⟶ E.level n).toBasedHom (hcontr n (t, x))) :
    (pullbackSpectrum.{u, v, w} φ E).IsGenuineOmegaSpectrum :=
  isGenuineOmegaSpectrum_of_equivariantContractible (pullbackSpectrum.{u, v, w} φ E)
    hcontr hbase (fun n t g x ↦ hH n t (φ g) x) hO

/-! ### 3. Trivial-Action No-Go Theorems and Non-Genuine Separation Witnesses -/

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin 1)` equals either `1` or `-id`. -/
theorem linearIsometryEquiv_finOne_eq_one_or_neg
    (e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    e = 1 ∨ e = LinearIsometryEquiv.neg ℝ := by
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hsq : ((e u₀).ofLp 0) ^ 2 = 1 := by
    have hnorm : ‖e u₀‖ ^ 2 = ‖u₀‖ ^ 2 := by rw [e.norm_map]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hnorm
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton] at hnorm
    exact hnorm.trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v.ofLp 0) • u₀ := fun v ↦ by
    ext i; fin_cases i; change v.ofLp 0 = v.ofLp 0 * 1; rw [mul_one]
  have hfact : ((e u₀).ofLp 0 - 1) * ((e u₀).ofLp 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h1 | hm1
  · have he1 : (e u₀).ofLp 0 = 1 := by linarith
    left; ext v i; fin_cases i
    change (e v).ofLp 0 = ((1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) v).ofLp 0
    have hev : (e v).ofLp 0 = (e ((v.ofLp 0) • u₀)).ofLp 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ (e w).ofLp 0) (hcoord v)
    rw [hev, map_smul]; change v.ofLp 0 * (e u₀).ofLp 0 = v.ofLp 0; rw [he1, mul_one]
  · have hem1 : (e u₀).ofLp 0 = -1 := by linarith
    right; ext v i; fin_cases i
    change (e v).ofLp 0 = (LinearIsometryEquiv.neg ℝ v).ofLp 0
    have hev : (e v).ofLp 0 = (e ((v.ofLp 0) • u₀)).ofLp 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ (e w).ofLp 0) (hcoord v)
    rw [hev, map_smul]; change v.ofLp 0 * (e u₀).ofLp 0 = -v.ofLp 0; rw [hem1, mul_neg_one]

/-- If an orthogonal `G`-representation `W` has `W.fixedDim ⊤ < W.dim`, then `W.ρ g ≠ 1` for
some `g : G`. -/
theorem OrthogonalRep.exists_ne_one_of_fixedDim_top_lt_dim {G : Type u} [Group G]
    {W : OrthogonalRep G} (h : W.fixedDim ⊤ < W.dim) :
    ∃ g : G, W.ρ g ≠ 1 := by
  by_contra htriv
  have hall : ∀ g : G, W.ρ g = 1 := fun g ↦ by by_contra hne; exact htriv ⟨g, hne⟩
  have htop : W.fixedSubmodule ⊤ = ⊤ := by
    ext v; refine ⟨fun _ ↦ Submodule.mem_top, fun _ g _ ↦ ?_⟩; rw [hall g]; rfl
  have hdim : W.fixedDim ⊤ = W.dim := by
    change Module.finrank ℝ (W.fixedSubmodule ⊤) = W.dim
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  omega

private noncomputable def castEuclidean {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  subst h
  exact LinearIsometryEquiv.refl ℝ _

private noncomputable def signFoldPush (t : unitInterval)
    (z : OnePoint (EuclideanSpace ℝ (Fin 1))) : OnePoint (EuclideanSpace ℝ (Fin 1)) :=
  if (t : ℝ) = 1 then ∞
  else match z with
    | ∞ => ∞
    | OnePoint.some v =>
        OnePoint.some (WithLp.toLp 2 (fun _ ↦ |v.ofLp 0| + (t : ℝ) / (1 - (t : ℝ))))

private lemma norm_signFoldPush_gt {t : unitInterval} (ht1 : (t : ℝ) ≠ 1) {R : ℝ}
    (v : EuclideanSpace ℝ (Fin 1)) (hr : R < |v.ofLp 0| + (t : ℝ) / (1 - (t : ℝ))) :
    R < ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ |v.ofLp 0| + (t : ℝ) / (1 - (t : ℝ)))‖ := by
  have h1mt : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_sq (add_nonneg (abs_nonneg _) (div_nonneg t.2.1 h1mt.le))]
  exact hr

private lemma continuous_signFoldPush :
    Continuous (fun p : unitInterval × OnePoint (EuclideanSpace ℝ (Fin 1)) ↦
      signFoldPush p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  by_cases ht1 : (t₀ : ℝ) = 1
  · rw [ContinuousAt, show signFoldPush t₀ z₀ = ∞ by simp [signFoldPush, ht1]]
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨U₀, hUsub, hUo, hUmem⟩ := mem_nhds_iff.mp hU
    obtain ⟨R, _, hR⟩ := exists_norm_gt_of_mem_nhds_infty hUo hUmem
    let W : Set unitInterval := {t : unitInterval | R / (R + 1) < (t : ℝ)}
    have hWo : IsOpen W := isOpen_lt continuous_const continuous_subtype_val
    have hWmem : t₀ ∈ W := by
      change R / (R + 1) < (t₀ : ℝ); rw [ht1, div_lt_one (by linarith)]; linarith
    have hnhds : W ×ˢ (Set.univ : Set (OnePoint (EuclideanSpace ℝ (Fin 1)))) ∈ 𝓝 (t₀, z₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod (hWo.mem_nhds hWmem) Filter.univ_mem
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨t, z⟩ ht
    apply hUsub
    by_cases ht1' : (t : ℝ) = 1
    · simpa [signFoldPush, ht1'] using hUmem
    · rcases z with _ | v
      · simpa [signFoldPush, ht1'] using hUmem
      · have h1mt : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1')
        have hgt : R < (t : ℝ) / (1 - (t : ℝ)) := by
          rw [lt_div_iff₀ h1mt]
          have hmul : R < (t : ℝ) * (R + 1) := (div_lt_iff₀ (by linarith)).mp ht.1
          linarith
        have hr : R < |v.ofLp 0| + (t : ℝ) / (1 - (t : ℝ)) :=
          lt_of_lt_of_le hgt (le_add_of_nonneg_left (abs_nonneg _))
        simpa [signFoldPush, ht1'] using hR _ (norm_signFoldPush_gt ht1' v hr)
  · have ht0lt : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 ht1
    induction z₀ using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, show signFoldPush t₀ ∞ = ∞ by simp [signFoldPush, ht1]]
      intro U hU
      rw [Filter.mem_map]
      obtain ⟨U₀, hUsub, hUo, hUmem⟩ := mem_nhds_iff.mp hU
      obtain ⟨R, _, hR⟩ := exists_norm_gt_of_mem_nhds_infty hUo hUmem
      let V : Set (OnePoint (EuclideanSpace ℝ (Fin 1))) :=
        (OnePoint.some '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ
      have hVo : IsOpen V := OnePoint.isOpen_compl_image_coe.mpr
        ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
      have hnhds : (Set.univ : Set unitInterval) ×ˢ V ∈
          𝓝 (t₀, (∞ : OnePoint (EuclideanSpace ℝ (Fin 1)))) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem (hVo.mem_nhds OnePoint.infty_notMem_image_coe)
      refine Filter.mem_of_superset hnhds ?_
      rintro ⟨t, z⟩ hz
      apply hUsub
      by_cases ht1' : (t : ℝ) = 1
      · simpa [signFoldPush, ht1'] using hUmem
      · induction z using OnePoint.rec with
        | infty => simpa [signFoldPush, ht1'] using hUmem
        | coe v =>
          have hnv : R < ‖v‖ := by
            by_contra hle; exact hz.2 ⟨v, mem_closedBall_zero_iff.mpr (not_lt.mp hle), rfl⟩
          have h1mt : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1')
          have hnn : 0 ≤ (t : ℝ) / (1 - (t : ℝ)) := div_nonneg t.2.1 h1mt.le
          have hnormv : ‖v‖ = |v.ofLp 0| := by
            rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
          have hr : R < |v.ofLp 0| + (t : ℝ) / (1 - (t : ℝ)) := by linarith
          simpa [signFoldPush, ht1'] using hR _ (norm_signFoldPush_gt ht1' v hr)
    | coe v₀ =>
      let W : Set unitInterval := {t : unitInterval | (t : ℝ) < 1}
      have hWo : IsOpen W := isOpen_lt continuous_subtype_val continuous_const
      have hN : W ×ˢ Set.range (OnePoint.some : EuclideanSpace ℝ (Fin 1) →
          OnePoint (EuclideanSpace ℝ (Fin 1))) ∈ 𝓝 (t₀, OnePoint.some v₀) :=
        (hWo.prod OnePoint.isOpen_range_coe).mem_nhds ⟨ht0lt, ⟨v₀, rfl⟩⟩
      let g : unitInterval × EuclideanSpace ℝ (Fin 1) → OnePoint (EuclideanSpace ℝ (Fin 1)) :=
        fun q ↦ OnePoint.some (WithLp.toLp 2 (fun _ ↦ |q.2.ofLp 0| + (q.1 : ℝ) / (1 - (q.1 : ℝ))))
      have hg : ContinuousAt g (t₀, v₀) := by
        refine OnePoint.continuous_coe.continuousAt.comp
          ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous.continuousAt.comp ?_)
        refine continuousAt_pi.mpr fun _ ↦ ?_
        have hnum : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin 1) ↦
            |(q.2.ofLp 0)|) (t₀, v₀) :=
          continuous_abs.continuousAt.comp ((continuous_apply 0).continuousAt.comp
            ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous.continuousAt.comp
              continuousAt_snd))
        have hden : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin 1) ↦
            (q.1 : ℝ) / (1 - (q.1 : ℝ))) (t₀, v₀) :=
          (continuous_subtype_val.continuousAt.comp continuousAt_fst).div
            (continuousAt_const.sub (continuous_subtype_val.continuousAt.comp continuousAt_fst))
            (sub_ne_zero.mpr (ne_of_gt ht0lt))
        exact hnum.add hden
      have hOpen : Topology.IsOpenEmbedding (fun q : unitInterval × EuclideanSpace ℝ (Fin 1) ↦
          (q.1, OnePoint.some q.2)) :=
        Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      have hmap : ContinuousAt (fun p : unitInterval × OnePoint (EuclideanSpace ℝ (Fin 1)) ↦
          OnePoint.some (WithLp.toLp 2 (fun _ : Fin 1 ↦ match p.2 with
            | ∞ => 0
            | OnePoint.some v => |v.ofLp 0| + (p.1 : ℝ) / (1 - (p.1 : ℝ)))))
          (t₀, OnePoint.some v₀) := by
        rw [ContinuousAt, ← hOpen.map_nhds_eq (t₀, v₀), Filter.tendsto_map'_iff]; exact hg
      refine hmap.congr_of_eventuallyEq (Filter.mem_of_superset hN ?_)
      rintro ⟨t, z⟩ ⟨htW, ⟨v, rfl⟩⟩
      have hne : (t : ℝ) ≠ 1 := ne_of_lt htW
      change signFoldPush t (OnePoint.some v) = _
      simp only [signFoldPush, ite_eq_right hne]

/-- **General trivial-action genuine `G`-`Ω`-spectrum no-go theorem**: if `G` admits a nontrivial
`1`-dimensional orthogonal representation `W` (`W.dim = 1` and `∃ g : G, W.ρ g ≠ 1`) and `E` is a
`G`-equivariant orthogonal spectrum whose level `1` has trivial `G`- and `O(1)`-actions while
`(E₀)^G` is not path-connected, then `E` cannot be a genuine `G`-`Ω`-spectrum. -/
theorem not_isGenuineOmegaSpectrum_of_trivialAction
    {G : Type u} [Group G] (W : OrthogonalRep G)
    (hdim : W.dim = 1) (hnt : ∃ g : G, W.ρ g ≠ 1)
    (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (htrivG : ∀ (g : G) (x : (E.level 1).toBased.carrier), g • x = x)
    (htrivO : ∀ (A : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)) (x : (E.level 1).toBased.carrier),
      ((E.orthAct 1 A).asIso.hom : E.level 1 ⟶ E.level 1).toBasedHom x = x)
    (hdisc : ¬ PathConnectedSpace ((E.level 0).fixedPoints ⊤).carrier) :
    ¬ E.IsGenuineOmegaSpectrum := by
  intro hgen
  let eDim : EuclideanSpace ℝ (Fin W.dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := castEuclidean hdim
  let W₁ : OrthogonalRep G :=
    { dim := 1
      ρ :=
        { toFun := fun g ↦ eDim.symm.trans ((W.ρ g).trans eDim)
          map_one' := by
            ext v i
            change (eDim (W.ρ 1 (eDim.symm v))).ofLp i = v.ofLp i
            rw [map_one]
            change (eDim (eDim.symm v)).ofLp i = v.ofLp i
            rw [eDim.apply_symm_apply]
          map_mul' := fun g₁ g₂ ↦ by
            ext v i
            change (eDim (W.ρ (g₁ * g₂) (eDim.symm v))).ofLp i =
              (eDim (W.ρ g₁ (eDim.symm (eDim (W.ρ g₂ (eDim.symm v)))))).ofLp i
            rw [map_mul, eDim.symm_apply_apply]; rfl } }
  let V := OrthogonalRep.trivial G 0
  have hweq := hgen.isWeakHomotopyEquivalence_repFixed ⊤ V W₁
  have hpcTarget :
      PathConnectedSpace
        ((BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).fixedPoints ⊤).carrier := by
    let T := ((BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).fixedPoints ⊤).carrier
    let bpt : T := ⟨(BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).toBased.basepoint,
      fun h ↦ (BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).smul_basepoint h.1⟩
    refine ⟨⟨bpt⟩, fun f g ↦ ?_⟩
    suffices hjoin : ∀ a : T, Joined a bpt from (hjoin f).trans (hjoin g).symm
    intro a
    obtain ⟨σ, hσ⟩ := hnt
    have hW₁ne : W₁.ρ σ⁻¹ ≠ 1 := by
      intro hinv
      have h1 : W₁.ρ σ = 1 := by
        have hinv' : (W₁.ρ σ)⁻¹ = 1 := by rwa [← map_inv]
        rw [← inv_inv (W₁.ρ σ), hinv', inv_one]
      have hEq : ∀ u : EuclideanSpace ℝ (Fin W.dim), W.ρ σ u = u := fun u ↦ by
        apply eDim.injective
        have hu : W₁.ρ σ (eDim u) = eDim u := by rw [h1]; rfl
        change eDim (W.ρ σ (eDim.symm (eDim u))) = eDim u at hu
        rwa [eDim.symm_apply_apply] at hu
      exact hσ (by
        ext u i; exact congrArg (fun w : EuclideanSpace ℝ (Fin W.dim) ↦ w.ofLp i) (hEq u))
    have hneg : W₁.ρ σ⁻¹ = LinearIsometryEquiv.neg ℝ := by
      rcases linearIsometryEquiv_finOne_eq_one_or_neg (W₁.ρ σ⁻¹) with h1 | hneg
      · exact absurd h1 hW₁ne
      · exact hneg
    have hact : ∀ (g : G) (y : (E.eval (V.add W₁)).toBased.carrier),
        (E.eval (V.add W₁)).mulAction.smul g y = y := fun g y ↦ by
      have hE : (E.eval (V.add W₁)).mulAction.smul g y =
          ((E.orthAct 1 ((V.add W₁).toOrthogonalGroup g)).asIso.hom).toBasedHom
            ((E.level 1).mulAction.smul g y) := E.eval_smul (V.add W₁) g y
      rw [hE]; exact (htrivO _ _).trans (htrivG _ _)
    have hσeven : ∀ v : EuclideanSpace ℝ (Fin 1),
        a.1.1 (OnePoint.some (-v)) = a.1.1 (OnePoint.some v) := fun v ↦ by
      have hfix : (σ • a.1).1 (OnePoint.some v) = a.1.1 (OnePoint.some v) :=
        congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 (OnePoint.some v))
          (a.2 ⟨σ, Subgroup.mem_top σ⟩)
      rw [BasedGSpace.repLoopSpace_smul_apply] at hfix
      change (E.eval (V.add W₁)).mulAction.smul σ
        (a.1.1 (OnePoint.map (W₁.ρ σ⁻¹) (OnePoint.some v))) = a.1.1 (OnePoint.some v) at hfix
      rw [hact, hneg] at hfix; exact hfix
    let pushC : C(unitInterval × OnePoint (EuclideanSpace ℝ (Fin 1)),
        OnePoint (EuclideanSpace ℝ (Fin 1))) :=
      ⟨fun p ↦ signFoldPush p.1 p.2, continuous_signFoldPush⟩
    have hbase : ∀ t : unitInterval,
        a.1.1 (signFoldPush t ∞) = (E.eval (V.add W₁)).toBased.basepoint := fun t ↦ by
      by_cases ht1 : (t : ℝ) = 1 <;> simp only [signFoldPush, ht1, ↓reduceIte] <;> exact a.1.2
    let γAt : unitInterval → T := fun t ↦
      ⟨⟨a.1.1.comp (pushC.curry t), hbase t⟩,
       fun h ↦ by
        refine Subtype.ext <| ContinuousMap.ext fun z ↦ ?_
        have hzfix : signFoldPush t (OnePoint.map (W₁.ρ h.1⁻¹) z) = signFoldPush t z := by
          by_cases ht1 : (t : ℝ) = 1
          · simp only [signFoldPush, ht1, ↓reduceIte]
          · rcases linearIsometryEquiv_finOne_eq_one_or_neg (W₁.ρ h.1⁻¹) with h1 | h1
            · rw [h1]; rcases z with _ | v <;> rfl
            · rw [h1]; rcases z with _ | v
              · rfl
              · simp only [signFoldPush, ht1, ↓reduceIte]
                apply congrArg OnePoint.some; apply congrArg (WithLp.toLp 2); funext _
                let v1 : EuclideanSpace ℝ (Fin 1) := v
                change |((-v1).ofLp 0)| + (t : ℝ) / (1 - (t : ℝ)) =
                  |v1.ofLp 0| + (t : ℝ) / (1 - (t : ℝ))
                simp only [PiLp.neg_apply, abs_neg]
        have hsm : ((BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).mulAction.smul h.1
            (⟨a.1.1.comp (pushC.curry t), hbase t⟩ :
              (BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).toBased.carrier)).1 z =
            (E.eval (V.add W₁)).mulAction.smul h.1
              (a.1.1 (signFoldPush t (OnePoint.map (W₁.ρ h.1⁻¹) z))) :=
          BasedGSpace.repLoopSpace_smul_apply W₁ (E.eval (V.add W₁)) h.1 _ z
        exact hsm.trans ((hact h.1 _).trans (congrArg a.1.1 hzfix))⟩
    have hγMap : Continuous (fun t ↦ (γAt t).1 :
        unitInterval → (BasedGSpace.repLoopSpace W₁ (E.eval (V.add W₁))).toBased.carrier) :=
      Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp a.1.1).comp pushC.curry.continuous)
        fun t ↦ (γAt t).1.2
    refine ⟨{
      toFun := γAt
      continuous_toFun := hγMap.subtype_mk fun t ↦ (γAt t).2
      source' := Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦ by
        induction z using OnePoint.rec with
        | infty =>
          change a.1.1 (signFoldPush 0 ∞) = a.1.1 ∞
          simp only [signFoldPush, Set.Icc.coe_zero, zero_ne_one, ↓reduceIte]
        | coe v =>
          let v1 : EuclideanSpace ℝ (Fin 1) := v
          change a.1.1 (signFoldPush 0 (OnePoint.some v1)) = a.1.1 (OnePoint.some v1)
          simp only [signFoldPush, Set.Icc.coe_zero, zero_ne_one, ↓reduceIte, sub_zero, div_one,
            add_zero]
          rcases le_or_gt 0 (v1.ofLp 0) with hpos | hneg'
          · rw [abs_of_nonneg hpos, show (WithLp.toLp 2 (fun _ : Fin 1 ↦ v1.ofLp 0) :
              EuclideanSpace ℝ (Fin 1)) = v1 from by ext i; fin_cases i; rfl]
          · rw [abs_of_neg hneg', show (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(v1.ofLp 0)) :
              EuclideanSpace ℝ (Fin 1)) = -v1 from by ext i; fin_cases i; rfl]
            exact hσeven v1
      target' := Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦ by
        change a.1.1 (signFoldPush 1 z) = (E.eval (V.add W₁)).toBased.basepoint
        simp only [signFoldPush, Set.Icc.coe_one, ↓reduceIte]; exact a.1.2 }⟩
  have hpcV : PathConnectedSpace ((E.eval V).fixedPoints ⊤).carrier :=
    hweq.pathConnectedSpace_iff.mpr hpcTarget
  have hpc0 : PathConnectedSpace ((E.level 0).fixedPoints ⊤).carrier := by
    have hidV : ((1 : Aut (E.level V.dim)).asIso.hom).toBasedHom =
        BasedTopologicalSpace.Hom.id _ := rfl
    let he : Homeomorph ((E.eval V).fixedPoints ⊤).carrier ((E.level 0).fixedPoints ⊤).carrier :=
      { toFun := fun x ↦ ⟨x.1, fun h ↦ by
          have hx := x.2 h
          rwa [Subgroup.smul_def, E.eval_smul, OrthogonalRep.toOrthogonalGroup_trivial, map_one,
            hidV, BasedTopologicalSpace.Hom.id_apply] at hx⟩
        invFun := fun x ↦ ⟨x.1, fun h ↦ by
          let y : (E.eval V).toBased.carrier := x.1
          change h • y = y
          rw [Subgroup.smul_def, E.eval_smul, OrthogonalRep.toOrthogonalGroup_trivial, map_one,
            hidV, BasedTopologicalSpace.Hom.id_apply]
          exact x.2 h⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact he.toHomotopyEquiv.isWeakHomotopyEquivalence.pathConnectedSpace_iff.mp hpcV
  exact hdisc hpc0

private lemma exists_pullback_zmod2SignRep_ne_one {G : Type u} [Group G]
    (φ : G →* Multiplicative (ZMod 2)) (hφ : Function.Surjective φ) :
    ∃ g : G, (OrthogonalRep.zmod2SignRep.pullback φ).ρ g ≠ 1 := by
  obtain ⟨σ, hσ⟩ := hφ (Multiplicative.ofAdd (1 : ZMod 2))
  refine ⟨σ, fun heq ↦ ?_⟩
  have hv := congrArg (fun ψ ↦ ψ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) heq
  have hneg : (OrthogonalRep.zmod2SignRep.pullback φ).ρ σ = LinearIsometryEquiv.neg ℝ := by
    rw [OrthogonalRep.pullback_ρ_apply, hσ]
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
        (1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))
      else LinearIsometryEquiv.neg ℝ) = _
    exact ite_eq_right (by decide)
  rw [hneg] at hv
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hv
  change -(1 : ℝ) = 1 at hcoord
  linarith

/-- **Sign-homomorphism trivial-action no-go theorem**: if `φ : G →* Multiplicative (ZMod 2)` is
surjective and `E` is a `G`-equivariant orthogonal spectrum whose level `1` has trivial `G`- and
`O(1)`-actions while `(E₀)^G` is not path-connected, then `E` cannot be a genuine
`G`-`Ω`-spectrum. -/
theorem not_isGenuineOmegaSpectrum_of_trivialAction_sign
    {G : Type u} [Group G] (φ : G →* Multiplicative (ZMod 2))
    (hφ : Function.Surjective φ)
    (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (htrivG : ∀ (g : G) (x : (E.level 1).toBased.carrier), g • x = x)
    (htrivO : ∀ (A : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)) (x : (E.level 1).toBased.carrier),
      ((E.orthAct 1 A).asIso.hom : E.level 1 ⟶ E.level 1).toBasedHom x = x)
    (hdisc : ¬ PathConnectedSpace ((E.level 0).fixedPoints ⊤).carrier) :
    ¬ E.IsGenuineOmegaSpectrum :=
  not_isGenuineOmegaSpectrum_of_trivialAction (OrthogonalRep.zmod2SignRep.pullback φ) rfl
    (exists_pullback_zmod2SignRep_ne_one φ hφ) E htrivG htrivO hdisc

/-- Concrete trivial-action `G`-equivariant orthogonal spectrum with discrete `ULift.{w} Bool` at
level `0` (based at `ULift.up false`) and `ULift.{w} PUnit` at levels `n ≥ 1`. -/
@[expose] noncomputable def trivialDiscreteZeroSpectrum (G : Type u) [Group G] :
    EquivariantOrthogonalSpectrum.{u, w} G :=
  let lvl : ℕ → BasedGSpace.{u, w} G := fun n ↦
    match n with
    | 0 =>
        let act : MulAction G (ULift.{w} Bool) :=
          { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
        @BasedGSpace.mk G _ { carrier := ULift.{w} Bool, basepoint := ULift.up false } act
          ⟨fun _ ↦ continuous_id⟩ (fun _ ↦ rfl)
    | _ + 1 =>
        let act : MulAction G (ULift.{w} PUnit) :=
          { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
        @BasedGSpace.mk G _ { carrier := ULift.{w} PUnit, basepoint := ULift.up PUnit.unit } act
          ⟨fun _ ↦ continuous_id⟩ (fun _ ↦ rfl)
  let zeroMap : C(ULift.{w} Bool × OnePoint (EuclideanSpace ℝ (Fin 0)), ULift.{w} Bool) :=
    ⟨fun p ↦ match p.2 with | ∞ => ULift.up false | OnePoint.some _ => p.1, by
      have hInf : ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0)))) =
          (OnePoint.some '' Set.univ)ᶜ := by ext z; rcases z with _ | _ <;> simp
      have hU : IsOpen ((Set.univ : Set (ULift.{w} Bool)) ×ˢ
          ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0))))) :=
        isOpen_univ.prod (hInf ▸ OnePoint.isOpen_compl_image_coe.mpr
          ⟨isClosed_univ, Set.Subsingleton.isCompact fun a _ b _ ↦ Subsingleton.elim a b⟩)
      have hV : IsOpen ((Set.univ : Set (ULift.{w} Bool)) ×ˢ
          Set.range (OnePoint.some : EuclideanSpace ℝ (Fin 0) → _)) :=
        isOpen_univ.prod OnePoint.isOpen_range_coe
      refine continuous_iff_continuousAt.mpr fun ⟨a, z⟩ ↦ ?_
      induction z using OnePoint.rec with
      | infty =>
        exact (continuousAt_const (y := ULift.up false)).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU.mem_nhds ⟨trivial, rfl⟩)
            fun ⟨_, q⟩ hq ↦ by obtain rfl : q = ∞ := hq.2; rfl)
      | coe v =>
        exact continuousAt_fst.congr_of_eventuallyEq
          (Filter.mem_of_superset (hV.mem_nhds ⟨trivial, ⟨v, rfl⟩⟩)
            fun ⟨_, q⟩ hq ↦ by obtain ⟨_, rfl⟩ := hq.2; rfl)⟩
  let constAdj : ∀ n m : ℕ, lvl n ⟶ BasedGSpace.basedLoopN m (lvl (n + m)) := fun n m ↦
    { toBasedHom :=
        { toContinuousMap :=
            ⟨fun _ ↦ ⟨ContinuousMap.const _ (lvl (n + m)).toBased.basepoint, rfl⟩,
              continuous_const⟩
          map_basepoint := rfl }
      map_smul := fun g _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ by
        rw [BasedGSpace.basedLoopN_smul_apply]
        exact ((lvl (n + m)).smul_basepoint g).symm }
  let adj : ∀ n m : ℕ, lvl n ⟶ BasedGSpace.basedLoopN m (lvl (n + m)) := fun n m ↦
    match n, m with
    | 0, 0 =>
        { toBasedHom :=
            { toContinuousMap :=
                ⟨fun x ↦ ⟨zeroMap.curry x, rfl⟩,
                  Continuous.subtype_mk zeroMap.curry.continuous fun _ ↦ rfl⟩
              map_basepoint := Subtype.ext <| ContinuousMap.ext fun v ↦ by
                rcases v with _ | _ <;> rfl }
          map_smul := fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun v ↦ by
            rw [BasedGSpace.basedLoopN_smul_apply]
            rcases v with _ | _ <;> rfl }
    | 0, m + 1 => constAdj 0 (m + 1)
    | n + 1, m => constAdj (n + 1) m
  { level := lvl
    orthAct := fun _ ↦
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (one_mul 1).symm }
    continuous_orthAct := fun n ↦ by
      have hid : ((1 : Aut (lvl n)).asIso.hom : lvl n ⟶ lvl n).toBasedHom =
          BasedTopologicalSpace.Hom.id _ := rfl
      refine (continuous_snd : Continuous (fun p :
          ↥(Matrix.orthogonalGroup (Fin n) ℝ) × (lvl n).toBased.carrier ↦ p.2)).congr
        fun p ↦ ?_
      change p.2 = ((1 : Aut (lvl n)).asIso.hom : lvl n ⟶ lvl n).toBasedHom p.2
      rw [hid, BasedTopologicalSpace.Hom.id_apply]
    iteratedAdjointMap := adj
    iteratedAdjointMap_unit := fun n _ ↦ by cases n <;> [exact rfl; exact Subsingleton.elim _ _]
    iteratedAdjointMap_orth := fun n m _ B x v ↦ by
      rcases n with _ | k
      · rcases m with _ | _
        · have hid : ((1 : Aut (lvl 0)).asIso.hom : lvl 0 ⟶ lvl 0).toBasedHom =
              BasedTopologicalSpace.Hom.id _ := rfl
          change ((adj 0 0).toBasedHom
              (((1 : Aut (lvl 0)).asIso.hom : lvl 0 ⟶ lvl 0).toBasedHom x)).1
              (OnePoint.map (orthGroupToLinearIsometryEquiv B) v) =
            ((1 : Aut (lvl 0)).asIso.hom : lvl 0 ⟶ lvl 0).toBasedHom
              (((adj 0 0).toBasedHom x).1 v)
          rw [hid, BasedTopologicalSpace.Hom.id_apply, BasedTopologicalSpace.Hom.id_apply]
          rcases v with _ | _ <;> rfl
        · exact Subsingleton.elim _ _
      · have hsub : Subsingleton ((lvl (k + 1 + m)).toBased.carrier) := by
          rw [show k + 1 + m = (k + m) + 1 by omega]
          exact inferInstanceAs (Subsingleton (ULift.{w} PUnit))
        exact @Subsingleton.elim _ hsub _ _
    iteratedAdjointMap_assoc := fun n m₁ m₂ _ v₁ v₂ ↦ by
      rcases n with _ | k
      · rcases m₁ with _ | _ <;> rcases m₂ with _ | _
        · rw [cast_eq]; rcases v₁ with _ | _ <;> rcases v₂ with _ | _ <;> rfl
        all_goals exact Subsingleton.elim _ _
      · have hsub : Subsingleton ((lvl (k + 1 + (m₁ + m₂))).toBased.carrier) := by
          rw [show k + 1 + (m₁ + m₂) = (k + m₁ + m₂) + 1 by omega]
          exact inferInstanceAs (Subsingleton (ULift.{w} PUnit))
        exact @Subsingleton.elim _ hsub _ _ }

/-- Evaluation of the trivial `G`-action on level `n` of `trivialDiscreteZeroSpectrum G`. -/
@[simp]
theorem trivialDiscreteZeroSpectrum_smul (G : Type u) [Group G] (n : ℕ) (g : G)
    (x : ((trivialDiscreteZeroSpectrum.{u, w} G).level n).toBased.carrier) :
    g • x = x := by
  dsimp only [trivialDiscreteZeroSpectrum]
  cases n <;> rfl

/-- Action of `A ∈ O(n)` on level `n` of `trivialDiscreteZeroSpectrum G`. -/
@[simp]
theorem trivialDiscreteZeroSpectrum_orthAct_apply (G : Type u) [Group G] (n : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : ((trivialDiscreteZeroSpectrum.{u, w} G).level n).toBased.carrier) :
    ((trivialDiscreteZeroSpectrum.{u, w} G).orthAct n A).asIso.hom.toBasedHom x = x := by
  dsimp only [trivialDiscreteZeroSpectrum]
  exact BasedTopologicalSpace.Hom.id_apply x

/-- Level `0` of `trivialDiscreteZeroSpectrum G` is `Nontrivial`. -/
theorem nontrivial_level_zero_trivialDiscreteZeroSpectrum (G : Type u) [Group G] :
    Nontrivial ((trivialDiscreteZeroSpectrum.{u, w} G).level 0).toBased.carrier :=
  inferInstanceAs (Nontrivial (ULift.{w} Bool))

/-- `trivialDiscreteZeroSpectrum G` is not a genuine `G`-`Ω`-spectrum whenever `G` admits a
nontrivial `1`-dimensional orthogonal representation `W` (`W.dim = 1` and `∃ g : G, W.ρ g ≠ 1`). -/
theorem not_isGenuineOmegaSpectrum_trivialDiscrete
    {G : Type u} [Group G] (W : OrthogonalRep G)
    (hdim : W.dim = 1) (hnt : ∃ g : G, W.ρ g ≠ 1) :
    ¬ (trivialDiscreteZeroSpectrum.{u, w} G).IsGenuineOmegaSpectrum := by
  refine not_isGenuineOmegaSpectrum_of_trivialAction W hdim hnt
    (trivialDiscreteZeroSpectrum.{u, w} G)
    (fun g x ↦ trivialDiscreteZeroSpectrum_smul G 1 g x)
    (fun A x ↦ trivialDiscreteZeroSpectrum_orthAct_apply G 1 A x) fun hpc ↦ ?_
  let E0 := ((trivialDiscreteZeroSpectrum.{u, w} G).level 0).fixedPoints ⊤
  let x₀ : E0.carrier := ⟨ULift.up false, fun _ ↦ rfl⟩
  let x₁ : E0.carrier := ⟨ULift.up true, fun _ ↦ rfl⟩
  have hz : false = true := by
    obtain ⟨γ⟩ := hpc.joined x₀ x₁
    let p : unitInterval → Bool := fun t ↦ (γ t).1.down
    have hval : Continuous (fun q : E0.carrier ↦ q.1) :=
      @continuous_subtype_val ((trivialDiscreteZeroSpectrum.{u, w} G).level 0).toBased.carrier
        ((trivialDiscreteZeroSpectrum.{u, w} G).level 0).toBased.topologicalSpace _
    have hp : Continuous p := continuous_uliftDown.comp (hval.comp γ.continuous)
    have hconst : p 0 = p 1 :=
      hp.isConst_of_preconnectedSpace (0 : unitInterval) (1 : unitInterval)
    simp only [p, γ.source, γ.target] at hconst
    exact hconst
  exact Bool.false_ne_true hz

/-- `trivialDiscreteZeroSpectrum G` is not a genuine `G`-`Ω`-spectrum whenever `G` surjects onto
`Multiplicative (ZMod 2)`. -/
theorem not_isGenuineOmegaSpectrum_trivialDiscrete_of_surj
    {G : Type u} [Group G] (φ : G →* Multiplicative (ZMod 2))
    (hφ : Function.Surjective φ) :
    ¬ (trivialDiscreteZeroSpectrum.{u, w} G).IsGenuineOmegaSpectrum :=
  not_isGenuineOmegaSpectrum_trivialDiscrete (OrthogonalRep.zmod2SignRep.pullback φ) rfl
    (exists_pullback_zmod2SignRep_ne_one φ hφ)

end PaperLib.AlgebraicTopology
