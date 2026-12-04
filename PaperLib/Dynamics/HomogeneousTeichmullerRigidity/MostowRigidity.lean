module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicDeformation
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.FiniteVolume

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MostowPrasadProof
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

-- Required to unfold `TauCeti.MostowRigidity`, which is not `@[expose]` and lacks a constructor.
import all TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Mostow

/-!
# Mostow–Prasad Strong Rigidity for Finite-Volume Hyperbolic Manifolds

This pillar leaf module proves the canonical Mostow–Prasad strong rigidity theorem for complete
finite-volume hyperbolic manifolds of real dimension at least three under standard Lean axioms and
derives its
standard rigidity and hyperbolic-volume consequences:

1. **Mostow–Prasad Strong Rigidity Theorem** (`TauCeti.mostowPrasad_strongRigidity`; Mostow 1968,
   *Publ. Math. IHES* 34, 53–104; Prasad 1973, *Invent. Math.* 21, 255–286): every isomorphism
   `φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂` between complete finite-volume
   connected boundaryless hyperbolic manifolds of equal real dimension `≥ 3` is realized by a
   unique smooth Riemannian isometry `Φ : HyperbolicMetric.IsometryBetween g₁ g₂`.
2. **Standard rigidity and volume corollaries**:
   - uniqueness of realizing isometries and triviality of self-isometries inducing the identity on
     `π₁(M, x)`;
   - existence of smooth Riemannian isometries and `C^∞` diffeomorphisms from `π₁`-isomorphisms
     and from homotopy equivalences (`ContinuousMap.HomotopyEquiv`);
   - two-manifold closed-manifold Mostow strong rigidity and unconditional proofs of
     `TauCeti.IsMostowRigid` and `TauCeti.MostowRigidity`;
   - metric-independence of closed hyperbolic volumes `TauCeti.hypVolumeOfMetric` and
     `TauCeti.hypVolume` in dimension `≥ 3`, together with equality of Riemannian volume measures
     (for finite-volume hyperbolic manifolds) and total volumes (for closed hyperbolic manifolds)
     with isomorphic fundamental groups.

Base cases (under standard Lean axioms) (`ℍ³` isometries, 2D conformal rigidity) and sharpness
counterexamples
(dimension-$2$ Fricke–Teichmüller deformations and infinite-volume cyclic scaling groups in
`Isom(ℍⁿ)`) live in `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicDeformation`.

## Main declarations

- `TauCeti.mostowPrasad_strongRigidity`: Mostow–Prasad strong rigidity theorem for complete
  finite-volume hyperbolic manifolds of equal real dimension `≥ 3`.
- `TauCeti.mostowPrasad_rigidity_and_volume_corollaries`: cohesive corollary theorem exporting
  uniqueness of realizing isometries, existence of isometries and smooth diffeomorphisms from
  `π₁`-isomorphisms and homotopy equivalences, identity-action rigidity, closed-manifold Mostow
  strong rigidity, `TauCeti.IsMostowRigid`, `TauCeti.MostowRigidity`, metric-independence and
  topological invariance of closed hyperbolic volume, and finite-volume / closed Riemannian volume
  invariance under fundamental-group isomorphism.
-/

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

universe uE uH uM uE₁ uH₁ uM₁ uE₂ uH₂ uM₂

namespace TauCeti

/-! ### 1. Mostow–Prasad strong rigidity theorem -/

section MainTheorem

/-- **Mostow–Prasad Strong Rigidity Theorem** (Mostow 1968, *Quasi-conformal mappings in $n$-space
and the rigidity of hyperbolic space forms*, Publ. Math. IHES 34, 53–104; Prasad 1973, *Strong
rigidity of $\mathbb{Q}$-rank $1$ lattices*, Invent. Math. 21, 255–286). Let `(M₁, g₁)` and
`(M₂, g₂)` be connected, boundaryless, `T3Space`, `LindelofSpace`, complete finite-volume
hyperbolic manifolds of equal real dimension `≥ 3`. Then every group isomorphism
`φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂` is induced by a **unique** smooth
Riemannian isometry `Φ : HyperbolicMetric.IsometryBetween g₁ g₂`. -/
theorem mostowPrasad_strongRigidity
    {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁]
    {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
    [LindelofSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂]
    {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂]
    [LindelofSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    (hdim : 3 ≤ Module.finrank ℝ E₁) (heq : Module.finrank ℝ E₂ = Module.finrank ℝ E₁)
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁))
    (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (hfin₁ : g₁.HasFiniteVolume) (hfin₂ : g₂.HasFiniteVolume)
    (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂) :
    ∃! Φ : HyperbolicMetric.IsometryBetween g₁ g₂,
      HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ :=
  mostowPrasad_strongRigidity_proof hdim heq g₁ g₂ hfin₁ hfin₂ x₁ x₂ φ

end MainTheorem

/-! ### 2. Cohesive Mostow–Prasad rigidity and hyperbolic-volume corollaries -/

section MostowCorollaries

/-- **Cohesive Mostow–Prasad Rigidity and Hyperbolic-Volume Corollaries**:
1. **Uniqueness, isometry, diffeomorphism, and homotopy-equivalence rigidity** for complete
   finite-volume hyperbolic manifolds of equal real dimension `≥ 3`, together with identity-action
   rigidity for self-isometries inducing the identity on `π₁`.
2. **Closed-manifold Mostow strong rigidity** and unconditional proofs of `TauCeti.IsMostowRigid`
   and `TauCeti.MostowRigidity`.
3. **Hyperbolic volume rigidity**: metric-independence of `TauCeti.hypVolumeOfMetric`, topological
   invariance of `TauCeti.hypVolume`, equality of `riemannianVolume` for finite-volume hyperbolic
   manifolds with isomorphic `π₁`, and equality of `hypVolumeOfMetric` (total volume) for closed
   hyperbolic manifolds with isomorphic `π₁`. -/
theorem mostowPrasad_rigidity_and_volume_corollaries :
    (∀ {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
        {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
        {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
        [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
        [LindelofSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
        {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
        {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
        {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
        [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂]
        [LindelofSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂],
      3 ≤ Module.finrank ℝ E₁ → Module.finrank ℝ E₂ = Module.finrank ℝ E₁ →
      ∀ (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂)),
      g₁.HasFiniteVolume → g₂.HasFiniteVolume →
      (∀ {x₁ : M₁} {x₂ : M₂} {φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂}
          {Φ Ψ : HyperbolicMetric.IsometryBetween g₁ g₂},
        HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ →
        HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Ψ → Φ = Ψ) ∧
      (∀ {x₁ : M₁} {x₂ : M₂}, (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂) →
        Nonempty (HyperbolicMetric.IsometryBetween g₁ g₂) ∧
          Nonempty (Diffeomorph I₁ I₂ M₁ M₂ ∞)) ∧
      (ContinuousMap.HomotopyEquiv M₁ M₂ →
        Nonempty (HyperbolicMetric.IsometryBetween g₁ g₂))) ∧
    (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type uM} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
        [LindelofSpace M] [MeasurableSpace M] [BorelSpace M],
      3 ≤ Module.finrank ℝ E →
      ∀ (g : HyperbolicMetric (I := I) (M := M)), g.HasFiniteVolume →
      ∀ (x : M) (Φ : HyperbolicMetric.Isometry g g),
        HyperbolicMetric.InducesFundamentalGroupIso g g x x (MulEquiv.refl _) Φ →
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.metric.toRiemannianMetric⟩
        Φ = RiemannianIsometry.refl I M) ∧
    (∀ {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
        {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
        {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
        [CompactSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
        {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
        {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
        {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
        [CompactSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂],
      3 ≤ Module.finrank ℝ E₁ → Module.finrank ℝ E₂ = Module.finrank ℝ E₁ →
      ∀ (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
        (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂),
      ∃! Φ : HyperbolicMetric.IsometryBetween g₁ g₂,
        HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ) ∧
    (MostowRigidity.{uE, uH, uM} ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]
        [PreconnectedSpace M] [CompactSpace M] [BoundarylessManifold I M]
        [MeasurableSpace M] [BorelSpace M],
      3 ≤ Module.finrank ℝ E →
      (∀ g g' : HyperbolicMetric (I := I) (M := M),
        hypVolumeOfMetric (I := I) g = hypVolumeOfMetric (I := I) g') ∧
      (∀ (h : IsHyperbolic (I := I) (M := M)) (g : HyperbolicMetric (I := I) (M := M)),
        hypVolume (I := I) h = hypVolumeOfMetric (I := I) g)) ∧
    (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E H₁}
        {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
        [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
        [LindelofSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
        {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E H₂}
        {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
        [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂]
        [LindelofSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂],
      3 ≤ Module.finrank ℝ E →
      ∀ (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂)),
      g₁.HasFiniteVolume → g₂.HasFiniteVolume →
      ∀ {x₁ : M₁} {x₂ : M₂}, (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂) →
      (let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) :=
         ⟨g₁.metric.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I₁ x) :=
         IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
           (IB := I₁) (n := ∞) (F := E) (V := fun x : M₁ ↦ TangentSpace I₁ x)
       riemannianVolume I₁ M₁ univ) =
        (let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) :=
           ⟨g₂.metric.toRiemannianMetric⟩
         let _ : IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace I₂ y) :=
           IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
             (IB := I₂) (n := ∞) (F := E) (V := fun y : M₂ ↦ TangentSpace I₂ y)
         riemannianVolume I₂ M₂ univ)) ∧
    (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E H₁}
        {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
        [CompactSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
        [BoundarylessManifold I₁ M₁] [MeasurableSpace M₁] [BorelSpace M₁]
        {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E H₂}
        {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
        [CompactSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
        [BoundarylessManifold I₂ M₂] [MeasurableSpace M₂] [BorelSpace M₂],
      3 ≤ Module.finrank ℝ E →
      ∀ (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
        {x₁ : M₁} {x₂ : M₂}, (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂) →
      hypVolumeOfMetric (I := I₁) g₁ = hypVolumeOfMetric (I := I₂) g₂) := by
  have hisom : ∀ {E : Type uE} {H : Type uH} {M : Type uM}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M],
      IsMostowRigid (I := I) (M := M) :=
    fun {E H M _ _ _ _ I _ _ _ _} ↦ isMostowRigid_of fun hdim g g' ↦ by
      let _ : MeasurableSpace M := borel M
      have _ : BorelSpace M := ⟨rfl⟩
      obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
      obtain ⟨Φ, _, _⟩ := mostowPrasad_strongRigidity hdim rfl g g'
        g.hasFiniteVolume_of_compactSpace g'.hasFiniteVolume_of_compactSpace x x
        (MulEquiv.refl (FundamentalGroup M x))
      exact ⟨Φ⟩
  refine ⟨?_, ?_, ?_, ⟨fun {_ _ _ _ _ _ _ _ _ _ _ _ _} ↦ hisom, ?_⟩, ?_, ?_⟩
  · intro E₁ _ _ _ H₁ _ I₁ M₁ _ _ _ _ _ _ _ _ _ E₂ _ _ _ H₂ _ I₂ M₂ _ _ _ _ _ _ _ _ _
      hdim heq g₁ g₂ hfin₁ hfin₂
    refine ⟨fun {x₁ x₂ φ Φ Ψ} hΦ hΨ ↦ ?_, fun {x₁ x₂} φ ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := mostowPrasad_strongRigidity hdim heq g₁ g₂ hfin₁ hfin₂ x₁ x₂ φ
      exact (huniq Φ hΦ).trans (huniq Ψ hΨ).symm
    · obtain ⟨Φ, _, _⟩ := mostowPrasad_strongRigidity hdim heq g₁ g₂ hfin₁ hfin₂ x₁ x₂ φ
      let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
      exact ⟨⟨Φ⟩, ⟨Φ.toDiffeomorph⟩⟩
    · obtain ⟨x₁⟩ := ‹ConnectedSpace M₁›.toNonempty
      obtain ⟨Φ, _, _⟩ := mostowPrasad_strongRigidity hdim heq g₁ g₂ hfin₁ hfin₂ x₁ (e x₁)
        (e.fundamentalGroupMulEquiv x₁)
      exact ⟨Φ⟩
  · intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ hdim g hfin x Φ hΦ
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.metric.toRiemannianMetric⟩
    obtain ⟨_, _, huniq⟩ := mostowPrasad_strongRigidity hdim rfl g g hfin hfin x x (MulEquiv.refl _)
    exact (huniq Φ hΦ).trans
      (huniq (RiemannianIsometry.refl I M)
        (HyperbolicMetric.inducesFundamentalGroupIso_refl g x)).symm
  · intro E₁ _ _ _ H₁ _ I₁ M₁ _ _ _ _ _ _ _ E₂ _ _ _ H₂ _ I₂ M₂ _ _ _ _ _ _ _
      hdim heq g₁ g₂ x₁ x₂ φ
    let _ : MeasurableSpace M₁ := borel M₁; have _ : BorelSpace M₁ := ⟨rfl⟩
    let _ : MeasurableSpace M₂ := borel M₂; have _ : BorelSpace M₂ := ⟨rfl⟩
    exact mostowPrasad_strongRigidity hdim heq g₁ g₂
      g₁.hasFiniteVolume_of_compactSpace g₂.hasFiniteVolume_of_compactSpace x₁ x₂ φ
  · intro E H M _ _ _ _ I _ _ _ _ _ _ _ _ _ hdim
    exact ⟨fun g g' ↦ hypVolumeOfMetric_eq_of_mostow hdim (hisom (I := I) (M := M)) g g',
      fun h g ↦ hypVolume_eq_hypVolumeOfMetric hdim (hisom (I := I) (M := M)) h g⟩
  · intro E _ _ _ H₁ _ I₁ M₁ _ _ _ _ _ _ _ _ _ H₂ _ I₂ M₂ _ _ _ _ _ _ _ _ _
      hdim g₁ g₂ hfin₁ hfin₂ x₁ x₂ φ
    obtain ⟨Φ, _, _⟩ := mostowPrasad_strongRigidity hdim rfl g₁ g₂ hfin₁ hfin₂ x₁ x₂ φ
    let b₁ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
    let c₁ : IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I₁ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I₁) (n := ∞) (F := E) (V := fun x : M₁ ↦ TangentSpace I₁ x)
    let b₂ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
    let c₂ : IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace I₂ y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I₂) (n := ∞) (F := E) (V := fun y : M₂ ↦ TangentSpace I₂ y)
    have hmp := @RiemannianIsometry.measurePreserving_riemannianVolume E _ _ _
      H₁ _ I₁ M₁ _ _ _ b₁ H₂ _ I₂ M₂ _ _ _ b₂ _ _ _ _ c₁ c₂ _ _ Φ
    simpa only [preimage_univ] using hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  · intro E _ _ _ H₁ _ I₁ M₁ _ _ _ _ _ _ _ _ _ H₂ _ I₂ M₂ _ _ _ _ _ _ _ _ _
      hdim g₁ g₂ x₁ x₂ φ
    obtain ⟨Φ, _, _⟩ := mostowPrasad_strongRigidity hdim rfl g₁ g₂
      g₁.hasFiniteVolume_of_compactSpace g₂.hasFiniteVolume_of_compactSpace x₁ x₂ φ
    let b₁ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
    let c₁ : IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I₁ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I₁) (n := ∞) (F := E) (V := fun x : M₁ ↦ TangentSpace I₁ x)
    let b₂ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
    let c₂ : IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace I₂ y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I₂) (n := ∞) (F := E) (V := fun y : M₂ ↦ TangentSpace I₂ y)
    rw [hypVolumeOfMetric_def g₁, hypVolumeOfMetric_def g₂]
    exact @RiemannianIsometry.riemannianTotalVolume_eq E _ _ _ H₁ _ I₁ M₁ _ _ _ _ _ _
      b₁ c₁ H₂ _ I₂ M₂ _ _ _ _ _ _ b₂ c₂ Φ

end MostowCorollaries

end TauCeti
end
