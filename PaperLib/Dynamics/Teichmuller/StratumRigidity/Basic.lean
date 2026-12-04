module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi
public import PaperLib.Dynamics.Teichmuller.Cylinder.Basic
public import PaperLib.Dynamics.Teichmuller.Cylinder.Decomposition
public import PaperLib.Dynamics.Teichmuller.Cylinder.ParabolicTwist
public import PaperLib.Dynamics.Teichmuller.Cylinder.TorusWitness
public import PaperLib.Dynamics.Teichmuller.Cylinder.Uniqueness
public import PaperLib.Dynamics.Teichmuller.HolonomyField
public import PaperLib.Meta.Megatheorem

/-!
# Stratum Rigidity Properties, Scaling, and EMM Cylinder Deformations

Foundational infrastructure connecting `Dynamics.IsAbelianStratum` surface models and
`Dynamics.eskinMirzakhaniMohammadi_orbitClosure` to flat cylinders, Veech groups, and trace fields:

1. **Under standard Lean axioms, translation-surface scaling, $\mathrm{GL}_2^+(\mathbb{R})$
   realization, and symplectic
   Riemann bilinear area on Abelian strata**:
   - `Dynamics.scaleTranslationStructure` scales a marked translation structure by a positive real
     scalar $r > 0$, realizing linear deformation by $r \cdot I_2$ while preserving marked
     $C^1$-diffeomorphism equivalence.
   - `Dynamics.exists_gl2Pos_deform_of_stratum_actions` and
     `Dynamics.exists_gl2Pos_deform_of_isAbelianStratum` factor any
     $g \in \mathrm{GL}_2^+(\mathbb{R})$ as
     $(\sqrt{\det g} \cdot I_2) \cdot ((\sqrt{\det g})^{-1} g)$ to realize full
     $\mathrm{GL}_2^+(\mathbb{R})$ linear deformations up to marked $C^1$-diffeomorphism.
   - `Dynamics.exists_riemannBilinearArea_relPeriodGroup` proves unconditionally in Lean with
     standard axioms from
     the period-chart axioms of `Dynamics.IsAbelianStratum.surfaceModel` that for every point
     $x \in X$, the stratum area $A(x)$ equals `riemannBilinearArea Aper Bper` for symplectic period
     tuples `Aper, Bper : Fin g → ℂ` lying in `relPeriodGroup (α x)`.
2. **Canonical stratum-level Teichmüller rigidity predicates**:
   - `Dynamics.VeechDichotomyProperty` (Veech 1989): every lattice translation structure in the
     family is completely periodic, has a parabolic Veech-group stabilizer in every cylinder
     direction (whereby complete parabolicity follows under standard Lean axioms via
     `Dynamics.isCompletelyParabolic_of_isCompletelyPeriodic_of_parabolic_stabilizers`), and has
     finitely many Veech-group orbits of cylinder directions.
   - `Dynamics.CylinderOpenPersistenceProperty`: continuous persistence of flat cylinder areas in
     open neighborhoods on `unitAreaLocus A`.
   - `Dynamics.WrightCylinderDeformationProperty` (Wright 2015, Theorems 1.1 & 1.5, Lemma 8.6,
     Corollary 9.1): every immersed affine invariant submanifold
     $M \subseteq \mathrm{unitAreaLocus}\,A$ containing a non-Veech surface admits either a
     two-class cylinder vertical stretch family or a nonzero area-preserving real-rel cylinder
     height deformation inside $M$.
   - `Dynamics.MasurTransverseParabolicsProperty` (Masur 1982; Veech 1989): every completely
     parabolic surface in the family admits two transverse parabolic elements in its Veech group.
   - `Dynamics.McMullenSimpleHyperbolicProperty` (McMullen 2003, Theorems 9.4–9.5, Corollary 9.6):
     every surface in the family whose Veech group contains a hyperbolic element admits a finite
     non-degenerate generating tuple of `relPeriodGroup` on which every hyperbolic element acts by a
     rational matrix with simple eigenvalues $\lambda, \lambda^{-1}$.
   - `Dynamics.HubertLanneauTraceFieldProperty` (Hubert–Lanneau 2006, Theorem 1.1): every surface in
     the family with two transverse parabolic Veech-group elements has trace field generated over
     $\mathbb{Q}$ by an eigenvalue of a rational Thurston–Veech weighted intersection product.
3. **`@[megatheorem_corollary]` EMM + Wright orbit-closure deformation**:
   - `Dynamics.exists_cylinder_deformation_of_not_isVeechSurface` combines
     `Dynamics.eskinMirzakhaniMohammadi_orbitClosure` with
     `Dynamics.WrightCylinderDeformationProperty` on any `Dynamics.IsAbelianStratum` to produce a
     two-class cylinder stretch or real-rel cylinder deformation inside
     `closure (MulAction.orbit SL(2, ℝ) x)` whenever `¬ IsVeechSurface x`.

## Main declarations

- `Dynamics.matRealLM_eq_matTwoRealAct`, `Dynamics.isLinearlyDeformedBy_mul`,
  `Dynamics.scaleTranslationStructure`, `Dynamics.scaleTranslationStructure_isLinearlyDeformedBy`,
  `Dynamics.scaleTranslationStructure_isMarkedDiffeoEquiv`,
  `Dynamics.exists_gl2Pos_deform_of_stratum_actions`,
  `Dynamics.exists_gl2Pos_deform_of_isAbelianStratum`,
  `Dynamics.exists_riemannBilinearArea_relPeriodGroup`,
  `Dynamics.isVeechSurface_unitAreaLocus_iff`,
  `Dynamics.cylinderAreas_finite_posReal_smul_iff`,
  `Dynamics.isCompletelyParabolic_posReal_smul_iff`.
- `Dynamics.VeechDichotomyProperty`, `Dynamics.CylinderOpenPersistenceProperty`,
  `Dynamics.WrightCylinderDeformationProperty`, `Dynamics.MasurTransverseParabolicsProperty`,
  `Dynamics.McMullenSimpleHyperbolicProperty`, `Dynamics.HubertLanneauTraceFieldProperty`.
- `Dynamics.exists_cylinder_deformation_of_not_isVeechSurface`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Radial scaling, `GL₂⁺(ℝ)` deformations, and symplectic area on Abelian strata -/

section StratumScalingAndArea

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- `Dynamics.matRealLM` and `Dynamics.matTwoRealAct` agree identically on every matrix and complex
number. -/
theorem matRealLM_eq_matTwoRealAct (B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    matRealLM B z = matTwoRealAct B z := by
  apply Complex.ext <;> simp [matRealLM_re, matRealLM_im, matTwoRealAct_re, matTwoRealAct_im]

/-- Composition law for `TranslationStructure.IsLinearlyDeformedBy`. -/
theorem isLinearlyDeformedBy_mul {α₁ α₂ α₃ : TranslationStructure S₀ p₀ κ}
    {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : α₁.IsLinearlyDeformedBy B₁ α₂) (h₂ : α₂.IsLinearlyDeformedBy B₂ α₃) :
    α₁.IsLinearlyDeformedBy (B₂ * B₁) α₃ := fun x v ↦ by
  rw [h₂ x v, h₁ x v, Matrix.mulVec_mulVec]

/-- Positive-real radial scaling of a marked translation structure `α` by `r > 0`, obtained by
multiplying the holomorphic $1$-form `α.ω` by `(r : ℂ)` while keeping the complex atlas and Weil
divisor fixed. -/
def scaleTranslationStructure (α : TranslationStructure S₀ p₀ κ) (r : {r : ℝ // 0 < r}) :
    TranslationStructure S₀ p₀ κ :=
  have hrC : (r.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.2.ne'
  let η : TauCeti.RiemannSurface.OneForm (ComplexSurface α) := (r.1 : ℂ) • α.complexOneForm
  have hhol : ∀ x : ComplexSurface α, η.HolomorphicAt x := fun x ↦
    (α.complexOneForm_holomorphic x).const_smul (r.1 : ℂ)
  have hne : ∃ x : ComplexSurface α, η x ≠ 0 := by
    obtain ⟨x, hx⟩ := α.ne_zero
    exact ⟨toComplexSurface α x, smul_ne_zero hrC hx⟩
  have hdiv : η.divisor =
      ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint
        (toComplexSurface α (p₀ i)) := by
    have hmer : ∀ x : ComplexSurface α, α.complexOneForm.MeromorphicAt x := fun x ↦
      (α.complexOneForm_holomorphic x).meromorphicAt
    have hmer' : ∀ x : ComplexSurface α, η.MeromorphicAt x := fun x ↦ (hmer x).const_smul _
    have hEq : η.divisor = α.complexOneForm.divisor := by
      refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun x ↦ ?_
      rw [TauCeti.RiemannSurface.OneForm.coeff_divisor hmer' x,
        TauCeti.RiemannSurface.OneForm.coeff_divisor hmer x,
        TauCeti.RiemannSurface.OneForm.order_const_smul hrC]
    exact hEq.trans α.divisor_eq
  TranslationStructure.mk
    α.complexCharts
    α.isRiemannSurface
    α.contMDiff_id_toComplex
    α.contMDiff_id_fromComplex
    η
    hhol
    hne
    hdiv

/-- Positive-real scaling `Dynamics.scaleTranslationStructure α r` realizes the linear deformation
of `α` by the scalar matrix `r • 1`. -/
theorem scaleTranslationStructure_isLinearlyDeformedBy (α : TranslationStructure S₀ p₀ κ)
    (r : {r : ℝ // 0 < r}) :
    α.IsLinearlyDeformedBy ((r.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scaleTranslationStructure α r) := by
  intro x v
  have hcov : (scaleTranslationStructure α r).complexCovector x v =
      (r.1 : ℂ) * α.complexCovector x v := rfl
  ext i
  fin_cases i
  · change ((scaleTranslationStructure α r).complexCovector x v).re = _
    rw [hcov]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TranslationStructure.realCovector_zero]
  · change ((scaleTranslationStructure α r).complexCovector x v).im = _
    rw [hcov]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TranslationStructure.realCovector_one]

/-- Positive-real scaling preserves marked $C^1$-diffeomorphism equivalence. -/
theorem scaleTranslationStructure_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) (r : {r : ℝ // 0 < r}) :
    (scaleTranslationStructure α₁ r).IsMarkedDiffeoEquiv (scaleTranslationStructure α₂ r) := by
  obtain ⟨f, hfp, hfω⟩ := h
  refine ⟨f, hfp, fun x v ↦ ?_⟩
  rw [scaleTranslationStructure_isLinearlyDeformedBy α₂ r (f x),
    scaleTranslationStructure_isLinearlyDeformedBy α₁ r x, hfω x v]

/-- Given an $\mathrm{SL}_2(\mathbb{R})$- and $\mathbb{R}_{>0}$-equivariant moduli map
`α : X → TranslationStructure S₀ p₀ κ`, every positive-determinant matrix
$g \in \mathrm{GL}_2^+(\mathbb{R})$ and point $x \in X$ admit a stratum point $y \in X$ and a
marked translation structure $\beta$ linearly deformed from $\alpha(x)$ by $g$ and
marked-$C^1$-diffeomorphic to $\alpha(y)$. -/
theorem exists_gl2Pos_deform_of_stratum_actions {X : Type*}
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (α : X → TranslationStructure S₀ p₀ κ)
    (hsl2 : ∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy B.1 β ∧ (α (B • x)).IsMarkedDiffeoEquiv β)
    (hpos : ∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
      (α (r • x)).IsMarkedDiffeoEquiv β)
    (x : X) {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det) :
    ∃ (y : X) (β : TranslationStructure S₀ p₀ κ),
      (α x).IsLinearlyDeformedBy g β ∧ (α y).IsMarkedDiffeoEquiv β := by
  let r : {r : ℝ // 0 < r} := ⟨Real.sqrt g.det, Real.sqrt_pos.mpr hg⟩
  let g₀ : SL(2, ℝ) := ⟨r.1⁻¹ • g, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']⟩
  have hfac : (r.1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * g₀.1 = g := by
    change (r.1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (r.1⁻¹ • g) = g
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul]
  obtain ⟨β₀, hβ₀_def, hβ₀_eq⟩ := hsl2 g₀ x
  obtain ⟨β₁, hβ₁_def, hβ₁_eq⟩ := hpos r (g₀ • x)
  let β : TranslationStructure S₀ p₀ κ := scaleTranslationStructure β₀ r
  have hβ_def : (α x).IsLinearlyDeformedBy g β := by
    rw [← hfac]
    exact isLinearlyDeformedBy_mul hβ₀_def (scaleTranslationStructure_isLinearlyDeformedBy β₀ r)
  have hβ₁_eq_scale : β₁.IsMarkedDiffeoEquiv (scaleTranslationStructure (α (g₀ • x)) r) := by
    refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1, fun _ ↦ rfl, fun z v ↦ ?_⟩
    change (scaleTranslationStructure (α (g₀ • x)) r).realCovector z
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z v) = β₁.realCovector z v
    rw [mfderiv_id, ContinuousLinearMap.id_apply,
      scaleTranslationStructure_isLinearlyDeformedBy (α (g₀ • x)) r z v, hβ₁_def z v]
  exact ⟨r • (g₀ • x), β, hβ_def,
    hβ₁_eq.trans (hβ₁_eq_scale.trans (scaleTranslationStructure_isMarkedDiffeoEquiv hβ₀_eq r))⟩

/-- Every canonical Abelian differential stratum (`Dynamics.IsAbelianStratum`) admits a finite-fiber
translation-surface moduli model supporting full $\mathrm{GL}_2^+(\mathbb{R})$ linear deformations
at every point. -/
theorem exists_gl2Pos_deform_of_isAbelianStratum (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : CompactSpace S₀)
      (_ : ConnectedSpace S₀) (_ : ChartedSpace ℂ S₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀) (p₀ : Fin m → S₀)
      (α : X → TranslationStructure S₀ p₀ κ),
      ∀ (x : X) (M : Matrix (Fin 2) (Fin 2) ℝ), 0 < M.det →
        ∃ (y : X) (β : TranslationStructure S₀ p₀ κ),
          (α x).IsLinearlyDeformedBy M β ∧ (α y).IsMarkedDiffeoEquiv β := by
  obtain ⟨S₀, hT, hT2, hComp, hConn, hCh, hMan, p₀, α, _, _, hsl2, hpos, _, _⟩ := hS.surfaceModel
  exact ⟨S₀, hT, hT2, hComp, hConn, hCh, hMan, p₀, α, fun x M hM ↦
    exists_gl2Pos_deform_of_stratum_actions α hsl2 hpos x hM⟩

/-- Equivalence between `Dynamics.IsVeechSurface` on `unitAreaLocus A` (under
`unitAreaSpecialLinearAct`) and `Dynamics.IsVeechSurface` on the ambient space `X`. -/
theorem isVeechSurface_unitAreaLocus_iff {X : Type*} [MulAction SL(2, ℝ) X]
    {A : X → ℝ} (hA_inv : ∀ (g : SL(2, ℝ)) (y : X), A (g • y) = A y)
    (x : unitAreaLocus A) :
    let instAct : MulAction SL(2, ℝ) (unitAreaLocus A) := unitAreaSpecialLinearAct A hA_inv
    @IsVeechSurface _ instAct x ↔ IsVeechSurface x.1 := by
  intro instAct
  have hstab : @MulAction.stabilizer SL(2, ℝ) _ _ instAct x =
      MulAction.stabilizer SL(2, ℝ) x.1 := by
    ext B; simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  simp only [@isVeechSurface_iff _ instAct, isVeechSurface_iff, hstab]

/-- Under $\mathbb{R}_{>0}$-equivariance of `α`, finiteness of `cylinderAreas` is invariant under
positive-real radial scaling `r • x`. -/
theorem cylinderAreas_finite_posReal_smul_iff {X : Type*} [MulAction {r : ℝ // 0 < r} X]
    (α : X → TranslationStructure S₀ p₀ κ)
    (hpos : ∀ (r : {r : ℝ // 0 < r}) (y : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α y).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
      (α (r • y)).IsMarkedDiffeoEquiv β)
    (r : {r : ℝ // 0 < r}) (x : X) :
    (cylinderAreas (α (r • x))).Finite ↔ (cylinderAreas (α x)).Finite := by
  obtain ⟨β, hdef, heq⟩ := hpos r x
  have hdet : 0 < ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact sq_pos_of_pos r.2
  rw [cylinderAreas_eq_of_isMarkedDiffeoEquiv heq, cylinderAreas_of_linearDeform hdet hdef]
  exact Set.finite_image_iff (mul_right_injective₀ hdet.ne').injOn

/-- Under $\mathbb{R}_{>0}$-equivariance of `α`, complete parabolicity `IsCompletelyParabolic` is
invariant under positive-real radial scaling `r • x`. -/
theorem isCompletelyParabolic_posReal_smul_iff {X : Type*} [MulAction {r : ℝ // 0 < r} X]
    (α : X → TranslationStructure S₀ p₀ κ)
    (hpos : ∀ (r : {r : ℝ // 0 < r}) (y : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α y).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
      (α (r • y)).IsMarkedDiffeoEquiv β)
    (r : {r : ℝ // 0 < r}) (x : X) :
    IsCompletelyParabolic (α (r • x)) ↔ IsCompletelyParabolic (α x) := by
  obtain ⟨β, hdef, heq⟩ := hpos r x
  have hdet : 0 < ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact sq_pos_of_pos r.2
  exact (isCompletelyParabolic_iff_of_isMarkedDiffeoEquiv heq).trans
    (isCompletelyParabolic_of_linearDeform hdet hdef).symm

/-- **Unconditional symplectic Riemann bilinear area in `relPeriodGroup`**: given any surface model
`α : X → TranslationStructure S₀ p₀ κ` satisfying the local period-chart and symplectic-area clause
of `Dynamics.IsAbelianStratum.surfaceModel`, for every `x : X` there exist symplectic period tuples
`Aper, Bper : Fin g → ℂ` with `Aper k ∈ relPeriodGroup (α x)` and `Bper k ∈ relPeriodGroup (α x)`
such that `A x = riemannBilinearArea Aper Bper`. -/
theorem exists_riemannBilinearArea_relPeriodGroup {g : ℕ} (hadm : IsAdmissibleAbelianStratum g κ)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    (A : X → ℝ) (α : X → TranslationStructure S₀ p₀ κ)
    (hcharts : ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
      ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
        (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
        (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
        IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
        (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
        (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
        ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
            (β y).pathPeriod (γ j)) ∧
          let q := periodSpaceToComplex (abelianPeriodDim g m)
            ((P.map (Int.castRingHom ℝ)).1.mulVec (e y).1,
              (P.map (Int.castRingHom ℝ)).1.mulVec (e y).2)
          A y = riemannBilinearArea
            (fun k : Fin g ↦ q ⟨k.1, by
              have := hadm.2.1; have := abelianPeriodDim_def g m; omega⟩)
            (fun k : Fin g ↦ q ⟨g + k.1, by
              have := hadm.2.1; have := abelianPeriodDim_def g m; omega⟩))
    (x : X) :
    ∃ Aper Bper : Fin g → ℂ,
      (∀ k, Aper k ∈ relPeriodGroup (α x)) ∧
      (∀ k, Bper k ∈ relPeriodGroup (α x)) ∧
      A x = riemannBilinearArea Aper Bper := by
  let d := abelianPeriodDim g m
  let e := chartAt (PeriodSpace d) x
  obtain ⟨U, β, γ, P, _, hxU, _, _, hβ_eq, hγ, hper⟩ :=
    hcharts e (chart_mem_atlas _ x) x (mem_chart_source _ x)
  obtain ⟨hper_x, harea_x⟩ := hper ⟨x, hxU⟩
  have hrel_eq : relPeriodGroup (β ⟨x, hxU⟩) = relPeriodGroup (α x) :=
    relPeriodGroup_eq_of_isMarkedDiffeoEquiv (hβ_eq ⟨x, hxU⟩)
  have hex_mem : ∀ j : Fin d, periodSpaceToComplex d (e x) j ∈ relPeriodGroup (α x) := fun j ↦ by
    obtain ⟨hγ_cd, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := hγ j
    let γp : Path (p₀ i₀) (p₀ i₁) :=
      ⟨⟨fun t : unitInterval ↦ γ j t, hγ_cd.continuous.comp continuous_subtype_val⟩,
        hi₀.symm, hi₁.symm⟩
    rw [hper_x j, ← hrel_eq,
      ← translationPathPeriod_eq_pathPeriod (β ⟨x, hxU⟩) hγ_cd γp fun _ ↦ rfl]
    exact translationPathPeriod_mem_relPeriodGroup (β ⟨x, hxU⟩) γp
  let q : Fin d → ℂ := periodSpaceToComplex d
    ((P.map (Int.castRingHom ℝ)).1.mulVec (e x).1, (P.map (Int.castRingHom ℝ)).1.mulVec (e x).2)
  have hq_mem : ∀ i : Fin d, q i ∈ relPeriodGroup (α x) := fun i ↦ by
    have hq_sum : q i = ∑ j : Fin d, P.1 i j • periodSpaceToComplex d (e x) j := by
      apply Complex.ext
      · simp only [q, periodSpaceToComplex_apply, Matrix.mulVec, dotProduct, Complex.re_sum,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_zero, mul_one, sub_zero,
          add_zero, zero_mul, Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom,
          zsmul_eq_mul]
        rfl
      · simp only [q, periodSpaceToComplex_apply, Matrix.mulVec, dotProduct, Complex.im_sum,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
          Complex.I_re, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero,
          zero_add, zero_mul, Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom,
          zsmul_eq_mul]
        rfl
    rw [hq_sum]
    exact (relPeriodGroup (α x)).sum_mem fun j _ ↦ (relPeriodGroup (α x)).zsmul_mem (hex_mem j) _
  have hd_eq : d = 2 * g + m - 1 := abelianPeriodDim_def g m
  exact ⟨fun k ↦ q ⟨k.1, by have := hadm.2.1; omega⟩,
    fun k ↦ q ⟨g + k.1, by have := hadm.2.1; omega⟩,
    fun k ↦ hq_mem _, fun k ↦ hq_mem _, harea_x⟩

end StratumScalingAndArea

/-! ### 2. Canonical Stratum-Level Teichmüller Rigidity Predicates -/

section RigidityPredicates

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **Veech's Dichotomy and Cusp-Finiteness Property** (Veech 1989, *Invent. Math.* 97, 553–583,
Theorems 1.1 & 1.4): on a family `α : X → TranslationStructure S₀ p₀ κ` of marked translation
structures, every lattice surface (`IsVeechTranslation (α x)`) is completely periodic, has a
parabolic Veech-group stabilizer in every cylinder direction, and has finitely many Veech-group
orbits of cylinder directions. -/
def VeechDichotomyProperty {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ x : X, IsVeechTranslation (α x) →
    IsCompletelyPeriodic (α x) ∧
    (∀ θ : ℝ, HasCylinderInDirection (α x) θ →
      ∃ B ∈ translationVeechGroup (α x), IsParabolicSL2 B ∧
        IsParallelAngle (linearDeformAngle B.1 θ) θ) ∧
    (∃ F : Finset ℝ, ∀ θ : ℝ, HasCylinderInDirection (α x) θ →
      ∃ B ∈ translationVeechGroup (α x), ∃ θ₀ ∈ F,
        IsParallelAngle (linearDeformAngle B.1 θ) θ₀)

/-- Definitional unfolding of `Dynamics.VeechDichotomyProperty`. -/
lemma veechDichotomyProperty_def {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) :
    VeechDichotomyProperty α = (∀ x : X, IsVeechTranslation (α x) →
      IsCompletelyPeriodic (α x) ∧
      (∀ θ : ℝ, HasCylinderInDirection (α x) θ →
        ∃ B ∈ translationVeechGroup (α x), IsParabolicSL2 B ∧
          IsParallelAngle (linearDeformAngle B.1 θ) θ) ∧
      (∃ F : Finset ℝ, ∀ θ : ℝ, HasCylinderInDirection (α x) θ →
        ∃ B ∈ translationVeechGroup (α x), ∃ θ₀ ∈ F,
          IsParallelAngle (linearDeformAngle B.1 θ) θ₀)) := rfl

/-- Logical characterization of `Dynamics.VeechDichotomyProperty`. -/
@[simp, grind =] lemma veechDichotomyProperty_iff {X : Type*}
    {α : X → TranslationStructure S₀ p₀ κ} :
    VeechDichotomyProperty α ↔ ∀ x : X, IsVeechTranslation (α x) →
      IsCompletelyPeriodic (α x) ∧
      (∀ θ : ℝ, HasCylinderInDirection (α x) θ →
        ∃ B ∈ translationVeechGroup (α x), IsParabolicSL2 B ∧
          IsParallelAngle (linearDeformAngle B.1 θ) θ) ∧
      (∃ F : Finset ℝ, ∀ θ : ℝ, HasCylinderInDirection (α x) θ →
        ∃ B ∈ translationVeechGroup (α x), ∃ θ₀ ∈ F,
          IsParallelAngle (linearDeformAngle B.1 θ) θ₀) := Iff.rfl

/-- **Open Persistence of Flat Cylinder Areas**: on the unit-area locus `unitAreaLocus A`, every
flat cylinder area `a ∈ cylinderAreas (α y.1)` persists continuously to nearby unit-area surfaces
in `𝓝 y`. -/
def CylinderOpenPersistenceProperty {X : Type*} [TopologicalSpace X] (A : X → ℝ)
    (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ (y : unitAreaLocus A) (a : ℝ), a ∈ cylinderAreas (α y.1) → ∀ δ > 0,
    ∀ᶠ z : unitAreaLocus A in 𝓝 y, ∃ a' ∈ cylinderAreas (α z.1), 0 < a' ∧ |a' - a| < δ

/-- Definitional unfolding of `Dynamics.CylinderOpenPersistenceProperty`. -/
lemma cylinderOpenPersistenceProperty_def {X : Type*} [TopologicalSpace X] (A : X → ℝ)
    (α : X → TranslationStructure S₀ p₀ κ) :
    CylinderOpenPersistenceProperty A α =
      (∀ (y : unitAreaLocus A) (a : ℝ), a ∈ cylinderAreas (α y.1) → ∀ δ > 0,
        ∀ᶠ z : unitAreaLocus A in 𝓝 y, ∃ a' ∈ cylinderAreas (α z.1), 0 < a' ∧ |a' - a| < δ) := rfl

/-- Logical characterization of `Dynamics.CylinderOpenPersistenceProperty`. -/
@[simp, grind =] lemma cylinderOpenPersistenceProperty_iff {X : Type*} [TopologicalSpace X]
    {A : X → ℝ} {α : X → TranslationStructure S₀ p₀ κ} :
    CylinderOpenPersistenceProperty A α ↔
      ∀ (y : unitAreaLocus A) (a : ℝ), a ∈ cylinderAreas (α y.1) → ∀ δ > 0,
        ∀ᶠ z : unitAreaLocus A in 𝓝 y, ∃ a' ∈ cylinderAreas (α z.1), 0 < a' ∧ |a' - a| < δ :=
  Iff.rfl

/-- **Wright's Cylinder Deformation Dichotomy** (Wright 2015, *Acta Math.* 214, 159–209, Theorems
1.1 & 1.5, Lemma 8.6, Corollary 9.1): on a stratum `X` of period dimension `d`, every immersed
affine invariant submanifold `M ⊆ unitAreaLocus A` containing a non-Veech surface `x` (`¬
IsVeechSurface x.1`) admits inside `M` either:
1. a two-class cylinder vertical stretch family (`rk M ≥ 2`), or
2. a horizontally periodic surface with a nonzero area-preserving real-rel height deformation
   (`rk M = 1`, `rel M ≥ 1`). -/
def WrightCylinderDeformationProperty (d : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ (M : Set (unitAreaLocus A)), IsAffineInvariantSubmanifold d A M →
    ∀ x ∈ M, ¬ IsVeechSurface x.1 →
      (∃ (aC aD aRest cArea : ℝ) (flow : ℝ → ℝ → X),
        0 < aC ∧ 0 < aD ∧ aC + aD + aRest = 1 ∧ 0 < cArea ∧ cArea ≤ aC ∧
        (∀ t s : ℝ, 0 < t → 0 < s →
          A (flow t s) = Real.exp (-t) * aC + Real.exp s * aD + aRest) ∧
        (∀ (t s : ℝ), 0 < t → 0 < s → ∀ hunit : A (flow t s) = 1,
          (⟨flow t s, hunit⟩ : unitAreaLocus A) ∈ M) ∧
        (∀ t s : ℝ, 0 < t → 0 < s →
          ∃ C : FlatCylinder (α (flow t s)), C.area = Real.exp (-t) * cArea)) ∨
      (∃ (n : ℕ) (c h v : Fin n → ℝ) (relPath : ℝ → unitAreaLocus A),
        (∀ j, 0 < c j) ∧ (∀ j, 0 < h j) ∧ (∑ j, c j * h j = 1) ∧
        (∑ j, c j * v j = 0) ∧ (∃ j, v j ≠ 0) ∧
        (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) → relPath t ∈ M) ∧
        (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) →
          ∀ j : Fin n, ∃ C : FlatCylinder (α (relPath t).1), C.area = c j * (h j + t * v j)))

/-- Definitional unfolding of `Dynamics.WrightCylinderDeformationProperty`. -/
lemma wrightCylinderDeformationProperty_def (d : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) (α : X → TranslationStructure S₀ p₀ κ) :
    WrightCylinderDeformationProperty d A α =
      (∀ (M : Set (unitAreaLocus A)), IsAffineInvariantSubmanifold d A M →
        ∀ x ∈ M, ¬ IsVeechSurface x.1 →
          (∃ (aC aD aRest cArea : ℝ) (flow : ℝ → ℝ → X),
            0 < aC ∧ 0 < aD ∧ aC + aD + aRest = 1 ∧ 0 < cArea ∧ cArea ≤ aC ∧
            (∀ t s : ℝ, 0 < t → 0 < s →
              A (flow t s) = Real.exp (-t) * aC + Real.exp s * aD + aRest) ∧
            (∀ (t s : ℝ), 0 < t → 0 < s → ∀ hunit : A (flow t s) = 1,
              (⟨flow t s, hunit⟩ : unitAreaLocus A) ∈ M) ∧
            (∀ t s : ℝ, 0 < t → 0 < s →
              ∃ C : FlatCylinder (α (flow t s)), C.area = Real.exp (-t) * cArea)) ∨
          (∃ (n : ℕ) (c h v : Fin n → ℝ) (relPath : ℝ → unitAreaLocus A),
            (∀ j, 0 < c j) ∧ (∀ j, 0 < h j) ∧ (∑ j, c j * h j = 1) ∧
            (∑ j, c j * v j = 0) ∧ (∃ j, v j ≠ 0) ∧
            (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) → relPath t ∈ M) ∧
            (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) →
              ∀ j : Fin n, ∃ C : FlatCylinder (α (relPath t).1),
                C.area = c j * (h j + t * v j)))) := rfl

/-- Logical characterization of `Dynamics.WrightCylinderDeformationProperty`. -/
@[simp, grind =] lemma wrightCylinderDeformationProperty_iff {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} {α : X → TranslationStructure S₀ p₀ κ} :
    WrightCylinderDeformationProperty d A α ↔
      ∀ (M : Set (unitAreaLocus A)), IsAffineInvariantSubmanifold d A M →
        ∀ x ∈ M, ¬ IsVeechSurface x.1 →
          (∃ (aC aD aRest cArea : ℝ) (flow : ℝ → ℝ → X),
            0 < aC ∧ 0 < aD ∧ aC + aD + aRest = 1 ∧ 0 < cArea ∧ cArea ≤ aC ∧
            (∀ t s : ℝ, 0 < t → 0 < s →
              A (flow t s) = Real.exp (-t) * aC + Real.exp s * aD + aRest) ∧
            (∀ (t s : ℝ), 0 < t → 0 < s → ∀ hunit : A (flow t s) = 1,
              (⟨flow t s, hunit⟩ : unitAreaLocus A) ∈ M) ∧
            (∀ t s : ℝ, 0 < t → 0 < s →
              ∃ C : FlatCylinder (α (flow t s)), C.area = Real.exp (-t) * cArea)) ∨
          (∃ (n : ℕ) (c h v : Fin n → ℝ) (relPath : ℝ → unitAreaLocus A),
            (∀ j, 0 < c j) ∧ (∀ j, 0 < h j) ∧ (∑ j, c j * h j = 1) ∧
            (∑ j, c j * v j = 0) ∧ (∃ j, v j ≠ 0) ∧
            (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) → relPath t ∈ M) ∧
            (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) →
              ∀ j : Fin n, ∃ C : FlatCylinder (α (relPath t).1),
                C.area = c j * (h j + t * v j))) := Iff.rfl

/-- **Masur–Veech Transverse Parabolic Twist Property** (Masur 1982, *Ergodic Theory Dynam. Systems*
2, 69–79; Veech 1989, *Invent. Math.* 97, Proposition 2.4): every completely parabolic translation
structure in the family `α` carries at least two non-parallel periodic cylinder directions whose
commensurable moduli yield two transverse parabolic elements in `translationVeechGroup (α x)`. -/
def MasurTransverseParabolicsProperty {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ x : X, IsCompletelyParabolic (α x) →
    ∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧ q ∈ translationVeechGroup (α x) ∧
      AreTransverseParabolicsSL2 p q

/-- Definitional unfolding of `Dynamics.MasurTransverseParabolicsProperty`. -/
lemma masurTransverseParabolicsProperty_def {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) :
    MasurTransverseParabolicsProperty α =
      (∀ x : X, IsCompletelyParabolic (α x) →
        ∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧ q ∈ translationVeechGroup (α x) ∧
          AreTransverseParabolicsSL2 p q) := rfl

/-- Logical characterization of `Dynamics.MasurTransverseParabolicsProperty`. -/
@[simp, grind =] lemma masurTransverseParabolicsProperty_iff {X : Type*}
    {α : X → TranslationStructure S₀ p₀ κ} :
    MasurTransverseParabolicsProperty α ↔
      ∀ x : X, IsCompletelyParabolic (α x) →
        ∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧ q ∈ translationVeechGroup (α x) ∧
          AreTransverseParabolicsSL2 p q := Iff.rfl

/-- **McMullen's Simple-Hyperbolic Homology Action Property** (McMullen 2003, *J. Amer. Math. Soc.*
16, 857–885, Theorems 9.4–9.5 & Corollary 9.6): every translation structure in the family `α` whose
Veech group contains a hyperbolic element has `relPeriodGroup (α x)` generated by a finite
non-degenerate tuple `v : Fin d → ℂ` on which every hyperbolic `B ∈ translationVeechGroup (α x)`
acts by a rational matrix `M : Matrix (Fin d) (Fin d) ℚ` whose eigenvalues `lam` and `lam⁻¹` are
simple (`finrank ker = 1`). -/
def McMullenSimpleHyperbolicProperty {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ x : X, (∃ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B) →
    ∃ (d : ℕ) (v : Fin d → ℂ),
      relPeriodGroup (α x) = AddSubgroup.closure (Set.range v) ∧
      (∃ j₁ j₂ : Fin d, (v j₁).re * (v j₂).im - (v j₁).im * (v j₂).re ≠ 0) ∧
      ∀ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B →
        ∃ (M : Matrix (Fin d) (Fin d) ℚ) (lam : ℝ),
          (∀ j, matTwoRealAct B.1 (v j) = ∑ k, (M j k : ℝ) • v k) ∧
          1 < |lam| ∧ lam + lam⁻¹ = Matrix.trace B.1 ∧
          Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
            (M.map (Rat.castHom ℝ) - lam • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1 ∧
          Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
            (M.map (Rat.castHom ℝ) - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1

/-- Definitional unfolding of `Dynamics.McMullenSimpleHyperbolicProperty`. -/
lemma mcMullenSimpleHyperbolicProperty_def {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) :
    McMullenSimpleHyperbolicProperty α =
      (∀ x : X, (∃ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B) →
        ∃ (d : ℕ) (v : Fin d → ℂ),
          relPeriodGroup (α x) = AddSubgroup.closure (Set.range v) ∧
          (∃ j₁ j₂ : Fin d, (v j₁).re * (v j₂).im - (v j₁).im * (v j₂).re ≠ 0) ∧
          ∀ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B →
            ∃ (M : Matrix (Fin d) (Fin d) ℚ) (lam : ℝ),
              (∀ j, matTwoRealAct B.1 (v j) = ∑ k, (M j k : ℝ) • v k) ∧
              1 < |lam| ∧ lam + lam⁻¹ = Matrix.trace B.1 ∧
              Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
                (M.map (Rat.castHom ℝ) - lam • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1 ∧
              Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
                (M.map (Rat.castHom ℝ) - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1) := rfl

/-- Logical characterization of `Dynamics.McMullenSimpleHyperbolicProperty`. -/
@[simp, grind =] lemma mcMullenSimpleHyperbolicProperty_iff {X : Type*}
    {α : X → TranslationStructure S₀ p₀ κ} :
    McMullenSimpleHyperbolicProperty α ↔
      ∀ x : X, (∃ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B) →
        ∃ (d : ℕ) (v : Fin d → ℂ),
          relPeriodGroup (α x) = AddSubgroup.closure (Set.range v) ∧
          (∃ j₁ j₂ : Fin d, (v j₁).re * (v j₂).im - (v j₁).im * (v j₂).re ≠ 0) ∧
          ∀ B ∈ translationVeechGroup (α x), IsHyperbolicSL2 B →
            ∃ (M : Matrix (Fin d) (Fin d) ℚ) (lam : ℝ),
              (∀ j, matTwoRealAct B.1 (v j) = ∑ k, (M j k : ℝ) • v k) ∧
              1 < |lam| ∧ lam + lam⁻¹ = Matrix.trace B.1 ∧
              Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
                (M.map (Rat.castHom ℝ) - lam • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1 ∧
              Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
                (M.map (Rat.castHom ℝ) - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))) = 1 := Iff.rfl

/-- **Hubert–Lanneau Thurston–Veech Trace-Field Property** (Hubert–Lanneau 2006, *Comment. Math.
Helv.* 81, 1–16, Theorem 1.1; Thurston 1988): every translation structure in the family `α` whose
Veech group contains two transverse parabolic elements has
`traceField (translationVeechGroup (α x))` contained in $\mathbb{Q}(\mu)$ for an eigenvalue $\mu$
of a rational Thurston–Veech weighted intersection product `diag(q₁) I diag(q₂) Iᵀ` (`q₁ ≥ 0`). -/
def HubertLanneauTraceFieldProperty {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ x : X, (∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧ q ∈ translationVeechGroup (α x) ∧
      AreTransverseParabolicsSL2 p q) →
    ∃ (k₁ k₂ : ℕ) (q₁ : Fin k₁ → ℚ) (q₂ : Fin k₂ → ℚ)
      (I_mat : Matrix (Fin k₁) (Fin k₂) ℚ) (eig : ℝ) (ev : Fin k₁ → ℝ),
      (∀ i, 0 ≤ q₁ i) ∧ ev ≠ 0 ∧
      ((Matrix.diagonal q₁ * I_mat * Matrix.diagonal q₂ * I_matᵀ).map
        (algebraMap ℚ ℝ)).mulVec ev = eig • ev ∧
      traceField (translationVeechGroup (α x)) ≤ Subfield.closure ({eig} : Set ℝ)

/-- Definitional unfolding of `Dynamics.HubertLanneauTraceFieldProperty`. -/
lemma hubertLanneauTraceFieldProperty_def {X : Type*} (α : X → TranslationStructure S₀ p₀ κ) :
    HubertLanneauTraceFieldProperty α =
      (∀ x : X, (∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧
          q ∈ translationVeechGroup (α x) ∧ AreTransverseParabolicsSL2 p q) →
        ∃ (k₁ k₂ : ℕ) (q₁ : Fin k₁ → ℚ) (q₂ : Fin k₂ → ℚ)
          (I_mat : Matrix (Fin k₁) (Fin k₂) ℚ) (eig : ℝ) (ev : Fin k₁ → ℝ),
          (∀ i, 0 ≤ q₁ i) ∧ ev ≠ 0 ∧
          ((Matrix.diagonal q₁ * I_mat * Matrix.diagonal q₂ * I_matᵀ).map
            (algebraMap ℚ ℝ)).mulVec ev = eig • ev ∧
          traceField (translationVeechGroup (α x)) ≤ Subfield.closure ({eig} : Set ℝ)) := rfl

/-- Logical characterization of `Dynamics.HubertLanneauTraceFieldProperty`. -/
@[simp, grind =] lemma hubertLanneauTraceFieldProperty_iff {X : Type*}
    {α : X → TranslationStructure S₀ p₀ κ} :
    HubertLanneauTraceFieldProperty α ↔
      ∀ x : X, (∃ p q : SL(2, ℝ), p ∈ translationVeechGroup (α x) ∧
          q ∈ translationVeechGroup (α x) ∧ AreTransverseParabolicsSL2 p q) →
        ∃ (k₁ k₂ : ℕ) (q₁ : Fin k₁ → ℚ) (q₂ : Fin k₂ → ℚ)
          (I_mat : Matrix (Fin k₁) (Fin k₂) ℚ) (eig : ℝ) (ev : Fin k₁ → ℝ),
          (∀ i, 0 ≤ q₁ i) ∧ ev ≠ 0 ∧
          ((Matrix.diagonal q₁ * I_mat * Matrix.diagonal q₂ * I_matᵀ).map
            (algebraMap ℚ ℝ)).mulVec ev = eig • ev ∧
          traceField (translationVeechGroup (α x)) ≤ Subfield.closure ({eig} : Set ℝ) := Iff.rfl

end RigidityPredicates

/-! ### 3. `@[megatheorem_corollary]` EMM Orbit-Closure + Wright Deformation Composition -/

section EMMWrightCorollary

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]

/-- **EMM + Wright Orbit-Closure Cylinder Deformation**: on any canonical Abelian differential
stratum (`IsAbelianStratum g κ A`) satisfying `Dynamics.WrightCylinderDeformationProperty`, for
every non-Veech unit-area surface `x : unitAreaLocus A`, applying the
Eskin–Mirzakhani–Mohammadi orbit-closure rigidity theorem
`Dynamics.eskinMirzakhaniMohammadi_orbitClosure` proves that `closure (MulAction.orbit SL(2, ℝ) x)`
is an immersed affine invariant submanifold containing `x`, and therefore admits either a two-class
cylinder vertical stretch family or a nonzero area-preserving real-rel cylinder height deformation
inside `closure (MulAction.orbit SL(2, ℝ) x)`. -/
@[megatheorem_corollary]
theorem exists_cylinder_deformation_of_not_isVeechSurface (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A]
    {p₀ : Fin m → S₀} (α : X → TranslationStructure S₀ p₀ κ)
    (hwright : WrightCylinderDeformationProperty (abelianPeriodDim g m) A α)
    (x : unitAreaLocus A) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ¬ IsVeechSurface x →
      (∃ (aC aD aRest cArea : ℝ) (flow : ℝ → ℝ → X),
        0 < aC ∧ 0 < aD ∧ aC + aD + aRest = 1 ∧ 0 < cArea ∧ cArea ≤ aC ∧
        (∀ t s : ℝ, 0 < t → 0 < s →
          A (flow t s) = Real.exp (-t) * aC + Real.exp s * aD + aRest) ∧
        (∀ (t s : ℝ), 0 < t → 0 < s → ∀ hunit : A (flow t s) = 1,
          (⟨flow t s, hunit⟩ : unitAreaLocus A) ∈ closure (MulAction.orbit SL(2, ℝ) x)) ∧
        (∀ t s : ℝ, 0 < t → 0 < s →
          ∃ C : FlatCylinder (α (flow t s)), C.area = Real.exp (-t) * cArea)) ∨
      (∃ (n : ℕ) (c h v : Fin n → ℝ) (relPath : ℝ → unitAreaLocus A),
        (∀ j, 0 < c j) ∧ (∀ j, 0 < h j) ∧ (∑ j, c j * h j = 1) ∧
        (∑ j, c j * v j = 0) ∧ (∃ j, v j ≠ 0) ∧
        (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) →
          relPath t ∈ closure (MulAction.orbit SL(2, ℝ) x)) ∧
        (∀ t : ℝ, 0 < t → (∀ j, 0 < h j + t * v j) →
          ∀ j : Fin n, ∃ C : FlatCylinder (α (relPath t).1), C.area = c j * (h j + t * v j))) := by
  intro _ hnotV
  have haff : IsAffineInvariantSubmanifold (abelianPeriodDim g m) A
      (closure (MulAction.orbit SL(2, ℝ) x)) :=
    (eskinMirzakhaniMohammadi_orbitClosure g κ A x).2.1
  have hx_mem : x ∈ closure (MulAction.orbit SL(2, ℝ) x) :=
    subset_closure ⟨1, one_smul _ x⟩
  have hnotV_base : ¬ IsVeechSurface x.1 := fun hV ↦
    hnotV ((isVeechSurface_unitAreaLocus_iff hS.periodManifold.area_sl2_invariant x).mpr hV)
  exact hwright (closure (MulAction.orbit SL(2, ℝ) x)) haff x hx_mem hnotV_base

end EMMWrightCorollary

end Dynamics
end
