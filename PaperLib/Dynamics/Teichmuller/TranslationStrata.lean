module

public import PaperLib.Dynamics.Teichmuller.Cylinder.Decomposition
public import PaperLib.Dynamics.Teichmuller.QuadraticDifferential
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi
import PaperLib.Dynamics.Teichmuller.TeichmullerRigidityCorollaries
import PaperLib.Dynamics.Teichmuller.Cylinder.TorusWitness
import PaperLib.Meta.Megatheorem

/-!
# Abelian and Quadratic Strata, Saddle Connections, $\mathrm{Rel}$ Flows, and Veech Groups

Flat-geometric, homological, and dynamical bridges between marked translation and half-translation
structures, flat saddle-connection paths and holonomies, the kernel-foliation $\mathrm{Rel}$
subspace and its intertwining with $\mathrm{SL}_2(\mathbb{R})$ flows, and Veech-group conjugation
and affine orbit-closure rigidity (all non-corollary declarations proved under standard Lean
axioms):

1. **Quadratic stratum dimension, half-translation structures, and squaring**: `quadPeriodDim`,
   `finrank_antiInvariant_eq_quadPeriodDim`, `IsAdmissibleAbelianStratum.toQuadStratum`,
   `IsHalfTranslationPair`, `HalfTranslationStructure`,
   `TranslationStructure.toHalfTranslationStructure`,
   `nonempty_halfTranslationStructure_gaussianTorus`, `sphere_holomorphic_vs_pillowcase_stratum`.
2. **Flat saddle-connection paths and holonomy deformation**: `saddleConnectionVelocity`,
   `saddleConnectionHolonomy`, `IsSaddleConnectionPath`, `saddleConnectionReverse`, membership in
   `relPeriodGroup`, $\mathrm{GL}_2(\mathbb{R})$ and marked $C^1$-diffeomorphism equivariance, and
   positive/negative Gaussian torus sharpness witnesses.
3. **Kernel-foliation $\mathrm{Rel}$ subspace and $\mathrm{SL}_2(\mathbb{R})$ intertwining**:
   `absPeriodRestrict`, `relSubspace`, `relSubspaceLinearEquiv`, exact complex dimension $|V| - 1$
   (`finrank_relSubspace`), `relFlow` preserving `riemannBilinearArea`, and `periodMatAct`
   intertwining with `sl2Geodesic`, `sl2UpperHorocycle`, and `sl2LowerHorocycle` on `IsRealRel` and
   `IsImagRel`.
4. **Veech stabilizer conjugation, lattice invariance, and EMM orbit-closure bridge**:
   `translationVeechGroup_of_glPos_linearDeform`,
   `stabilizer_unitAreaTorusStratum_one`, `isVeechSurface_unitAreaTorusStratum`, and
   `@[megatheorem_corollary]` `veech_and_emm_orbitClosure_stratum` (uniqueness and ergodicity of
   the canonical affine invariant probability measure on the orbit closure).

## Main declarations

- `Dynamics.quadPeriodDim`, `Dynamics.finrank_antiInvariant_eq_quadPeriodDim`,
  `Dynamics.IsAdmissibleAbelianStratum.toQuadStratum`, `Dynamics.IsHalfTranslationPair`,
  `Dynamics.HalfTranslationStructure`, `Dynamics.TranslationStructure.toHalfTranslationStructure`,
  `Dynamics.nonempty_halfTranslationStructure_gaussianTorus`,
  `Dynamics.sphere_holomorphic_vs_pillowcase_stratum`
- `Dynamics.saddleConnectionVelocity`, `Dynamics.saddleConnectionHolonomy`,
  `Dynamics.IsSaddleConnectionPath`, `Dynamics.saddleConnectionReverse`,
  `Dynamics.saddleConnectionHolonomy_mem_relPeriodGroup`,
  `Dynamics.isSaddleConnectionPath_of_linearDeform_iff`,
  `Dynamics.isSaddleConnectionPath_gaussianTorusHorizPath`,
  `Dynamics.not_isSaddleConnectionPath_const`,
  `Dynamics.not_isSaddleConnectionPath_gaussianTorus_doubleHoriz`,
  `Dynamics.not_isSaddleConnectionPath_gaussianTorus_curvedDetour`
- `Dynamics.absPeriodRestrict`, `Dynamics.relSubspace`, `Dynamics.relSubspaceLinearEquiv`,
  `Dynamics.finrank_relSubspace`, `Dynamics.relSubspace_eq_bot_iff`,
  `Dynamics.nontrivial_relSubspace_iff`, `Dynamics.relFlow`, `Dynamics.riemannBilinearArea_relFlow`,
  `Dynamics.periodMatAct`, `Dynamics.periodMatAct_relFlow`, `Dynamics.IsRealRel`,
  `Dynamics.IsImagRel`, `Dynamics.periodMatAct_sl2Geodesic_of_isRealRel`,
  `Dynamics.periodMatAct_sl2Geodesic_of_isImagRel`,
  `Dynamics.periodMatAct_sl2UpperHorocycle_relFlow_of_isRealRel`,
  `Dynamics.periodMatAct_sl2LowerHorocycle_relFlow_of_isImagRel`
- `Dynamics.translationVeechGroup_of_glPos_linearDeform`,
  `Dynamics.translationVeechGroup_of_sl2_linearDeform`,
  `Dynamics.stabilizer_unitAreaTorusStratum_one`,
  `Dynamics.isVeechSurface_unitAreaTorusStratum`, `Dynamics.veech_and_emm_orbitClosure_stratum`
-/

@[expose] public section
noncomputable section

open Filter Function IsManifold MeasureTheory OnePoint Set TauCeti.RiemannSurface Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Quadratic stratum dimension, marked half-translation structures, and squaring -/

section QuadraticStrataAndSquaring

/-- Effective anti-invariant complex period dimension $2g + s - 2$ of a quadratic differential
stratum of genus `g` with `s` singularities. -/
def quadPeriodDim (g s : ℕ) : ℕ := 2 * g + s - 2

/-- Definitional formula for `Dynamics.quadPeriodDim`. -/
theorem quadPeriodDim_def (g s : ℕ) : quadPeriodDim g s = 2 * g + s - 2 := rfl

/-- The genus-$0$ four-pole pillowcase stratum `(0, 4)` has quadratic period dimension `2`. -/
@[simp, grind =] theorem quadPeriodDim_zero_four : quadPeriodDim 0 4 = 2 := rfl

/-- A genus-$2$ single-zero quadratic stratum `(2, 1)` has quadratic period dimension `3`. -/
@[simp, grind =] theorem quadPeriodDim_two_one : quadPeriodDim 2 1 = 3 := rfl

/-- Subtraction-free bridge from `quadPeriodDim` to `antiInvariant_period_rank_add_two`. -/
theorem quadPeriodDim_add_two_of_isAdmissibleQuadStratum {S : Type*} [Fintype S] {g : ℕ}
    {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    quadPeriodDim g (Fintype.card S) + 2 = 2 * g + Fintype.card S :=
  antiInvariant_period_rank_add_two hadm

/-- Every admissible quadratic stratum `(g, μ)` has positive `quadPeriodDim`. -/
theorem one_le_quadPeriodDim_of_isAdmissibleQuadStratum {S : Type*} [Fintype S] {g : ℕ}
    {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    1 ≤ quadPeriodDim g (Fintype.card S) := by
  rw [quadPeriodDim_def]; have hpos := (antiInvariant_period_rank_int hadm).1; omega

/-- Anti-invariant eigenspace dimension equals `quadPeriodDim g |S|` for admissible `(g, μ)`. -/
theorem finrank_antiInvariant_eq_quadPeriodDim {K W S W₀ : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype S]
    [AddCommGroup W₀] [Module K W₀] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) {T : Module.End K W} (hT : T ^ 2 = 1)
    (e : W₀ ≃ₗ[K] LinearMap.ker (T - 1))
    (hW : Module.finrank K W = 2 * doubleCoverGenus g μ + Fintype.card (LiftedSingularity μ) - 1)
    (hW₀ : Module.finrank K W₀ = 2 * g + Fintype.card S - 1) :
    Module.finrank K (LinearMap.ker (T + 1)) = quadPeriodDim g (Fintype.card S) :=
  (cover_and_antiInvariant_period_finrank hadm hT e hW hW₀).2.1

/-- Doubling an integer-cast singularity order vector yields zero odd-order singularities. -/
@[simp] theorem oddSingularityCard_two_mul {m : ℕ} (κ : Fin m → ℕ) :
    oddSingularityCard (fun i ↦ 2 * (κ i : ℤ)) = 0 := by
  rw [oddSingularityCard_def, oddSingularityFinset_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _; rw [Int.not_odd_iff_even]; exact ⟨(κ i : ℤ), by ring⟩

/-- Doubling an integer-cast singularity order vector on `Fin m` yields `m` even singularities. -/
@[simp] theorem evenSingularityCard_two_mul {m : ℕ} (κ : Fin m → ℕ) :
    evenSingularityCard (fun i ↦ 2 * (κ i : ℤ)) = m := by
  have h := oddSingularityCard_add_evenSingularityCard (fun i ↦ 2 * (κ i : ℤ))
  rw [oddSingularityCard_two_mul, zero_add, Fintype.card_fin] at h; exact h

/-- **Admissibility squaring bridge**: if `(g, κ)` is an admissible Abelian differential stratum on
`Fin m`, then `(g, 2κ)` is an admissible quadratic differential stratum. -/
theorem IsAdmissibleAbelianStratum.toQuadStratum {g m : ℕ} {κ : Fin m → ℕ}
    (h : IsAdmissibleAbelianStratum g κ) :
    IsAdmissibleQuadStratum g (fun i ↦ 2 * (κ i : ℤ)) := by
  rcases isAdmissibleAbelianStratum_iff.mp h with ⟨hg, hm, hsum⟩
  rw [isAdmissibleQuadStratum_iff]
  refine ⟨fun _ ↦ by omega, ?_, fun ⟨_, hemp⟩ ↦ hemp.false ⟨0, hm⟩⟩
  rw [← Finset.mul_sum, ← Nat.cast_sum, hsum]; omega

/-- For an admissible Abelian stratum `(g, κ)`, the unramified double cover of `(g, 2κ)` has formal
genus `2 * g - 1`. -/
theorem doubleCoverGenus_two_mul {g m : ℕ} {κ : Fin m → ℕ} (h : IsAdmissibleAbelianStratum g κ) :
    doubleCoverGenus g (fun i ↦ 2 * (κ i : ℤ)) = 2 * g - 1 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat h.toQuadStratum
  rw [oddSingularityCard_two_mul] at hrh
  have hg : 1 ≤ g := (isAdmissibleAbelianStratum_iff.mp h).1; omega

/-- Predicate that `p = ⟨c, q⟩` of a complex atlas `c` on `S₀` and a quadratic differential `q` on
`(S₀, c)` forms a **marked half-translation structure** with marked points `q₀` and orders `σ`. -/
def IsHalfTranslationPair (S₀ : Type*) [TopologicalSpace S₀] [CompactSpace S₀]
    [baseCharts : ChartedSpace ℂ S₀] {s : ℕ} (q₀ : Fin s → S₀) (σ : Fin s → ℤ)
    (p : (c : ChartedSpace ℂ S₀) × @QuadraticDifferential S₀ _ c) : Prop :=
  ∃ hm : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ p.1,
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 1 id ∧
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts 1 id ∧
    (∀ x, @QuadraticDifferential.MeromorphicAt S₀ _ p.1 p.2 x) ∧
    (∀ x, x ∉ Set.range q₀ → @QuadraticDifferential.HolomorphicAt S₀ _ p.1 p.2 x) ∧
    (∃ x, p.2 x ≠ 0) ∧ @QuadraticDifferential.divisor S₀ _ p.1 hm _ p.2 =
      ∑ j : Fin s, σ j • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (q₀ j)

/-- Definitional unfolding of `Dynamics.IsHalfTranslationPair`. -/
theorem isHalfTranslationPair_def (S₀ : Type*) [TopologicalSpace S₀] [CompactSpace S₀]
    [baseCharts : ChartedSpace ℂ S₀] {s : ℕ} (q₀ : Fin s → S₀) (σ : Fin s → ℤ)
    (p : (c : ChartedSpace ℂ S₀) × @QuadraticDifferential S₀ _ c) :
    IsHalfTranslationPair S₀ q₀ σ p = (∃ hm : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ p.1,
      @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 1 id ∧
      @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts 1 id ∧
      (∀ x, @QuadraticDifferential.MeromorphicAt S₀ _ p.1 p.2 x) ∧
      (∀ x, x ∉ Set.range q₀ → @QuadraticDifferential.HolomorphicAt S₀ _ p.1 p.2 x) ∧
      (∃ x, p.2 x ≠ 0) ∧ @QuadraticDifferential.divisor S₀ _ p.1 hm _ p.2 =
        ∑ j : Fin s, σ j • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (q₀ j)) := rfl

/-- Logical characterization of `Dynamics.IsHalfTranslationPair`. -/
@[simp, grind =] theorem isHalfTranslationPair_iff {S₀ : Type*} [TopologicalSpace S₀]
    [CompactSpace S₀] [baseCharts : ChartedSpace ℂ S₀] {s : ℕ} {q₀ : Fin s → S₀} {σ : Fin s → ℤ}
    {p : (c : ChartedSpace ℂ S₀) × @QuadraticDifferential S₀ _ c} :
    IsHalfTranslationPair S₀ q₀ σ p ↔ ∃ hm : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ p.1,
      @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 1 id ∧
      @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ p.1 ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts 1 id ∧
      (∀ x, @QuadraticDifferential.MeromorphicAt S₀ _ p.1 p.2 x) ∧
      (∀ x, x ∉ Set.range q₀ → @QuadraticDifferential.HolomorphicAt S₀ _ p.1 p.2 x) ∧
      (∃ x, p.2 x ≠ 0) ∧ @QuadraticDifferential.divisor S₀ _ p.1 hm _ p.2 =
        ∑ j : Fin s, σ j • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (q₀ j) := Iff.rfl

/-- Type of **marked half-translation structures** on `S₀` with marked points `q₀` and orders `σ`.
-/
def HalfTranslationStructure (S₀ : Type*) [TopologicalSpace S₀] [CompactSpace S₀]
    [ChartedSpace ℂ S₀] {s : ℕ} (q₀ : Fin s → S₀) (σ : Fin s → ℤ) : Type _ :=
  {p : (c : ChartedSpace ℂ S₀) × @QuadraticDifferential S₀ _ c // IsHalfTranslationPair S₀ q₀ σ p}

namespace HalfTranslationStructure
variable {S₀ : Type*} [TopologicalSpace S₀] [CompactSpace S₀] [ChartedSpace ℂ S₀]
  {s : ℕ} {q₀ : Fin s → S₀} {σ : Fin s → ℤ}
/-- Underlying complex Riemann-surface atlas of a `HalfTranslationStructure`. -/
@[instance_reducible]
def complexCharts (β : HalfTranslationStructure S₀ q₀ σ) : ChartedSpace ℂ S₀ := β.1.1

/-- Underlying quadratic differential of a `HalfTranslationStructure`. -/
def quadDiff (β : HalfTranslationStructure S₀ q₀ σ) :
    @QuadraticDifferential S₀ _ β.complexCharts := β.1.2

/-- Holomorphic `1`-manifold property of `β.complexCharts`. -/
theorem isRiemannSurface (β : HalfTranslationStructure S₀ q₀ σ) :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ β.complexCharts := β.2.choose

/-- Everywhere meromorphy of `β.quadDiff`. -/
theorem meromorphic (β : HalfTranslationStructure S₀ q₀ σ) (x : S₀) :
    @QuadraticDifferential.MeromorphicAt S₀ _ β.complexCharts β.quadDiff x :=
  β.2.choose_spec.2.2.1 x

/-- Holomorphy of `β.quadDiff` outside `Set.range q₀`. -/
theorem holomorphic_off_range (β : HalfTranslationStructure S₀ q₀ σ) {x : S₀}
    (hx : x ∉ Set.range q₀) :
    @QuadraticDifferential.HolomorphicAt S₀ _ β.complexCharts β.quadDiff x :=
  β.2.choose_spec.2.2.2.1 x hx

/-- Nonvanishing of `β.quadDiff` at some point of `S₀`. -/
theorem ne_zero (β : HalfTranslationStructure S₀ q₀ σ) : ∃ x, β.quadDiff x ≠ 0 :=
  β.2.choose_spec.2.2.2.2.1

/-- Exact Weil divisor identity for `β.quadDiff`. -/
theorem divisor_eq (β : HalfTranslationStructure S₀ q₀ σ) :
    @QuadraticDifferential.divisor S₀ _ β.complexCharts β.isRiemannSurface _ β.quadDiff =
      ∑ j : Fin s, σ j • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (q₀ j) :=
  β.2.choose_spec.2.2.2.2.2
end HalfTranslationStructure

private lemma holomorphicAt_sq_of_holomorphicAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {η : OneForm X} {x : X} (hη : η.HolomorphicAt x) : η.sq.HolomorphicAt x := by
  rw [QuadraticDifferential.holomorphicAt_def, QuadraticDifferential.coeff_sq]
  exact ((OneForm.holomorphicAt_def η x).mp hη).pow 2

private lemma sq_ne_zero_of_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {η : OneForm X} {x : X} (hx : η x ≠ 0) : η.sq x ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℂ) x, η x v ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (ContinuousLinearMap.ext hall)
  intro hsq; have hval : η.sq x v v = 0 := by rw [hsq]; rfl
  rw [OneForm.sq_apply] at hval; exact mul_ne_zero hv hv hval

namespace TranslationStructure
variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **Canonical squaring functor** sending `α = (S₀, p₀, κ, ω)` to `(S₀, p₀, 2κ, ω^{\otimes 2})`. -/
def toHalfTranslationStructure (α : TranslationStructure S₀ p₀ κ) :
    HalfTranslationStructure S₀ p₀ (fun i ↦ 2 * (κ i : ℤ)) :=
  ⟨⟨α.complexCharts, @OneForm.sq S₀ _ α.complexCharts α.ω⟩, by
    refine ⟨α.isRiemannSurface, α.contMDiff_id_toComplex, α.contMDiff_id_fromComplex,
      fun x ↦ ?_, fun x _ ↦ ?_, ?_, ?_⟩
    · exact @QuadraticDifferential.HolomorphicAt.meromorphicAt S₀ _ α.complexCharts _ x
        (@holomorphicAt_sq_of_holomorphicAt S₀ _ α.complexCharts α.ω x (α.holomorphic x))
    · exact @holomorphicAt_sq_of_holomorphicAt S₀ _ α.complexCharts α.ω x (α.holomorphic x)
    · obtain ⟨x, hx⟩ := α.ne_zero; exact ⟨x, @sq_ne_zero_of_ne_zero S₀ _ α.complexCharts α.ω x hx⟩
    · have hmer : ∀ x : ComplexSurface α, α.complexOneForm.MeromorphicAt x :=
        fun x ↦ (α.complexOneForm_holomorphic x).meromorphicAt
      have hsq := @QuadraticDifferential.divisor_sq S₀ _ α.complexCharts α.isRiemannSurface _ α.ω
        hmer (complexOneForm_order_ne_top α)
      rw [hsq, α.divisor_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only; rw [two_smul, ← add_smul, two_mul]⟩

/-- `toHalfTranslationStructure` preserves the underlying complex Riemann-surface atlas. -/
@[simp, grind =] theorem toHalfTranslationStructure_complexCharts
    (α : TranslationStructure S₀ p₀ κ) : α.toHalfTranslationStructure.complexCharts =
      α.complexCharts := rfl

/-- The quadratic differential of `α.toHalfTranslationStructure` is `α.ω.sq`. -/
@[simp, grind =] theorem toHalfTranslationStructure_quadDiff (α : TranslationStructure S₀ p₀ κ) :
    α.toHalfTranslationStructure.quadDiff = @OneForm.sq S₀ _ α.complexCharts α.ω := rfl

/-- The quadratic square `α.toHalfTranslationStructure.quadDiff` is holomorphic everywhere. -/
theorem toHalfTranslationStructure_holomorphic (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    @QuadraticDifferential.HolomorphicAt S₀ _ α.complexCharts
      α.toHalfTranslationStructure.quadDiff x :=
  @holomorphicAt_sq_of_holomorphicAt S₀ _ α.complexCharts α.ω x (α.holomorphic x)

/-- Exact Weil divisor doubling law for `α.toHalfTranslationStructure`. -/
theorem toHalfTranslationStructure_divisor (α : TranslationStructure S₀ p₀ κ) :
    @QuadraticDifferential.divisor S₀ _ α.complexCharts α.isRiemannSurface _
      α.toHalfTranslationStructure.quadDiff =
    ∑ i : Fin m, (2 * (κ i : ℤ)) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i) :=
  α.toHalfTranslationStructure.divisor_eq

/-- When `p₀` is injective, the quadratic square `ω^{\otimes 2}` has order `2 * κ i` at `p₀ i`. -/
theorem toHalfTranslationStructure_order_at_marked (hp₀ : Function.Injective p₀)
    (α : TranslationStructure S₀ p₀ κ) (i : Fin m) :
    @QuadraticDifferential.order S₀ _ α.complexCharts α.toHalfTranslationStructure.quadDiff (p₀ i) =
      ((2 * (κ i : ℤ) : ℤ) : WithTop ℤ) := by
  have hmer := (α.complexOneForm_holomorphic (toComplexSurface α (p₀ i))).meromorphicAt
  have hsq := @QuadraticDifferential.order_sq (ComplexSurface α) _ _ (toComplexSurface α (p₀ i))
    α.complexOneForm hmer
  change α.complexOneForm.sq.order (toComplexSurface α (p₀ i)) = _
  rw [hsq, complexOneForm_order_at_marked hp₀ α i, ← WithTop.coe_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat]
end TranslationStructure

/-- Non-vacuity witness for `Dynamics.HalfTranslationStructure` via the Gaussian torus. -/
theorem nonempty_halfTranslationStructure_gaussianTorus :
    Nonempty (HalfTranslationStructure GaussianTorus
      (fun _ : Fin 1 ↦ torusProj 0) (fun i : Fin 1 ↦ 2 * ((![0] : Fin 1 → ℕ) i : ℤ))) :=
  ⟨gaussianTorusTranslationStructure.toHalfTranslationStructure⟩

/-- **Genus-$0$ holomorphic vs.\ meromorphic pillowcase contrast**: on `OnePoint ℂ`, every global
holomorphic quadratic differential vanishes identically, whereas `pillowcaseQuadOrder` is an
admissible meromorphic quadratic stratum of period dimension `2` and double-cover torus genus `1`.
-/
theorem sphere_holomorphic_vs_pillowcase_stratum :
    holomorphicQuadraticDifferentials (OnePoint ℂ) = ⊥ ∧
      IsAdmissibleQuadStratum 0 pillowcaseQuadOrder ∧
      quadPeriodDim 0 (Fintype.card (Fin 4)) = 2 ∧
      doubleCoverGenus 0 pillowcaseQuadOrder = 1 :=
  ⟨holomorphicQuadraticDifferentials_sphere_eq_bot,
    isAdmissibleQuadStratum_pillowcaseQuadOrder, by simp, doubleCoverGenus_pillowcaseQuadOrder⟩

end QuadraticStrataAndSquaring

/-! ### 2. Flat saddle-connection paths and holonomy deformation -/

section SaddleConnections
/-- Parameter reversal `t ↦ γ (1 - t)` of a curve `γ : ℝ → X` on `[0, 1]`. -/
def saddleConnectionReverse {X : Type*} (γ : ℝ → X) : ℝ → X := fun t ↦ γ (1 - t)

/-- Definitional formula for `Dynamics.saddleConnectionReverse`. -/
theorem saddleConnectionReverse_def {X : Type*} (γ : ℝ → X) :
    saddleConnectionReverse γ = fun t ↦ γ (1 - t) := rfl

/-- Pointwise evaluation of `Dynamics.saddleConnectionReverse`. -/
@[simp, grind =] theorem saddleConnectionReverse_apply {X : Type*} (γ : ℝ → X) (t : ℝ) :
    saddleConnectionReverse γ t = γ (1 - t) := rfl

private lemma contMDiff_saddleConnectionReverse {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (saddleConnectionReverse γ) :=
  hγ.comp (contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id))

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Flat complex tangent velocity `ω(γ'(t)) ∈ ℂ` of a curve `γ : ℝ → S₀` at `t : ℝ`. -/
def saddleConnectionVelocity (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (t : ℝ) : ℂ :=
  α.complexCovector (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))

/-- Definitional formula for `Dynamics.saddleConnectionVelocity`. -/
theorem saddleConnectionVelocity_def (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (t : ℝ) :
    saddleConnectionVelocity α γ t = α.complexCovector (γ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1)) := rfl

/-- Complex holonomy period `z_α(γ) = ∫_0^1 ω(γ'(t)) dt ∈ ℂ` of `γ : ℝ → S₀` on `α`. -/
def saddleConnectionHolonomy (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) : ℂ := α.pathPeriod γ

/-- Definitional formula for `Dynamics.saddleConnectionHolonomy`. -/
theorem saddleConnectionHolonomy_def (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) :
    saddleConnectionHolonomy α γ = α.pathPeriod γ := rfl

/-- On any $C^1$-smooth curve `γ : ℝ → S₀` restricting on `[0, 1]` to `γp : Path x y`,
`Dynamics.saddleConnectionHolonomy` agrees with `Dynamics.translationPathPeriod`. -/
theorem saddleConnectionHolonomy_eq_translationPathPeriod (α : TranslationStructure S₀ p₀ κ)
    {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {x y : S₀} (γp : Path x y)
    (hγp : ∀ t : unitInterval, γp t = γ t) :
    saddleConnectionHolonomy α γ = translationPathPeriod α (Path.Homotopic.Quotient.mk γp) :=
  (translationPathPeriod_eq_pathPeriod α hγ γp hγp).symm

/-- A curve `γ : ℝ → S₀` is a **flat saddle-connection path** on `α` if `γ` is $C^1$-smooth, its
endpoints `γ 0, γ 1` lie in `Set.range p₀`, its open interior `γ((0, 1))` avoids `Set.range p₀`,
its complex holonomy `α.pathPeriod γ` is nonzero, and along `(0, 1)` its flat tangent velocity
`saddleConnectionVelocity α γ t` is a positive real multiple of `α.pathPeriod γ`. -/
def IsSaddleConnectionPath (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧ γ 0 ∈ Set.range p₀ ∧ γ 1 ∈ Set.range p₀ ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∉ Set.range p₀) ∧ α.pathPeriod γ ≠ 0 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      saddleConnectionVelocity α γ t = (r : ℂ) * α.pathPeriod γ

/-- Definitional unfolding of `Dynamics.IsSaddleConnectionPath`. -/
theorem isSaddleConnectionPath_def (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) :
    IsSaddleConnectionPath α γ = (ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧ γ 0 ∈ Set.range p₀ ∧
      γ 1 ∈ Set.range p₀ ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∉ Set.range p₀) ∧ α.pathPeriod γ ≠ 0 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        saddleConnectionVelocity α γ t = (r : ℂ) * α.pathPeriod γ) := rfl

/-- Logical characterization of `Dynamics.IsSaddleConnectionPath`. -/
@[simp, grind =] theorem isSaddleConnectionPath_iff {α : TranslationStructure S₀ p₀ κ}
    {γ : ℝ → S₀} : IsSaddleConnectionPath α γ ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧
      γ 0 ∈ Set.range p₀ ∧ γ 1 ∈ Set.range p₀ ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∉ Set.range p₀) ∧
      α.pathPeriod γ ≠ 0 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        saddleConnectionVelocity α γ t = (r : ℂ) * α.pathPeriod γ := Iff.rfl

/-- Every flat saddle-connection path is $C^1$-smooth. -/
theorem IsSaddleConnectionPath.contMDiff {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀}
    (h : IsSaddleConnectionPath α γ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := h.1

/-- Every flat saddle-connection path has nonzero holonomy vector. -/
theorem IsSaddleConnectionPath.holonomy_ne_zero {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀}
    (h : IsSaddleConnectionPath α γ) : saddleConnectionHolonomy α γ ≠ 0 := h.2.2.2.2.1

private def c1UnitPath {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : Path (γ 0) (γ 1) where
  toFun u := γ u
  continuous_toFun := hγ.continuous.comp continuous_subtype_val
  source' := rfl
  target' := rfl

private lemma complexCovector_neg (α : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : α.complexCovector x (-v) = -α.complexCovector x v := by
  rw [α.complexCovector_def, α.complexCovector_def, map_neg, map_neg, map_neg, map_neg]

private lemma saddleConnectionVelocity_reverse (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    saddleConnectionVelocity α (saddleConnectionReverse γ) t =
      -saddleConnectionVelocity α γ (1 - t) := by
  let rev : ℝ → ℝ := fun s ↦ 1 - s
  have hrev_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) rev t :=
    ((contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)) t).mdifferentiableAt one_ne_zero
  have hd : HasDerivAt rev (0 - 1) t := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hcast : NormedSpace.fromTangentSpace (rev t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) rev t ((NormedSpace.fromTangentSpace t).symm 1)) = -1 := by
    simp only [mfderiv, hrev_md, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, id_eq]
    change (fderiv ℝ rev t) 1 = -1; rw [hd.hasFDerivAt.fderiv]; norm_num
  have hrev_v : mfderiv 𝓘(ℝ) 𝓘(ℝ) rev t ((NormedSpace.fromTangentSpace t).symm 1) =
      -((NormedSpace.fromTangentSpace (1 - t)).symm 1) :=
    (NormedSpace.fromTangentSpace (rev t)).injective
      (by rw [hcast, map_neg, ContinuousLinearEquiv.apply_symm_apply])
  rw [saddleConnectionVelocity_def, saddleConnectionVelocity_def,
    show saddleConnectionReverse γ = γ ∘ rev from rfl,
    mfderiv_comp_apply t ((hγ (rev t)).mdifferentiableAt one_ne_zero) hrev_md, hrev_v, map_neg,
    Function.comp_apply, complexCovector_neg]

/-- Reversing a $C^1$-smooth curve negates `Dynamics.saddleConnectionHolonomy`. -/
theorem saddleConnectionHolonomy_reverse (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    saddleConnectionHolonomy α (saddleConnectionReverse γ) = -saddleConnectionHolonomy α γ := by
  rw [saddleConnectionHolonomy_eq_translationPathPeriod α (contMDiff_saddleConnectionReverse hγ)
      (c1UnitPath hγ).symm (fun u ↦ by simp [c1UnitPath, unitInterval.coe_symm_eq]),
    saddleConnectionHolonomy_eq_translationPathPeriod α hγ (c1UnitPath hγ) (fun _ ↦ rfl),
    Path.Homotopic.Quotient.mk_symm, translationPathPeriod_symm]

/-- Reversing a flat saddle-connection path yields a flat saddle-connection path. -/
theorem IsSaddleConnectionPath.reverse {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀}
    (h : IsSaddleConnectionPath α γ) : IsSaddleConnectionPath α (saddleConnectionReverse γ) := by
  rcases h with ⟨hγ, h0, h1, hint, hne, hvel⟩
  have hper : α.pathPeriod (saddleConnectionReverse γ) = -α.pathPeriod γ :=
    saddleConnectionHolonomy_reverse α hγ
  refine ⟨contMDiff_saddleConnectionReverse hγ, by simpa using h1, by simpa using h0,
    fun t ht ↦ hint (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by rw [hper, neg_ne_zero]; exact hne, fun t ht ↦ ?_⟩
  obtain ⟨r, hr, hvt⟩ := hvel (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨r, hr, by rw [saddleConnectionVelocity_reverse α hγ t, hvt, hper, mul_neg]⟩

/-- Any $C^1$ curve `γ : ℝ → S₀` with `γ 0, γ 1 ∈ Set.range p₀` has holonomy in
`Dynamics.relPeriodGroup α`. -/
theorem saddleConnectionHolonomy_mem_relPeriodGroup (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ Set.range p₀) (h1 : γ 1 ∈ Set.range p₀) :
    saddleConnectionHolonomy α γ ∈ relPeriodGroup α := by
  obtain ⟨i, hi⟩ := h0; obtain ⟨j, hj⟩ := h1
  rw [saddleConnectionHolonomy_eq_translationPathPeriod α hγ ((c1UnitPath hγ).cast hi hj)
    (fun _ ↦ rfl)]
  exact translationPathPeriod_mem_relPeriodGroup α ((c1UnitPath hγ).cast hi hj)

/-- The holonomy of every flat saddle-connection path lies in `Dynamics.relPeriodGroup α`. -/
theorem IsSaddleConnectionPath.holonomy_mem_relPeriodGroup {α : TranslationStructure S₀ p₀ κ}
    {γ : ℝ → S₀} (h : IsSaddleConnectionPath α γ) :
    saddleConnectionHolonomy α γ ∈ relPeriodGroup α :=
  saddleConnectionHolonomy_mem_relPeriodGroup α h.1 h.2.1 h.2.2.1

private lemma complexCovector_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hdef : α₁.IsLinearlyDeformedBy B α₂)
    (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α₂.complexCovector x v = matRealCLM B (α₁.complexCovector x v) :=
  Complex.ext
    (by simpa [TranslationStructure.realCovector_zero, TranslationStructure.realCovector_one,
      matRealCLM_re, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hdef x v) 0)
    (by simpa [TranslationStructure.realCovector_zero, TranslationStructure.realCovector_one,
      matRealCLM_im, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hdef x v) 1)

/-- Linear deformation equivariance of `Dynamics.saddleConnectionHolonomy` on $C^1$ curves. -/
theorem saddleConnectionHolonomy_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hdef : α₁.IsLinearlyDeformedBy B α₂) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    saddleConnectionHolonomy α₂ γ = matRealCLM B (saddleConnectionHolonomy α₁ γ) := by
  rw [saddleConnectionHolonomy_eq_translationPathPeriod α₂ hγ (c1UnitPath hγ) (fun _ ↦ rfl),
    saddleConnectionHolonomy_eq_translationPathPeriod α₁ hγ (c1UnitPath hγ) (fun _ ↦ rfl)]
  exact translationPathPeriod_of_linearDeform hdef (Path.Homotopic.Quotient.mk (c1UnitPath hγ))

/-- Forward transport of `Dynamics.IsSaddleConnectionPath` along an invertible linear
deformation (`B.det ≠ 0`). -/
theorem IsSaddleConnectionPath.of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (hdef : α₁.IsLinearlyDeformedBy B α₂)
    {γ : ℝ → S₀} (hγ : IsSaddleConnectionPath α₁ γ) : IsSaddleConnectionPath α₂ γ := by
  rcases hγ with ⟨hcd, h0, h1, hint, hne, hvel⟩
  have hper : α₂.pathPeriod γ = matRealCLM B (α₁.pathPeriod γ) :=
    saddleConnectionHolonomy_of_linearDeform hdef hcd
  refine ⟨hcd, h0, h1, hint, ?_, fun t ht ↦ ?_⟩
  · rw [hper, ← matRealCLE_apply B hB]
    exact (map_ne_zero_iff _ (matRealCLE B hB).injective).mpr hne
  · obtain ⟨r, hr, hvt⟩ := hvel t ht
    exact ⟨r, hr, by rw [saddleConnectionVelocity_def, complexCovector_of_linearDeform hdef,
      ← saddleConnectionVelocity_def, hvt, hper, ← Complex.real_smul, map_smul, Complex.real_smul]⟩

/-- Invertible linear deformations (`B.det ≠ 0`) preserve `Dynamics.IsSaddleConnectionPath`. -/
theorem isSaddleConnectionPath_of_linearDeform_iff {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (hdef : α₁.IsLinearlyDeformedBy B α₂)
    (γ : ℝ → S₀) : IsSaddleConnectionPath α₂ γ ↔ IsSaddleConnectionPath α₁ γ := by
  have hBinv : B⁻¹.det ≠ 0 := by
    have hmul := Matrix.det_mul B B⁻¹
    rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.det_one] at hmul
    exact right_ne_zero_of_mul_eq_one hmul.symm
  exact ⟨fun h ↦ h.of_linearDeform hBinv (α₁.isLinearlyDeformedBy_inv hB hdef),
    fun h ↦ h.of_linearDeform hB hdef⟩

private lemma saddleConnectionVelocity_map_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    saddleConnectionVelocity α₂ ((f : S₀ → S₀) ∘ γ) t = saddleConnectionVelocity α₁ γ t := by
  rw [saddleConnectionVelocity_def, saddleConnectionVelocity_def, Function.comp_apply,
    mfderiv_comp_apply t ((f.contMDiff (γ t)).mdifferentiableAt one_ne_zero)
      ((hγ t).mdifferentiableAt one_ne_zero)]
  exact Complex.ext (congrFun (hfω (γ t) _) 0) (congrFun (hfω (γ t) _) 1)

/-- Marked $C^1$-diffeomorphism invariance of `Dynamics.saddleConnectionHolonomy`. -/
theorem saddleConnectionHolonomy_map_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    saddleConnectionHolonomy α₂ ((f : S₀ → S₀) ∘ γ) = saddleConnectionHolonomy α₁ γ := by
  rw [saddleConnectionHolonomy_def, saddleConnectionHolonomy_def,
    TranslationStructure.pathPeriod_def, TranslationStructure.pathPeriod_def]
  simp_rw [← saddleConnectionVelocity_def, saddleConnectionVelocity_map_diffeo f hfω hγ]

/-- Pushing a flat saddle-connection path forward along a marked $C^1$-diffeomorphism equivalence
preserves `Dynamics.IsSaddleConnectionPath`. -/
theorem IsSaddleConnectionPath.map_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀) (hfp : ∀ i, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {γ : ℝ → S₀} (hγ : IsSaddleConnectionPath α₁ γ) :
    IsSaddleConnectionPath α₂ ((f : S₀ → S₀) ∘ γ) := by
  rcases hγ with ⟨hcd, ⟨i, hi⟩, ⟨j, hj⟩, hint, hne, hvel⟩
  have hper : α₂.pathPeriod ((f : S₀ → S₀) ∘ γ) = α₁.pathPeriod γ :=
    saddleConnectionHolonomy_map_diffeo f hfω hcd
  refine ⟨f.contMDiff.comp hcd, ⟨i, by rw [Function.comp_apply, ← hi, hfp i]⟩,
    ⟨j, by rw [Function.comp_apply, ← hj, hfp j]⟩,
    fun t ht ⟨k, hk⟩ ↦ hint t ht ⟨k, f.injective ((hfp k).trans hk)⟩, hper.symm ▸ hne,
    fun t ht ↦ by rw [saddleConnectionVelocity_map_diffeo f hfω hcd t, hper]; exact hvel t ht⟩

private lemma saddleConnectionVelocity_gaussianTorus_torusProj {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    {t : ℝ} {d : ℂ} (hd : HasDerivAt φ d t) :
    saddleConnectionVelocity gaussianTorusTranslationStructure (fun s ↦ torusProj (φ s)) t = d := by
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) φ t :=
    ((contMDiff_iff_contDiff.mpr hφ) t).mdifferentiableAt one_ne_zero
  have hcast : NormedSpace.fromTangentSpace (φ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) φ t ((NormedSpace.fromTangentSpace t).symm 1)) = d := by
    simp only [mfderiv, hmd, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, id_eq]
    change (fderiv ℝ φ t) 1 = d; rw [hd.hasFDerivAt.fderiv]; simp
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s ↦ torusProj (φ s)) t
      ((NormedSpace.fromTangentSpace t).symm 1) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (φ t)
        ((NormedSpace.fromTangentSpace (φ t)).symm d) := by
    rw [show (fun s ↦ torusProj (φ s)) = torusProj ∘ φ from rfl,
      mfderiv_comp_apply t ((contMDiff_torusProj (φ t)).mdifferentiableAt one_ne_zero) hmd]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (φ t))
      ((NormedSpace.fromTangentSpace (φ t)).injective (by simpa using hcast))
  rw [saddleConnectionVelocity_def, hcomp, gaussianTorusTranslationStructure_complexCovector,
    tangentSpaceCastModel_mfderiv_torusProj]

/-- Velocity of `torusLoop 0` on `Dynamics.gaussianTorusTranslationStructure` is identically `1`. -/
@[simp, grind =] theorem saddleConnectionVelocity_gaussianTorusHorizPath (t : ℝ) :
    saddleConnectionVelocity gaussianTorusTranslationStructure (torusLoop 0) t = 1 := by
  rw [saddleConnectionVelocity_def, mfderiv_torusLoop 0 t, torusLoop_apply,
    gaussianTorusTranslationStructure_complexCovector, tangentSpaceCastModel_mfderiv_torusProj,
    torusDir_zero]

/-- The horizontal geodesic loop `torusLoop 0` on `Dynamics.gaussianTorusTranslationStructure` has
holonomy `1`. -/
@[simp, grind =] theorem saddleConnectionHolonomy_gaussianTorusHorizPath :
    saddleConnectionHolonomy gaussianTorusTranslationStructure (torusLoop 0) = 1 := by
  rw [saddleConnectionHolonomy_def, TranslationStructure.pathPeriod_def]
  simp_rw [← saddleConnectionVelocity_def, saddleConnectionVelocity_gaussianTorusHorizPath]; simp

/-- Positive `[Nontrivial]` witness: `torusLoop 0` is a flat saddle-connection path on
`Dynamics.gaussianTorusTranslationStructure`. -/
theorem isSaddleConnectionPath_gaussianTorusHorizPath :
    IsSaddleConnectionPath gaussianTorusTranslationStructure (torusLoop 0) := by
  have hper : gaussianTorusTranslationStructure.pathPeriod (torusLoop 0) = 1 :=
    saddleConnectionHolonomy_gaussianTorusHorizPath
  refine ⟨contMDiff_torusLoop 0, ⟨0, (torusLoop_zero_one 0).1.symm⟩,
    ⟨0, (torusLoop_zero_one 0).2.symm⟩, fun t ht ⟨_, hi⟩ ↦ ?_, hper.symm ▸ one_ne_zero,
    fun t _ ↦ ⟨1, one_pos, by simp [hper]⟩⟩
  have h0 : torusProj (t • (1 : ℂ)) = torusProj 0 := by
    simpa [torusLoop_apply, torusDir_zero] using hi.symm
  obtain ⟨a, _, hab⟩ := mem_gaussianLattice_iff.mp
    (gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp h0)
  have hre : t = (a : ℝ) := by simpa using congrArg Complex.re hab
  have ha0 : (0 : ℤ) < a := Int.cast_pos (R := ℝ).mp (by linarith [ht.1])
  have ha1 : a < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by rw [Int.cast_one]; linarith [ht.2])
  omega

/-- Every constant curve `fun _ : ℝ ↦ x` has holonomy `0`. -/
@[simp] theorem saddleConnectionHolonomy_const (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    saddleConnectionHolonomy α (fun _ : ℝ ↦ x) = 0 := by
  rw [saddleConnectionHolonomy_eq_translationPathPeriod α contMDiff_const (Path.refl x)
    (fun _ ↦ rfl)]
  exact translationPathPeriod_refl α x

/-- Negative sharpness witness (nonzero holonomy): no constant curve `fun _ : ℝ ↦ x` is a flat
saddle-connection path. -/
theorem not_isSaddleConnectionPath_const (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ¬ IsSaddleConnectionPath α (fun _ : ℝ ↦ x) :=
  fun h ↦ h.holonomy_ne_zero (saddleConnectionHolonomy_const α x)

/-- Negative sharpness witness (interior singularity avoidance): `t ↦ torusProj (2t)` fails
`Dynamics.IsSaddleConnectionPath` on `Dynamics.gaussianTorusTranslationStructure` at `t = 1 / 2`. -/
theorem not_isSaddleConnectionPath_gaussianTorus_doubleHoriz :
    ¬ IsSaddleConnectionPath gaussianTorusTranslationStructure
      (fun t : ℝ ↦ torusProj ((2 * t : ℝ) : ℂ)) := by
  refine fun h ↦ h.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨0, ?_⟩
  symm; norm_num; exact mem_gaussianLattice_iff.mpr ⟨1, 0, by simp⟩

/-- Negative sharpness witness (constant flat tangent direction): the smooth curved detour
`t ↦ torusProj (2t + t(1 - t)i)` avoids `torusProj 0` on `(0, 1)` with nonzero holonomy, yet fails
`Dynamics.IsSaddleConnectionPath` because its tangent velocity turns between `t = 1 / 4` and
`t = 3 / 4`. -/
theorem not_isSaddleConnectionPath_gaussianTorus_curvedDetour :
    ¬ IsSaddleConnectionPath gaussianTorusTranslationStructure
      (fun t : ℝ ↦ torusProj (((2 * t : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I)) := by
  intro h
  let L_I : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp Complex.ofRealCLM
  let φ : ℝ → ℂ := fun t ↦ ((2 * t : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I
  have hφ_cd : ContDiff ℝ 1 φ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).add
      (L_I.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id)))
  have hφ_deriv (t : ℝ) : HasDerivAt φ
      (((2 : ℝ) : ℂ) + (((1 * (1 - t) + t * (0 - 1) : ℝ) : ℂ) * Complex.I)) t := by
    have hd₁ : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd₁).add
      (L_I.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))))
  obtain ⟨r₁, hr₁, hv₁⟩ := h.2.2.2.2.2 (1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨r₂, hr₂, hv₂⟩ := h.2.2.2.2.2 (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [saddleConnectionVelocity_gaussianTorus_torusProj hφ_cd (hφ_deriv (1 / 4))] at hv₁
  rw [saddleConnectionVelocity_gaussianTorus_torusProj hφ_cd (hφ_deriv (3 / 4))] at hv₂
  let z := gaussianTorusTranslationStructure.pathPeriod (fun t ↦ torusProj (φ t))
  have him₁ : (1 / 2 : ℝ) = r₁ * z.im := by
    have him := congrArg Complex.im hv₁
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him; linarith
  have him₂ : -(1 / 2 : ℝ) = r₂ * z.im := by
    have him := congrArg Complex.im hv₂
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him; linarith
  have hzim : z.im = 0 := (mul_eq_zero.mp (show (r₁ + r₂) * z.im = 0 by linarith)).resolve_left
    (by linarith)
  rw [hzim, mul_zero] at him₁; norm_num at him₁
end SaddleConnections

/-! ### 3. Kernel-foliation $\mathrm{Rel}$ subspace and $\mathrm{SL}_2(\mathbb{R})$ intertwining -/

section RelSubspaceAndFlows
variable {H_abs H_rel V : Type*} [AddCommGroup H_abs] [AddCommGroup H_rel] [Fintype V]
/-- Absolute-period restriction `(H_rel →ₗ[ℤ] ℂ) →ₗ[ℂ] (H_abs →ₗ[ℤ] ℂ)` precomposing relative
period homomorphisms with `ι : H_abs →ₗ[ℤ] H_rel`. -/
def absPeriodRestrict (ι : H_abs →ₗ[ℤ] H_rel) : (H_rel →ₗ[ℤ] ℂ) →ₗ[ℂ] (H_abs →ₗ[ℤ] ℂ) where
  toFun ξ := ξ.comp ι
  map_add' _ _ := by ext c; rfl
  map_smul' _ _ := by ext c; rfl

/-- Definitional formula for `Dynamics.absPeriodRestrict`. -/
theorem absPeriodRestrict_def (ι : H_abs →ₗ[ℤ] H_rel) (ξ : H_rel →ₗ[ℤ] ℂ) :
    absPeriodRestrict ι ξ = ξ.comp ι := rfl

/-- Evaluation of `Dynamics.absPeriodRestrict` on an absolute homology class `c : H_abs`. -/
@[simp, grind =] theorem absPeriodRestrict_apply (ι : H_abs →ₗ[ℤ] H_rel) (ξ : H_rel →ₗ[ℤ] ℂ)
    (c : H_abs) : absPeriodRestrict ι ξ c = ξ (ι c) := rfl

/-- The **$\mathrm{Rel}$ (kernel-foliation) subspace** `ker (absPeriodRestrict ι)` of relative
period homomorphisms vanishing on all absolute cycles `ι(H_abs)`. -/
def relSubspace (ι : H_abs →ₗ[ℤ] H_rel) : Submodule ℂ (H_rel →ₗ[ℤ] ℂ) :=
  LinearMap.ker (absPeriodRestrict ι)

/-- Definitional formula for `Dynamics.relSubspace`. -/
theorem relSubspace_def (ι : H_abs →ₗ[ℤ] H_rel) :
    relSubspace ι = LinearMap.ker (absPeriodRestrict ι) := rfl

/-- Membership characterization for `Dynamics.relSubspace`. -/
@[simp, grind =] theorem mem_relSubspace_iff {ι : H_abs →ₗ[ℤ] H_rel} {ξ : H_rel →ₗ[ℤ] ℂ} :
    ξ ∈ relSubspace ι ↔ ∀ c : H_abs, ξ (ι c) = 0 := by
  rw [relSubspace_def, LinearMap.mem_ker, DFunLike.ext_iff]; rfl

/-- Boundary-pullback `ℂ`-linear map `(reducedZeroHomology V →ₗ[ℤ] ℂ) →ₗ[ℂ] relSubspace ι`. -/
def bdryPullbackLinearMap {ι : H_abs →ₗ[ℤ] H_rel} {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V}
    (hseq : IsRelativeHomologySeq ι bdry) :
    (reducedZeroHomology V →ₗ[ℤ] ℂ) →ₗ[ℂ] relSubspace ι where
  toFun φ := ⟨φ.comp bdry, mem_relSubspace_iff.mpr fun c ↦ by
    simp [hseq.exact.apply_apply_eq_zero c]⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Canonical `ℂ`-linear isomorphism `(reducedZeroHomology V →ₗ[ℤ] ℂ) ≃ₗ[ℂ] relSubspace ι`
sending `φ ↦ φ.comp bdry` for any short exact relative homology sequence `hseq`. -/
def relSubspaceLinearEquiv {ι : H_abs →ₗ[ℤ] H_rel} {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V}
    (hseq : IsRelativeHomologySeq ι bdry) :
    (reducedZeroHomology V →ₗ[ℤ] ℂ) ≃ₗ[ℂ] relSubspace ι :=
  LinearEquiv.ofBijective (bdryPullbackLinearMap hseq)
    ⟨fun φ₁ φ₂ h ↦ LinearMap.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := hseq.surjective_bdry z
      exact DFunLike.congr_fun (congrArg Subtype.val h) x,
     fun ⟨η, hη⟩ ↦ by
      obtain ⟨σ, hσ⟩ := exists_section_of_isRelativeHomologySeq hseq
      refine ⟨η.comp σ, Subtype.ext <| LinearMap.ext fun x ↦ ?_⟩
      have hker : x - σ (bdry x) ∈ LinearMap.ker bdry := by
        have hσx : bdry (σ (bdry x)) = bdry x := by simpa using LinearMap.congr_fun hσ (bdry x)
        rw [LinearMap.mem_ker, map_sub, hσx, sub_self]
      rw [hseq.exact.linearMap_ker_eq, LinearMap.mem_range] at hker; obtain ⟨c, hc⟩ := hker
      have h0 : η (x - σ (bdry x)) = 0 := hc ▸ mem_relSubspace_iff.mp hη c
      exact (sub_eq_zero.mp (map_sub η x (σ (bdry x)) ▸ h0)).symm⟩

/-- Underlying linear map of `relSubspaceLinearEquiv hseq φ` is `φ.comp bdry`. -/
@[simp, grind =] theorem coe_relSubspaceLinearEquiv {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (φ : reducedZeroHomology V →ₗ[ℤ] ℂ) :
    ((relSubspaceLinearEquiv hseq φ : relSubspace ι) : H_rel →ₗ[ℤ] ℂ) = φ.comp bdry := rfl

/-- Pointwise evaluation of `relSubspaceLinearEquiv hseq φ` on `x : H_rel`. -/
@[simp, grind =] theorem relSubspaceLinearEquiv_apply {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (φ : reducedZeroHomology V →ₗ[ℤ] ℂ) (x : H_rel) :
    ((relSubspaceLinearEquiv hseq φ : relSubspace ι) : H_rel →ₗ[ℤ] ℂ) x = φ (bdry x) := rfl

/-- Evaluating `(relSubspaceLinearEquiv hseq).symm v` on `bdry x` recovers `v.1 x`. -/
@[simp, grind =] theorem relSubspaceLinearEquiv_symm_apply_bdry {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (v : relSubspace ι) (x : H_rel) :
    (relSubspaceLinearEquiv hseq).symm v (bdry x) = (v : H_rel →ₗ[ℤ] ℂ) x :=
  DFunLike.congr_fun (congrArg Subtype.val ((relSubspaceLinearEquiv hseq).apply_symm_apply v)) x

/-- Evaluation `ℂ`-linear isomorphism `((J → ℤ) →ₗ[ℤ] ℂ) ≃ₗ[ℂ] (J → ℂ)` on standard basis vectors
for a finite index type `J`. -/
def intPiDualLinearEquiv (J : Type*) [Fintype J] [DecidableEq J] :
    ((J → ℤ) →ₗ[ℤ] ℂ) ≃ₗ[ℂ] (J → ℂ) where
  toFun f j := f (Pi.single j 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w :=
    { toFun := fun u ↦ ∑ j : J, (u j : ℂ) * w j
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul,
          Finset.mul_sum, mul_assoc] }
  left_inv f := LinearMap.ext fun u ↦ by
    have hu : u = ∑ j : J, u j • Pi.single j (1 : ℤ) := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hu]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, zsmul_eq_mul]
  right_inv w := funext fun j₀ ↦ by
    change ∑ j : J, ((Pi.single (M := fun _ : J ↦ ℤ) j₀ 1 j : ℤ) : ℂ) * w j = w j₀
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- Base-vertex `ℂ`-linear isomorphism
`(reducedZeroHomology V →ₗ[ℤ] ℂ) ≃ₗ[ℂ] ({v : V // v ≠ v₀} → ℂ)`. -/
def reducedZeroHomologyDualLinearEquiv [DecidableEq V] (v₀ : V) :
    (reducedZeroHomology V →ₗ[ℤ] ℂ) ≃ₗ[ℂ] ({v : V // v ≠ v₀} → ℂ) :=
  LinearEquiv.trans
    ({ toFun := fun φ ↦ φ.comp (reducedZeroHomologyLinearEquiv v₀).symm.toLinearMap
       map_add' := fun _ _ ↦ by ext; rfl
       map_smul' := fun _ _ ↦ by ext; rfl
       invFun := fun ψ ↦ ψ.comp (reducedZeroHomologyLinearEquiv v₀).toLinearMap
       left_inv := fun φ ↦ by ext c; simp
       right_inv := fun ψ ↦ by ext u; simp } :
      (reducedZeroHomology V →ₗ[ℤ] ℂ) ≃ₗ[ℂ] (({v : V // v ≠ v₀} → ℤ) →ₗ[ℤ] ℂ))
    (intPiDualLinearEquiv {v : V // v ≠ v₀})

/-- Finite-dimensionality of `relSubspace ι` over `ℂ` in any relative homology sequence. -/
theorem finiteDimensional_relSubspace {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    FiniteDimensional ℂ (relSubspace ι) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    exact Module.Finite.equiv
      ((reducedZeroHomologyDualLinearEquiv v₀).symm.trans (relSubspaceLinearEquiv hseq))
  · rw [not_nonempty_iff] at hV
    have _ : Subsingleton (reducedZeroHomology V →ₗ[ℤ] ℂ) :=
      ⟨fun f g ↦ LinearMap.ext fun c ↦ by
        have hc : c = 0 := Subtype.ext (funext fun v ↦ hV.elim v); rw [hc, map_zero, map_zero]⟩
    have _ : Subsingleton (relSubspace ι) :=
      (relSubspaceLinearEquiv hseq).symm.injective.subsingleton
    exact Module.Finite.of_basis (Module.Basis.empty (M := relSubspace ι) (ι := Empty))

/-- **Exact complex dimension of the $\mathrm{Rel}$ subspace**: for any nonempty finite vertex set
`V` and any relative homology sequence `hseq`, `Module.finrank ℂ (relSubspace ι) = |V| - 1`. -/
theorem finrank_relSubspace [Nonempty V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    Module.finrank ℂ (relSubspace ι) = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : Fintype.card {x : V // x = v₀} = 1 :=
    Fintype.card_ofSubsingleton (⟨v₀, rfl⟩ : {x : V // x = v₀})
  rw [← (relSubspaceLinearEquiv hseq).finrank_eq,
    (reducedZeroHomologyDualLinearEquiv v₀).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype_compl, h1]

/-- Real dimension formula `Module.finrank ℝ (relSubspace ι) = 2 * (Fintype.card V - 1)`. -/
theorem finrank_real_relSubspace [Nonempty V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    Module.finrank ℝ (relSubspace ι) = 2 * (Fintype.card V - 1) := by
  have _ : FiniteDimensional ℂ (relSubspace ι) := finiteDimensional_relSubspace hseq
  rw [← Module.finrank_mul_finrank ℝ ℂ (relSubspace ι), Complex.finrank_real_complex,
    finrank_relSubspace hseq]

/-- `relSubspace ι = ⊥` if and only if `Fintype.card V ≤ 1` (minimal strata have trivial `Rel`). -/
theorem relSubspace_eq_bot_iff {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    relSubspace ι = ⊥ ↔ Fintype.card V ≤ 1 := by
  have _ : FiniteDimensional ℂ (relSubspace ι) := finiteDimensional_relSubspace hseq
  rw [← Submodule.finrank_eq_zero (R := ℂ) (S := relSubspace ι)]
  by_cases hV : Nonempty V
  · rw [finrank_relSubspace hseq]; have hpos : 1 ≤ Fintype.card V := Fintype.card_pos; omega
  · rw [not_nonempty_iff] at hV; have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have _ : Subsingleton (reducedZeroHomology V →ₗ[ℤ] ℂ) :=
      ⟨fun f g ↦ LinearMap.ext fun c ↦ by
        have hc : c = 0 := Subtype.ext (funext fun v ↦ hV.elim v); rw [hc, map_zero, map_zero]⟩
    have _ : Subsingleton (relSubspace ι) :=
      (relSubspaceLinearEquiv hseq).symm.injective.subsingleton
    rw [hcard, Module.finrank_zero_of_subsingleton]; simp

/-- The $\mathrm{Rel}$ subspace is `[Nontrivial]` if and only if `2 ≤ Fintype.card V`. -/
theorem nontrivial_relSubspace_iff {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    Nontrivial (relSubspace ι) ↔ 2 ≤ Fintype.card V := by
  rw [Submodule.nontrivial_iff_ne_bot, ne_eq, relSubspace_eq_bot_iff hseq]; omega

/-- Additive $\mathrm{Rel}$ translation `Φ^{Rel}_v(ξ) = ξ + v` on `H_rel →ₗ[ℤ] ℂ`. -/
def relFlow {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) : H_rel →ₗ[ℤ] ℂ :=
  ξ + v.1

/-- Definitional formula for `Dynamics.relFlow`. -/
theorem relFlow_def {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) :
    relFlow v ξ = ξ + v.1 := rfl

/-- Pointwise evaluation of `Dynamics.relFlow`. -/
@[simp, grind =] theorem relFlow_apply {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι)
    (ξ : H_rel →ₗ[ℤ] ℂ) (c : H_rel) : relFlow v ξ c = ξ c + (v : H_rel →ₗ[ℤ] ℂ) c := rfl

/-- Identity action law `relFlow 0 ξ = ξ`. -/
@[simp, grind =] theorem relFlow_zero {ι : H_abs →ₗ[ℤ] H_rel} (ξ : H_rel →ₗ[ℤ] ℂ) :
    relFlow (0 : relSubspace ι) ξ = ξ := by ext c; simp

/-- Additive group action law `relFlow (u + v) ξ = relFlow u (relFlow v ξ)`. -/
theorem relFlow_add {ι : H_abs →ₗ[ℤ] H_rel} (u v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) :
    relFlow (u + v) ξ = relFlow u (relFlow v ξ) := by
  ext c; simp only [relFlow_apply, Submodule.coe_add, LinearMap.add_apply]; ring

/-- Inverse cancellation `relFlow (-v) (relFlow v ξ) = ξ`. -/
@[simp, grind =] theorem relFlow_neg_cancel {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι)
    (ξ : H_rel →ₗ[ℤ] ℂ) : relFlow (-v) (relFlow v ξ) = ξ := by
  rw [← relFlow_add, neg_add_cancel, relFlow_zero]

/-- Every $\mathrm{Rel}$ translation preserves every absolute period `ξ (ι c)`. -/
theorem relFlow_apply_incl {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ)
    (c : H_abs) : relFlow v ξ (ι c) = ξ (ι c) := by
  change ξ (ι c) + v.1 (ι c) = ξ (ι c); rw [mem_relSubspace_iff.mp v.2 c, add_zero]

/-- `Dynamics.absPeriodRestrict` is invariant under `Dynamics.relFlow`. -/
@[simp, grind =] theorem absPeriodRestrict_relFlow {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι)
    (ξ : H_rel →ₗ[ℤ] ℂ) : absPeriodRestrict ι (relFlow v ξ) = absPeriodRestrict ι ξ := by
  ext c; rw [absPeriodRestrict_apply, absPeriodRestrict_apply, relFlow_apply_incl]

/-- **Exact symplectic area invariance under $\mathrm{Rel}$ translations**: for any finite index
type `J` and absolute cycles `aCycle bCycle : J → H_abs`, `riemannBilinearArea` is invariant. -/
theorem riemannBilinearArea_relFlow {ι : H_abs →ₗ[ℤ] H_rel} {J : Type*} [Fintype J]
    (aCycle bCycle : J → H_abs) (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) :
    riemannBilinearArea (fun j ↦ relFlow v ξ (ι (aCycle j)))
      (fun j ↦ relFlow v ξ (ι (bCycle j))) =
      riemannBilinearArea (fun j ↦ ξ (ι (aCycle j))) (fun j ↦ ξ (ι (bCycle j))) := by
  simp only [relFlow_apply_incl]

/-- Symplectic Riemann bilinear flat area functional on `H_rel →ₗ[ℤ] ℂ`. -/
def periodSymplecticArea (ι : H_abs →ₗ[ℤ] H_rel) {J : Type*} [Fintype J]
    (aCycle bCycle : J → H_abs) (ξ : H_rel →ₗ[ℤ] ℂ) : ℝ :=
  riemannBilinearArea (fun j ↦ ξ (ι (aCycle j))) (fun j ↦ ξ (ι (bCycle j)))

/-- Definitional formula for `Dynamics.periodSymplecticArea`. -/
theorem periodSymplecticArea_def (ι : H_abs →ₗ[ℤ] H_rel) {J : Type*} [Fintype J]
    (aCycle bCycle : J → H_abs) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodSymplecticArea ι aCycle bCycle ξ =
      riemannBilinearArea (fun j ↦ ξ (ι (aCycle j))) (fun j ↦ ξ (ι (bCycle j))) := rfl

/-- `Dynamics.periodSymplecticArea` is invariant under every `v : relSubspace ι`. -/
@[simp, grind =] theorem periodSymplecticArea_relFlow {ι : H_abs →ₗ[ℤ] H_rel} {J : Type*}
    [Fintype J] (aCycle bCycle : J → H_abs) (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodSymplecticArea ι aCycle bCycle (relFlow v ξ) =
      periodSymplecticArea ι aCycle bCycle ξ :=
  riemannBilinearArea_relFlow aCycle bCycle v ξ

/-- Post-composition action `(B · ξ)(c) = matTwoRealAct B (ξ c)` on `H_rel →ₗ[ℤ] ℂ`. -/
def periodMatAct (B : Matrix (Fin 2) (Fin 2) ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) : H_rel →ₗ[ℤ] ℂ :=
  ((matTwoRealAct B).restrictScalars ℤ).comp ξ

/-- Definitional formula for `Dynamics.periodMatAct`. -/
theorem periodMatAct_def (B : Matrix (Fin 2) (Fin 2) ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct B ξ = ((matTwoRealAct B).restrictScalars ℤ).comp ξ := rfl

/-- Pointwise evaluation of `Dynamics.periodMatAct`. -/
@[simp, grind =] theorem periodMatAct_apply (B : Matrix (Fin 2) (Fin 2) ℝ) (ξ : H_rel →ₗ[ℤ] ℂ)
    (c : H_rel) : periodMatAct B ξ c = matTwoRealAct B (ξ c) := rfl

/-- Identity matrix law for `Dynamics.periodMatAct`. -/
@[simp, grind =] theorem periodMatAct_one (ξ : H_rel →ₗ[ℤ] ℂ) : periodMatAct 1 ξ = ξ := by
  ext c; exact matTwoRealAct_one (ξ c)

/-- Associative matrix-multiplication law for `Dynamics.periodMatAct`. -/
@[simp, grind =] theorem periodMatAct_mul (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct (B₁ * B₂) ξ = periodMatAct B₁ (periodMatAct B₂ ξ) := by
  ext c; exact matTwoRealAct_mul B₁ B₂ (ξ c)

/-- `Dynamics.periodMatAct` fixes `0`. -/
@[simp, grind =] theorem periodMatAct_zero (B : Matrix (Fin 2) (Fin 2) ℝ) :
    periodMatAct B (0 : H_rel →ₗ[ℤ] ℂ) = 0 := by ext c; simp

/-- Additivity of `Dynamics.periodMatAct` in the period homomorphism. -/
@[simp, grind =] theorem periodMatAct_add (B : Matrix (Fin 2) (Fin 2) ℝ) (ξ₁ ξ₂ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct B (ξ₁ + ξ₂) = periodMatAct B ξ₁ + periodMatAct B ξ₂ := by
  ext c; exact map_add (matTwoRealAct B) (ξ₁ c) (ξ₂ c)

/-- Real-scalar homogeneity of `Dynamics.periodMatAct`. -/
theorem periodMatAct_real_smul (B : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct B ((r : ℂ) • ξ) = (r : ℂ) • periodMatAct B ξ := by
  ext c
  have hsmul : ∀ z : ℂ, (r : ℂ) * z = r • z := fun z ↦ (Complex.real_smul (x := r) (z := z)).symm
  change matTwoRealAct B ((r : ℂ) * ξ c) = (r : ℂ) * matTwoRealAct B (ξ c)
  rw [hsmul, map_smul, hsmul]

/-- Determinant scaling of `Dynamics.periodSymplecticArea` under `Dynamics.periodMatAct B`. -/
theorem periodSymplecticArea_periodMatAct (ι : H_abs →ₗ[ℤ] H_rel) {J : Type*} [Fintype J]
    (aCycle bCycle : J → H_abs) (B : Matrix (Fin 2) (Fin 2) ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodSymplecticArea ι aCycle bCycle (periodMatAct B ξ) =
      B.det * periodSymplecticArea ι aCycle bCycle ξ :=
  riemannBilinearArea_smul_matrix B (fun j ↦ ξ (ι (aCycle j))) (fun j ↦ ξ (ι (bCycle j)))

/-- Every `2 × 2` real matrix `B` maps `relSubspace ι` into `relSubspace ι`. -/
theorem periodMatAct_mem_relSubspace {ι : H_abs →ₗ[ℤ] H_rel} (B : Matrix (Fin 2) (Fin 2) ℝ)
    {v : H_rel →ₗ[ℤ] ℂ} (hv : v ∈ relSubspace ι) :
    periodMatAct B v ∈ relSubspace ι := by
  rw [mem_relSubspace_iff] at hv ⊢; intro c; rw [periodMatAct_apply, hv c, map_zero]

/-- **Semidirect-product intertwining law** `B · (ξ + v) = (B · ξ) + (B · v)`. -/
theorem periodMatAct_relFlow {ι : H_abs →ₗ[ℤ] H_rel} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (v : relSubspace ι) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct B (relFlow v ξ) =
      relFlow ⟨periodMatAct B v.1, periodMatAct_mem_relSubspace B v.2⟩ (periodMatAct B ξ) := by
  ext c; simp [relFlow_apply, map_add]

/-- Predicate that `v : relSubspace ι` is **horizontal real-$\mathrm{Rel}$** (purely real). -/
def IsRealRel {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) : Prop :=
  ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).im = 0

/-- Definitional unfolding of `Dynamics.IsRealRel`. -/
theorem isRealRel_def {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) :
    IsRealRel v = ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).im = 0 := rfl

/-- Characterization of `Dynamics.IsRealRel`. -/
@[simp, grind =] theorem isRealRel_iff {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι} :
    IsRealRel v ↔ ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).im = 0 := Iff.rfl

/-- Predicate that `v : relSubspace ι` is **vertical imaginary-$\mathrm{Rel}$** (purely imaginary).
-/
def IsImagRel {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) : Prop :=
  ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).re = 0

/-- Definitional unfolding of `Dynamics.IsImagRel`. -/
theorem isImagRel_def {ι : H_abs →ₗ[ℤ] H_rel} (v : relSubspace ι) :
    IsImagRel v = ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).re = 0 := rfl

/-- Characterization of `Dynamics.IsImagRel`. -/
@[simp, grind =] theorem isImagRel_iff {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι} :
    IsImagRel v ↔ ∀ c : H_rel, ((v : H_rel →ₗ[ℤ] ℂ) c).re = 0 := Iff.rfl

/-- `sl2Geodesic t` expands every horizontal real-$\mathrm{Rel}$ vector by `Real.exp t`. -/
theorem periodMatAct_sl2Geodesic_of_isRealRel {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι}
    (hv : IsRealRel v) (t : ℝ) :
    periodMatAct (sl2Geodesic t).1 v.1 = (Real.exp t : ℂ) • v.1 := by
  ext c; apply Complex.ext <;>
    simp only [periodMatAct_apply, matTwoRealAct_re, matTwoRealAct_im, sl2Geodesic_apply,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hv c] <;> ring

/-- Intertwining `g_t · (ξ + v) = g_t · ξ + e^t v` for horizontal real-$\mathrm{Rel}$ `v`. -/
theorem periodMatAct_sl2Geodesic_relFlow_of_isRealRel {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι}
    (hv : IsRealRel v) (t : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct (sl2Geodesic t).1 (relFlow v ξ) =
      relFlow ((Real.exp t : ℂ) • v) (periodMatAct (sl2Geodesic t).1 ξ) := by
  rw [periodMatAct_relFlow]; congr 1
  exact Subtype.ext (periodMatAct_sl2Geodesic_of_isRealRel hv t)

/-- `sl2Geodesic t` contracts every vertical imaginary-$\mathrm{Rel}$ vector by `Real.exp (-t)`. -/
theorem periodMatAct_sl2Geodesic_of_isImagRel {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι}
    (hv : IsImagRel v) (t : ℝ) :
    periodMatAct (sl2Geodesic t).1 v.1 = (Real.exp (-t) : ℂ) • v.1 := by
  ext c; apply Complex.ext <;>
    simp only [periodMatAct_apply, matTwoRealAct_re, matTwoRealAct_im, sl2Geodesic_apply,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hv c] <;> ring

/-- Intertwining `g_t · (ξ + v) = g_t · ξ + e^{-t} v` for vertical imaginary-$\mathrm{Rel}$ `v`. -/
theorem periodMatAct_sl2Geodesic_relFlow_of_isImagRel {ι : H_abs →ₗ[ℤ] H_rel} {v : relSubspace ι}
    (hv : IsImagRel v) (t : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct (sl2Geodesic t).1 (relFlow v ξ) =
      relFlow ((Real.exp (-t) : ℂ) • v) (periodMatAct (sl2Geodesic t).1 ξ) := by
  rw [periodMatAct_relFlow]; congr 1
  exact Subtype.ext (periodMatAct_sl2Geodesic_of_isImagRel hv t)

/-- `sl2UpperHorocycle s` fixes every horizontal real-$\mathrm{Rel}$ vector pointwise. -/
@[grind =] theorem periodMatAct_sl2UpperHorocycle_of_isRealRel {ι : H_abs →ₗ[ℤ] H_rel}
    {v : relSubspace ι} (hv : IsRealRel v) (s : ℝ) :
    periodMatAct (sl2UpperHorocycle s).1 v.1 = v.1 := by
  ext c; apply Complex.ext <;>
    simp only [periodMatAct_apply, matTwoRealAct_re, matTwoRealAct_im, sl2UpperHorocycle_apply,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, ↓reduceIte, hv c] <;> ring

/-- **Exact commutation of the upper horocycle flow with horizontal real-$\mathrm{Rel}$**:
`u_s · (ξ + v) = (u_s · ξ) + v` whenever `IsRealRel v`. -/
theorem periodMatAct_sl2UpperHorocycle_relFlow_of_isRealRel {ι : H_abs →ₗ[ℤ] H_rel}
    {v : relSubspace ι} (hv : IsRealRel v) (s : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct (sl2UpperHorocycle s).1 (relFlow v ξ) =
      relFlow v (periodMatAct (sl2UpperHorocycle s).1 ξ) := by
  rw [periodMatAct_relFlow]; congr 1
  exact Subtype.ext (periodMatAct_sl2UpperHorocycle_of_isRealRel hv s)

/-- `sl2LowerHorocycle s` fixes every vertical imaginary-$\mathrm{Rel}$ vector pointwise. -/
@[grind =] theorem periodMatAct_sl2LowerHorocycle_of_isImagRel {ι : H_abs →ₗ[ℤ] H_rel}
    {v : relSubspace ι} (hv : IsImagRel v) (s : ℝ) :
    periodMatAct (sl2LowerHorocycle s).1 v.1 = v.1 := by
  ext c; apply Complex.ext <;>
    simp only [periodMatAct_apply, matTwoRealAct_re, matTwoRealAct_im, sl2LowerHorocycle_apply,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, ↓reduceIte, hv c] <;> ring

/-- Exact commutation of `sl2LowerHorocycle s` with vertical imaginary-$\mathrm{Rel}$
translations. -/
theorem periodMatAct_sl2LowerHorocycle_relFlow_of_isImagRel {ι : H_abs →ₗ[ℤ] H_rel}
    {v : relSubspace ι} (hv : IsImagRel v) (s : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodMatAct (sl2LowerHorocycle s).1 (relFlow v ξ) =
      relFlow v (periodMatAct (sl2LowerHorocycle s).1 ξ) := by
  rw [periodMatAct_relFlow]; congr 1
  exact Subtype.ext (periodMatAct_sl2LowerHorocycle_of_isImagRel hv s)
end RelSubspaceAndFlows

/-! ### 4. Veech stabilizer conjugation, lattice invariance, and EMM orbit-closure bridge -/

section VeechAndOrbitClosure
private lemma conjAct_smul_subgroup_eq_map_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, ?_, by group⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · rwa [inv_inv] at hx
  · rw [← hxy]; convert hy using 1; group

private lemma glPosToSL2R_toGLPos (g : SL(2, ℝ)) :
    glPosToSL2R (Matrix.SpecialLinearGroup.toGLPos g) = g := by
  ext i j
  simp [glPosToSL2R_coe_matrix]

section SurfaceVeechDeform
variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α₁ α₂ : TranslationStructure S₀ p₀ κ}

/-- Under `α₁.IsLinearlyDeformedBy A.1.1 α₂` (`A : GL(2, ℝ)⁺`), `translationVeechGroup` conjugates
by `glPosToSL2R A`. -/
theorem translationVeechGroup_of_glPos_linearDeform (A : GL(2, ℝ)⁺)
    (hdef : α₁.IsLinearlyDeformedBy A.1.1 α₂) :
    translationVeechGroup α₂ =
      (translationVeechGroup α₁).map (MulAut.conj (glPosToSL2R A)).toMonoidHom := by
  have hpos : 0 < A.1.1.det := A.2
  have hconj := translationVeechGroup_of_linearDeform (B := A.1.1) hpos hdef; dsimp only at hconj
  have heq :
      (⟨(Real.sqrt A.1.1.det)⁻¹ • A.1.1, by
        rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hpos.le,
          inv_mul_cancel₀ hpos.ne']⟩ : SL(2, ℝ)) = glPosToSL2R A :=
    Subtype.ext (glPosToSL2R_coe_matrix A).symm
  rw [heq] at hconj
  exact hconj.trans (conjAct_smul_subgroup_eq_map_conj (glPosToSL2R A) (translationVeechGroup α₁))

/-- `GL(2, ℝ)⁺` linear-deformation invariance of `Dynamics.IsVeechTranslation`. -/
theorem isVeechTranslation_iff_of_glPos_linearDeform (A : GL(2, ℝ)⁺)
    (hdef : α₁.IsLinearlyDeformedBy A.1.1 α₂) :
    IsVeechTranslation α₁ ↔ IsVeechTranslation α₂ :=
  isVeechTranslation_iff_of_linearDeform A.2 hdef

/-- Under `α₁.IsLinearlyDeformedBy g.1 α₂` (`g : SL(2, ℝ)`), `translationVeechGroup` conjugates by
`g`. -/
theorem translationVeechGroup_of_sl2_linearDeform (g : SL(2, ℝ))
    (hdef : α₁.IsLinearlyDeformedBy g.1 α₂) :
    translationVeechGroup α₂ =
      (translationVeechGroup α₁).map (MulAut.conj g).toMonoidHom := by
  simpa [glPosToSL2R_toGLPos] using
    translationVeechGroup_of_glPos_linearDeform (Matrix.SpecialLinearGroup.toGLPos g) hdef

/-- `SL(2, ℝ)` linear-deformation invariance of `Dynamics.IsVeechTranslation`. -/
theorem isVeechTranslation_iff_of_sl2_linearDeform (g : SL(2, ℝ))
    (hdef : α₁.IsLinearlyDeformedBy g.1 α₂) :
    IsVeechTranslation α₁ ↔ IsVeechTranslation α₂ :=
  isVeechTranslation_iff_of_glPos_linearDeform (Matrix.SpecialLinearGroup.toGLPos g) hdef
end SurfaceVeechDeform

/-- On `Dynamics.UnitAreaTorusStratum`, the stabilizer of `QuotientGroup.mk 1` is
`specialLinearIntSubgroup 2` ($\mathrm{SL}_2(\mathbb{Z})$). -/
theorem stabilizer_unitAreaTorusStratum_one :
    MulAction.stabilizer SL(2, ℝ) (QuotientGroup.mk 1 : UnitAreaTorusStratum) =
      specialLinearIntSubgroup 2 := by
  ext B; rw [MulAction.mem_stabilizer_iff, mem_specialLinearIntSubgroup_iff]
  change (QuotientGroup.mk (B * 1) : UnitAreaTorusStratum) = QuotientGroup.mk 1 ↔ _
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, TauCeti.Lie.mem_integralSL2Subgroup]

/-- Every point of `Dynamics.UnitAreaTorusStratum` is a Veech lattice surface. -/
theorem isVeechSurface_unitAreaTorusStratum (u : UnitAreaTorusStratum) : IsVeechSurface u := by
  have h := isVeechSurface_torusStratum ((⟨1, one_pos⟩ : {r : ℝ // 0 < r}), u)
  have hstab : MulAction.stabilizer SL(2, ℝ) ((⟨1, one_pos⟩ : {r : ℝ // 0 < r}), u) =
      MulAction.stabilizer SL(2, ℝ) u := by
    ext B; simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun hB ↦ congrArg Prod.snd hB, fun hB ↦ Prod.ext rfl hB⟩
  rwa [isVeechSurface_iff, hstab, ← isVeechSurface_iff] at h

/-- **Veech stabilizer conjugation and Eskin--Mirzakhani--Mohammadi orbit-closure bridge** on the
unit-area locus `unitAreaLocus A` of any Abelian differential stratum `IsAbelianStratum g κ A`,
including uniqueness and $\mathrm{SL}_2(\mathbb{R})$-ergodicity of the canonical affine invariant
probability measure on the orbit closure. -/
@[megatheorem_corollary]
theorem veech_and_emm_orbitClosure_stratum (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    (∀ B : SL(2, ℝ),
      MulAction.stabilizer SL(2, ℝ) (B • x) =
        (MulAction.stabilizer SL(2, ℝ) x).map (MulAut.conj B).toMonoidHom ∧
      (IsVeechSurface (B • x) ↔ IsVeechSurface x)) ∧
    closure (MulAction.orbit upperParabolicSubgroup x) = closure (MulAction.orbit SL(2, ℝ) x) ∧
    IsAffineInvariantSubmanifold (abelianPeriodDim g m) A (closure (MulAction.orbit SL(2, ℝ) x)) ∧
    ∃! ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
        ν.support = closure (MulAction.orbit SL(2, ℝ) x) ∧
        ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  obtain ⟨hPeq, haff_cl, -⟩ := eskinMirzakhaniMohammadi_orbitClosure g κ A x
  let huniq_erg := PaperLib.Dynamics.eskinMirzakhaniMohammadi_uniqueCanonicalMeasure g κ A x
  obtain ⟨ν₀, ⟨haff₀, hsupp₀⟩, huniq⟩ := huniq_erg.1
  have herg₀ := huniq_erg.2 ν₀ haff₀ hsupp₀
  exact ⟨fun B ↦ ⟨MulAction.stabilizer_smul_eq_stabilizer_map_conj B x,
      isVeechSurface_smul_iff B x⟩,
    hPeq, haff_cl, ν₀, ⟨haff₀, hsupp₀, herg₀⟩,
    fun ν ⟨haff', hsupp', _⟩ ↦ huniq ν ⟨haff', hsupp'⟩⟩

end VeechAndOrbitClosure

end Dynamics
end
