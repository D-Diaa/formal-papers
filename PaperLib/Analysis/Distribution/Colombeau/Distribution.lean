module

public import PaperLib.Analysis.Distribution.Colombeau.Basic
public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.Analysis.Distribution.SubmersionPullback
public import TauCeti.Analysis.Distribution.SmulLeft

/-!
# Special Colombeau Algebras and Distributional Association

This module connects the locally convex Colombeau quotient `Colombeau.Generalized` to spaces of
smooth functions `SmoothMap Ω F` and classical Schwartz distributions `𝓓'(Ω, F)`:

1. **Special Colombeau algebras `Colombeau.SpecialColombeau`**:
   Proves `Colombeau.instHasBoundedMulSmoothMapSeminormFamily` for `SmoothMap.seminormFamily`
   on normed commutative `ℝ`-algebras, endowing `SpecialColombeau 𝕜 Ω A` with its commutative
   ring and algebra structure.
2. **Lifting continuous linear operators**:
   `Colombeau.isBounded_of_continuous` converts any continuous linear map between locally convex
   spaces into `Seminorm.IsBounded`, giving `Colombeau.liftCLM` and specializations to
   `SmoothMap.restrictCLM`, `SmoothMap.lineDerivCLM`, `SmoothMap.partialDerivCLM`,
   `SmoothMap.mulLeftCLM`, and `SmoothMap.compCLM`.
3. **Distributional association (`Colombeau.IsAssociated`, `Colombeau.IsDistAssociated`, and
   `Colombeau.IsSmoothWeakAssociated`)**:
   - `Colombeau.IsDistAssociated T w` expresses `Tendsto T (𝓝[>] 0) (𝓝 w)` in the
     compact-convergence topology of `𝓓'(Ω, F)` and establishes uniqueness as well as compatibility
     with vector-space operations, `lineDerivOp`, `smulLeftCLM`, `mapCLM`, and
     `Distribution.submersionPullbackCLM`.
   - `Colombeau.IsAssociated L u w` lifts distributional association to any generalized element
     `u : Colombeau.Generalized p` equipped with a continuous embedding `L : G →L[ℝ] 𝓓'(Ω, F)`
     (`IsNegligible p n → L (n ε) → 0` in `𝓓'(Ω, F)`).
   - `Colombeau.IsSmoothWeakAssociated μ u w` expresses weak distributional association
     `∀ φ : 𝓓(Ω, ℝ), Tendsto (fun ε ↦ ∫ x, φ x • (u₀ ε).extend x ∂μ) (𝓝[>] 0) (𝓝 (w φ))` on
     `SpecialColombeau ℝ Ω F`, well-defined modulo negligible nets, with uniqueness, linearity,
     directional derivatives (via integration by parts), and smooth multiplication compatibility.
4. **Bridges from `VeryWeakSolution` smooth nets and non-vacuity**:
   Connects `VeryWeakSolution.IsModerateSmoothNet` and `VeryWeakSolution.IsNegligibleSmoothNet`
   to `Colombeau.IsModerate` and `Colombeau.IsNegligible` on `SmoothMap Ω F`, and provides
   positive and negative non-vacuity witnesses (`1/ε` fails association while constant regular
   distributions are associated to themselves).

All results are proved under standard Lean axioms.

## Main declarations

* `Colombeau.SpecialColombeau`: the special Colombeau space
  `Generalized (SmoothMap.seminormFamily)`.
* `Colombeau.instHasBoundedMulSmoothMapSeminormFamily`,
  `Colombeau.instCommRingSpecialColombeau`, `Colombeau.instAlgebraSpecialColombeau`: bounded
  multiplication, commutative ring, and `𝕜`-algebra structure on `SpecialColombeau`.
* `Colombeau.isBounded_of_continuous`, `Colombeau.liftCLM`, `Colombeau.liftCLM_mk`,
  `Colombeau.liftCLM_const`: continuous linear operator lifting under `WithSeminorms`.
* `Colombeau.liftSmoothMapRestrict`, `Colombeau.liftSmoothMapRestrictAlgHom`,
  `Colombeau.liftSmoothMapLineDeriv`, `Colombeau.liftSmoothMapPartialDeriv`,
  `Colombeau.liftSmoothMapMulLeft`, `Colombeau.liftSmoothMapComp`: lifted calculus operators and
  presheaf/Leibniz laws on `SpecialColombeau`.
* `Colombeau.smoothMapLineDerivDerivation`, `Colombeau.liftSmoothMapLineDerivDerivation`:
  lifted directional derivations on `SpecialColombeau`.
* `Colombeau.IsDistAssociated`, `Colombeau.isDistAssociated_def`,
  `Colombeau.isDistAssociated_iff`: distributional association `T ≈ w` in `𝓓'(Ω, F)`.
* `Colombeau.IsAssociated`, `Colombeau.isAssociated_def`, `Colombeau.isAssociated_iff`:
  distributional association `u ≈ w` for generalized elements via continuous embeddings into
  `𝓓'(Ω, F)`.
* `Colombeau.IsSmoothWeakAssociated`, `Colombeau.isSmoothWeakAssociated_def`,
  `Colombeau.isSmoothWeakAssociated_iff`: weak distributional association on `SpecialColombeau`.
* `Colombeau.isModerate_smoothMap_of_isModerateSmoothNet`,
  `Colombeau.isNegligible_smoothMap_of_isNegligibleSmoothNet`: bridges from `VeryWeakSolution`
  smooth nets.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactConvergenceCLM ContDiff Distributions Topology

/-! ### Bounded Multiplication and Lifted Smooth-Map Operators -/

namespace Colombeau

section SpecialAlgebra

/-- `SmoothMap.seminormFamily` has bounded multiplication whenever `A` is a normed commutative
`ℝ`-algebra with compatible `𝕜`-module structure. -/
instance instHasBoundedMulSmoothMapSeminormFamily (𝕜 : Type*) [NormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
    (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    HasBoundedMul (SmoothMap.seminormFamily 𝕜 Ω A) where
  mul_bound j := by
    classical
    rcases j with ⟨K, n⟩
    let s : Finset (Compacts Ω × ℕ) :=
      ((Finset.range (n + 1)).image (fun i ↦ (K, i))) ∪
        ((Finset.range (n + 1)).image (fun i ↦ (K, n - i)))
    refine ⟨s, ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ),
      Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _), fun f g ↦ ?_⟩
    rw [SmoothMap.seminormFamily_apply]
    refine SmoothMap.seminorm_le_bound 𝕜 K n (f * g) (mul_nonneg (mul_nonneg
      (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (apply_nonneg _ _))
      (apply_nonneg _ _)) fun x hx ↦ ?_
    have hcongr : iteratedFDerivWithin ℝ n (f * g).extend Ω x.1 =
        iteratedFDerivWithin ℝ n (fun y ↦ f.extend y * g.extend y) Ω x.1 :=
      SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (f * g)
        (fun y ↦ by rw [f.extend_coe y, g.extend_coe y]; rfl) n x.2
    rw [hcongr]
    have hle := norm_iteratedFDerivWithin_mul_le f.contDiffOn_extend g.contDiffOn_extend
      Ω.isOpen.uniqueDiffOn x.2 (mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i f.extend Ω x.1‖ *
          ‖iteratedFDerivWithin ℝ (n - i) g.extend Ω x.1‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (s.sup (SmoothMap.seminormFamily 𝕜 Ω A) f) *
            (s.sup (SmoothMap.seminormFamily 𝕜 Ω A) g) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : (K, i) ∈ s := Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          have hi2 : (K, n - i) ∈ s := Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          have hf_le : ‖iteratedFDerivWithin ℝ i f.extend Ω x.1‖ ≤
              s.sup (SmoothMap.seminormFamily 𝕜 Ω A) f :=
            (SmoothMap.le_seminorm 𝕜 K i f hx).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := SmoothMap.seminormFamily 𝕜 Ω A) hi1) f)
          have hg_le : ‖iteratedFDerivWithin ℝ (n - i) g.extend Ω x.1‖ ≤
              s.sup (SmoothMap.seminormFamily 𝕜 Ω A) g :=
            (SmoothMap.le_seminorm 𝕜 K (n - i) g hx).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := SmoothMap.seminormFamily 𝕜 Ω A) hi2) g)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg _)) hg_le
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
            (s.sup (SmoothMap.seminormFamily 𝕜 Ω A) f) *
            (s.sup (SmoothMap.seminormFamily 𝕜 Ω A) g) := by
          simp_rw [← Finset.sum_mul]

/-- The special Colombeau space `G(Ω, F)` of generalized `F`-valued functions on an open subset
`Ω ⊆ E`. -/
abbrev SpecialColombeau (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] : Type _ :=
  Generalized (SmoothMap.seminormFamily 𝕜 Ω F)

/-- Commutative ring structure on `SpecialColombeau 𝕜 Ω 𝕜`, provided directly without triggering
stuck `SmoothMap.instCommRing` metavariables during downstream `algebraMap` synthesis. -/
instance instCommRingSpecialColombeau (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    CommRing (SpecialColombeau 𝕜 Ω 𝕜) :=
  instCommRingGeneralized (SmoothMap.seminormFamily 𝕜 Ω 𝕜)

example (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    instCommRingSpecialColombeau 𝕜 Ω =
      instCommRingGeneralized (SmoothMap.seminormFamily 𝕜 Ω 𝕜) :=
  rfl

example (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    (instCommRingSpecialColombeau 𝕜 Ω).toAddCommGroup =
      instAddCommGroupGeneralized (SmoothMap.seminormFamily 𝕜 Ω 𝕜) :=
  rfl

/-- `𝕜`-algebra structure on the scalar special Colombeau algebra `SpecialColombeau 𝕜 Ω 𝕜`,
provided directly without triggering cross-instance scalar-tower backtracking on `SmoothMap`. -/
instance instAlgebraSpecialColombeau (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    Algebra 𝕜 (SpecialColombeau 𝕜 Ω 𝕜) :=
  @instAlgebraGeneralized 𝕜 (SmoothMap Ω 𝕜) _ _ _ _ (SmoothMap.seminormFamily 𝕜 Ω 𝕜) _
    (@IsScalarTower.right 𝕜 (SmoothMap Ω 𝕜) _ _ SmoothMap.instAlgebra)
    (@Algebra.to_smulCommClass 𝕜 (SmoothMap Ω 𝕜) _ _ SmoothMap.instAlgebra)

example (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    (instAlgebraSpecialColombeau 𝕜 Ω).toSMul =
      (instModuleGeneralized (SmoothMap.seminormFamily 𝕜 Ω 𝕜)).toSMul :=
  rfl

example (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) :
    @Algebra.toModule 𝕜 (SpecialColombeau 𝕜 Ω 𝕜) _ _ (instAlgebraSpecialColombeau 𝕜 Ω) =
      instModuleGeneralized (SmoothMap.seminormFamily 𝕜 Ω 𝕜) :=
  rfl

/-- The algebra map into `SpecialColombeau 𝕜 Ω 𝕜` sends `c : 𝕜` to the constant embedding of
`SmoothMap.const c`. -/
theorem algebraMap_specialColombeau_const (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) (c : 𝕜) :
    algebraMap 𝕜 (SpecialColombeau 𝕜 Ω 𝕜) c =
      const (SmoothMap.seminormFamily 𝕜 Ω 𝕜) (SmoothMap.const c) := by
  rw [Algebra.algebraMap_eq_smul_one, ← const_one, ← map_smul]
  congr 1
  ext x
  simp

/-- Representative form of `algebraMap` into `SpecialColombeau 𝕜 Ω 𝕜`. -/
theorem algebraMap_specialColombeau_apply (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E) (c : 𝕜) :
    algebraMap 𝕜 (SpecialColombeau 𝕜 Ω 𝕜) c =
      mk (fun _ ↦ SmoothMap.const c) (isModerate_const (SmoothMap.const c)) := by
  rw [algebraMap_specialColombeau_const, const_def]

end SpecialAlgebra

section LiftCLM

variable {𝕜 G H ι ι' : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
  [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
  {p : SeminormFamily 𝕜 G ι} {q : SeminormFamily 𝕜 H ι'}

/-- Any continuous `𝕜`-linear map between spaces whose topologies are given by `WithSeminorms`
is seminorm-bounded. -/
theorem isBounded_of_continuous (hp : WithSeminorms p) (hq : WithSeminorms q)
    (L : G →L[𝕜] H) : Seminorm.IsBounded p q (L : G →ₗ[𝕜] H) := by
  intro j
  have hcont : Continuous ((q j).comp (L : G →ₗ[𝕜] H)) :=
    (hq.continuous_seminorm j).comp L.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp ((q j).comp (L : G →ₗ[𝕜] H)) hcont
  exact ⟨s, C, hC⟩

/-- Lift any continuous `𝕜`-linear map `L : G →L[𝕜] H` between locally convex spaces equipped with
`WithSeminorms` to a linear map `Generalized p →ₗ[𝕜] Generalized q`. -/
def liftCLM (hp : WithSeminorms p) (hq : WithSeminorms q) (L : G →L[𝕜] H) :
    Generalized p →ₗ[𝕜] Generalized q :=
  liftLinear (L : G →ₗ[𝕜] H) (isBounded_of_continuous hp hq L)

@[simp, grind =]
theorem liftCLM_mk (hp : WithSeminorms p) (hq : WithSeminorms q) (L : G →L[𝕜] H)
    {u : ℝ → G} (hu : IsModerate p u) :
    liftCLM hp hq L (mk u hu) =
      mk (fun ε ↦ L (u ε))
        (hu.comp_linearMap (L : G →ₗ[𝕜] H) (isBounded_of_continuous hp hq L)) := by
  unfold liftCLM
  exact liftLinear_mk (L : G →ₗ[𝕜] H) (isBounded_of_continuous hp hq L) hu

@[simp]
theorem liftCLM_const (hp : WithSeminorms p) (hq : WithSeminorms q) (L : G →L[𝕜] H) (x : G) :
    liftCLM hp hq L (const p x) = const q (L x) := by
  unfold liftCLM
  exact liftLinear_const (L : G →ₗ[𝕜] H) (isBounded_of_continuous hp hq L) x

end LiftCLM

private lemma smoothMap_lineDerivCLM_mul {E A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedCommRing A] [NormedAlgebra ℝ A] (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] {Ω : Opens E} (v : E) (f g : SmoothMap Ω A) :
    SmoothMap.lineDerivCLM 𝕜 v (f * g) =
      SmoothMap.lineDerivCLM 𝕜 v f * g + f * SmoothMap.lineDerivCLM 𝕜 v g := by
  ext x
  have hf : HasFDerivAt f.extend (fderiv ℝ f.extend x.1) x.1 :=
    ((f.contDiffAt_extend x.2).differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt g.extend (fderiv ℝ g.extend x.1) x.1 :=
    ((g.contDiffAt_extend x.2).differentiableAt (by simp)).hasFDerivAt
  have hcongr : (f * g).extend =ᶠ[𝓝 x.1] f.extend * g.extend := by
    filter_upwards [Ω.isOpen.mem_nhds x.2] with y hy
    change (f * g).extend y = f.extend y * g.extend y
    rw [(f * g).extend_apply_of_mem hy, f.extend_apply_of_mem hy, g.extend_apply_of_mem hy]
    rfl
  rw [SmoothMap.lineDerivCLM_apply_eq_fderiv, hcongr.fderiv_eq, (hf.mul hg).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_apply, SmoothMap.lineDerivCLM_apply_eq_fderiv,
    f.extend_coe, g.extend_coe]
  ring

section SmoothMapOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Restriction of special Colombeau generalized functions along an open inclusion `Ω₁ ≤ Ω₂`. -/
def liftSmoothMapRestrict {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) :
    SpecialColombeau 𝕜 Ω₂ F →ₗ[𝕜] SpecialColombeau 𝕜 Ω₁ F :=
  liftCLM (SmoothMap.withSeminorms_seminormFamily 𝕜)
    (SmoothMap.withSeminorms_seminormFamily 𝕜) (SmoothMap.restrictCLM 𝕜 h)

@[simp, grind =]
theorem liftSmoothMapRestrict_mk {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂)
    {u : ℝ → SmoothMap Ω₂ F} (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω₂ F) u) :
    liftSmoothMapRestrict 𝕜 h (mk u hu) =
      mk (fun ε ↦ SmoothMap.restrictCLM 𝕜 h (u ε))
        (hu.comp_linearMap _ (isBounded_of_continuous
          (SmoothMap.withSeminorms_seminormFamily 𝕜)
          (SmoothMap.withSeminorms_seminormFamily 𝕜) _)) := by
  unfold liftSmoothMapRestrict
  exact liftCLM_mk _ _ _ hu

/-- Directional derivative along `v : E` on special Colombeau generalized functions. -/
def liftSmoothMapLineDeriv {Ω : Opens E} (v : E) :
    SpecialColombeau 𝕜 Ω F →ₗ[𝕜] SpecialColombeau 𝕜 Ω F :=
  liftCLM (SmoothMap.withSeminorms_seminormFamily 𝕜)
    (SmoothMap.withSeminorms_seminormFamily 𝕜) (SmoothMap.lineDerivCLM 𝕜 v)

@[simp, grind =]
theorem liftSmoothMapLineDeriv_mk {Ω : Opens E} (v : E)
    {u : ℝ → SmoothMap Ω F} (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) u) :
    liftSmoothMapLineDeriv 𝕜 v (mk u hu) =
      mk (fun ε ↦ SmoothMap.lineDerivCLM 𝕜 v (u ε))
        (hu.comp_linearMap _ (isBounded_of_continuous
          (SmoothMap.withSeminorms_seminormFamily 𝕜)
          (SmoothMap.withSeminorms_seminormFamily 𝕜) _)) := by
  unfold liftSmoothMapLineDeriv
  exact liftCLM_mk _ _ _ hu

/-- Coordinate partial derivative on `SpecialColombeau 𝕜 Ω F` for
`Ω : Opens (EuclideanSpace ℝ (Fin d))`. -/
def liftSmoothMapPartialDeriv {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d) :
    SpecialColombeau 𝕜 Ω F →ₗ[𝕜] SpecialColombeau 𝕜 Ω F :=
  liftCLM (SmoothMap.withSeminorms_seminormFamily 𝕜)
    (SmoothMap.withSeminorms_seminormFamily 𝕜) (SmoothMap.partialDerivCLM 𝕜 j)

@[simp, grind =]
theorem liftSmoothMapPartialDeriv_mk {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d)
    {u : ℝ → SmoothMap Ω F} (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) u) :
    liftSmoothMapPartialDeriv 𝕜 j (mk u hu) =
      mk (fun ε ↦ SmoothMap.partialDerivCLM 𝕜 j (u ε))
        (hu.comp_linearMap _ (isBounded_of_continuous
          (SmoothMap.withSeminorms_seminormFamily 𝕜)
          (SmoothMap.withSeminorms_seminormFamily 𝕜) _)) := by
  unfold liftSmoothMapPartialDeriv
  exact liftCLM_mk _ _ _ hu

/-- Smooth pullback along a `C^∞` map `φ : E₁ → E₂` mapping `Ω₁` into `Ω₂`, lifted to
special Colombeau generalized functions. -/
def liftSmoothMapComp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (φ : E₁ → E₂) (hφ : ContDiffOn ℝ ∞ φ Ω₁) (hmaps : MapsTo φ Ω₁ Ω₂) :
    SpecialColombeau 𝕜 Ω₂ F →ₗ[𝕜] SpecialColombeau 𝕜 Ω₁ F :=
  liftCLM (SmoothMap.withSeminorms_seminormFamily 𝕜)
    (SmoothMap.withSeminorms_seminormFamily 𝕜) (SmoothMap.compCLM 𝕜 φ hφ hmaps)

@[simp, grind =]
theorem liftSmoothMapComp_mk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (φ : E₁ → E₂) (hφ : ContDiffOn ℝ ∞ φ Ω₁) (hmaps : MapsTo φ Ω₁ Ω₂)
    {u : ℝ → SmoothMap Ω₂ F} (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω₂ F) u) :
    liftSmoothMapComp 𝕜 φ hφ hmaps (mk u hu) =
      mk (fun ε ↦ SmoothMap.compCLM 𝕜 φ hφ hmaps (u ε))
        (hu.comp_linearMap _ (isBounded_of_continuous
          (SmoothMap.withSeminorms_seminormFamily 𝕜)
          (SmoothMap.withSeminorms_seminormFamily 𝕜) _)) := by
  unfold liftSmoothMapComp
  exact liftCLM_mk _ _ _ hu

/-- Smooth left multiplication by `g : SmoothMap Ω 𝕜` lifted to special Colombeau generalized
functions. -/
def liftSmoothMapMulLeft {Ω : Opens E} [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F]
    (g : SmoothMap Ω 𝕜) :
    SpecialColombeau 𝕜 Ω F →ₗ[𝕜] SpecialColombeau 𝕜 Ω F :=
  liftCLM (SmoothMap.withSeminorms_seminormFamily 𝕜)
    (SmoothMap.withSeminorms_seminormFamily 𝕜) (SmoothMap.mulLeftCLM g)

@[simp, grind =]
theorem liftSmoothMapMulLeft_mk {Ω : Opens E} [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F]
    (g : SmoothMap Ω 𝕜) {u : ℝ → SmoothMap Ω F}
    (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) u) :
    liftSmoothMapMulLeft 𝕜 g (mk u hu) =
      mk (fun ε ↦ SmoothMap.mulLeftCLM g (u ε))
        (hu.comp_linearMap _ (isBounded_of_continuous
          (SmoothMap.withSeminorms_seminormFamily 𝕜)
          (SmoothMap.withSeminorms_seminormFamily 𝕜) _)) := by
  unfold liftSmoothMapMulLeft
  exact liftCLM_mk _ _ _ hu

/-- Restricting a special Colombeau generalized function along `le_refl Ω` is the identity. -/
@[simp]
theorem liftSmoothMapRestrict_id {Ω : Opens E} (u : SpecialColombeau 𝕜 Ω F) :
    liftSmoothMapRestrict 𝕜 (le_refl Ω) u = u := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  rw [liftSmoothMapRestrict_mk]
  congr 1
  ext ε x
  simp

/-- Presheaf functoriality of restriction on `SpecialColombeau`: restricting along `Ω₁ ≤ Ω₂`
and then `Ω₂ ≤ Ω₃` equals restricting along `Ω₁ ≤ Ω₃`. -/
theorem liftSmoothMapRestrict_comp {Ω₁ Ω₂ Ω₃ : Opens E} (h₁₂ : Ω₁ ≤ Ω₂) (h₂₃ : Ω₂ ≤ Ω₃)
    (u : SpecialColombeau 𝕜 Ω₃ F) :
    liftSmoothMapRestrict 𝕜 h₁₂ (liftSmoothMapRestrict 𝕜 h₂₃ u) =
      liftSmoothMapRestrict 𝕜 (h₁₂.trans h₂₃) u := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  simp only [liftSmoothMapRestrict_mk]
  congr 1
  ext ε x
  simp

/-- Restriction commutes with the constant embedding into `SpecialColombeau`. -/
@[simp]
theorem liftSmoothMapRestrict_const {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) (f : SmoothMap Ω₂ F) :
    liftSmoothMapRestrict 𝕜 h (const (SmoothMap.seminormFamily 𝕜 Ω₂ F) f) =
      const (SmoothMap.seminormFamily 𝕜 Ω₁ F) (SmoothMap.restrictCLM 𝕜 h f) := by
  unfold liftSmoothMapRestrict
  exact liftCLM_const _ _ _ f

/-- Restriction preserves the multiplicative identity `1` on `SpecialColombeau 𝕜 Ω A`. -/
@[simp]
theorem liftSmoothMapRestrict_one {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) :
    liftSmoothMapRestrict 𝕜 h (1 : SpecialColombeau 𝕜 Ω₂ A) = 1 := by
  rw [← const_one, ← const_one, liftSmoothMapRestrict_const]
  congr 1
  ext x
  simp [SmoothMap.restrictCLM_apply]

/-- Restriction preserves multiplication on `SpecialColombeau 𝕜 Ω A`. -/
@[simp]
theorem liftSmoothMapRestrict_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂)
    (u w : SpecialColombeau 𝕜 Ω₂ A) :
    liftSmoothMapRestrict 𝕜 h (u * w) =
      liftSmoothMapRestrict 𝕜 h u * liftSmoothMapRestrict 𝕜 h w := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  obtain ⟨g, hg, rfl⟩ := exists_rep w
  simp only [← mk_mul, liftSmoothMapRestrict_mk]
  congr 1
  ext ε x
  simp

/-- Restriction of scalar special Colombeau functions along `Ω₁ ≤ Ω₂` as a unital `𝕜`-algebra
homomorphism. -/
def liftSmoothMapRestrictAlgHom [NormedAlgebra ℝ 𝕜] {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) :
    SpecialColombeau 𝕜 Ω₂ 𝕜 →ₐ[𝕜] SpecialColombeau 𝕜 Ω₁ 𝕜 where
  toFun := liftSmoothMapRestrict 𝕜 h
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := liftSmoothMapRestrict_one 𝕜 h
  map_mul' := liftSmoothMapRestrict_mul 𝕜 h
  commutes' c := by
    rw [algebraMap_specialColombeau_const, algebraMap_specialColombeau_const,
      liftSmoothMapRestrict_const]
    congr 1
    ext x
    simp [SmoothMap.restrictCLM_apply]

@[simp, grind =]
theorem liftSmoothMapRestrictAlgHom_apply [NormedAlgebra ℝ 𝕜] {Ω₁ Ω₂ : Opens E}
    (h : Ω₁ ≤ Ω₂) (u : SpecialColombeau 𝕜 Ω₂ 𝕜) :
    liftSmoothMapRestrictAlgHom 𝕜 h u = liftSmoothMapRestrict 𝕜 h u := by
  unfold liftSmoothMapRestrictAlgHom
  rfl

/-- Restriction commutes with directional differentiation on `SpecialColombeau`. -/
theorem liftSmoothMapRestrict_lineDeriv {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) (v : E)
    (u : SpecialColombeau 𝕜 Ω₂ F) :
    liftSmoothMapRestrict 𝕜 h (liftSmoothMapLineDeriv 𝕜 v u) =
      liftSmoothMapLineDeriv 𝕜 v (liftSmoothMapRestrict 𝕜 h u) := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  simp only [liftSmoothMapRestrict_mk, liftSmoothMapLineDeriv_mk]
  congr 1
  funext ε
  exact congrArg (fun L ↦ L (f ε)) (SmoothMap.lineDerivCLM_comp_restrictCLM 𝕜 h v).symm

/-- Leibniz product rule for directional derivatives on `SpecialColombeau 𝕜 Ω A`. -/
theorem liftSmoothMapLineDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] {Ω : Opens E} (v : E)
    (u w : SpecialColombeau 𝕜 Ω A) :
    liftSmoothMapLineDeriv 𝕜 v (u * w) =
      liftSmoothMapLineDeriv 𝕜 v u * w + u * liftSmoothMapLineDeriv 𝕜 v w := by
  unfold liftSmoothMapLineDeriv liftCLM
  exact liftLinear_mul _ _ (smoothMap_lineDerivCLM_mul 𝕜 v) u w

/-- Directional derivatives annihilate `1` in `SpecialColombeau 𝕜 Ω A`. -/
@[simp]
theorem liftSmoothMapLineDeriv_one {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] {Ω : Opens E} (v : E) :
    liftSmoothMapLineDeriv 𝕜 v (1 : SpecialColombeau 𝕜 Ω A) = 0 := by
  unfold liftSmoothMapLineDeriv liftCLM
  exact liftLinear_const_one_of_leibniz _ _ (smoothMap_lineDerivCLM_mul 𝕜 v)

/-- Schwarz symmetry of mixed directional derivatives on `SpecialColombeau 𝕜 Ω F`. -/
theorem liftSmoothMapLineDeriv_comm {Ω : Opens E} (v w : E) (u : SpecialColombeau 𝕜 Ω F) :
    liftSmoothMapLineDeriv 𝕜 v (liftSmoothMapLineDeriv 𝕜 w u) =
      liftSmoothMapLineDeriv 𝕜 w (liftSmoothMapLineDeriv 𝕜 v u) := by
  unfold liftSmoothMapLineDeriv liftCLM
  exact liftLinear_comp_comm _ _ _ _ (SmoothMap.lineDerivCLM_comm 𝕜 v w) u

/-- Coordinate partial derivatives on `SpecialColombeau` agree with directional derivatives
along the standard basis vectors. -/
theorem liftSmoothMapPartialDeriv_eq_lineDeriv {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d) (u : SpecialColombeau 𝕜 Ω F) :
    liftSmoothMapPartialDeriv 𝕜 j u =
      liftSmoothMapLineDeriv 𝕜 (EuclideanSpace.single j 1) u := by
  unfold liftSmoothMapPartialDeriv liftSmoothMapLineDeriv
  rfl

/-- Leibniz product rule for coordinate partial derivatives on `SpecialColombeau 𝕜 Ω A`. -/
theorem liftSmoothMapPartialDeriv_mul {d : ℕ} {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d) (u w : SpecialColombeau 𝕜 Ω A) :
    liftSmoothMapPartialDeriv 𝕜 j (u * w) =
      liftSmoothMapPartialDeriv 𝕜 j u * w + u * liftSmoothMapPartialDeriv 𝕜 j w := by
  simp only [liftSmoothMapPartialDeriv_eq_lineDeriv]
  exact liftSmoothMapLineDeriv_mul 𝕜 (EuclideanSpace.single j 1) u w

/-- Coordinate partial derivatives annihilate `1` in `SpecialColombeau 𝕜 Ω A`. -/
@[simp]
theorem liftSmoothMapPartialDeriv_one {d : ℕ} {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d) :
    liftSmoothMapPartialDeriv 𝕜 j (1 : SpecialColombeau 𝕜 Ω A) = 0 := by
  rw [liftSmoothMapPartialDeriv_eq_lineDeriv]
  exact liftSmoothMapLineDeriv_one 𝕜 (EuclideanSpace.single j 1)

/-- Schwarz symmetry of mixed coordinate partial derivatives on `SpecialColombeau`. -/
theorem liftSmoothMapPartialDeriv_comm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i j : Fin d) (u : SpecialColombeau 𝕜 Ω F) :
    liftSmoothMapPartialDeriv 𝕜 i (liftSmoothMapPartialDeriv 𝕜 j u) =
      liftSmoothMapPartialDeriv 𝕜 j (liftSmoothMapPartialDeriv 𝕜 i u) := by
  simp only [liftSmoothMapPartialDeriv_eq_lineDeriv]
  exact liftSmoothMapLineDeriv_comm 𝕜 _ _ u

end SmoothMapOperators

section SmoothMapDerivations

/-- Directional derivative along `v : E` as a `𝕜`-derivation on `SmoothMap Ω 𝕜`. -/
def smoothMapLineDerivDerivation (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (v : E) :
    Derivation 𝕜 (SmoothMap Ω 𝕜) (SmoothMap Ω 𝕜) where
  toLinearMap := (SmoothMap.lineDerivCLM 𝕜 v).toLinearMap
  map_one_eq_zero' := SmoothMap.lineDerivCLM_const 𝕜 v 1
  leibniz' f g := by
    change SmoothMap.lineDerivCLM 𝕜 v (f * g) =
      f * SmoothMap.lineDerivCLM 𝕜 v g + g * SmoothMap.lineDerivCLM 𝕜 v f
    rw [smoothMap_lineDerivCLM_mul]
    ring

theorem smoothMapLineDerivDerivation_apply (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (v : E)
    (f : SmoothMap Ω 𝕜) :
    smoothMapLineDerivDerivation 𝕜 v f = SmoothMap.lineDerivCLM 𝕜 v f := by
  unfold smoothMapLineDerivDerivation
  rfl

/-- Seminorm boundedness of the directional derivative `SmoothMap.lineDerivCLM`. -/
theorem isBounded_lineDerivCLM (𝕜 : Type*) [NormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} (v : E) :
    Seminorm.IsBounded (SmoothMap.seminormFamily 𝕜 Ω F) (SmoothMap.seminormFamily 𝕜 Ω F)
      (SmoothMap.lineDerivCLM 𝕜 v).toLinearMap := by
  rintro ⟨K, n⟩
  refine ⟨{(K, n + 1)}, ⟨‖v‖, norm_nonneg v⟩, ?_⟩
  rw [Seminorm.le_def]
  intro f
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, SmoothMap.seminormFamily_apply,
    Finset.sup_singleton]
  refine SmoothMap.seminorm_le_bound 𝕜 K n _
    (mul_nonneg (norm_nonneg v) (apply_nonneg _ _)) fun x hx ↦ ?_
  have hcongr :
      iteratedFDerivWithin ℝ n (SmoothMap.lineDerivCLM 𝕜 v f).extend Ω x.1 =
        iteratedFDerivWithin ℝ n (fun y ↦ fderivWithin ℝ f.extend Ω y v) Ω x.1 :=
    SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn _ (fun _ ↦ rfl) n x.2
  rw [hcongr]
  have hfd : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ f.extend Ω) Ω x.1 :=
    (f.contDiffOn_extend.fderivWithin Ω.isOpen.uniqueDiffOn (by simp)).contDiffWithinAt x.2
  calc
    ‖iteratedFDerivWithin ℝ n (fun y ↦ fderivWithin ℝ f.extend Ω y v) Ω x.1‖
        ≤ ‖v‖ * ‖iteratedFDerivWithin ℝ n (fderivWithin ℝ f.extend Ω) Ω x.1‖ :=
          norm_iteratedFDerivWithin_clm_apply_const hfd Ω.isOpen.uniqueDiffOn x.2
            (mod_cast le_top)
    _ = ‖v‖ * ‖iteratedFDerivWithin ℝ (n + 1) f.extend Ω x.1‖ := by
          rw [norm_iteratedFDerivWithin_fderivWithin Ω.isOpen.uniqueDiffOn x.2]
    _ ≤ ‖v‖ * SmoothMap.seminorm 𝕜 K (n + 1) f :=
          mul_le_mul_of_nonneg_left (SmoothMap.le_seminorm 𝕜 K (n + 1) f hx) (norm_nonneg v)

private lemma isBounded_smoothMapLineDerivDerivation (𝕜 : Type*) [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (v : E) :
    Seminorm.IsBounded (SmoothMap.seminormFamily 𝕜 Ω 𝕜) (SmoothMap.seminormFamily 𝕜 Ω 𝕜)
      (smoothMapLineDerivDerivation 𝕜 v).toLinearMap := by
  have heq : (smoothMapLineDerivDerivation 𝕜 (Ω := Ω) v).toLinearMap =
      (SmoothMap.lineDerivCLM 𝕜 v).toLinearMap := by
    unfold smoothMapLineDerivDerivation
    rfl
  rw [heq]
  exact isBounded_lineDerivCLM 𝕜 v

/-- Directional derivative along `v : E` as a `𝕜`-derivation on `SpecialColombeau 𝕜 Ω 𝕜`. -/
def liftSmoothMapLineDerivDerivation (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (v : E) :
    Derivation 𝕜 (SpecialColombeau 𝕜 Ω 𝕜) (SpecialColombeau 𝕜 Ω 𝕜) :=
  liftDerivation (smoothMapLineDerivDerivation 𝕜 v)
    (isBounded_smoothMapLineDerivDerivation 𝕜 v)

theorem liftSmoothMapLineDerivDerivation_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (v : E) (u : SpecialColombeau 𝕜 Ω 𝕜) :
    liftSmoothMapLineDerivDerivation 𝕜 v u = liftSmoothMapLineDeriv 𝕜 v u := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  unfold liftSmoothMapLineDerivDerivation liftSmoothMapLineDeriv liftCLM
  rw [liftDerivation_mk, liftLinear_mk]
  congr 1

@[simp, grind =]
theorem liftSmoothMapLineDerivDerivation_mk (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (v : E)
    {u : ℝ → SmoothMap Ω 𝕜} (hu : IsModerate (SmoothMap.seminormFamily 𝕜 Ω 𝕜) u) :
    liftSmoothMapLineDerivDerivation 𝕜 v (mk u hu) =
      mk (fun ε ↦ SmoothMap.lineDerivCLM 𝕜 v (u ε))
        (hu.comp_linearMap _ (isBounded_lineDerivCLM 𝕜 v)) := by
  unfold liftSmoothMapLineDerivDerivation
  rw [liftDerivation_mk]
  congr 1

/-- Mixed directional derivations on `SpecialColombeau 𝕜 Ω 𝕜` commute. -/
theorem liftSmoothMapLineDerivDerivation_comm (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (v w : E)
    (u : SpecialColombeau 𝕜 Ω 𝕜) :
    liftSmoothMapLineDerivDerivation 𝕜 v (liftSmoothMapLineDerivDerivation 𝕜 w u) =
      liftSmoothMapLineDerivDerivation 𝕜 w (liftSmoothMapLineDerivDerivation 𝕜 v u) := by
  unfold liftSmoothMapLineDerivDerivation
  exact liftDerivation_comp_comm _ _ _ _ (SmoothMap.lineDerivCLM_comm 𝕜 v w) u

end SmoothMapDerivations

/-! ### Distributional Association in `𝓓'(Ω, F)` -/

section DistAssociation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Distributional association `T ≈ w` for a one-parameter net of classical distributions
`T : ℝ → 𝓓'(Ω, F)` and a limit distribution `w : 𝓓'(Ω, F)`, meaning convergence
`T ε → w` in `𝓓'(Ω, F)` as `ε → 0⁺`. -/
def IsDistAssociated (T : ℝ → 𝓓'(Ω, F)) (w : 𝓓'(Ω, F)) : Prop :=
  Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 w)

/-- Definitional unfolding of `Colombeau.IsDistAssociated`. -/
theorem isDistAssociated_def (T : ℝ → 𝓓'(Ω, F)) (w : 𝓓'(Ω, F)) :
    IsDistAssociated T w = Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  unfold IsDistAssociated; rfl

/-- Characterization of `Colombeau.IsDistAssociated T w`. -/
@[simp, grind =]
theorem isDistAssociated_iff {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)} :
    IsDistAssociated T w ↔ Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 w) :=
  Iff.rfl

section TopologicalOps

/-- Uniqueness of the associated limit distribution in `𝓓'(Ω, F)` when `F` is Hausdorff. -/
theorem IsDistAssociated.unique [T2Space F] {T : ℝ → 𝓓'(Ω, F)} {w₁ w₂ : 𝓓'(Ω, F)}
    (h₁ : IsDistAssociated T w₁) (h₂ : IsDistAssociated T w₂) : w₁ = w₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Distributional association implies pointwise convergence on every test function `φ : 𝓓(Ω, ℝ)`.
-/
theorem IsDistAssociated.tendsto_eval {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)}
    (h : IsDistAssociated T w) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun ε ↦ T ε φ) (𝓝[>] (0 : ℝ)) (𝓝 (w φ)) :=
  (continuous_eval_const φ).continuousAt.tendsto.comp h

/-- Constant distribution nets are associated to themselves. -/
theorem isDistAssociated_const (w : 𝓓'(Ω, F)) : IsDistAssociated (fun _ ↦ w) w :=
  tendsto_const_nhds

/-- Distributional association is preserved under addition. -/
theorem IsDistAssociated.add {T₁ T₂ : ℝ → 𝓓'(Ω, F)} {w₁ w₂ : 𝓓'(Ω, F)}
    (h₁ : IsDistAssociated T₁ w₁) (h₂ : IsDistAssociated T₂ w₂) :
    IsDistAssociated (T₁ + T₂) (w₁ + w₂) :=
  Filter.Tendsto.add h₁ h₂

/-- Distributional association is preserved under negation. -/
theorem IsDistAssociated.neg {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)}
    (h : IsDistAssociated T w) : IsDistAssociated (-T) (-w) :=
  Filter.Tendsto.neg h

/-- Distributional association is preserved under subtraction. -/
theorem IsDistAssociated.sub {T₁ T₂ : ℝ → 𝓓'(Ω, F)} {w₁ w₂ : 𝓓'(Ω, F)}
    (h₁ : IsDistAssociated T₁ w₁) (h₂ : IsDistAssociated T₂ w₂) :
    IsDistAssociated (T₁ - T₂) (w₁ - w₂) :=
  Filter.Tendsto.sub h₁ h₂

/-- Distributional association is preserved under real scalar multiplication. -/
theorem IsDistAssociated.smul [ContinuousSMul ℝ F] (c : ℝ) {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)}
    (h : IsDistAssociated T w) : IsDistAssociated (c • T) (c • w) :=
  Filter.Tendsto.const_smul h c

variable [ContinuousSMul ℝ F]

/-- Distributional association commutes with continuous linear postcomposition `mapCLM`. -/
theorem IsDistAssociated.mapCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']
    (A : F →L[ℝ] F') {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)} (h : IsDistAssociated T w) :
    IsDistAssociated (fun ε ↦ Distribution.mapCLM A (T ε)) (Distribution.mapCLM A w) :=
  (Distribution.mapCLM (Ω := Ω) (n := ⊤) A).continuous.continuousAt.tendsto.comp h

/-- Distributional association is preserved by directional differentiation `LineDeriv.lineDerivOp`.
-/
theorem IsDistAssociated.lineDerivOp (v : E) {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)}
    (h : IsDistAssociated T w) :
    IsDistAssociated (fun ε ↦ LineDeriv.lineDerivOp v (T ε)) (LineDeriv.lineDerivOp v w) :=
  (Distribution.lineDerivCLM (Ω := Ω) (F := F) (k := ⊤) (n := ⊤)
    v).continuous.continuousAt.tendsto.comp h

/-- Distributional association is preserved by smooth left multiplication
`Distribution.smulLeftCLM`. -/
theorem IsDistAssociated.smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {T : ℝ → 𝓓'(Ω, F)} {w : 𝓓'(Ω, F)} (h : IsDistAssociated T w) :
    IsDistAssociated (fun ε ↦ Distribution.smulLeftCLM hg (T ε))
      (Distribution.smulLeftCLM hg w) :=
  (Distribution.smulLeftCLM (Ω := Ω) (F := F) (n := ⊤) hg).continuous.continuousAt.tendsto.comp h

/-- Distributional association commutes with pullback along a real-valued smooth submersion. -/
theorem IsDistAssociated.submersionPullbackCLM [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω' : Opens ℝ} {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) {T : ℝ → 𝓓'(Ω', F)} {w : 𝓓'(Ω', F)}
    (h : IsDistAssociated T w) :
    IsDistAssociated (fun ε ↦ Distribution.submersionPullbackCLM μ f hf hmaps hsub (T ε))
      (Distribution.submersionPullbackCLM μ f hf hmaps hsub w) :=
  Distribution.tendsto_submersionPullbackCLM μ hf hmaps hsub h

end TopologicalOps

end DistAssociation

section GenAssociation

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {ι : Type*} {p : SeminormFamily ℝ G ι}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- Distributional association `u ≈ w` for a generalized element `u : Colombeau.Generalized p`
equipped with a continuous linear map `L : G →L[ℝ] 𝓓'(Ω, F)` under `WithSeminorms p`: there exists
(equivalently, for every) moderate representative `u₀` of `u`, the distribution net `L (u₀ ε)`
is distributionally associated with `w`. -/
def IsAssociated (L : G →L[ℝ] 𝓓'(Ω, F)) (u : Generalized p) (w : 𝓓'(Ω, F)) : Prop :=
  ∀ {u₀ : ℝ → G} (hu₀ : IsModerate p u₀), mk u₀ hu₀ = u →
    IsDistAssociated (fun ε ↦ L (u₀ ε)) w

/-- Definitional unfolding of `Colombeau.IsAssociated`. -/
theorem isAssociated_def (L : G →L[ℝ] 𝓓'(Ω, F)) (u : Generalized p) (w : 𝓓'(Ω, F)) :
    IsAssociated L u w =
      (∀ {u₀ : ℝ → G} (hu₀ : IsModerate p u₀), mk u₀ hu₀ = u →
        IsDistAssociated (fun ε ↦ L (u₀ ε)) w) := by
  unfold IsAssociated; rfl

/-- Characterization of `Colombeau.IsAssociated L (mk u₀ hu₀) w` when `WithSeminorms p` holds:
any single representative suffices because negligible perturbations vanish in `𝓓'(Ω, F)`. -/
@[simp, grind =]
theorem isAssociated_iff (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F))
    {u₀ : ℝ → G} (hu₀ : IsModerate p u₀) (w : 𝓓'(Ω, F)) :
    IsAssociated L (mk u₀ hu₀) w ↔ IsDistAssociated (fun ε ↦ L (u₀ ε)) w := by
  constructor
  · intro h
    exact h hu₀ rfl
  · intro h u₁ hu₁ hmk
    have hdiff_neg : IsNegligible p (u₁ - u₀) := (mk_eq_mk_iff hu₁ hu₀).mp hmk
    have hzero : Tendsto (fun ε ↦ L (u₁ ε - u₀ ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Pi.sub_apply, map_zero] using
        L.continuous.continuousAt.tendsto.comp (hdiff_neg.tendsto_zero hp)
    have heq : (fun ε ↦ L (u₁ ε)) = fun ε ↦ L (u₁ ε - u₀ ε) + L (u₀ ε) := by
      ext ε
      rw [← map_add, sub_add_cancel]
    rw [isDistAssociated_iff, heq]
    simpa only [zero_add] using hzero.add h

/-- Uniqueness of associated distributions for `Colombeau.IsAssociated`. -/
theorem IsAssociated.unique [T2Space F] (L : G →L[ℝ] 𝓓'(Ω, F)) {u : Generalized p}
    {w₁ w₂ : 𝓓'(Ω, F)} (h₁ : IsAssociated L u w₁) (h₂ : IsAssociated L u w₂) : w₁ = w₂ := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  exact (h₁ hu₀ rfl).unique (h₂ hu₀ rfl)

/-- Every constant generalized element `const p x` is associated to `L x`. -/
theorem isAssociated_const (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F)) (x : G) :
    IsAssociated L (const p x) (L x) := by
  rw [const_def, isAssociated_iff hp]
  exact isDistAssociated_const (L x)

/-- Distributional association of generalized elements is preserved by addition. -/
theorem IsAssociated.add (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F))
    {u v : Generalized p} {w₁ w₂ : 𝓓'(Ω, F)}
    (hu : IsAssociated L u w₁) (hv : IsAssociated L v w₂) :
    IsAssociated L (u + v) (w₁ + w₂) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  obtain ⟨v₀, hv₀, rfl⟩ := exists_rep v
  rw [← mk_add, isAssociated_iff hp]
  rw [isAssociated_iff hp] at hu hv
  have heq : (fun ε ↦ L ((u₀ + v₀) ε)) = (fun ε ↦ L (u₀ ε)) + (fun ε ↦ L (v₀ ε)) := by
    ext ε φ
    change L (u₀ ε + v₀ ε) φ = (L (u₀ ε) + L (v₀ ε)) φ
    rw [map_add, add_apply]
  rw [isDistAssociated_iff, heq]
  exact hu.add hv

/-- Distributional association of generalized elements is preserved by negation. -/
theorem IsAssociated.neg (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F))
    {u : Generalized p} {w : 𝓓'(Ω, F)} (hu : IsAssociated L u w) :
    IsAssociated L (-u) (-w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [← mk_neg, isAssociated_iff hp]
  rw [isAssociated_iff hp] at hu
  have heq : (fun ε ↦ L ((-u₀) ε)) = -(fun ε ↦ L (u₀ ε)) := by
    ext ε φ
    change L (-u₀ ε) φ = (-L (u₀ ε)) φ
    rw [map_neg, neg_apply]
  rw [isDistAssociated_iff, heq]
  exact hu.neg

/-- Distributional association of generalized elements is preserved by subtraction. -/
theorem IsAssociated.sub (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F))
    {u v : Generalized p} {w₁ w₂ : 𝓓'(Ω, F)}
    (hu : IsAssociated L u w₁) (hv : IsAssociated L v w₂) :
    IsAssociated L (u - v) (w₁ - w₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hu.add hp L (hv.neg hp L)

/-- Distributional association of generalized elements is preserved by real scalar
multiplication. -/
theorem IsAssociated.smul (hp : WithSeminorms p) (L : G →L[ℝ] 𝓓'(Ω, F))
    (c : ℝ) {u : Generalized p} {w : 𝓓'(Ω, F)} (hu : IsAssociated L u w) :
    IsAssociated L (c • u) (c • w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [← mk_smul, isAssociated_iff hp]
  rw [isAssociated_iff hp] at hu
  have heq : (fun ε ↦ L ((c • u₀) ε)) = c • (fun ε ↦ L (u₀ ε)) := by
    ext ε φ
    change L (c • u₀ ε) φ = (c • L (u₀ ε)) φ
    rw [map_smul, smul_apply]
  rw [isDistAssociated_iff, heq]
  exact hu.smul c

end GenAssociation

/-! ### Weak Distributional Association on `SpecialColombeau ℝ Ω F` -/

section SmoothWeakAssociation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

private lemma smoothMap_extend_locallyIntegrableOn [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ] (f : SmoothMap Ω F) :
    LocallyIntegrableOn f.extend Ω μ :=
  f.contDiffOn_extend.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet

private lemma negligible_smoothMap_integral_tendsto_zero
    [MeasurableSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {n : ℝ → SmoothMap Ω F} (hn : IsNegligible (SmoothMap.seminormFamily ℝ Ω F) n)
    (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun ε ↦ ∫ x, φ x • (n ε).extend x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Kset : Set Ω := ((↑) : Ω → E) ⁻¹' tsupport (φ : E → ℝ)
  have hKc : IsCompact Kset :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      φ.hasCompactSupport (by simpa using φ.tsupport_subset)
  let K : Compacts Ω := ⟨Kset, hKc⟩
  have h0 : Tendsto (fun ε ↦ SmoothMap.seminorm ℝ K 0 (n ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htn := hn.tendsto_zero (SmoothMap.withSeminorms_seminormFamily ℝ)
    have hcont : Continuous (fun f : SmoothMap Ω F ↦ SmoothMap.seminorm ℝ K 0 f) :=
      (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).continuous_seminorm (K, 0)
    have hsn : SmoothMap.seminorm ℝ K 0 (0 : SmoothMap Ω F) = 0 := map_zero _
    simpa only [Function.comp_def, hsn] using hcont.continuousAt.tendsto.comp htn
  let Mφ : ℝ := ‖(φ : BoundedContinuousFunction E ℝ)‖
  let Cμ : ℝ := μ.real (tsupport (φ : E → ℝ))
  have hbd : ∀ ε : ℝ, ‖∫ x, φ x • (n ε).extend x ∂μ‖ ≤
      (Mφ * Cμ) * SmoothMap.seminorm ℝ K 0 (n ε) := fun ε ↦ by
    have hsupp_in :
        Function.support (fun x ↦ φ x • (n ε).extend x) ⊆ tsupport (φ : E → ℝ) := by
      intro x hx
      by_contra hnot
      apply hx
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have hnorm_on : ∀ x ∈ tsupport (φ : E → ℝ),
        ‖φ x • (n ε).extend x‖ ≤ Mφ * SmoothMap.seminorm ℝ K 0 (n ε) := fun x hx ↦ by
      have hxΩ : x ∈ Ω := φ.tsupport_subset hx
      have hxK : (⟨x, hxΩ⟩ : Ω) ∈ K := hx
      rw [norm_smul, (n ε).extend_apply_of_mem hxΩ]
      exact mul_le_mul ((φ : BoundedContinuousFunction E ℝ).norm_coe_le_norm x)
        (SmoothMap.norm_apply_le_seminorm ℝ K (n ε) hxK) (norm_nonneg _) (norm_nonneg _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      by_contra hne; exact hx (hsupp_in hne)]
    calc ‖∫ x in tsupport (φ : E → ℝ), φ x • (n ε).extend x ∂μ‖
        ≤ (Mφ * SmoothMap.seminorm ℝ K 0 (n ε)) * μ.real (tsupport (φ : E → ℝ)) :=
          norm_setIntegral_le_of_norm_le_const φ.hasCompactSupport.measure_lt_top hnorm_on
      _ = (Mφ * Cμ) * SmoothMap.seminorm ℝ K 0 (n ε) := by ring
  have hmul : Tendsto (fun ε ↦ (Mφ * Cμ) * SmoothMap.seminorm ℝ K 0 (n ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h0)
  exact squeeze_zero_norm (fun ε ↦ hbd ε) hmul

/-- Weak distributional association `u ≈ w` for a special Colombeau generalized function
`u : SpecialColombeau ℝ Ω F` against a distribution `w : 𝓓'(Ω, F)` with respect to `μ`: for every
representative `u₀` of `u` and every test function `φ : 𝓓(Ω, ℝ)`,
`∫ x, φ x • (u₀ ε).extend x ∂μ → w φ` as `ε → 0⁺`. -/
def IsSmoothWeakAssociated [MeasurableSpace E] (μ : Measure E)
    (u : SpecialColombeau ℝ Ω F) (w : 𝓓'(Ω, F)) : Prop :=
  ∀ {u₀ : ℝ → SmoothMap Ω F} (hu₀ : IsModerate (SmoothMap.seminormFamily ℝ Ω F) u₀),
    mk u₀ hu₀ = u → ∀ φ : 𝓓(Ω, ℝ),
      Tendsto (fun ε ↦ ∫ x, φ x • (u₀ ε).extend x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (w φ))

/-- Definitional unfolding of `Colombeau.IsSmoothWeakAssociated`. -/
theorem isSmoothWeakAssociated_def [MeasurableSpace E] (μ : Measure E)
    (u : SpecialColombeau ℝ Ω F) (w : 𝓓'(Ω, F)) :
    IsSmoothWeakAssociated μ u w =
      (∀ {u₀ : ℝ → SmoothMap Ω F} (hu₀ : IsModerate (SmoothMap.seminormFamily ℝ Ω F) u₀),
        mk u₀ hu₀ = u → ∀ φ : 𝓓(Ω, ℝ),
          Tendsto (fun ε ↦ ∫ x, φ x • (u₀ ε).extend x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (w φ))) := by
  unfold IsSmoothWeakAssociated; rfl

/-- Representative-independent characterization of `Colombeau.IsSmoothWeakAssociated`: checking
weak convergence on a single moderate representative `u₀` suffices. -/
@[simp, grind =]
theorem isSmoothWeakAssociated_iff [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u₀ : ℝ → SmoothMap Ω F} (hu₀ : IsModerate (SmoothMap.seminormFamily ℝ Ω F) u₀)
    (w : 𝓓'(Ω, F)) :
    IsSmoothWeakAssociated μ (mk u₀ hu₀) w ↔ ∀ φ : 𝓓(Ω, ℝ),
      Tendsto (fun ε ↦ ∫ x, φ x • (u₀ ε).extend x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (w φ)) := by
  constructor
  · intro h φ
    exact h hu₀ rfl φ
  · intro h u₁ hu₁ hmk φ
    have hdiff : IsNegligible (SmoothMap.seminormFamily ℝ Ω F) (u₁ - u₀) :=
      (mk_eq_mk_iff hu₁ hu₀).mp hmk
    have hzero := negligible_smoothMap_integral_tendsto_zero μ hdiff φ
    have heq : (fun ε ↦ ∫ x, φ x • (u₁ ε).extend x ∂μ) =
        fun ε ↦ (∫ x, φ x • ((u₁ - u₀) ε).extend x ∂μ) +
          ∫ x, φ x • (u₀ ε).extend x ∂μ := by
      ext ε
      have hi1 : Integrable (fun x ↦ φ x • ((u₁ - u₀) ε).extend x) μ :=
        φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ ((u₁ - u₀) ε))
      have hi0 : Integrable (fun x ↦ φ x • (u₀ ε).extend x) μ :=
        φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ (u₀ ε))
      rw [← integral_add hi1 hi0]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change φ x • (u₁ ε).extend x =
        φ x • ((u₁ ε - u₀ ε).extend x) + φ x • (u₀ ε).extend x
      rw [SmoothMap.extend_sub, Pi.sub_apply, smul_sub, sub_add_cancel]
    rw [heq]
    simpa only [zero_add] using hzero.add (h φ)

/-- Uniqueness of the weakly associated distribution on `SpecialColombeau ℝ Ω F`. -/
theorem IsSmoothWeakAssociated.unique [MeasurableSpace E] (μ : Measure E)
    {u : SpecialColombeau ℝ Ω F} {w₁ w₂ : 𝓓'(Ω, F)}
    (h₁ : IsSmoothWeakAssociated μ u w₁) (h₂ : IsSmoothWeakAssociated μ u w₂) : w₁ = w₂ := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  ext φ
  exact tendsto_nhds_unique (h₁ hu₀ rfl φ) (h₂ hu₀ rfl φ)

/-- If the regular distributions `Distribution.ofFun Ω (u₀ ε).extend μ ⊤` are associated to
`w` in `𝓓'(Ω, F)`, then `mk u₀ hu₀` is weakly associated to `w`. -/
theorem isSmoothWeakAssociated_of_isDistAssociated [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u₀ : ℝ → SmoothMap Ω F} (hu₀ : IsModerate (SmoothMap.seminormFamily ℝ Ω F) u₀)
    {w : 𝓓'(Ω, F)}
    (h : IsDistAssociated (fun ε ↦ Distribution.ofFun Ω (u₀ ε).extend μ ⊤) w) :
    IsSmoothWeakAssociated μ (mk u₀ hu₀) w := by
  rw [isSmoothWeakAssociated_iff μ hu₀]
  intro φ
  have heval := h.tendsto_eval φ
  simpa only [Distribution.ofFun_apply (smoothMap_extend_locallyIntegrableOn μ (u₀ _))] using heval

/-- Constant smooth maps embed weakly associated to their regular distributions
`Distribution.ofFun`. -/
theorem isSmoothWeakAssociated_const [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (f : SmoothMap Ω F) :
    IsSmoothWeakAssociated μ (const (SmoothMap.seminormFamily ℝ Ω F) f)
      (Distribution.ofFun Ω f.extend μ ⊤) := by
  rw [const_def,
    isSmoothWeakAssociated_iff μ (isModerate_const (p := SmoothMap.seminormFamily ℝ Ω F) f)]
  intro φ
  rw [Distribution.ofFun_apply (smoothMap_extend_locallyIntegrableOn μ f)]
  exact tendsto_const_nhds

/-- Weak distributional association is preserved under addition. -/
theorem IsSmoothWeakAssociated.add [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u v : SpecialColombeau ℝ Ω F} {w₁ w₂ : 𝓓'(Ω, F)}
    (hu : IsSmoothWeakAssociated μ u w₁) (hv : IsSmoothWeakAssociated μ v w₂) :
    IsSmoothWeakAssociated μ (u + v) (w₁ + w₂) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  obtain ⟨v₀, hv₀, rfl⟩ := exists_rep v
  rw [← mk_add, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu hv
  intro φ
  have heq : (fun ε ↦ ∫ x, φ x • ((u₀ + v₀) ε).extend x ∂μ) =
      fun ε ↦ (∫ x, φ x • (u₀ ε).extend x ∂μ) + (∫ x, φ x • (v₀ ε).extend x ∂μ) := by
    ext ε
    have h1 := φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ (u₀ ε))
    have h2 := φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ (v₀ ε))
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change φ x • (u₀ ε + v₀ ε).extend x = φ x • (u₀ ε).extend x + φ x • (v₀ ε).extend x
    rw [SmoothMap.extend_add, Pi.add_apply, smul_add]
  rw [heq, add_apply]
  exact (hu φ).add (hv φ)

/-- Weak distributional association is preserved under negation. -/
theorem IsSmoothWeakAssociated.neg [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u : SpecialColombeau ℝ Ω F} {w : 𝓓'(Ω, F)} (hu : IsSmoothWeakAssociated μ u w) :
    IsSmoothWeakAssociated μ (-u) (-w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [← mk_neg, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu
  intro φ
  have heq : (fun ε ↦ ∫ x, φ x • ((-u₀) ε).extend x ∂μ) =
      fun ε ↦ -(∫ x, φ x • (u₀ ε).extend x ∂μ) := by
    ext ε
    have hsub : (fun x ↦ φ x • ((-u₀) ε).extend x) = fun x ↦ -(φ x • (u₀ ε).extend x) := by
      ext x
      change φ x • (-u₀ ε).extend x = -(φ x • (u₀ ε).extend x)
      rw [SmoothMap.extend_neg, Pi.neg_apply, smul_neg]
    rw [hsub, integral_neg]
  rw [heq, neg_apply]
  exact (hu φ).neg

/-- Weak distributional association is preserved under subtraction. -/
theorem IsSmoothWeakAssociated.sub [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u v : SpecialColombeau ℝ Ω F} {w₁ w₂ : 𝓓'(Ω, F)}
    (hu : IsSmoothWeakAssociated μ u w₁) (hv : IsSmoothWeakAssociated μ v w₂) :
    IsSmoothWeakAssociated μ (u - v) (w₁ - w₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hu.add μ (hv.neg μ)

/-- Weak distributional association is preserved under real scalar multiplication. -/
theorem IsSmoothWeakAssociated.smul [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ] (c : ℝ)
    {u : SpecialColombeau ℝ Ω F} {w : 𝓓'(Ω, F)} (hu : IsSmoothWeakAssociated μ u w) :
    IsSmoothWeakAssociated μ (c • u) (c • w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [← mk_smul, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu
  intro φ
  have heq : (fun ε ↦ ∫ x, φ x • ((c • u₀) ε).extend x ∂μ) =
      fun ε ↦ c • (∫ x, φ x • (u₀ ε).extend x ∂μ) := by
    ext ε
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change φ x • (c • u₀ ε).extend x = c • (φ x • (u₀ ε).extend x)
    rw [SmoothMap.extend_smul, Pi.smul_apply, smul_comm c]
  rw [heq, smul_apply]
  exact (hu φ).const_smul c

/-- Weak distributional association is preserved by smooth left multiplication when the multiplier
extends smoothly to `E` (`g : E → ℝ`, `ContDiff ℝ ∞ g`). -/
theorem IsSmoothWeakAssociated.mulLeftCLM [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) {u : SpecialColombeau ℝ Ω F} {w : 𝓓'(Ω, F)}
    (hu : IsSmoothWeakAssociated μ u w) :
    IsSmoothWeakAssociated μ
      (liftSmoothMapMulLeft ℝ (SmoothMap.ofContDiff g hg) u)
      (Distribution.smulLeftCLM (hg.of_le (mod_cast le_top : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)) w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [liftSmoothMapMulLeft_mk, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu
  intro φ
  let hgTop : ContDiff ℝ (⊤ : ℕ∞) g := hg.of_le (mod_cast le_top : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)
  have heq : (fun ε ↦ ∫ x, φ x • (SmoothMap.mulLeftCLM (SmoothMap.ofContDiff g hg) (u₀ ε)).extend x
      ∂μ) = fun ε ↦ ∫ x, (TestFunction.smulLeftCLM hgTop φ) x • (u₀ ε).extend x ∂μ := by
    ext ε
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · change φ x • (SmoothMap.mulLeftCLM (SmoothMap.ofContDiff g hg) (u₀ ε)).extend x =
        (TestFunction.smulLeftCLM hgTop φ) x • (u₀ ε).extend x
      rw [(SmoothMap.mulLeftCLM _ (u₀ ε)).extend_apply_of_mem hx, SmoothMap.mulLeftCLM_apply,
        SmoothMap.ofContDiff_apply, (u₀ ε).extend_apply_of_mem hx, TestFunction.smulLeftCLM_apply,
        smul_eq_mul, smul_smul, mul_comm (φ x) (g x), mul_smul]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp [hφ0, TestFunction.smulLeftCLM_apply]
  rw [heq, Distribution.smulLeftCLM_apply]
  exact hu (TestFunction.smulLeftCLM hgTop φ)

/-- Weak distributional association intertwines `liftSmoothMapLineDeriv` with
`LineDeriv.lineDerivOp` against any additive Haar measure `μ`. -/
theorem IsSmoothWeakAssociated.lineDerivCLM [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (v : E)
    {u : SpecialColombeau ℝ Ω F} {w : 𝓓'(Ω, F)} (hu : IsSmoothWeakAssociated μ u w) :
    IsSmoothWeakAssociated μ (liftSmoothMapLineDeriv ℝ v u) (LineDeriv.lineDerivOp v w) := by
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [liftSmoothMapLineDeriv_mk, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu
  intro φ
  have h1 : ∀ ε : ℝ, ∫ x, φ x • (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x ∂μ =
      -∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x ∂μ := fun ε ↦ by
    have hsm : Integrable (fun x ↦ (φ : E → ℝ) x • fderiv ℝ (u₀ ε).extend x v) μ := by
      have hint_d : Integrable (fun x ↦ (φ : E → ℝ) x •
          (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x) μ :=
        φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ _)
      refine hint_d.congr (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · change φ x • (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x =
          φ x • fderiv ℝ (u₀ ε).extend x v
        rw [(SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend_apply_of_mem hx,
          SmoothMap.lineDerivCLM_apply_eq_fderiv]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
        simp [hφ0]
    have hfd_supp : ∀ x ∈ tsupport (φ : E → ℝ),
        HasFDerivAt (u₀ ε).extend (fderiv ℝ (u₀ ε).extend x) x := fun x hx ↦
      (((u₀ ε).contDiffAt_extend (φ.tsupport_subset hx)).differentiableAt (by simp)).hasFDerivAt
    have hφd : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x) μ := by
      let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v φ
      have hld : ∀ x : E, dφ x = fderiv ℝ (φ : E → ℝ) x v := fun x ↦ by
        change (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x = _
        rw [TestFunction.lineDerivCLM_apply_of_le le_top,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hint_ld := dφ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ (u₀ ε))
      refine hint_ld.congr (ae_of_all _ fun x ↦ ?_)
      change dφ x • (u₀ ε).extend x = fderiv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x
      rw [hld x]
    have hφd_cont : ∀ x ∈ tsupport (u₀ ε).extend, HasFDerivAt (φ : E → ℝ)
        (fderiv ℝ (φ : E → ℝ) x) x := fun x _ ↦
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hibp := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (μ := μ) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (v := v)
      (f := (φ : E → ℝ)) (f' := fun x ↦ fderiv ℝ (φ : E → ℝ) x)
      (g := (u₀ ε).extend) (g' := fun x ↦ fderiv ℝ (u₀ ε).extend x)
      hφd hsm (φ.integrable_smul (smoothMap_extend_locallyIntegrableOn μ (u₀ ε)))
      hφd_cont hfd_supp
    have hleft : ∫ x, φ x • (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x ∂μ =
        ∫ x, φ x • fderiv ℝ (u₀ ε).extend x v ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · change φ x • (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x =
          φ x • fderiv ℝ (u₀ ε).extend x v
        rw [(SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend_apply_of_mem hx,
          SmoothMap.lineDerivCLM_apply_eq_fderiv]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
        simp [hφ0]
    have hright : ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x ∂μ =
        ∫ x, fderiv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change lineDeriv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x =
        fderiv ℝ (φ : E → ℝ) x v • (u₀ ε).extend x
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [hleft, hright]
    exact hibp
  have heq : (fun ε ↦ ∫ x, φ x • (SmoothMap.lineDerivCLM ℝ v (u₀ ε)).extend x ∂μ) =
      fun ε ↦ ∫ x, (-(TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ))) x • (u₀ ε).extend x ∂μ := by
    ext ε
    rw [h1 ε, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [TestFunction.lineDerivCLM_apply_of_le le_top, neg_smul]
  rw [heq, Distribution.lineDerivOp_apply_apply]
  exact hu (-TestFunction.lineDerivCLM ℝ v φ)

end SmoothWeakAssociation

/-! ### Bridges from `VeryWeakSolution` Smooth Nets and Non-Vacuity Witnesses -/

section SmoothNetBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct a `SmoothMap Ω F` net from a smooth spatial net `v : ℝ → E → F` satisfying
`ContDiff ℝ ∞ (v ε)` for `ε ∈ Ioc 0 1` (using `0` outside `Ioc 0 1`). -/
def smoothMapNetOfContDiff (Ω : Opens E) (v : ℝ → E → F)
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) : ℝ → SmoothMap Ω F :=
  fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then SmoothMap.ofContDiff (v ε) (hv ε hε) else 0

@[simp, grind =]
theorem smoothMapNetOfContDiff_apply_of_mem {Ω : Opens E} {v : ℝ → E → F}
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (x : Ω) :
    smoothMapNetOfContDiff Ω v hv ε x = v ε x.1 := by
  simp [smoothMapNetOfContDiff, hε]

/-- Every `VeryWeakSolution.IsModerateSmoothNet` yields a `Colombeau.IsModerate` net in
`SmoothMap Ω F` with respect to `SmoothMap.seminormFamily 𝕜 Ω F`. -/
theorem isModerate_smoothMap_of_isModerateSmoothNet (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (Ω : Opens E) {v : ℝ → E → F}
    (hv : VeryWeakSolution.IsModerateSmoothNet v) :
    IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) (smoothMapNetOfContDiff Ω v hv.1) := by
  rw [isModerate_iff]
  rintro ⟨K, n⟩
  let Kambient : Set E := ((↑) : Ω → E) '' (K : Set Ω)
  have hKambient : IsCompact Kambient := K.isCompact.image continuous_subtype_val
  obtain ⟨N, c, hc, hbd⟩ := hv.2 Kambient hKambient n
  refine ⟨N, c, hc, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
  rw [SmoothMap.seminormFamily_apply]
  refine SmoothMap.seminorm_le_bound 𝕜 K n _ (mul_nonneg hc.le (zpow_nonneg hε.1.le _))
    fun x hx ↦ ?_
  have hxamb : x.1 ∈ Kambient := ⟨x, hx, rfl⟩
  have heq : iteratedFDerivWithin ℝ n (smoothMapNetOfContDiff Ω v hv.1 ε).extend Ω x.1 =
      iteratedFDeriv ℝ n (v ε) x.1 := by
    have hcongr : iteratedFDerivWithin ℝ n (smoothMapNetOfContDiff Ω v hv.1 ε).extend Ω x.1 =
        iteratedFDerivWithin ℝ n (v ε) Ω x.1 :=
      SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn _ (fun y ↦
        (smoothMapNetOfContDiff_apply_of_mem hv.1 hε y).symm) n x.2
    rw [hcongr, iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2]
  rw [heq]
  exact hbd ε hε x.1 hxamb

/-- Every `VeryWeakSolution.IsNegligibleSmoothNet` yields a `Colombeau.IsNegligible` net in
`SmoothMap Ω F` with respect to `SmoothMap.seminormFamily 𝕜 Ω F`. -/
theorem isNegligible_smoothMap_of_isNegligibleSmoothNet (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (Ω : Opens E) {v : ℝ → E → F}
    (hv : VeryWeakSolution.IsNegligibleSmoothNet v) :
    IsNegligible (SmoothMap.seminormFamily 𝕜 Ω F) (smoothMapNetOfContDiff Ω v hv.1) := by
  rw [isNegligible_iff]
  rintro ⟨K, n⟩ q
  let Kambient : Set E := ((↑) : Ω → E) '' (K : Set Ω)
  have hKambient : IsCompact Kambient := K.isCompact.image continuous_subtype_val
  obtain ⟨c, hc, hbd⟩ := hv.2 Kambient hKambient n q
  refine ⟨c, hc, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
  rw [SmoothMap.seminormFamily_apply]
  refine SmoothMap.seminorm_le_bound 𝕜 K n _ (mul_nonneg hc.le (pow_nonneg hε.1.le q))
    fun x hx ↦ ?_
  have hxamb : x.1 ∈ Kambient := ⟨x, hx, rfl⟩
  have heq : iteratedFDerivWithin ℝ n (smoothMapNetOfContDiff Ω v hv.1 ε).extend Ω x.1 =
      iteratedFDeriv ℝ n (v ε) x.1 := by
    have hcongr : iteratedFDerivWithin ℝ n (smoothMapNetOfContDiff Ω v hv.1 ε).extend Ω x.1 =
        iteratedFDerivWithin ℝ n (v ε) Ω x.1 :=
      SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn _ (fun y ↦
        (smoothMapNetOfContDiff_apply_of_mem hv.1 hε y).symm) n x.2
    rw [hcongr, iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2]
  rw [heq]
  exact hbd ε hε x.1 hxamb

end SmoothNetBridge

section NonVacuity

/-- Positive non-vacuity witness: the constant `1` on `(⊤ : Opens ℝ)` in `SpecialColombeau ℝ ⊤ ℝ`
is weakly associated with the regular Lebesgue distribution `1`. -/
theorem exists_isSmoothWeakAssociated_const_one :
    ∃ (u : SpecialColombeau ℝ (⊤ : Opens ℝ) ℝ) (w : 𝓓'((⊤ : Opens ℝ), ℝ)),
      u ≠ 0 ∧ IsSmoothWeakAssociated volume u w := by
  refine ⟨1, Distribution.ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℝ)) volume ⊤, ?_, ?_⟩
  · intro h0
    have hinj := const_injective (p := SmoothMap.seminormFamily ℝ (⊤ : Opens ℝ) ℝ) fun f hf ↦ by
      have hex : ∃ x : (⊤ : Opens ℝ), f x ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (SmoothMap.ext h)
      obtain ⟨x, hx⟩ := hex
      refine ⟨({x}, 0), ne_of_gt ?_⟩
      rw [SmoothMap.seminormFamily_apply]
      exact lt_of_lt_of_le (norm_pos_iff.mpr hx)
        (SmoothMap.norm_apply_le_seminorm ℝ {x} f (by simp))
    have h10 : (1 : SmoothMap (⊤ : Opens ℝ) ℝ) = 0 := hinj (by
      rw [const_one, map_zero, h0])
    have hval := congrArg (fun f : SmoothMap (⊤ : Opens ℝ) ℝ ↦ f ⟨0, trivial⟩) h10
    simp at hval
  · have hext : (1 : SmoothMap (⊤ : Opens ℝ) ℝ).extend = fun _ : ℝ ↦ (1 : ℝ) := by
      ext x
      rw [(1 : SmoothMap (⊤ : Opens ℝ) ℝ).extend_apply_of_mem (Set.mem_univ x)]
      rfl
    rw [← hext, ← const_one (p := SmoothMap.seminormFamily ℝ (⊤ : Opens ℝ) ℝ)]
    apply isSmoothWeakAssociated_const

/-- Negative non-vacuity witness: the singular net `fun ε ↦ ε⁻¹ • δ_0` is not associated with any
distribution `w : 𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem exists_not_isDistAssociated :
    ∃ T : ℝ → 𝓓'((⊤ : Opens ℝ), ℝ), ∀ w : 𝓓'((⊤ : Opens ℝ), ℝ), ¬ IsDistAssociated T w := by
  refine ⟨fun ε ↦ ε⁻¹ • Distribution.delta (0 : ℝ), fun w hw ↦ ?_⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hten : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (w φ)) := by
    have hev := hw.tendsto_eval φ
    have hb0 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simpa [hb0] using hev
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero (w φ) hten

end NonVacuity

end Colombeau

end
