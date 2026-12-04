module

public import PaperLib.GroupTheory.Amenable.BiInvariant
public import PaperLib.GroupTheory.Amenable.DayFixedPoint
public import PaperLib.GroupTheory.Amenable.DiscreteMean
public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.Amenable.Growth
public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.GroupTheory.Amenable.Average
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Complex
public import TauCeti.GroupTheory.Amenable.Content
public import TauCeti.GroupTheory.Amenable.Extension
public import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Cross-Stack Amenability Bridge: Means, Følner Nets, Day Fixed Points, and Growth

This module bridges the topological-group amenability hierarchy (`TauCeti.Amenable`,
`TauCeti.Mean`, `TauCeti.ComplexMean`, `TauCeti.Mean.contentEquiv`, `TauCeti.Mean.ofIsFoelner`)
with the discrete and functional-analytic amenability hierarchy in `PaperLib`
(`lp.DiscreteMean`, `Semigroup.IsLeftAmenable`, `Monoid.IsTopologicallyAmenable`,
`TauCeti.Mean.IsBiInvariant`, `Group.HasSubexponentialGrowth`, and `Group.IsElementaryAmenable`).

## Main declarations

* `GroupTheory.Amenable.CrossStackInterop.tauCetiMeanEquivDiscreteMean`,
  `GroupTheory.Amenable.CrossStackInterop.discreteMeanEquivProbContent`,
  `GroupTheory.Amenable.CrossStackInterop.isLeftInvariant_tauCetiMean_iff_isLeftInvariantMean`,
  `GroupTheory.Amenable.CrossStackInterop.tauCetiAmenable_iff_discreteMean`:
  explicit bijections between `TauCeti.Mean G`, `lp.DiscreteMean G`, and finitely additive
  probability contents on any discrete group `G`, preserving left invariance and identifying
  `TauCeti.Amenable G` with `Semigroup.IsLeftAmenable G`.
* `GroupTheory.Amenable.CrossStackInterop.crossStack_amenable_tfae`,
  `GroupTheory.Amenable.CrossStackInterop.amenable_iff_dayFixedPoint_bridge`,
  `GroupTheory.Amenable.CrossStackInterop.amenable_iff_biInvariant_mean`,
  `GroupTheory.Amenable.CrossStackInterop.amenable_iff_foelner_net`,
  `GroupTheory.Amenable.CrossStackInterop.foelner_net_to_invariant_discreteMean`:
  eight-way cross-stack equivalence linking real and complex left-invariant means,
  inversion-symmetric bi-invariant means, finitely additive probability contents, discrete
  `ℓ^∞(G, ℝ)` means, Følner nets, Day's convex-combination fixed-point property without local
  convexity, and non-paradoxicality.
* `GroupTheory.Amenable.CrossStackInterop.subexponentialGrowth_implies_tauCetiAmenable`,
  `GroupTheory.Amenable.CrossStackInterop.elementaryAmenable_implies_tauCetiAmenable`,
  `GroupTheory.Amenable.CrossStackInterop.elementaryAmenable_closure_summary`,
  `GroupTheory.Amenable.CrossStackInterop.elementaryAmenable_of_directed_iSup`,
  `GroupTheory.Amenable.CrossStackInterop.containsFreeTwo_not_tauCetiAmenable`:
  cross-stack transfer of subexponential word growth and elementary amenability (with subgroup,
  quotient, extension, and directed-union closure) and von Neumann's non-amenability obstruction
  for groups containing `FreeGroup (Fin 2)`.
* `GroupTheory.Amenable.CrossStackInterop.witness_int_crossStack_amenable`,
  `GroupTheory.Amenable.CrossStackInterop.witness_freeGroup_finTwo_not_amenable`:
  non-degenerate positive and negative witnesses under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise lp

universe u v w

namespace GroupTheory.Amenable.CrossStackInterop

/-! ### 1. Equivalence between `TauCeti.Mean` and `lp.DiscreteMean` on discrete groups -/

section MeanEquiv

/-- Embed a bounded continuous function `f : G →ᵇ ℝ` into `ℓ^∞(G, ℝ)` by forgetting continuity. -/
def boundedToLInfty (G : Type u) [TopologicalSpace G] (f : G →ᵇ ℝ) : ℓ^∞(G, ℝ) :=
  lp.ofForallNormLe (fun x : G ↦ f x) ‖f‖ fun x ↦ f.norm_coe_le_norm x

/-- Pointwise evaluation of `boundedToLInfty`. -/
@[simp, grind =]
theorem boundedToLInfty_apply {G : Type u} [TopologicalSpace G] (f : G →ᵇ ℝ) (x : G) :
    boundedToLInfty G f x = f x :=
  lp.ofForallNormLe_apply _ _ _ x

/-- Promote an element `f : ℓ^∞(G, ℝ)` on a discrete space `G` to a bounded continuous function
`G →ᵇ ℝ`. -/
def lInftyToBounded (G : Type u) [TopologicalSpace G] [DiscreteTopology G]
    (f : ℓ^∞(G, ℝ)) : G →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : G ↦ f x, continuous_of_discreteTopology⟩ (2 * ‖f‖) fun x y ↦ by
      have hx : ‖f x‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f x
      have hy : ‖f y‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f y
      calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm (f x) (f y)
        _ ≤ ‖f‖ + ‖f‖ := add_le_add hx hy
        _ = 2 * ‖f‖ := (two_mul _).symm

/-- Pointwise evaluation of `lInftyToBounded`. -/
@[simp, grind =]
theorem lInftyToBounded_apply {G : Type u} [TopologicalSpace G] [DiscreteTopology G]
    (f : ℓ^∞(G, ℝ)) (x : G) :
    lInftyToBounded G f x = f x :=
  (rfl)

/-- Left inverse between `boundedToLInfty` and `lInftyToBounded`. -/
@[simp]
theorem lInftyToBounded_boundedToLInfty {G : Type u} [TopologicalSpace G] [DiscreteTopology G]
    (f : G →ᵇ ℝ) :
    lInftyToBounded G (boundedToLInfty G f) = f := by
  ext x
  simp

/-- Right inverse between `boundedToLInfty` and `lInftyToBounded`. -/
@[simp]
theorem boundedToLInfty_lInftyToBounded {G : Type u} [TopologicalSpace G] [DiscreteTopology G]
    (f : ℓ^∞(G, ℝ)) :
    boundedToLInfty G (lInftyToBounded G f) = f := by
  ext x
  simp

private lemma boundedToLInfty_one (G : Type u) [TopologicalSpace G] :
    boundedToLInfty G (1 : G →ᵇ ℝ) = (1 : ℓ^∞(G, ℝ)) := by
  ext x
  simp

private lemma lInftyToBounded_one (G : Type u) [TopologicalSpace G] [DiscreteTopology G] :
    lInftyToBounded G (1 : ℓ^∞(G, ℝ)) = (1 : G →ᵇ ℝ) := by
  ext x
  simp

private lemma lInftyToBounded_add {G : Type u} [TopologicalSpace G] [DiscreteTopology G]
    (f g : ℓ^∞(G, ℝ)) :
    lInftyToBounded G (f + g) = lInftyToBounded G f + lInftyToBounded G g := by
  ext x
  simp

private lemma lInftyToBounded_smul {G : Type u} [TopologicalSpace G] [DiscreteTopology G]
    (c : ℝ) (f : ℓ^∞(G, ℝ)) :
    lInftyToBounded G (c • f) = c • lInftyToBounded G f := by
  ext x
  simp

private lemma boundedToLInfty_add {G : Type u} [TopologicalSpace G] (f g : G →ᵇ ℝ) :
    boundedToLInfty G (f + g) = boundedToLInfty G f + boundedToLInfty G g := by
  ext x
  simp

private lemma boundedToLInfty_smul {G : Type u} [TopologicalSpace G] (c : ℝ) (f : G →ᵇ ℝ) :
    boundedToLInfty G (c • f) = c • boundedToLInfty G f := by
  ext x
  simp

/-- Convert a `TauCeti.Mean G` on a discrete group `G` into a discrete mean `lp.DiscreteMean G`. -/
def tauCetiMeanToDiscreteMean {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : TauCeti.Mean G) : lp.DiscreteMean G :=
  lp.DiscreteMean.mk₀
    { toFun := fun f ↦ (TauCeti.Mean.boundedContinuousFunctionEquiv G m).1 (lInftyToBounded G f)
      map_add' := fun f g ↦ by
        rw [lInftyToBounded_add, map_add]
      map_smul' := fun c f ↦ by
        rw [lInftyToBounded_smul, map_smul, RingHom.id_apply] }
    (fun f hf ↦ by
      refine map_nonneg (TauCeti.Mean.boundedContinuousFunctionEquiv G m).1 ?_
      intro x
      exact hf x)
    (by
      change (TauCeti.Mean.boundedContinuousFunctionEquiv G m).1 (lInftyToBounded G 1) = 1
      rw [lInftyToBounded_one]
      exact (TauCeti.Mean.boundedContinuousFunctionEquiv G m).2)

/-- Convert a discrete mean `μ : lp.DiscreteMean G` on a discrete group `G` into a
`TauCeti.Mean G`. -/
def discreteMeanToTauCetiMean {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (μ : lp.DiscreteMean G) : TauCeti.Mean G :=
  (TauCeti.Mean.boundedContinuousFunctionEquiv G).symm
    ⟨{ toLinearMap :=
        { toFun := fun f ↦ μ (boundedToLInfty G f)
          map_add' := fun f g ↦ by
            rw [boundedToLInfty_add, map_add]
          map_smul' := fun c f ↦ by
            rw [boundedToLInfty_smul, map_smul, RingHom.id_apply] }
       monotone' := fun f g hfg ↦ by
        refine OrderHomClass.mono μ fun x ↦ ?_
        simpa using hfg x },
     by
      change μ (boundedToLInfty G (1 : G →ᵇ ℝ)) = 1
      rw [boundedToLInfty_one, μ.map_one]⟩

/-- Evaluation formula for `tauCetiMeanToDiscreteMean`. -/
@[simp, grind =]
theorem tauCetiMeanToDiscreteMean_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : TauCeti.Mean G) (f : ℓ^∞(G, ℝ)) :
    tauCetiMeanToDiscreteMean m f =
      m ((TauCeti.UCB.discreteAlgEquiv G).symm (lInftyToBounded G f)) := by
  simp [tauCetiMeanToDiscreteMean, lp.DiscreteMean.mk₀_apply]

/-- Evaluation formula for `discreteMeanToTauCetiMean`. -/
@[simp, grind =]
theorem discreteMeanToTauCetiMean_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (μ : lp.DiscreteMean G) (f : TauCeti.UCB G) :
    discreteMeanToTauCetiMean μ f = μ (boundedToLInfty G (f : G →ᵇ ℝ)) := by
  rw [discreteMeanToTauCetiMean, TauCeti.Mean.boundedContinuousFunctionEquiv_symm_apply]
  rfl

/-- Canonical equivalence between `TauCeti.Mean G` and `lp.DiscreteMean G` on any discrete group
`G`. -/
def tauCetiMeanEquivDiscreteMean (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Mean G ≃ lp.DiscreteMean G where
  toFun := tauCetiMeanToDiscreteMean
  invFun := discreteMeanToTauCetiMean
  left_inv m := by
    ext f
    rw [discreteMeanToTauCetiMean_apply, tauCetiMeanToDiscreteMean_apply,
      lInftyToBounded_boundedToLInfty]
    have hcoe : TauCeti.UCB.discreteAlgEquiv G f = (f : G →ᵇ ℝ) :=
      TauCeti.UCB.discreteAlgEquiv_apply f
    rw [← hcoe]
    exact congrArg m ((TauCeti.UCB.discreteAlgEquiv G).symm_apply_apply f)
  right_inv μ := by
    ext f
    rw [tauCetiMeanToDiscreteMean_apply, discreteMeanToTauCetiMean_apply]
    have hcoe : (((TauCeti.UCB.discreteAlgEquiv G).symm (lInftyToBounded G f) : TauCeti.UCB G) :
        G →ᵇ ℝ) = lInftyToBounded G f := by
      rw [← TauCeti.UCB.discreteAlgEquiv_apply]
      exact (TauCeti.UCB.discreteAlgEquiv G).apply_symm_apply (lInftyToBounded G f)
    rw [hcoe, boundedToLInfty_lInftyToBounded]

/-- Forward evaluation of `tauCetiMeanEquivDiscreteMean`. -/
@[simp]
theorem tauCetiMeanEquivDiscreteMean_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : TauCeti.Mean G) :
    tauCetiMeanEquivDiscreteMean G m = tauCetiMeanToDiscreteMean m :=
  (rfl)

/-- Backward evaluation of `tauCetiMeanEquivDiscreteMean`. -/
@[simp]
theorem tauCetiMeanEquivDiscreteMean_symm_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (μ : lp.DiscreteMean G) :
    (tauCetiMeanEquivDiscreteMean G).symm μ = discreteMeanToTauCetiMean μ :=
  (rfl)

/-- Canonical equivalence between discrete means `lp.DiscreteMean G` and finitely additive
probability contents `{ν : AddContent ℝ≥0∞ Set.univ // ν Set.univ = 1}` via
`TauCeti.Mean.contentEquiv`. -/
def discreteMeanEquivProbContent (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    lp.DiscreteMean G ≃ {ν : AddContent ℝ≥0∞ (Set.univ : Set (Set G)) // ν Set.univ = 1} :=
  (tauCetiMeanEquivDiscreteMean G).symm.trans (TauCeti.Mean.contentEquiv G)

/-- Forward evaluation of `discreteMeanEquivProbContent`. -/
@[simp]
theorem discreteMeanEquivProbContent_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (μ : lp.DiscreteMean G) :
    (discreteMeanEquivProbContent G μ : AddContent ℝ≥0∞ (Set.univ : Set (Set G))) =
      (discreteMeanToTauCetiMean μ).toContent := by
  change (TauCeti.Mean.contentEquiv G (discreteMeanToTauCetiMean μ) :
    AddContent ℝ≥0∞ (Set.univ : Set (Set G))) = (discreteMeanToTauCetiMean μ).toContent
  exact TauCeti.Mean.coe_contentEquiv_apply (discreteMeanToTauCetiMean μ)

/-- Backward evaluation of `discreteMeanEquivProbContent`. -/
@[simp]
theorem discreteMeanEquivProbContent_symm_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (ν : {ν : AddContent ℝ≥0∞ (Set.univ : Set (Set G)) // ν Set.univ = 1}) :
    (discreteMeanEquivProbContent G).symm ν =
      tauCetiMeanToDiscreteMean ((TauCeti.Mean.contentEquiv G).symm ν) :=
  (rfl)

/-- A `TauCeti.Mean G` on a discrete group `G` is left-invariant if and only if its image under
`tauCetiMeanEquivDiscreteMean` is a left-invariant discrete mean in the sense of
`Semigroup.IsLeftInvariantMean`. -/
theorem isLeftInvariant_tauCetiMean_iff_isLeftInvariantMean {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (m : TauCeti.Mean G) :
    m.IsLeftInvariant ↔ Semigroup.IsLeftInvariantMean (tauCetiMeanEquivDiscreteMean G m) := by
  rw [TauCeti.Mean.isLeftInvariant_iff_boundedContinuousFunction,
    Semigroup.isLeftInvariantMean_iff]
  constructor
  · intro hm g
    ext f
    rw [lp.DiscreteMean.map_apply, tauCetiMeanEquivDiscreteMean_apply,
      tauCetiMeanToDiscreteMean_apply, tauCetiMeanToDiscreteMean_apply]
    have hcomp : lInftyToBounded G (lp.compRightInfty (g * ·) f) =
        (lInftyToBounded G f).compContinuous (ContinuousMap.mulLeft g⁻¹⁻¹) := by
      ext x
      simp
    have hmg := hm g⁻¹ (lInftyToBounded G f)
    simpa only [TauCeti.Mean.boundedContinuousFunctionEquiv_apply, hcomp] using hmg
  · intro hm g f
    have hmg := congrArg (fun μ : lp.DiscreteMean G ↦ μ (boundedToLInfty G f)) (hm g⁻¹)
    rw [lp.DiscreteMean.map_apply, tauCetiMeanEquivDiscreteMean_apply,
      tauCetiMeanToDiscreteMean_apply, tauCetiMeanToDiscreteMean_apply,
      lInftyToBounded_boundedToLInfty] at hmg
    have hcomp : lInftyToBounded G (lp.compRightInfty (g⁻¹ * ·) (boundedToLInfty G f)) =
        f.compContinuous (ContinuousMap.mulLeft g⁻¹) := by
      ext x
      simp
    rw [hcomp] at hmg
    simpa only [TauCeti.Mean.boundedContinuousFunctionEquiv_apply] using hmg

/-- The finitely additive probability `setMeasure` of `tauCetiMeanToDiscreteMean m` agrees with
the real-valued `TauCeti.Mean.toContent` on every subset `A ⊆ G`. -/
theorem setMeasure_tauCetiMeanToDiscreteMean_eq_toReal_toContent {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (m : TauCeti.Mean G) (A : Set G) :
    (tauCetiMeanToDiscreteMean m).setMeasure A = (m.toContent A).toReal := by
  rw [lp.DiscreteMean.setMeasure_def, tauCetiMeanToDiscreteMean_apply,
    TauCeti.Mean.toReal_toContent]
  congr 2
  ext x
  simp [lp.DiscreteMean.indicatorInfty_apply, BoundedContinuousFunction.indicator_apply]

/-- Evaluating the probability content associated to a discrete mean `μ` via
`discreteMeanEquivProbContent` recovers `μ.setMeasure` on every subset `A ⊆ G`. -/
theorem toReal_discreteMeanEquivProbContent_apply {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (μ : lp.DiscreteMean G) (A : Set G) :
    ((discreteMeanEquivProbContent G μ).1 A).toReal = μ.setMeasure A := by
  rw [discreteMeanEquivProbContent_apply,
    ← setMeasure_tauCetiMeanToDiscreteMean_eq_toReal_toContent]
  have h : tauCetiMeanToDiscreteMean (discreteMeanToTauCetiMean μ) = μ :=
    (tauCetiMeanEquivDiscreteMean G).apply_symm_apply μ
  rw [h]

/-- **Cross-Stack Discrete Mean Equivalence**: a discrete group `G` is amenable in the sense of
`TauCeti.Amenable G` if and only if it is left-amenable in the sense of
`Semigroup.IsLeftAmenable G` (existence of a left-invariant `lp.DiscreteMean G`). -/
theorem tauCetiAmenable_iff_discreteMean {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Amenable G ↔ Semigroup.IsLeftAmenable G := by
  rw [TauCeti.amenable_iff, Semigroup.isLeftAmenable_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨tauCetiMeanEquivDiscreteMean G m,
      (isLeftInvariant_tauCetiMean_iff_isLeftInvariantMean m).mp hm⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨(tauCetiMeanEquivDiscreteMean G).symm μ, ?_⟩⟩
  rw [isLeftInvariant_tauCetiMean_iff_isLeftInvariantMean, Equiv.apply_symm_apply]
  exact hμ

/-- A discrete group `G` is `TauCeti.Amenable` if and only if its left regular action on itself
is amenable in the sense of `MulAction.IsAmenable G G`. -/
theorem tauCetiAmenable_iff_mulActionAmenable_self {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Amenable G ↔ MulAction.IsAmenable G G :=
  (MulAction.isAmenable_self_iff_amenable).symm

end MeanEquiv

/-! ### 2. Eight-Way Cross-Stack Amenability Equivalence, Følner Nets, and Day Fixed Points -/

section EightWayBridge

/-- **Eight-Way Cross-Stack Amenability Characterization**: for any discrete group `G`, the
following eight conditions spanning `TauCeti` and `PaperLib` are equivalent:
1. `TauCeti.Amenable G` (existence of a left-invariant real mean on `UCB G`);
2. existence of a left-invariant complex mean on `ComplexUCB G`;
3. existence of an inversion-symmetric two-sided invariant mean on `UCB G`;
4. existence of a left-invariant finitely additive probability content on `Set G`;
5. `Semigroup.IsLeftAmenable G` (existence of a left-invariant discrete mean on `ℓ^∞(G, ℝ)`);
6. `TauCeti.HasFoelnerSets G` (Følner finite-subset condition);
7. `Monoid.IsTopologicallyAmenable G` (Day's fixed-point property for continuous convex-combination
   actions on compact convex subsets of Hausdorff real topological vector spaces without local
   convexity);
8. `¬ TauCeti.Paradoxical G (Set.univ : Set G)` (Tarski non-paradoxicality). -/
theorem crossStack_amenable_tfae {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    List.TFAE
      [TauCeti.Amenable G,
        ∃ M : TauCeti.ComplexMean G, M.IsLeftInvariant,
        ∃ m : TauCeti.Mean G,
          m.IsBiInvariant ∧ m.invOfEq TauCeti.ucb_eq_rightUcb_of_discreteTopology = m,
        ∃ ν : AddContent ℝ≥0∞ (Set.univ : Set (Set G)),
          ν Set.univ = 1 ∧ ∀ (g : G) (s : Set G), ν (g • s) = ν s,
        Semigroup.IsLeftAmenable G,
        TauCeti.HasFoelnerSets G,
        Monoid.IsTopologicallyAmenable G,
        ¬ TauCeti.Paradoxical G (Set.univ : Set G)] := by
  tfae_have 1 ↔ 2 := TauCeti.amenable_iff_exists_complexMean
  tfae_have 1 ↔ 3 := TauCeti.amenable_iff_exists_isBiInvariant_and_invOfEq_eq
  tfae_have 1 ↔ 4 := TauCeti.amenable_iff_exists_invariantContent G
  tfae_have 1 ↔ 5 := tauCetiAmenable_iff_discreteMean
  tfae_have 1 ↔ 6 := TauCeti.amenable_iff_hasFoelnerSets
  tfae_have 5 ↔ 7 := (Monoid.isTopologicallyAmenable_iff_isLeftAmenable (M := G)).symm
  tfae_have 6 ↔ 8 := TauCeti.hasFoelnerSets_iff_not_paradoxical_univ
  tfae_finish

/-- **Day Fixed-Point Cross-Stack Bridge**: a discrete group `G` is `TauCeti.Amenable` if and only
if every continuous convex-combination action of `G` on a nonempty compact convex subset of a
Hausdorff real topological vector space (without local convexity) admits a common fixed point. -/
theorem amenable_iff_dayFixedPoint_bridge {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Amenable G ↔ Monoid.IsTopologicallyAmenable G :=
  (crossStack_amenable_tfae (G := G)).out 1 7

/-- **Bi-Invariant Mean Cross-Stack Bridge**: a discrete group `G` is `TauCeti.Amenable` if and
only if it admits a two-sided invariant mean `m : TauCeti.Mean G`. -/
theorem amenable_iff_biInvariant_mean {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Amenable G ↔ ∃ m : TauCeti.Mean G, m.IsBiInvariant :=
  TauCeti.amenable_iff_exists_isBiInvariant

/-- **Følner Net Cross-Stack Bridge**: a discrete group `G` is `TauCeti.Amenable` if and only if
it admits counting-measure Følner sets (`TauCeti.HasFoelnerSets G`). -/
theorem amenable_iff_foelner_net {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    TauCeti.Amenable G ↔ TauCeti.HasFoelnerSets G :=
  TauCeti.amenable_iff_hasFoelnerSets

/-- A counting-measure Følner net `hF : IsFoelner G MeasureTheory.Measure.count u F` along an
ultrafilter `u` on a discrete group `G` produces a left-invariant discrete mean on `ℓ^∞(G, ℝ)` via
`TauCeti.Mean.ofIsFoelner`. -/
theorem foelner_net_to_invariant_discreteMean {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {ι : Type*} {u : Ultrafilter ι} {F : ι → Set G}
    (hF : IsFoelner G MeasureTheory.Measure.count u F) :
    Semigroup.IsLeftInvariantMean
      (tauCetiMeanToDiscreteMean (TauCeti.Mean.ofIsFoelner hF)) :=
  (isLeftInvariant_tauCetiMean_iff_isLeftInvariantMean (TauCeti.Mean.ofIsFoelner hF)).mp
    (TauCeti.Mean.isLeftInvariant_ofIsFoelner hF)

end EightWayBridge

/-! ### 3. Subexponential Growth, Elementary Amenable Closure, and $F_2$ Obstructions -/

section GrowthElementaryAndFreeTwo

/-- **Subexponential Growth Amenability Transfer**: every group of subexponential word growth is
`TauCeti.Amenable G` under every topological group topology. -/
theorem subexponentialGrowth_implies_tauCetiAmenable {G : Type u} [Group G]
    [Group.HasSubexponentialGrowth G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.Amenable G :=
  Group.HasSubexponentialGrowth.amenable

/-- Every group of subexponential word growth admits a left-invariant discrete mean on
`ℓ^∞(G, ℝ)`. -/
theorem subexponentialGrowth_implies_discreteMean {G : Type u} [Group G]
    [Group.HasSubexponentialGrowth G] :
    Semigroup.IsLeftAmenable G := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot _
  exact (tauCetiAmenable_iff_discreteMean (G := G)).mp subexponentialGrowth_implies_tauCetiAmenable

/-- **Elementary Amenable Transfer**: every elementary amenable group is `TauCeti.Amenable G` under
every topological group topology. -/
theorem elementaryAmenable_implies_tauCetiAmenable {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : Group.IsElementaryAmenable G) :
    TauCeti.Amenable G :=
  hG.amenable

/-- Every elementary amenable group admits a left-invariant discrete mean on `ℓ^∞(G, ℝ)`. -/
theorem elementaryAmenable_implies_discreteMean {G : Type u} [Group G]
    (hG : Group.IsElementaryAmenable G) :
    Semigroup.IsLeftAmenable G := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot _
  exact (tauCetiAmenable_iff_discreteMean (G := G)).mp
    (elementaryAmenable_implies_tauCetiAmenable hG)

/-- **Elementary Amenable Closure Summary**: `Group.IsElementaryAmenable` is closed under
subgroups, quotients, and group extensions (`φ.ker ≤ ψ.range`), and implies `TauCeti.Amenable` in
every topological group topology. See also `elementaryAmenable_of_directed_iSup` for closure under
directed unions of subgroups. -/
theorem elementaryAmenable_closure_summary {G : Type u} [Group G]
    (hG : Group.IsElementaryAmenable G) :
    (∀ H : Subgroup G, Group.IsElementaryAmenable H) ∧
      (∀ (N : Subgroup G) [N.Normal], Group.IsElementaryAmenable (G ⧸ N)) ∧
      (∀ (E Q : Type u) [Group E] [Group Q] (ψ : G →* E) (φ : E →* Q),
        φ.ker ≤ ψ.range → Group.IsElementaryAmenable Q → Group.IsElementaryAmenable E) ∧
      (∀ [TopologicalSpace G] [IsTopologicalGroup G], TauCeti.Amenable G) :=
  ⟨fun H ↦ hG.subgroup H,
   fun N _ ↦ hG.quotient N,
   fun _ _ _ _ ψ φ hker hQ ↦ Group.IsElementaryAmenable.of_ker_le_range ψ φ hker hG hQ,
   fun {_} _ ↦ elementaryAmenable_implies_tauCetiAmenable hG⟩

/-- **Directed-Union Closure of Elementary Amenability**: if `G` is the directed union of a
nonempty family of elementary amenable subgroups `H i`, then `G` is elementary amenable and
`TauCeti.Amenable` in every topological group topology. -/
theorem elementaryAmenable_of_directed_iSup {G : Type u} [Group G] {ι : Type v} [Nonempty ι]
    {H : ι → Subgroup G} (hdir : Directed (· ≤ ·) H) (htop : ⨆ i, H i = ⊤)
    (hH : ∀ i, Group.IsElementaryAmenable (H i)) :
    Group.IsElementaryAmenable G ∧
      ∀ [TopologicalSpace G] [IsTopologicalGroup G], TauCeti.Amenable G :=
  have hG : Group.IsElementaryAmenable G :=
    Group.IsElementaryAmenable.of_directed_iSup hdir htop hH
  ⟨hG, fun {_} _ ↦ elementaryAmenable_implies_tauCetiAmenable hG⟩

/-- **von Neumann Free-Subgroup Obstruction (`TauCeti.Amenable`)**: no discrete group `G`
containing an injective copy of the nonabelian free group `FreeGroup (Fin 2)` is
`TauCeti.Amenable G`. -/
theorem containsFreeTwo_not_tauCetiAmenable {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ) :
    ¬ TauCeti.Amenable G :=
  TauCeti.not_amenable_of_injective_freeGroup φ hφ

/-- **von Neumann Free-Subgroup Obstruction (`Semigroup.IsLeftAmenable`)**: no group `G`
containing an injective copy of `FreeGroup (Fin 2)` admits a left-invariant discrete mean on
`ℓ^∞(G, ℝ)`. -/
theorem containsFreeTwo_not_discreteMean {G : Type u} [Group G]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ) :
    ¬ Semigroup.IsLeftAmenable G := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot _
  intro h
  exact containsFreeTwo_not_tauCetiAmenable φ hφ ((tauCetiAmenable_iff_discreteMean (G := G)).mpr h)

/-- No group containing an injective copy of `FreeGroup (Fin 2)` is elementary amenable. -/
theorem containsFreeTwo_not_elementaryAmenable {G : Type u} [Group G]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ) :
    ¬ Group.IsElementaryAmenable G := fun hG ↦
  containsFreeTwo_not_discreteMean φ hφ (elementaryAmenable_implies_discreteMean hG)

/-- No group containing an injective copy of `FreeGroup (Fin 2)` has subexponential word growth. -/
theorem containsFreeTwo_not_subexponentialGrowth {G : Type u} [Group G]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ) :
    ¬ Group.HasSubexponentialGrowth G := fun hG ↦
  containsFreeTwo_not_discreteMean φ hφ (@subexponentialGrowth_implies_discreteMean G _ hG)

end GrowthElementaryAndFreeTwo

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Non-degenerate positive witness: `Multiplicative ℤ` is nontrivial and satisfies every
cross-stack amenability condition (subexponential growth, elementary amenability, left-invariant
discrete mean, Day's topological fixed-point property, and `TauCeti.Amenable` in every group
topology). -/
theorem witness_int_crossStack_amenable :
    Nontrivial (Multiplicative ℤ) ∧
      Group.HasSubexponentialGrowth (Multiplicative ℤ) ∧
      Group.IsElementaryAmenable (Multiplicative ℤ) ∧
      Semigroup.IsLeftAmenable (Multiplicative ℤ) ∧
      Monoid.IsTopologicallyAmenable (Multiplicative ℤ) ∧
      ∀ [TopologicalSpace (Multiplicative ℤ)] [IsTopologicalGroup (Multiplicative ℤ)],
        TauCeti.Amenable (Multiplicative ℤ) := by
  have hsub : Group.HasSubexponentialGrowth (Multiplicative ℤ) :=
    Group.HasSubexponentialGrowth.of_commGroup_fg
  have helem : Group.IsElementaryAmenable (Multiplicative ℤ) :=
    Group.isElementaryAmenable_multiplicative_int
  have hdisc : Semigroup.IsLeftAmenable (Multiplicative ℤ) :=
    @subexponentialGrowth_implies_discreteMean (Multiplicative ℤ) _ hsub
  have hday : Monoid.IsTopologicallyAmenable (Multiplicative ℤ) :=
    Monoid.IsTopologicallyAmenable.of_isLeftAmenable hdisc
  exact ⟨inferInstance, hsub, helem, hdisc, hday,
    fun {_} _ ↦ @subexponentialGrowth_implies_tauCetiAmenable (Multiplicative ℤ) _ hsub _ _⟩

/-- Non-degenerate negative witness: `FreeGroup (Fin 2)` is nontrivial and fails every cross-stack
amenability condition (`Semigroup.IsLeftAmenable`, `Group.IsElementaryAmenable`,
`Group.HasSubexponentialGrowth`, and `TauCeti.Amenable` in the discrete topology). -/
theorem witness_freeGroup_finTwo_not_amenable :
    Nontrivial (FreeGroup (Fin 2)) ∧
      ¬ Semigroup.IsLeftAmenable (FreeGroup (Fin 2)) ∧
      ¬ Group.IsElementaryAmenable (FreeGroup (Fin 2)) ∧
      ¬ Group.HasSubexponentialGrowth (FreeGroup (Fin 2)) ∧
      ∀ [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))],
        ¬ TauCeti.Amenable (FreeGroup (Fin 2)) :=
  ⟨inferInstance,
   containsFreeTwo_not_discreteMean (MonoidHom.id _) Function.injective_id,
   Group.not_isElementaryAmenable_freeGroup,
   Group.not_hasSubexponentialGrowth_freeGroup,
   fun {_} _ ↦ TauCeti.not_amenable_freeGroup⟩

end Witnesses

end GroupTheory.Amenable.CrossStackInterop
