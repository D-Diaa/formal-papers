module

public import PaperLib.Geometry.Metric.TreeOfSpaces.CATZero
public import PaperLib.GroupTheory.BassSerre.LoopSplitting

/-!
# Equivariant Group Actions on Trees of Metric Spaces

Equivariant metric geometry of Bridson–Haefliger trees of spaces (under standard Lean axioms)
over `PaperLib.Geometry.Metric.TreeOfSpaces.CATZero` and
`PaperLib.GroupTheory.BassSerre.LoopSplitting`:

1. **Fiberwise cylinder isometries and `TreeOfSpacesAction`** (`PaperLib.Metric.smulIsometryEquiv`,
   `PaperLib.Metric.mapCylinderFiber`, `PaperLib.Metric.TreeOfSpacesAction`,
   `PaperLib.Metric.TreeOfSpacesAction.toIsometryEquiv`,
   `PaperLib.Metric.TreeOfSpacesAction.toMonoidHom`, `PaperLib.Metric.TreeOfSpacesAction.mulAction`,
   `PaperLib.Metric.TreeOfSpacesAction.isIsometricSMul`).
2. **Width rescaling equivariance and translation-length continuity**
   (`PaperLib.Metric.TreeOfSpacesAction.withWidth`,
   `PaperLib.Metric.TreeOfSpacesAction.rescale_toIsometryEquiv`,
   `PaperLib.Metric.TreeOfSpacesAction.continuousOn_translationLength_withWidth`).
3. **Hyperbolic translation-length lower bound, proper discontinuity, and cocompactness**
   (`PaperLib.Metric.TreeOfSpacesAction.tree_translationLength_mul_le_dist`,
   `PaperLib.Metric.TreeOfSpacesAction.tree_translationLength_mul_le_translationLength`,
   `PaperLib.Metric.TreeOfSpacesAction.properlyDiscontinuousSMul`,
   `PaperLib.Metric.TreeOfSpacesAction.exists_isCompact_smul_mem`,
   `PaperLib.Metric.TreeOfSpacesAction.compactSpace_orbitRelQuotient`).

## Main declarations
- `PaperLib.Metric.smulIsometryEquiv`, `PaperLib.Metric.mapCylinderFiber`,
  `PaperLib.Metric.TreeOfSpacesAction`, `PaperLib.Metric.TreeOfSpacesAction.toIsometryEquiv`,
  `PaperLib.Metric.TreeOfSpacesAction.toMonoidHom`, `PaperLib.Metric.TreeOfSpacesAction.mulAction`,
  `PaperLib.Metric.TreeOfSpacesAction.isIsometricSMul`.
- `PaperLib.Metric.TreeOfSpacesAction.withWidth`,
  `PaperLib.Metric.TreeOfSpacesAction.rescale_toIsometryEquiv`,
  `PaperLib.Metric.TreeOfSpacesAction.continuousOn_translationLength_withWidth`.
- `PaperLib.Metric.TreeOfSpacesAction.tree_translationLength_mul_le_dist`,
  `PaperLib.Metric.TreeOfSpacesAction.tree_translationLength_mul_le_translationLength`,
  `PaperLib.Metric.TreeOfSpacesAction.properlyDiscontinuousSMul`,
  `PaperLib.Metric.TreeOfSpacesAction.exists_isCompact_smul_mem`,
  `PaperLib.Metric.TreeOfSpacesAction.compactSpace_orbitRelQuotient`.

## References
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter II.11.
- M. Bestvina and M. Feighn, *A combination theorem for negatively curved groups*,
  J. Differential Geom. 35 (1992), 85–101.
- J.-P. Serre, *Trees*, Springer, 1980.
-/

public section

open Filter Function Set
open scoped Topology Pointwise

universe u v w

namespace PaperLib.Metric
open _root_.Metric

/-! ### 1. Fiberwise Cylinder Isometries and Equivariant Actions on `TreeOfSpaces` -/

/-- Canonical `IsometryEquiv` `(g • ·) : X ≃ᵢ X` associated to an isometric group action. -/
def smulIsometryEquiv {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (g : G) : X ≃ᵢ X :=
  ⟨MulAction.toPerm g, isometry_smul X g⟩

@[simp, grind =] theorem smulIsometryEquiv_apply {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (g : G) (x : X) :
    smulIsometryEquiv g x = g • x := by rfl

@[simp, grind =] theorem smulIsometryEquiv_symm_apply {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (g : G) (x : X) :
    (smulIsometryEquiv g).symm x = g⁻¹ • x := by rfl

/-- Isometric equivalence `EdgeCylinder Z₁ ε ≃ᵢ EdgeCylinder Z₂ ε` induced by `σ : Z₁ ≃ᵢ Z₂`. -/
def mapCylinderFiber {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁] [PseudoMetricSpace Z₂] {ε : ℝ}
    (σ : Z₁ ≃ᵢ Z₂) : EdgeCylinder Z₁ ε ≃ᵢ EdgeCylinder Z₂ ε where
  toFun c := WithLp.toLp 2 (σ c.fst, c.snd)
  invFun c := WithLp.toLp 2 (σ.symm c.fst, c.snd)
  left_inv c := WithLp.ofLp_injective 2 (Prod.ext (σ.symm_apply_apply c.fst) rfl)
  right_inv c := WithLp.ofLp_injective 2 (Prod.ext (σ.apply_symm_apply c.fst) rfl)
  isometry_toFun := Isometry.of_dist_eq fun c₁ c₂ ↦ by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (dist_nonneg (x := c₁)),
      dist_edgeCylinder_sq, dist_edgeCylinder_sq]
    exact congrArg Real.sqrt (congrArg (· + ((c₁.snd : ℝ) - (c₂.snd : ℝ)) ^ 2)
      (congrArg (· ^ 2) (σ.isometry.dist_eq c₁.fst c₂.fst)))

@[simp, grind =] theorem mapCylinderFiber_fst {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁]
    [PseudoMetricSpace Z₂] {ε : ℝ} (σ : Z₁ ≃ᵢ Z₂) (c : EdgeCylinder Z₁ ε) :
    (mapCylinderFiber σ c).fst = σ c.fst := by rfl

@[simp, grind =] theorem mapCylinderFiber_snd {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁]
    [PseudoMetricSpace Z₂] {ε : ℝ} (σ : Z₁ ≃ᵢ Z₂) (c : EdgeCylinder Z₁ ε) :
    (mapCylinderFiber σ c).snd = c.snd := by rfl

@[simp, grind =] theorem mapCylinderFiber_sliceZero {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁]
    [PseudoMetricSpace Z₂] {ε : ℝ} (hε : 0 ≤ ε) (σ : Z₁ ≃ᵢ Z₂) (z : Z₁) :
    mapCylinderFiber σ (sliceZero ε hε z) = sliceZero ε hε (σ z) :=
  WithLp.ofLp_injective 2 rfl

@[simp, grind =] theorem mapCylinderFiber_sliceTop {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁]
    [PseudoMetricSpace Z₂] {ε : ℝ} (hε : 0 ≤ ε) (σ : Z₁ ≃ᵢ Z₂) (z : Z₁) :
    mapCylinderFiber σ (sliceTop ε hε z) = sliceTop ε hε (σ z) :=
  WithLp.ofLp_injective 2 rfl

theorem scaleCylinder_mapCylinderFiber {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁]
    [PseudoMetricSpace Z₂] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (σ : Z₁ ≃ᵢ Z₂)
    (c : EdgeCylinder Z₁ ε) :
    scaleCylinder hε hε' (mapCylinderFiber σ c) =
      mapCylinderFiber σ (scaleCylinder hε hε' c) :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp) (Subtype.ext (by simp)))

/-- Equivariant group-action datum on a `TreeOfSpacesDiagram` `D` over a `G`-tree `T`, consisting
of vertex isometries `α g v : D.Y v ≃ᵢ D.Y (g • v)` and edge-fiber isometries
`β g e : D.Z e ≃ᵢ D.Z (g • e)` satisfying cocycle, reversal, and attaching compatibility. -/
structure TreeOfSpacesAction {G : Type*} [Group G] {T : TauCeti.GTree.{u, v} G}
    (D : TreeOfSpacesDiagram.{u, v, w} T.toSerreGraph) where
  /-- Vertex-space isometries along the `G`-action on `T.V`. -/
  α : ∀ (g : G) (v : T.V), D.Y v ≃ᵢ D.Y (g • v)
  /-- Edge-fiber isometries along the `G`-action on `T.E`. -/
  β : ∀ (g : G) (e : T.E), D.Z e ≃ᵢ D.Z (g • e)
  /-- Identity law on vertex spaces. -/
  one_α : ∀ (v : T.V) (y : D.Y v), α 1 v y ≍ y
  /-- Composition cocycle law on vertex spaces. -/
  mul_α : ∀ (g h : G) (v : T.V) (y : D.Y v), α (g * h) v y ≍ α g (h • v) (α h v y)
  /-- Identity law on edge fibers. -/
  one_β : ∀ (e : T.E) (z : D.Z e), β 1 e z ≍ z
  /-- Composition cocycle law on edge fibers. -/
  mul_β : ∀ (g h : G) (e : T.E) (z : D.Z e), β (g * h) e z ≍ β g (h • e) (β h e z)
  /-- Compatibility with dart-reversal involutions `D.revEquiv`. -/
  rev_compat : ∀ (g : G) (e : T.E) (z : D.Z e),
    D.revEquiv (g • e) (β g e z) ≍ β g (T.rev e) (D.revEquiv e z)
  /-- Compatibility with source attaching maps `D.attach`. -/
  attach_compat : ∀ (g : G) (e : T.E) (z : D.Z e),
    D.attach (g • e) (β g e z) ≍ α g (T.src e) (D.attach e z)

namespace TreeOfSpacesAction

section ActionAndRescaling
variable {G : Type*} [Group G] {T : TauCeti.GTree.{u, v} G}
  {D : TreeOfSpacesDiagram.{u, v, w} T.toSerreGraph} (A : TreeOfSpacesAction D)

private lemma inV_heq {v₁ v₂ : T.V} (hv : v₁ = v₂) {y₁ : D.Y v₁} {y₂ : D.Y v₂} (hy : y₁ ≍ y₂) :
    TreeOfSpaces.inV D v₁ y₁ = TreeOfSpaces.inV D v₂ y₂ := by
  subst hv; cases eq_of_heq hy; rfl

private lemma inE_toLp_heq {e₁ e₂ : T.E} (he : e₁ = e₂) {z₁ : D.Z e₁} {z₂ : D.Z e₂}
    (hz : z₁ ≍ z₂) (t : Icc (0 : ℝ) D.ε) :
    TreeOfSpaces.inE D e₁ (WithLp.toLp 2 (z₁, t)) =
      TreeOfSpaces.inE D e₂ (WithLp.toLp 2 (z₂, t)) := by
  subst he; cases eq_of_heq hz; rfl

/-- Underlying map `X(D) → X(D)` of `g : G` induced by `A : TreeOfSpacesAction D`. -/
noncomputable def actFun (g : G) : TreeOfSpaces D → TreeOfSpaces D :=
  TreeOfSpaces.lift D
    (fun v y ↦ TreeOfSpaces.inV D (g • v) (A.α g v y))
    (fun e c ↦ TreeOfSpaces.inE D (g • e) (mapCylinderFiber (A.β g e) c))
    (fun e z ↦ by
      rw [mapCylinderFiber_sliceZero D.ε_pos.le, TreeOfSpaces.inE_sliceZero]
      exact inV_heq (T.src_smul g e) (A.attach_compat g e z))
    (fun e c ↦ by
      have hcylL : mapCylinderFiber (A.β g (T.rev e)) (flipCylinder (D.revEquiv e) c) =
          WithLp.toLp 2 (A.β g (T.rev e) (D.revEquiv e c.fst),
            (flipCylinder (D.revEquiv e) c).snd) :=
        WithLp.ofLp_injective 2 (Prod.ext (by
          change (mapCylinderFiber (A.β g (T.rev e)) (flipCylinder (D.revEquiv e) c)).fst = _
          simp only [mapCylinderFiber_fst, flipCylinder_fst]) rfl)
      have hcylR : flipCylinder (D.revEquiv (g • e)) (mapCylinderFiber (A.β g e) c) =
          WithLp.toLp 2 (D.revEquiv (g • e) (A.β g e c.fst),
            (flipCylinder (D.revEquiv e) c).snd) :=
        WithLp.ofLp_injective 2 (Prod.ext
          (by change (flipCylinder (D.revEquiv (g • e)) (mapCylinderFiber (A.β g e) c)).fst = _
              simp only [flipCylinder_fst, mapCylinderFiber_fst])
          (Subtype.ext (by
            change ((flipCylinder (D.revEquiv (g • e))
              (mapCylinderFiber (A.β g e) c)).snd : ℝ) =
              ((flipCylinder (D.revEquiv e) c).snd : ℝ)
            simp only [flipCylinder_snd_coe, mapCylinderFiber_snd])))
      have h1 : TreeOfSpaces.inE D (g • T.rev e)
          (mapCylinderFiber (A.β g (T.rev e)) (flipCylinder (D.revEquiv e) c)) =
          TreeOfSpaces.inE D (T.rev (g • e))
            (flipCylinder (D.revEquiv (g • e)) (mapCylinderFiber (A.β g e) c)) := by
        rw [hcylL, hcylR]
        exact inE_toLp_heq (T.rev_smul g e).symm (A.rev_compat g e c.fst).symm
          (flipCylinder (D.revEquiv e) c).snd
      exact h1.trans (TreeOfSpaces.inE_rev D (g • e) (mapCylinderFiber (A.β g e) c)))

@[simp, grind =] theorem actFun_inV (g : G) (v : T.V) (y : D.Y v) :
    A.actFun g (TreeOfSpaces.inV D v y) = TreeOfSpaces.inV D (g • v) (A.α g v y) := by rfl

@[simp, grind =] theorem actFun_inE (g : G) (e : T.E) (c : EdgeCylinder (D.Z e) D.ε) :
    A.actFun g (TreeOfSpaces.inE D e c) =
      TreeOfSpaces.inE D (g • e) (mapCylinderFiber (A.β g e) c) := by rfl

@[simp, grind =] theorem one_actFun (p : TreeOfSpaces D) : A.actFun 1 p = p := by
  induction p using TreeOfSpaces.ind with
  | hV v y => exact inV_heq (one_smul G v) (A.one_α v y)
  | hE e c => exact inE_toLp_heq (one_smul G e) (A.one_β e c.fst) c.snd

theorem mul_actFun (g h : G) (p : TreeOfSpaces D) :
    A.actFun (g * h) p = A.actFun g (A.actFun h p) := by
  induction p using TreeOfSpaces.ind with
  | hV v y => exact inV_heq (mul_smul g h v) (A.mul_α g h v y)
  | hE e c => exact inE_toLp_heq (mul_smul g h e) (A.mul_β g h e c.fst) c.snd

private lemma dist_actFun_le (g : G) (p q : TreeOfSpaces D) :
    dist (A.actFun g p) (A.actFun g q) ≤ dist p q :=
  TreeOfSpaces.dist_map_le D
    (fun v y₁ y₂ ↦ (TreeOfSpaces.dist_inV_le D (g • v) _ _).trans_eq
      ((A.α g v).isometry.dist_eq y₁ y₂))
    (fun e c₁ c₂ ↦ (TreeOfSpaces.dist_inE_le D (g • e) _ _).trans_eq
      ((mapCylinderFiber (A.β g e)).isometry.dist_eq c₁ c₂)) p q

/-- Isometric equivalence `X(D) ≃ᵢ X(D)` induced by `g : G`. -/
noncomputable def toIsometryEquiv (g : G) : TreeOfSpaces D ≃ᵢ TreeOfSpaces D where
  toFun := A.actFun g
  invFun := A.actFun g⁻¹
  left_inv p := by rw [← A.mul_actFun, inv_mul_cancel, A.one_actFun]
  right_inv p := by rw [← A.mul_actFun, mul_inv_cancel, A.one_actFun]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ le_antisymm (A.dist_actFun_le g p q) <| by
    have h := A.dist_actFun_le g⁻¹ (A.actFun g p) (A.actFun g q)
    rwa [← A.mul_actFun, ← A.mul_actFun, inv_mul_cancel, A.one_actFun, A.one_actFun] at h

@[simp, grind =] theorem one_toIsometryEquiv (p : TreeOfSpaces D) :
    A.toIsometryEquiv 1 p = p := A.one_actFun p

theorem mul_toIsometryEquiv (g h : G) (p : TreeOfSpaces D) :
    A.toIsometryEquiv (g * h) p = A.toIsometryEquiv g (A.toIsometryEquiv h p) :=
  A.mul_actFun g h p

@[simp, grind =] theorem toIsometryEquiv_inV (g : G) (v : T.V) (y : D.Y v) :
    A.toIsometryEquiv g (TreeOfSpaces.inV D v y) = TreeOfSpaces.inV D (g • v) (A.α g v y) := by rfl

@[simp, grind =] theorem toIsometryEquiv_inE (g : G) (e : T.E) (c : EdgeCylinder (D.Z e) D.ε) :
    A.toIsometryEquiv g (TreeOfSpaces.inE D e c) =
      TreeOfSpaces.inE D (g • e) (mapCylinderFiber (A.β g e) c) := by rfl

/-- Group homomorphism `G →* (TreeOfSpaces D ≃ᵢ TreeOfSpaces D)` of `A`. -/
noncomputable def toMonoidHom : G →* (TreeOfSpaces D ≃ᵢ TreeOfSpaces D) where
  toFun := A.toIsometryEquiv
  map_one' := IsometryEquiv.ext A.one_actFun
  map_mul' g h := IsometryEquiv.ext (A.mul_actFun g h)

/-- Canonical `MulAction G (TreeOfSpaces D)` induced by `A : TreeOfSpacesAction D`. -/
@[reducible] noncomputable def mulAction : MulAction G (TreeOfSpaces D) where
  smul g p := A.toIsometryEquiv g p
  one_smul := A.one_actFun
  mul_smul := A.mul_actFun

/-- Action evaluation of `A.mulAction` agrees with `A.toIsometryEquiv`. -/
@[simp] theorem mulAction_smul (g : G) (p : TreeOfSpaces D) :
    A.mulAction.smul g p = A.toIsometryEquiv g p := by rfl

/-- The action `A.mulAction` on `TreeOfSpaces D` is isometric. -/
theorem isIsometricSMul : @IsIsometricSMul G (TreeOfSpaces D) _ A.mulAction.toSMul :=
  let _ : MulAction G (TreeOfSpaces D) := A.mulAction
  ⟨fun g ↦ (A.toIsometryEquiv g).isometry⟩

/-- Transported `TreeOfSpacesAction` on the width-rescaled diagram `D.withWidth ε' hε'`. -/
@[expose] def withWidth (ε' : ℝ) (hε' : 0 < ε') : TreeOfSpacesAction (D.withWidth ε' hε') where
  α := A.α
  β := A.β
  one_α := A.one_α
  mul_α := A.mul_α
  one_β := A.one_β
  mul_β := A.mul_β
  rev_compat := A.rev_compat
  attach_compat := A.attach_compat

/-- Width rescaling `TreeOfSpaces.rescale` intertwines `A.toIsometryEquiv g` and
`(A.withWidth ε' hε').toIsometryEquiv g` for every `g : G`. -/
theorem rescale_toIsometryEquiv (ε' : ℝ) (hε' : 0 < ε') (g : G) (p : TreeOfSpaces D) :
    TreeOfSpaces.rescale D ε' hε' (A.toIsometryEquiv g p) =
      (A.withWidth ε' hε').toIsometryEquiv g (TreeOfSpaces.rescale D ε' hε' p) := by
  induction p using TreeOfSpaces.ind with
  | hV v y =>
    rw [toIsometryEquiv_inV, TreeOfSpaces.rescale_inV, TreeOfSpaces.rescale_inV,
      toIsometryEquiv_inV]
    rfl
  | hE e c =>
    simp only [toIsometryEquiv_inE, TreeOfSpaces.rescale_inE]
    exact congrArg (TreeOfSpaces.inE (D.withWidth ε' hε') (g • e))
      (scaleCylinder_mapCylinderFiber D.ε_pos hε' (A.β g e) c)

/-- **Continuity of metric translation length under cylinder-width rescaling.** For any `g : G`
and nonempty `TreeOfSpaces D`, any function `f : ℝ → ℝ` agreeing on `Ioi 0` with
`ε' ↦ ((A.withWidth ε' hε').toIsometryEquiv g).translationLength` is continuous on `Ioi 0`. -/
theorem continuousOn_translationLength_withWidth [Nonempty (TreeOfSpaces D)] (g : G) (f : ℝ → ℝ)
    (hf : ∀ (ε' : ℝ) (hε' : 0 < ε'),
      f ε' = ((A.withWidth ε' hε').toIsometryEquiv g).translationLength) :
    ContinuousOn f (Ioi 0) := by
  intro ε₀ hε₀
  rw [mem_Ioi] at hε₀
  have : Nonempty (TreeOfSpaces (D.withWidth ε₀ hε₀)) :=
    ⟨TreeOfSpaces.rescale D ε₀ hε₀ (Classical.arbitrary _)⟩
  have hinter : ∀ (ε' : ℝ) (hε' : 0 < ε') (q : TreeOfSpaces (D.withWidth ε₀ hε₀)),
      TreeOfSpaces.rescale (D.withWidth ε₀ hε₀) ε' hε' ((A.withWidth ε₀ hε₀).toIsometryEquiv g q) =
        (A.withWidth ε' hε').toIsometryEquiv g
          (TreeOfSpaces.rescale (D.withWidth ε₀ hε₀) ε' hε' q) :=
    fun ε' hε' q ↦ (A.withWidth ε₀ hε₀).rescale_toIsometryEquiv ε' hε' g q
  have hlo : ∀ᶠ ε' in 𝓝[Ioi 0] ε₀, min 1 (ε' / ε₀) * f ε₀ ≤ f ε' :=
    eventually_nhdsWithin_of_forall fun ε' hε' ↦ by
      rw [mem_Ioi] at hε'; rw [hf ε₀ hε₀, hf ε' hε']
      exact TreeOfSpaces.min_mul_translationLength_le_intertwined_rescale
        (D.withWidth ε₀ hε₀) ε' hε' _ _ (hinter ε' hε')
  have hhi : ∀ᶠ ε' in 𝓝[Ioi 0] ε₀, f ε' ≤ max 1 (ε' / ε₀) * f ε₀ :=
    eventually_nhdsWithin_of_forall fun ε' hε' ↦ by
      rw [mem_Ioi] at hε'; rw [hf ε₀ hε₀, hf ε' hε']
      exact TreeOfSpaces.translationLength_intertwined_rescale_le
        (D.withWidth ε₀ hε₀) ε' hε' _ _ (hinter ε' hε')
  have hdiv : Tendsto (fun ε' : ℝ ↦ ε' / ε₀) (𝓝[Ioi 0] ε₀) (𝓝 1) := by
    rw [← div_self hε₀.ne']; exact (tendsto_id.mono_left nhdsWithin_le_nhds).div_const ε₀
  have hlim_lo : Tendsto (fun ε' : ℝ ↦ min 1 (ε' / ε₀) * f ε₀) (𝓝[Ioi 0] ε₀) (𝓝 (f ε₀)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).min hdiv).mul (tendsto_const_nhds (x := f ε₀))
    rwa [min_self, one_mul] at h
  have hlim_hi : Tendsto (fun ε' : ℝ ↦ max 1 (ε' / ε₀) * f ε₀) (𝓝[Ioi 0] ε₀) (𝓝 (f ε₀)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).max hdiv).mul (tendsto_const_nhds (x := f ε₀))
    rwa [max_self, one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi

/-! ### 2. Hyperbolic Translation Lower Bound, Proper Discontinuity, and Cocompactness -/

/-- **Combinatorial-to-metric displacement lower bound.** Every `g : G` displaces every point
`p : TreeOfSpaces D` by at least `(T.translationLength g : ℝ) * D.ε`. -/
theorem tree_translationLength_mul_le_dist (g : G) (p : TreeOfSpaces D) :
    (T.translationLength g : ℝ) * D.ε ≤ dist p (A.toIsometryEquiv g p) := by
  have hnear : ∃ (v : T.V) (y : D.Y v), dist p (TreeOfSpaces.inV D v y) ≤ D.ε := by
    induction p using TreeOfSpaces.ind with
    | hV v y => exact ⟨v, y, by rw [dist_self]; exact D.ε_pos.le⟩
    | hE e c =>
      refine ⟨T.src e, D.attach e c.fst, ?_⟩
      rw [← TreeOfSpaces.inE_sliceZero D e c.fst]
      refine (TreeOfSpaces.dist_inE_le D e c _).trans ?_
      rw [← Real.sqrt_sq dist_nonneg, dist_edgeCylinder_sq]
      simp only [sliceZero_fst, sliceZero_snd_coe, dist_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, sub_zero, Real.sqrt_sq c.snd.2.1]
      exact c.snd.2.2
  obtain ⟨v, y, hvy⟩ := hnear
  have hpow_dist : ∀ n : ℕ, dist p (A.toIsometryEquiv (g ^ n) p) ≤
      (n : ℝ) * dist p (A.toIsometryEquiv g p) := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero]
      have h1 : A.toIsometryEquiv 1 p = p := A.one_actFun p
      rw [h1, dist_self]; simp
    | succ n ih =>
      have hstep : A.toIsometryEquiv (g ^ (n + 1)) p =
          A.toIsometryEquiv (g ^ n) (A.toIsometryEquiv g p) := by
        rw [pow_succ]; exact A.mul_actFun (g ^ n) g p
      have hiso : dist (A.toIsometryEquiv (g ^ n) p) (A.toIsometryEquiv (g ^ (n + 1)) p) =
          dist p (A.toIsometryEquiv g p) := by
        rw [hstep, (A.toIsometryEquiv (g ^ n)).isometry.dist_eq]
      have htri := dist_triangle p (A.toIsometryEquiv (g ^ n) p) (A.toIsometryEquiv (g ^ (n + 1)) p)
      push_cast; linarith
  by_contra! hlt
  set δ := (T.translationLength g : ℝ) * D.ε - dist p (A.toIsometryEquiv g p)
  have hδ : 0 < δ := sub_pos.2 hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D.ε / δ)
  have hN_ineq : 2 * D.ε < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
  let q := TreeOfSpaces.inV D v y
  have hq_gn : dist (A.toIsometryEquiv (g ^ N) p) (A.toIsometryEquiv (g ^ N) q) ≤ D.ε := by
    rwa [(A.toIsometryEquiv (g ^ N)).isometry.dist_eq]
  have htri4 := dist_triangle4 q p (A.toIsometryEquiv (g ^ N) p) (A.toIsometryEquiv (g ^ N) q)
  rw [dist_comm q p] at htri4
  have hlow : (N : ℝ) * ((T.translationLength g : ℝ) * D.ε) ≤
      dist q (A.toIsometryEquiv (g ^ N) q) := by
    rw [toIsometryEquiv_inV]
    have h1 := TreeOfSpaces.dist_inV_ge_tree_dist D v ((g ^ N) • v) y (A.α (g ^ N) v y)
    have h2 : N * T.translationLength g ≤ T.dist v ((g ^ N) • v) := by
      rw [← T.translationLength_pow g N]; exact T.translationLength_le (g ^ N) v
    have h2' : ((N : ℝ) * (T.translationLength g : ℝ)) * D.ε ≤
        (T.dist v ((g ^ N) • v) : ℝ) * D.ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) D.ε_pos.le
    linarith
  linarith [hpow_dist N]

/-- **Hyperbolic translation-length lower bound.** On a nonempty `TreeOfSpaces D`,
`(T.translationLength g : ℝ) * D.ε ≤ (A.toIsometryEquiv g).translationLength`. -/
theorem tree_translationLength_mul_le_translationLength [Nonempty (TreeOfSpaces D)] (g : G) :
    (T.translationLength g : ℝ) * D.ε ≤ (A.toIsometryEquiv g).translationLength :=
  IsometryEquiv.le_translationLength (A.tree_translationLength_mul_le_dist g)

/-- Canonical `MulAction` of the vertex stabilizer `MulAction.stabilizer G v` on `D.Y v`. -/
@[reducible] def stabMulActionV (v : T.V) : MulAction ↥(MulAction.stabilizer G v) (D.Y v) where
  smul h y := h.2 ▸ A.α h.1 v y
  one_smul y := eq_of_heq ((eqRec_heq _ _).trans (A.one_α v y))
  mul_smul h₁ h₂ y := by
    refine eq_of_heq ((eqRec_heq _ _).trans ((A.mul_α h₁.1 h₂.1 v y).trans ?_))
    refine HEq.symm ((eqRec_heq _ _).trans ?_)
    have hcast : ∀ {v' : T.V} (hv : v' = v) (x : D.Y v'),
        A.α h₁.1 v (hv ▸ x) ≍ A.α h₁.1 v' x := by rintro _ rfl x; exact HEq.rfl
    exact hcast h₂.2 (A.α h₂.1 v y)

/-- Canonical `MulAction` of the dart stabilizer `MulAction.stabilizer G e` on `D.Z e`. -/
@[reducible] def stabMulActionE (e : T.E) : MulAction ↥(MulAction.stabilizer G e) (D.Z e) where
  smul h z := h.2 ▸ A.β h.1 e z
  one_smul z := eq_of_heq ((eqRec_heq _ _).trans (A.one_β e z))
  mul_smul h₁ h₂ z := by
    refine eq_of_heq ((eqRec_heq _ _).trans ((A.mul_β h₁.1 h₂.1 e z).trans ?_))
    refine HEq.symm ((eqRec_heq _ _).trans ?_)
    have hcast : ∀ {e' : T.E} (he : e' = e) (x : D.Z e'),
        A.β h₁.1 e (he ▸ x) ≍ A.β h₁.1 e' x := by rintro _ rfl x; exact HEq.rfl
    exact hcast h₂.2 (A.β h₂.1 e z)

theorem inV_stabSMulV (v : T.V) (h : ↥(MulAction.stabilizer G v)) (y : D.Y v) :
    TreeOfSpaces.inV D v ((A.stabMulActionV v).smul h y) =
      A.toIsometryEquiv h.1 (TreeOfSpaces.inV D v y) :=
  inV_heq h.2.symm (eqRec_heq h.2 (A.α h.1 v y))

theorem inE_stabSMulE (e : T.E) (h : ↥(MulAction.stabilizer G e))
    (z : D.Z e) (t : Icc (0 : ℝ) D.ε) :
    TreeOfSpaces.inE D e (WithLp.toLp 2 ((A.stabMulActionE e).smul h z, t)) =
      A.toIsometryEquiv h.1 (TreeOfSpaces.inE D e (WithLp.toLp 2 (z, t))) :=
  inE_toLp_heq h.2.symm (eqRec_heq h.2 (A.β h.1 e z)) t

/-- **Proper discontinuity on `TreeOfSpaces D`.** If every vertex space `D.Y v` and edge fiber
`D.Z e` is proper, `D` is metrically locally finite, and each vertex stabilizer acts properly
discontinuously on `D.Y v`, then `G` acts properly discontinuously on `TreeOfSpaces D`. -/
theorem properlyDiscontinuousSMul [∀ v : T.V, ProperSpace (D.Y v)]
    [∀ e : T.E, ProperSpace (D.Z e)] (hmlf : D.IsMetricallyLocallyFinite)
    (hpd : ∀ v : T.V, @ProperlyDiscontinuousSMul ↥(MulAction.stabilizer G v) (D.Y v) _
      (A.stabMulActionV v).toSMul) :
    @ProperlyDiscontinuousSMul G (TreeOfSpaces D) _ A.mulAction.toSMul := by
  classical
  let _ : MulAction G (TreeOfSpaces D) := A.mulAction
  have : ProperSpace (TreeOfSpaces D) := TreeOfSpaces.properSpace D hmlf
  refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
  rcases K₁.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hv₀ : ∃ (v₀ : T.V) (_ : D.Y v₀), True := by
    induction p₀ using TreeOfSpaces.ind with
    | hV v y => exact ⟨v, y, trivial⟩
    | hE e c => exact ⟨T.src e, D.attach e c.fst, trivial⟩
  obtain ⟨v₀, x₀, -⟩ := hv₀
  let q₀ := TreeOfSpaces.inV D v₀ x₀
  obtain ⟨r₁, hr₁⟩ := hK₁.isBounded.subset_closedBall q₀
  obtain ⟨r₂, hr₂⟩ := hK₂.isBounded.subset_closedBall q₀
  set R := max r₁ 0 + max r₂ 0
  let S_R : Set G := {g : G | dist q₀ (g • q₀) ≤ R}
  have hsub_SR : {g : G | ((g • ·) '' K₁ ∩ K₂).Nonempty} ⊆ S_R := by
    rintro g ⟨_, ⟨p₁, hp₁, rfl⟩, hp₂⟩
    have hd₁ : dist p₁ q₀ ≤ max r₁ 0 := (mem_closedBall.1 (hr₁ hp₁)).trans (le_max_left _ _)
    have hd₂ : dist (g • p₁) q₀ ≤ max r₂ 0 := (mem_closedBall.1 (hr₂ hp₂)).trans (le_max_left _ _)
    have hiso : dist (g • p₁) (g • q₀) = dist p₁ q₀ := (A.toIsometryEquiv g).isometry.dist_eq p₁ q₀
    have htri := dist_triangle q₀ (g • p₁) (g • q₀)
    rw [dist_comm q₀ (g • p₁)] at htri
    change dist q₀ (g • q₀) ≤ R; linarith
  suffices hfin_SR : S_R.Finite from hfin_SR.subset hsub_SR
  let O : Set (TreeOfSpaces D) := (fun g ↦ g • q₀) '' S_R
  have hO_sub : closure O ⊆ closedBall q₀ R :=
    closure_minimal (by rintro _ ⟨g, hg, rfl⟩; rw [mem_closedBall, dist_comm]; exact hg)
      isClosed_closedBall
  have hK_cl : IsCompact (closure O) := (isCompact_closedBall q₀ R).of_isClosed_subset
    isClosed_closure hO_sub
  let U : T.V → Set (TreeOfSpaces D) :=
    fun v ↦ {p : TreeOfSpaces D | TreeOfSpaces.radialProj D v p < D.ε / 2}
  have hU_open : ∀ v : T.V, IsOpen (U v) := fun v ↦
    isOpen_lt (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      simpa using TreeOfSpaces.dist_radialProj_le D v p q).continuous continuous_const
  have hcov : closure O ⊆ ⋃ v : T.V, U v := fun p hp ↦ by
    obtain ⟨o, ⟨g, _, rfl⟩, hpo⟩ := mem_closure_iff.1 hp (D.ε / 2) (half_pos D.ε_pos)
    refine mem_iUnion.2 ⟨g • v₀, ?_⟩
    have hlip := TreeOfSpaces.dist_radialProj_le D (g • v₀) p (g • q₀)
    have hgq₀ : g • q₀ = TreeOfSpaces.inV D (g • v₀) (A.α g v₀ x₀) :=
      A.toIsometryEquiv_inV g v₀ x₀
    have hrad0 : TreeOfSpaces.radialProj D (g • v₀) (g • q₀) = 0 := by
      rw [hgq₀, TreeOfSpaces.radialProj_inV, T.toSerreGraph.dist_self, Nat.cast_zero, zero_mul]
    rw [hrad0, Real.dist_eq, sub_zero] at hlip
    exact (le_abs_self _).trans_lt (hlip.trans_lt hpo)
  obtain ⟨FV, hFV⟩ := hK_cl.elim_finite_subcover U hU_open hcov
  have hVR_sub : (fun g ↦ g • v₀) '' S_R ⊆ ↑FV := by
    rintro _ ⟨g, hg, rfl⟩
    have hmem : g • q₀ ∈ closure O := subset_closure ⟨g, hg, rfl⟩
    obtain ⟨v, hvFV, hgv⟩ := mem_iUnion₂.1 (hFV hmem)
    have hgq₀ : g • q₀ = TreeOfSpaces.inV D (g • v₀) (A.α g v₀ x₀) :=
      A.toIsometryEquiv_inV g v₀ x₀
    have hlt : (T.dist v (g • v₀) : ℝ) * D.ε < D.ε / 2 := by
      change TreeOfSpaces.radialProj D v (g • q₀) < D.ε / 2 at hgv
      rwa [hgq₀, TreeOfSpaces.radialProj_inV] at hgv
    have hlt1 : (T.dist v (g • v₀) : ℝ) < 1 :=
      (mul_lt_iff_lt_one_left D.ε_pos).1 (hlt.trans (half_lt_self D.ε_pos))
    have h0 : T.dist v (g • v₀) = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hlt1)
    have hv_eq : v = g • v₀ := (T.toSerreGraph.dist_eq_zero_iff (T.isTree.nonempty_path _ _)).1 h0
    change g • v₀ ∈ ↑FV; rwa [← hv_eq]
  have hfiber_fin : ∀ v ∈ FV, {g ∈ S_R | g • v₀ = v}.Finite := fun v _ ↦ by
    by_cases hne : {g ∈ S_R | g • v₀ = v}.Nonempty
    · obtain ⟨g₀, hg₀R, hg₀v⟩ := hne
      let _ : MulAction ↥(MulAction.stabilizer G v₀) (D.Y v₀) := A.stabMulActionV v₀
      have := hpd v₀
      let stabSet : Set ↥(MulAction.stabilizer G v₀) :=
        {h | (((h • ·) '' ({x₀} : Set (D.Y v₀))) ∩ closedBall x₀ (2 * R)).Nonempty}
      have hstab_fin : stabSet.Finite :=
        ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
          (isCompact_closedBall x₀ (2 * R))
      refine (hstab_fin.image fun h : ↥(MulAction.stabilizer G v₀) ↦ g₀ * h.1).subset ?_
      rintro g ⟨hgR, hgv⟩
      have hmem_stab : g₀⁻¹ * g ∈ MulAction.stabilizer G v₀ := by
        change (g₀⁻¹ * g) • v₀ = v₀; rw [mul_smul, hgv, ← hg₀v, inv_smul_smul]
      let h : ↥(MulAction.stabilizer G v₀) := ⟨g₀⁻¹ * g, hmem_stab⟩
      refine ⟨h, ⟨h • x₀, ⟨x₀, mem_singleton x₀, rfl⟩, mem_closedBall.2 ?_⟩,
        mul_inv_cancel_left g₀ g⟩
      have hsmul : TreeOfSpaces.inV D v₀ (h • x₀) = (g₀⁻¹ * g) • q₀ :=
        A.inV_stabSMulV v₀ h x₀
      rw [dist_comm, ← TreeOfSpaces.dist_inV_inV D v₀ x₀ (h • x₀), hsmul]
      have hiso : dist (g₀ • q₀) (g • q₀) = dist q₀ ((g₀⁻¹ * g) • q₀) := by
        have hh := (A.toIsometryEquiv g₀).isometry.dist_eq q₀ ((g₀⁻¹ * g) • q₀)
        change dist (g₀ • q₀) (g₀ • ((g₀⁻¹ * g) • q₀)) = dist q₀ ((g₀⁻¹ * g) • q₀) at hh
        rwa [← mul_smul, mul_inv_cancel_left] at hh
      have htri := dist_triangle (g₀ • q₀) q₀ (g • q₀)
      rw [dist_comm (g₀ • q₀) q₀] at htri
      have h0R : dist q₀ (g₀ • q₀) ≤ R := hg₀R
      have hgR' : dist q₀ (g • q₀) ≤ R := hgR
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact finite_empty
  have hSR_eq : S_R = ⋃ v ∈ FV, {g ∈ S_R | g • v₀ = v} := by
    ext g; refine ⟨fun hg ↦ mem_iUnion₂.2 ⟨g • v₀, hVR_sub ⟨g, hg, rfl⟩, hg, rfl⟩, ?_⟩
    rintro h; obtain ⟨_, _, hg, _⟩ := mem_iUnion₂.1 h; exact hg
  rw [hSR_eq]; exact FV.finite_toSet.biUnion hfiber_fin

/-- **Cocompactness on `TreeOfSpaces D`.** If `G \ T.V` and `G \ T.GeomEdge` are finite and every
vertex stabilizer on `D.Y v` and dart stabilizer on `D.Z e` admits a compact orbit-covering set,
then `G` admits a compact orbit-covering set in `TreeOfSpaces D`. -/
theorem exists_isCompact_smul_mem [Finite (MulAction.orbitRel.Quotient G T.V)]
    [Finite (MulAction.orbitRel.Quotient G T.GeomEdge)]
    (hcoV : ∀ v : T.V, ∃ K : Set (D.Y v), IsCompact K ∧
      ∀ y : D.Y v, ∃ h : ↥(MulAction.stabilizer G v), (A.stabMulActionV v).smul h y ∈ K)
    (hcoE : ∀ e : T.E, ∃ L : Set (D.Z e), IsCompact L ∧
      ∀ z : D.Z e, ∃ h : ↥(MulAction.stabilizer G e), (A.stabMulActionE e).smul h z ∈ L) :
    ∃ K : Set (TreeOfSpaces D), IsCompact K ∧
      ∀ p : TreeOfSpaces D, ∃ g : G, A.toIsometryEquiv g p ∈ K := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T.V)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T.GeomEdge)
  let repV : MulAction.orbitRel.Quotient G T.V → T.V := Quotient.out
  let repGE : MulAction.orbitRel.Quotient G T.GeomEdge → T.GeomEdge := Quotient.out
  let repE : MulAction.orbitRel.Quotient G T.GeomEdge → T.E :=
    fun q ↦ (T.toSerreGraph.toGeomEdge_surjective (repGE q)).choose
  have hrepE : ∀ q, T.toGeomEdge (repE q) = repGE q :=
    fun q ↦ (T.toSerreGraph.toGeomEdge_surjective (repGE q)).choose_spec
  choose KV hKV_comp hKV_cov using hcoV
  choose LE hLE_comp hLE_cov using hcoE
  have : CompactSpace (Icc (0 : ℝ) D.ε) := isCompact_iff_compactSpace.1 isCompact_Icc
  let cylSet (e : T.E) : Set (EdgeCylinder (D.Z e) D.ε) :=
    (WithLp.homeomorphProd 2 (D.Z e) (Icc (0 : ℝ) D.ε)).symm '' (LE e ×ˢ univ)
  have hcyl_comp : ∀ e : T.E, IsCompact (cylSet e) := fun e ↦
    ((hLE_comp e).prod isCompact_univ).image
      (WithLp.homeomorphProd 2 (D.Z e) (Icc (0 : ℝ) D.ε)).symm.continuous
  let K : Set (TreeOfSpaces D) :=
    (⋃ q : MulAction.orbitRel.Quotient G T.V, TreeOfSpaces.inV D (repV q) '' KV (repV q)) ∪
    (⋃ q : MulAction.orbitRel.Quotient G T.GeomEdge,
      TreeOfSpaces.inE D (repE q) '' cylSet (repE q))
  have hK_comp : IsCompact K :=
    (isCompact_iUnion fun q ↦ (hKV_comp (repV q)).image
      (TreeOfSpaces.isometry_inV D (repV q)).continuous).union
    (isCompact_iUnion fun q ↦ (hcyl_comp (repE q)).image
      (TreeOfSpaces.isometry_inE D (repE q)).continuous)
  refine ⟨K, hK_comp, fun p ↦ ?_⟩
  induction p using TreeOfSpaces.ind with
  | hV v y =>
    let q : MulAction.orbitRel.Quotient G T.V := ⟦v⟧
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G, g₁ • v = repV q := Quotient.exact (Quotient.out_eq q)
    let y₁ : D.Y (repV q) := hg₁ ▸ A.α g₁ v y
    obtain ⟨h, hh⟩ := hKV_cov (repV q) y₁
    refine ⟨h.1 * g₁, Or.inl <| mem_iUnion.2 ⟨q, (A.stabMulActionV (repV q)).smul h y₁, hh, ?_⟩⟩
    rw [A.inV_stabSMulV (repV q) h y₁]
    have hy₁ : TreeOfSpaces.inV D (repV q) y₁ = A.toIsometryEquiv g₁ (TreeOfSpaces.inV D v y) :=
      inV_heq hg₁.symm (eqRec_heq hg₁ (A.α g₁ v y))
    rw [hy₁, ← A.mul_toIsometryEquiv]
  | hE e c =>
    let q : MulAction.orbitRel.Quotient G T.GeomEdge := ⟦T.toGeomEdge e⟧
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G, g₁ • T.toGeomEdge e = repGE q :=
      Quotient.exact (Quotient.out_eq q)
    have hge : T.toGeomEdge (g₁ • e) = repGE q :=
      (TauCeti.GTree.smul_toGeomEdge_def g₁ e).symm.trans hg₁
    rcases (T.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff).1
        ((hrepE q).trans hge.symm) with heq | hrev
    · let z₁ : D.Z (repE q) := heq ▸ A.β g₁ e c.fst
      obtain ⟨h, hh⟩ := hLE_cov (repE q) z₁
      refine ⟨h.1 * g₁, Or.inr <| mem_iUnion.2 ⟨q,
        WithLp.toLp 2 ((A.stabMulActionE (repE q)).smul h z₁, c.snd),
        ⟨((A.stabMulActionE (repE q)).smul h z₁, c.snd), ⟨hh, trivial⟩, rfl⟩, ?_⟩⟩
      rw [A.inE_stabSMulE (repE q) h z₁ c.snd]
      have hz₁ : TreeOfSpaces.inE D (repE q) (WithLp.toLp 2 (z₁, c.snd)) =
          A.toIsometryEquiv g₁ (TreeOfSpaces.inE D e c) :=
        inE_toLp_heq heq.symm (eqRec_heq heq (A.β g₁ e c.fst)) c.snd
      rw [hz₁, ← A.mul_toIsometryEquiv]
    · have heq' : g₁ • T.rev e = repE q := by rw [← T.rev_smul, hrev, T.rev_rev]
      let c' := flipCylinder (D.revEquiv e) c
      let z₁ : D.Z (repE q) := heq' ▸ A.β g₁ (T.rev e) c'.fst
      obtain ⟨h, hh⟩ := hLE_cov (repE q) z₁
      refine ⟨h.1 * g₁, Or.inr <| mem_iUnion.2 ⟨q,
        WithLp.toLp 2 ((A.stabMulActionE (repE q)).smul h z₁, c'.snd),
        ⟨((A.stabMulActionE (repE q)).smul h z₁, c'.snd), ⟨hh, trivial⟩, rfl⟩, ?_⟩⟩
      rw [← TreeOfSpaces.inE_rev D e c, A.inE_stabSMulE (repE q) h z₁ c'.snd]
      have hz₁ : TreeOfSpaces.inE D (repE q) (WithLp.toLp 2 (z₁, c'.snd)) =
          A.toIsometryEquiv g₁ (TreeOfSpaces.inE D (T.rev e) c') :=
        inE_toLp_heq heq'.symm (eqRec_heq heq' (A.β g₁ (T.rev e) c'.fst)) c'.snd
      rw [hz₁, ← A.mul_toIsometryEquiv]

/-- Quotient-compactness form of `exists_isCompact_smul_mem`. -/
theorem compactSpace_orbitRelQuotient [Finite (MulAction.orbitRel.Quotient G T.V)]
    [Finite (MulAction.orbitRel.Quotient G T.GeomEdge)]
    (hcoV : ∀ v : T.V, ∃ K : Set (D.Y v), IsCompact K ∧
      ∀ y : D.Y v, ∃ h : ↥(MulAction.stabilizer G v), (A.stabMulActionV v).smul h y ∈ K)
    (hcoE : ∀ e : T.E, ∃ L : Set (D.Z e), IsCompact L ∧
      ∀ z : D.Z e, ∃ h : ↥(MulAction.stabilizer G e), (A.stabMulActionE e).smul h z ∈ L) :
    let _ : MulAction G (TreeOfSpaces D) := A.mulAction
    CompactSpace (MulAction.orbitRel.Quotient G (TreeOfSpaces D)) := by
  let _ : MulAction G (TreeOfSpaces D) := A.mulAction
  obtain ⟨K, hK, hcov⟩ := A.exists_isCompact_smul_mem hcoV hcoE
  refine isCompact_univ_iff.1 ?_
  have hsurj : (Quotient.mk'' : TreeOfSpaces D → MulAction.orbitRel.Quotient G (TreeOfSpaces D)) ''
      K = univ := eq_univ_iff_forall.2 fun q ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, hg⟩ := hcov p
    exact ⟨g • p, hg, Quotient.sound ⟨g, rfl⟩⟩
  rw [← hsurj]; exact hK.image continuous_quot_mk

end ActionAndRescaling
end TreeOfSpacesAction
end PaperLib.Metric
