module

public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Double Glued Metric Spaces, Sheet-Swap Involution, and Signed Boundary Distance

Given a metric space $Y$ and a nonempty subset $Z \subseteq Y$, gluing two isometric copies of
$Y$ along the canonical isometric embedding $Z \hookrightarrow Y$ produces the double glued
metric space `Metric.DoubleGluedSpace Y Z` with sheet embeddings `Metric.DoubleGluedSpace.inl`
and `Metric.DoubleGluedSpace.inr`. The canonical sheet-swap involution
`Metric.DoubleGluedSpace.swap` defines an isometric action of $\mathbb{Z}^\times = \{\pm 1\}$
whose orbital metric quotient recovers $Y$ isometrically via
`Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv`. Moreover, the signed distance to
the gluing locus `Metric.DoubleGluedSpace.signedInfDist` is $1$-Lipschitz, controls the
sheet-swap displacement via $\mathrm{dist}(q, \sigma(q)) = 2\,|s_Z(q)|$, and admits a
simultaneous orbital-distance minimizer that does not increase the signed-distance gap.

## Main declarations

- `Metric.DoubleGluedSpace`, `Metric.DoubleGluedSpace_def`,
  `Metric.instMetricSpaceDoubleGluedSpace`, `Metric.instNonemptyDoubleGluedSpace`: the double of
  $Y$ glued along $Z \subseteq Y$ via `Metric.GlueSpace`.
- `Metric.DoubleGluedSpace.inl`, `Metric.DoubleGluedSpace.inr`,
  `Metric.DoubleGluedSpace.isometry_inl`, `Metric.DoubleGluedSpace.isometry_inr`,
  `Metric.DoubleGluedSpace.dist_inl_inl`, `Metric.DoubleGluedSpace.dist_inr_inr`,
  `Metric.DoubleGluedSpace.dist_inl_inr`, `Metric.DoubleGluedSpace.dist_inr_inl`,
  `Metric.DoubleGluedSpace.inl_eq_inr_of_mem`, `Metric.DoubleGluedSpace.eq_of_inl_eq_inr`,
  `Metric.DoubleGluedSpace.inl_eq_inr_iff`, `Metric.DoubleGluedSpace.induction_on`,
  `Metric.DoubleGluedSpace.lipschitzWith_lift`, `Metric.DoubleGluedSpace.lift_unique`:
  isometric sheet embeddings, cross-sheet distance formulas, gluing-locus characterization for
  closed $Z$, sheet induction, and universal $1$-Lipschitz unique descent.
- `Metric.DoubleGluedSpace.swap`, `Metric.DoubleGluedSpace.swap_inl`,
  `Metric.DoubleGluedSpace.swap_inr`, `Metric.DoubleGluedSpace.swap_swap`,
  `Metric.DoubleGluedSpace.swap_symm`, `Metric.DoubleGluedSpace.instMulActionUnitsInt`,
  `Metric.DoubleGluedSpace.instIsIsometricSMulUnitsInt`,
  `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv`: involutive sheet-swap isometry,
  induced isometric $\mathbb{Z}^\times$-action, and isometric identification of the orbit
  quotient with $Y$.
- `Metric.DoubleGluedSpace.signedInfDist`, `Metric.DoubleGluedSpace.signedInfDist_inl`,
  `Metric.DoubleGluedSpace.signedInfDist_inr`, `Metric.DoubleGluedSpace.signedInfDist_swap`,
  `Metric.DoubleGluedSpace.lipschitzWith_signedInfDist`,
  `Metric.DoubleGluedSpace.dist_swap_eq_two_abs_signedInfDist`,
  `Metric.DoubleGluedSpace.dist_swap_le_two_abs_signedInfDist`,
  `Metric.DoubleGluedSpace.exists_smul_simultaneous_min_signedInfDist`,
  `Metric.DoubleGluedSpace.exists_smul_simultaneous_argmin_signedInfDist`: signed distance to a
  gluing locus, its $1$-Lipschitz bound, exact swap displacement identity, and simultaneous
  orbital-distance / signed-gap minimization.
- `Metric.DoubleGluedSpace.inl_eq_inr_real_singleton_zero`,
  `Metric.DoubleGluedSpace.dist_inl_inr_real_singleton_zero`,
  `Metric.DoubleGluedSpace.inl_ne_inr_real_singleton_zero`: concrete non-degeneracy witnesses
  for $(\mathbb{R}, \{0\})$.

## Source correspondence

- `\label{sec:double_glued_space}`: `Metric.DoubleGluedSpace`,
  `Metric.DoubleGluedSpace.swap`, `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv`,
  `Metric.DoubleGluedSpace.signedInfDist`
- `\label{def:double_glued_space}`: `Metric.DoubleGluedSpace`, `Metric.DoubleGluedSpace_def`,
  `Metric.instMetricSpaceDoubleGluedSpace`, `Metric.instNonemptyDoubleGluedSpace`,
  `Metric.DoubleGluedSpace.inl`, `Metric.DoubleGluedSpace.inl_def`,
  `Metric.DoubleGluedSpace.inr`, `Metric.DoubleGluedSpace.inr_def`
- `\label{thm:double_glued_embeddings}`: `Metric.DoubleGluedSpace.isometry_inl`,
  `Metric.DoubleGluedSpace.isometry_inr`, `Metric.DoubleGluedSpace.dist_inl_inl`,
  `Metric.DoubleGluedSpace.dist_inr_inr`, `Metric.DoubleGluedSpace.dist_inl_inr`,
  `Metric.DoubleGluedSpace.dist_inr_inl`, `Metric.DoubleGluedSpace.inl_eq_inr_of_mem`,
  `Metric.DoubleGluedSpace.eq_of_inl_eq_inr`, `Metric.DoubleGluedSpace.inl_eq_inr_iff`,
  `Metric.DoubleGluedSpace.induction_on`, `Metric.DoubleGluedSpace.lift`,
  `Metric.DoubleGluedSpace.lift_def`, `Metric.DoubleGluedSpace.lift_inl`,
  `Metric.DoubleGluedSpace.lift_inr`, `Metric.DoubleGluedSpace.lipschitzWith_lift`,
  `Metric.DoubleGluedSpace.lift_unique`
- `\label{def:double_glued_swap_and_action}`: `Metric.DoubleGluedSpace.swap`,
  `Metric.DoubleGluedSpace.swap_def`, `Metric.DoubleGluedSpace.instMulActionUnitsInt`,
  `Metric.DoubleGluedSpace.unitsInt_smul_def`,
  `Metric.DoubleGluedSpace.instIsIsometricSMulUnitsInt`,
  `Metric.DoubleGluedSpace.instContinuousSMulUnitsInt`
- `\label{thm:double_glued_swap_and_quotient}`: `Metric.DoubleGluedSpace.swap_inl`,
  `Metric.DoubleGluedSpace.swap_inr`, `Metric.DoubleGluedSpace.swap_swap`,
  `Metric.DoubleGluedSpace.swap_symm`, `Metric.DoubleGluedSpace.isometry_swap`,
  `Metric.DoubleGluedSpace.dist_swap_swap`, `Metric.DoubleGluedSpace.one_smul_eq`,
  `Metric.DoubleGluedSpace.neg_one_smul_eq`,
  `Metric.DoubleGluedSpace.instMetricSpaceOrbitRelQuotient`,
  `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv`,
  `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv_mk_inl`,
  `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv_mk_inr`,
  `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv_symm_apply`
- `\label{def:double_glued_signed_inf_dist}`: `Metric.DoubleGluedSpace.signedInfDist`,
  `Metric.DoubleGluedSpace.signedInfDist_def`
- `\label{thm:double_glued_signed_inf_dist}`: `Metric.DoubleGluedSpace.signedInfDist_inl`,
  `Metric.DoubleGluedSpace.signedInfDist_inr`, `Metric.DoubleGluedSpace.signedInfDist_swap`,
  `Metric.DoubleGluedSpace.lipschitzWith_signedInfDist`,
  `Metric.DoubleGluedSpace.dist_swap_eq_two_abs_signedInfDist`,
  `Metric.DoubleGluedSpace.dist_swap_le_two_abs_signedInfDist`,
  `Metric.DoubleGluedSpace.exists_smul_simultaneous_min_signedInfDist`,
  `Metric.DoubleGluedSpace.exists_smul_simultaneous_argmin_signedInfDist`
- `\label{prop:double_glued_real_witness}`:
  `Metric.DoubleGluedSpace.inl_eq_inr_real_singleton_zero`,
  `Metric.DoubleGluedSpace.dist_inl_inr_real_singleton_zero`,
  `Metric.DoubleGluedSpace.inl_ne_inr_real_singleton_zero`
-/

public section

namespace Metric

universe u

/-- The double glued metric space obtained by gluing two isometric copies of a metric space $Y$
along a nonempty subset $Z \subseteq Y$. -/
@[expose]
def DoubleGluedSpace (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] : Type u :=
  GlueSpace (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
    (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))

/-- Definitional unfolding of `Metric.DoubleGluedSpace` as a `Metric.GlueSpace` along
`Subtype.val : Z → Y`. -/
theorem DoubleGluedSpace_def (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    DoubleGluedSpace Y Z =
      GlueSpace (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
        (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) := rfl

/-- The canonical `MetricSpace` structure on `Metric.DoubleGluedSpace Y Z` induced by
`Metric.GlueSpace`. -/
noncomputable instance instMetricSpaceDoubleGluedSpace (Y : Type u) [MetricSpace Y] (Z : Set Y)
    [Nonempty Z] : MetricSpace (DoubleGluedSpace Y Z) :=
  inferInstanceAs <| MetricSpace <|
    GlueSpace (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
      (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))

/-- Since $Z$ is nonempty, `Metric.DoubleGluedSpace Y Z` is nonempty. -/
instance instNonemptyDoubleGluedSpace (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    Nonempty (DoubleGluedSpace Y Z) :=
  let ⟨z⟩ := ‹Nonempty Z›
  ⟨toGlueL (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
    (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) z.1⟩

namespace DoubleGluedSpace

/-! ### Canonical sheet embeddings, induction, and universal lift -/

section Embeddings

variable (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z]

/-- The left sheet isometric embedding $Y \hookrightarrow \mathrm{DoubleGluedSpace}(Y, Z)$. -/
@[expose]
noncomputable def inl (y : Y) : DoubleGluedSpace Y Z :=
  toGlueL (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
    (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) y

/-- Definitional unfolding of `Metric.DoubleGluedSpace.inl` in terms of `Metric.toGlueL`. -/
theorem inl_def :
    inl Y Z =
      toGlueL (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
        (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) := rfl

/-- The right sheet isometric embedding $Y \hookrightarrow \mathrm{DoubleGluedSpace}(Y, Z)$. -/
@[expose]
noncomputable def inr (y : Y) : DoubleGluedSpace Y Z :=
  toGlueR (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
    (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) y

/-- Definitional unfolding of `Metric.DoubleGluedSpace.inr` in terms of `Metric.toGlueR`. -/
theorem inr_def :
    inr Y Z =
      toGlueR (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
        (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)) := rfl

end Embeddings

section EmbeddingProperties

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- The left sheet map `Metric.DoubleGluedSpace.inl` is an isometry. -/
theorem isometry_inl : Isometry (inl Y Z) :=
  toGlueL_isometry _ _

/-- The right sheet map `Metric.DoubleGluedSpace.inr` is an isometry. -/
theorem isometry_inr : Isometry (inr Y Z) :=
  toGlueR_isometry _ _

/-- Distance between two points on the left sheet agrees with their distance in $Y$. -/
@[simp]
theorem dist_inl_inl (x y : Y) : dist (inl Y Z x) (inl Y Z y) = dist x y :=
  isometry_inl.dist_eq x y

/-- Distance between two points on the right sheet agrees with their distance in $Y$. -/
@[simp]
theorem dist_inr_inr (x y : Y) : dist (inr Y Z x) (inr Y Z y) = dist x y :=
  isometry_inr.dist_eq x y

/-- Cross-sheet distance from `inl x` to `inr y` is the infimum over $z \in Z$ of
$\mathrm{dist}(x, z) + \mathrm{dist}(y, z)$. -/
theorem dist_inl_inr (x y : Y) :
    dist (inl Y Z x) (inr Y Z y) = ⨅ z : Z, (dist x (z : Y) + dist y (z : Y)) :=
  add_zero _

/-- Cross-sheet distance from `inr x` to `inl y` is the infimum over $z \in Z$ of
$\mathrm{dist}(x, z) + \mathrm{dist}(y, z)$. -/
theorem dist_inr_inl (x y : Y) :
    dist (inr Y Z x) (inl Y Z y) = ⨅ z : Z, (dist x (z : Y) + dist y (z : Y)) :=
  (dist_comm _ _).trans ((dist_inl_inr y x).trans (by simp_rw [add_comm]))

/-- Points lying in the gluing locus $Z$ have equal left and right sheet images. -/
theorem inl_eq_inr_of_mem {y : Y} (hy : y ∈ Z) : inl Y Z y = inr Y Z y :=
  congr_fun (toGlue_commute (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
    (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))) ⟨y, hy⟩

/-- When $Z$ is closed in $Y$, equality `inl x = inr y` forces $x = y$ and $y \in Z$. -/
theorem eq_of_inl_eq_inr (hZ : IsClosed Z) {x y : Y} (h : inl Y Z x = inr Y Z y) :
    x = y ∧ y ∈ Z := by
  have hle_xy : dist x y ≤ dist (inl Y Z x) (inr Y Z y) := by
    rw [dist_inl_inr]
    refine le_ciInf fun z ↦ ?_
    simpa only [dist_comm y (z : Y)] using dist_triangle x (z : Y) y
  have hxy : x = y := dist_eq_zero.mp
    (le_antisymm (hle_xy.trans (by rw [h, dist_self])) dist_nonneg)
  subst hxy
  have hZne : Z.Nonempty := Set.nonempty_coe_sort.mp ‹Nonempty Z›
  refine ⟨rfl, hZ.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hZne).mpr ?_⟩
  refine le_antisymm ?_ Metric.infDist_nonneg
  have hzero : dist (inl Y Z x) (inr Y Z x) = 0 := by rw [h, dist_self]
  rw [dist_inl_inr] at hzero
  have hle : Metric.infDist x Z ≤ ⨅ z : Z, (dist x (z : Y) + dist x (z : Y)) := by
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun z ↦ ?_
    have hz : (⨅ w : Z, dist x (w : Y)) ≤ dist x (z : Y) :=
      ciInf_le ⟨(0 : ℝ), Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ z
    linarith [dist_nonneg (x := x) (y := (z : Y))]
  linarith

/-- When $Z$ is closed in $Y$, `inl x = inr y` holds if and only if $x = y$ and $y \in Z$. -/
theorem inl_eq_inr_iff (hZ : IsClosed Z) (x y : Y) :
    inl Y Z x = inr Y Z y ↔ x = y ∧ y ∈ Z :=
  ⟨eq_of_inl_eq_inr hZ, fun ⟨hxy, hy⟩ ↦ hxy ▸ inl_eq_inr_of_mem (hxy ▸ hy)⟩

/-- Induction principle for `Metric.DoubleGluedSpace Y Z`: every point lies in the image of
`inl` or `inr`. -/
theorem induction_on {motive : DoubleGluedSpace Y Z → Prop} (q : DoubleGluedSpace Y Z)
    (inl : ∀ y : Y, motive (inl Y Z y)) (inr : ∀ y : Y, motive (inr Y Z y)) : motive q := by
  refine Quotient.inductionOn q fun s ↦ ?_
  rcases s with y | y
  · exact inl y
  · exact inr y

@[elab_as_elim]
private theorem indOn {motive : DoubleGluedSpace Y Z → Prop} (q : DoubleGluedSpace Y Z)
    (inl : ∀ y : Y, motive (inl Y Z y)) (inr : ∀ y : Y, motive (inr Y Z y)) : motive q :=
  induction_on q inl inr

end EmbeddingProperties

section Lift

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- Descend a map $f : Y \oplus Y \to \alpha$ bounded by `glueDist` on the gluing locus to
`Metric.DoubleGluedSpace Y Z`. -/
@[expose]
noncomputable def lift {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b) :
    DoubleGluedSpace Y Z → α :=
  @SeparationQuotient.lift (Y ⊕ Y) α
    (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
      (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))).toUniformSpace.toTopologicalSpace
    f
    (fun a b hab ↦ by
      have hd0 : glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b = 0 :=
        (@Metric.inseparable_iff (Y ⊕ Y)
          (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
            (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))) a b).mp hab
      exact dist_eq_zero.mp (le_antisymm ((hf a b).trans_eq hd0) dist_nonneg))

/-- Definitional unfolding of `Metric.DoubleGluedSpace.lift`. -/
theorem lift_def {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b) :
    (lift (Y := Y) (Z := Z) f hf) =
      @SeparationQuotient.lift (Y ⊕ Y) α
        (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
          (isometry_subtype_coe :
            Isometry (Subtype.val : Z → Y))).toUniformSpace.toTopologicalSpace
        f
        (fun a b hab ↦ by
          have hd0 : glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b = 0 :=
            (@Metric.inseparable_iff (Y ⊕ Y)
              (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
                (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))) a b).mp hab
          exact dist_eq_zero.mp (le_antisymm ((hf a b).trans_eq hd0) dist_nonneg)) := rfl

/-- Evaluation of `Metric.DoubleGluedSpace.lift` on the left sheet `inl y`. -/
@[simp]
theorem lift_inl {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b)
    (y : Y) : lift (Y := Y) (Z := Z) f hf (inl Y Z y) = f (Sum.inl y) := by
  rw [lift_def, inl_def, toGlueL, Quotient.mk''_eq_mk]
  exact @SeparationQuotient.lift_mk (Y ⊕ Y) α
    (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
      (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))).toUniformSpace.toTopologicalSpace
    f _ (Sum.inl y)

/-- Evaluation of `Metric.DoubleGluedSpace.lift` on the right sheet `inr y`. -/
@[simp]
theorem lift_inr {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b)
    (y : Y) : lift (Y := Y) (Z := Z) f hf (inr Y Z y) = f (Sum.inr y) := by
  rw [lift_def, inr_def, toGlueR, Quotient.mk''_eq_mk]
  exact @SeparationQuotient.lift_mk (Y ⊕ Y) α
    (gluePremetric (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))
      (isometry_subtype_coe : Isometry (Subtype.val : Z → Y))).toUniformSpace.toTopologicalSpace
    f _ (Sum.inr y)

/-- The descended map `Metric.DoubleGluedSpace.lift f hf` is $1$-Lipschitz. -/
theorem lipschitzWith_lift {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b) :
    LipschitzWith 1 (lift (Y := Y) (Z := Z) f hf) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
    refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
  · simpa only [lift_inl, dist_inl_inl, glueDist] using hf (Sum.inl x) (Sum.inl y)
  · simpa only [lift_inl, lift_inr, dist_inl_inr, glueDist, add_zero] using
      hf (Sum.inl x) (Sum.inr y)
  · simpa only [lift_inr, lift_inl, dist_inr_inl, glueDist, zero_add, add_comm] using
      hf (Sum.inr x) (Sum.inl y)
  · simpa only [lift_inr, dist_inr_inr, glueDist] using hf (Sum.inr x) (Sum.inr y)

/-- Uniqueness of the descent `Metric.DoubleGluedSpace.lift f hf` among maps agreeing with `f`
on both sheets `inl` and `inr`. -/
theorem lift_unique {α : Type*} [MetricSpace α] (f : Y ⊕ Y → α)
    (hf : ∀ a b : Y ⊕ Y,
      dist (f a) (f b) ≤ glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b)
    (g : DoubleGluedSpace Y Z → α)
    (hl : ∀ y : Y, g (inl Y Z y) = f (Sum.inl y))
    (hr : ∀ y : Y, g (inr Y Z y) = f (Sum.inr y)) :
    g = lift (Y := Y) (Z := Z) f hf := by
  ext q
  refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
  · rw [hl y, lift_inl]
  · rw [hr y, lift_inr]

end Lift

/-! ### Sheet-swap involution, $\mathbb{Z}^\times$-action, and quotient isometry -/

section SwapAndAction

variable (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z]

/-- The canonical involutive sheet-swap isometry exchanging `inl` and `inr` on
`Metric.DoubleGluedSpace Y Z`. -/
@[expose]
noncomputable def swap : DoubleGluedSpace Y Z ≃ᵢ DoubleGluedSpace Y Z where
  toFun :=
    lift (Y := Y) (Z := Z) (Sum.elim (inr Y Z) (inl Y Z)) fun a b ↦ by
      have hswap_eq : ∀ s : Y ⊕ Y, Sum.elim (inr Y Z) (inl Y Z) s = Quotient.mk'' s.swap := by
        rintro (y | y) <;> rfl
      rw [hswap_eq a, hswap_eq b]
      exact (glueDist_swap Subtype.val Subtype.val 0 a b).le
  invFun :=
    lift (Y := Y) (Z := Z) (Sum.elim (inr Y Z) (inl Y Z)) fun a b ↦ by
      have hswap_eq : ∀ s : Y ⊕ Y, Sum.elim (inr Y Z) (inl Y Z) s = Quotient.mk'' s.swap := by
        rintro (y | y) <;> rfl
      rw [hswap_eq a, hswap_eq b]
      exact (glueDist_swap Subtype.val Subtype.val 0 a b).le
  left_inv q := by
    refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
    · simp only [lift_inl, Sum.elim_inl, lift_inr, Sum.elim_inr]
    · simp only [lift_inr, Sum.elim_inr, lift_inl, Sum.elim_inl]
  right_inv q := by
    refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
    · simp only [lift_inl, Sum.elim_inl, lift_inr, Sum.elim_inr]
    · simp only [lift_inr, Sum.elim_inr, lift_inl, Sum.elim_inl]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
      refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
    · simp only [lift_inl, Sum.elim_inl, dist_inr_inr, dist_inl_inl]
    · simp only [lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, dist_inr_inl, dist_inl_inr]
    · simp only [lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, dist_inl_inr, dist_inr_inl]
    · simp only [lift_inr, Sum.elim_inr, dist_inl_inl, dist_inr_inr]

/-- Definitional unfolding of the underlying map of `Metric.DoubleGluedSpace.swap`. -/
theorem swap_def :
    (swap Y Z : DoubleGluedSpace Y Z → DoubleGluedSpace Y Z) =
      lift (Y := Y) (Z := Z) (Sum.elim (inr Y Z) (inl Y Z)) fun a b ↦ by
        have hswap_eq : ∀ s : Y ⊕ Y, Sum.elim (inr Y Z) (inl Y Z) s = Quotient.mk'' s.swap := by
          rintro (y | y) <;> rfl
        rw [hswap_eq a, hswap_eq b]
        exact (glueDist_swap Subtype.val Subtype.val 0 a b).le := rfl

/-- The canonical sheet-exchange action of $\mathbb{Z}^\times = \{\pm 1\}$ on
`Metric.DoubleGluedSpace Y Z`. -/
noncomputable instance instMulActionUnitsInt : MulAction ℤˣ (DoubleGluedSpace Y Z) where
  smul u q := if u = 1 then q else swap Y Z q
  one_smul q := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  mul_smul u v q := by
    change (if u * v = 1 then q else swap Y Z q) =
      (if u = 1 then (if v = 1 then q else swap Y Z q) else
        swap Y Z (if v = 1 then q else swap Y Z q))
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [neg_mul, one_mul, neg_neg, ↓reduceIte, neg_units_ne_self]
      exact ((swap Y Z).left_inv q).symm

/-- Definitional unfolding of the $\mathbb{Z}^\times$-action on `Metric.DoubleGluedSpace Y Z`. -/
theorem unitsInt_smul_def (u : ℤˣ) (q : DoubleGluedSpace Y Z) :
    u • q = if u = 1 then q else swap Y Z q := rfl

end SwapAndAction

section SwapAndActionProperties

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- The sheet-swap isometry sends `inl y` to `inr y`. -/
@[simp]
theorem swap_inl (y : Y) : swap Y Z (inl Y Z y) = inr Y Z y := by
  rw [swap_def, lift_inl, Sum.elim_inl]

/-- The sheet-swap isometry sends `inr y` to `inl y`. -/
@[simp]
theorem swap_inr (y : Y) : swap Y Z (inr Y Z y) = inl Y Z y := by
  rw [swap_def, lift_inr, Sum.elim_inr]

/-- Applying `Metric.DoubleGluedSpace.swap` twice is the identity. -/
@[simp]
theorem swap_swap (q : DoubleGluedSpace Y Z) : swap Y Z (swap Y Z q) = q :=
  (swap Y Z).left_inv q

/-- The inverse of `Metric.DoubleGluedSpace.swap` is itself. -/
@[simp]
theorem swap_symm : (swap Y Z).symm = swap Y Z := rfl

/-- `Metric.DoubleGluedSpace.swap` is an isometry. -/
theorem isometry_swap : Isometry (swap Y Z) :=
  (swap Y Z).isometry

/-- `Metric.DoubleGluedSpace.swap` preserves distances. -/
theorem dist_swap_swap (q₁ q₂ : DoubleGluedSpace Y Z) :
    dist (swap Y Z q₁) (swap Y Z q₂) = dist q₁ q₂ :=
  (swap Y Z).dist_eq q₁ q₂

/-- The unit $1 \in \mathbb{Z}^\times$ acts trivially on `Metric.DoubleGluedSpace Y Z`. -/
theorem one_smul_eq (q : DoubleGluedSpace Y Z) : (1 : ℤˣ) • q = q :=
  one_smul ℤˣ q

/-- The unit $-1 \in \mathbb{Z}^\times$ acts as `Metric.DoubleGluedSpace.swap`. -/
@[simp]
theorem neg_one_smul_eq (q : DoubleGluedSpace Y Z) : (-1 : ℤˣ) • q = swap Y Z q := by
  rw [unitsInt_smul_def]
  simp

/-- The sheet-exchange $\mathbb{Z}^\times$-action on `Metric.DoubleGluedSpace Y Z` is isometric. -/
instance instIsIsometricSMulUnitsInt : IsIsometricSMul ℤˣ (DoubleGluedSpace Y Z) where
  isometry_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hact : (fun q : DoubleGluedSpace Y Z ↦ (1 : ℤˣ) • q) = id := by ext q; simp
      exact hact ▸ isometry_id
    · have hact : (fun q : DoubleGluedSpace Y Z ↦ (-1 : ℤˣ) • q) = swap Y Z := by
        ext q; simp
      exact hact ▸ isometry_swap

/-- The sheet-exchange $\mathbb{Z}^\times$-action on `Metric.DoubleGluedSpace Y Z` is
continuous. -/
instance instContinuousSMulUnitsInt : ContinuousSMul ℤˣ (DoubleGluedSpace Y Z) :=
  ⟨continuous_prod_of_discrete_left.mpr fun u ↦
    (instIsIsometricSMulUnitsInt.isometry_smul u).continuous⟩

end SwapAndActionProperties

section QuotientIsometry

variable (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z]

/-- Scoped `MetricSpace` instance on `MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)`
induced by `PaperLib.MulAction.orbitRelQuotientMetricSpace`. -/
noncomputable scoped instance instMetricSpaceOrbitRelQuotient :
    MetricSpace (MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)) :=
  PaperLib.MulAction.orbitRelQuotientMetricSpace ℤˣ (DoubleGluedSpace Y Z)

/-- The canonical isometric equivalence between the $\mathbb{Z}^\times$-orbit quotient of
`Metric.DoubleGluedSpace Y Z` and the base metric space $Y$. -/
@[expose]
noncomputable def orbitQuotientIsometryEquiv :
    MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z) ≃ᵢ Y where
  toFun :=
    Quotient.lift
      (lift (Y := Y) (Z := Z) (Sum.elim id id) fun a b ↦ by
        rcases a with x | x <;> rcases b with y | y
        · exact le_rfl
        · simp only [Sum.elim_inl, Sum.elim_inr, id_eq, glueDist, add_zero]
          refine le_ciInf fun z ↦ ?_
          simpa only [dist_comm y (z : Y)] using dist_triangle x (z : Y) y
        · simp only [Sum.elim_inl, Sum.elim_inr, id_eq, glueDist, add_zero]
          refine le_ciInf fun z ↦ ?_
          rw [dist_comm x y]
          simpa only [dist_comm x (z : Y)] using dist_triangle y (z : Y) x
        · exact le_rfl)
      (fun q₁ q₂ h ↦ by
        obtain ⟨u, rfl⟩ := h
        dsimp only
        rcases Int.units_eq_one_or u with rfl | rfl
        · rw [one_smul_eq]
        · rw [neg_one_smul_eq]
          refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
          · simp only [swap_inl, lift_inr, lift_inl, Sum.elim_inr, Sum.elim_inl, id_eq]
          · simp only [swap_inr, lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, id_eq])
  invFun y := Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y)
  left_inv q := by
    refine Quotient.inductionOn q fun p ↦ ?_
    refine indOn p (fun y ↦ rfl) (fun y ↦ ?_)
    change Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) =
      Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y)
    refine Quotient.sound ⟨-1, ?_⟩
    dsimp only
    rw [neg_one_smul_eq, swap_inr]
  right_inv y := by
    change lift (Y := Y) (Z := Z) (Sum.elim id id) _ (inl Y Z y) = y
    simp only [lift_inl, Sum.elim_inl, id_eq]
  isometry_toFun := by
    have hfoldSum : ∀ a b : Y ⊕ Y,
        dist (Sum.elim id id a) (Sum.elim id id b) ≤
          glueDist (Subtype.val : Z → Y) (Subtype.val : Z → Y) 0 a b := by
      intro a b
      rcases a with x | x <;> rcases b with y | y
      · exact le_rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, id_eq, glueDist, add_zero]
        refine le_ciInf fun z ↦ ?_
        simpa only [dist_comm y (z : Y)] using dist_triangle x (z : Y) y
      · simp only [Sum.elim_inl, Sum.elim_inr, id_eq, glueDist, add_zero]
        refine le_ciInf fun z ↦ ?_
        rw [dist_comm x y]
        simpa only [dist_comm x (z : Y)] using dist_triangle y (z : Y) x
      · exact le_rfl
    let foldMap : DoubleGluedSpace Y Z → Y :=
      lift (Y := Y) (Z := Z) (Sum.elim id id) hfoldSum
    have hsmul (u : ℤˣ) (q : DoubleGluedSpace Y Z) : foldMap (u • q) = foldMap q := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [one_smul_eq]
      · rw [neg_one_smul_eq]
        refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
        · simp only [foldMap, swap_inl, lift_inr, lift_inl, Sum.elim_inr, Sum.elim_inl, id_eq]
        · simp only [foldMap, swap_inr, lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, id_eq]
    have hlip (q₁ q₂ : DoubleGluedSpace Y Z) : dist (foldMap q₁) (foldMap q₂) ≤ dist q₁ q₂ := by
      refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
        refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
      · have h1 := hfoldSum (Sum.inl x) (Sum.inl y)
        simpa only [foldMap, lift_inl, dist_inl_inl, glueDist] using h1
      · have h1 := hfoldSum (Sum.inl x) (Sum.inr y)
        simpa only [foldMap, lift_inl, lift_inr, dist_inl_inr, glueDist, add_zero] using h1
      · have h1 := hfoldSum (Sum.inr x) (Sum.inl y)
        simpa only [foldMap, lift_inr, lift_inl, dist_inr_inl, glueDist, add_zero, zero_add,
          add_comm] using h1
      · have h1 := hfoldSum (Sum.inr x) (Sum.inr y)
        simpa only [foldMap, lift_inr, dist_inr_inr, glueDist] using h1
    refine Isometry.of_dist_eq fun a b ↦ ?_
    refine Quotient.inductionOn₂ a b fun q₁ q₂ ↦ ?_
    change dist (foldMap q₁) (foldMap q₂) =
      PaperLib.MulAction.orbitDist ℤˣ
        (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₁)
        (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₂)
    refine le_antisymm ?_ ?_
    · rw [PaperLib.MulAction.orbitDist_mk]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      dsimp only
      calc
        dist (foldMap q₁) (foldMap q₂)
          = dist (foldMap (u • q₁)) (foldMap q₂) := by rw [hsmul]
        _ ≤ dist (u • q₁) q₂ := hlip (u • q₁) q₂
    · refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
        refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
      · simpa only [foldMap, lift_inl, Sum.elim_inl, id_eq, dist_inl_inl] using
          PaperLib.MulAction.orbitDist_mk_le_dist (G := ℤˣ) (inl Y Z x) (inl Y Z y)
      · have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) =
            Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) := by
          refine Quotient.sound ⟨-1, ?_⟩
          dsimp only
          rw [neg_one_smul_eq, swap_inl]
        rw [hrel]
        simpa only [foldMap, lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, id_eq, dist_inl_inl]
          using
            PaperLib.MulAction.orbitDist_mk_le_dist (G := ℤˣ) (inl Y Z x) (inl Y Z y)
      · have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z x) =
            Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z x) := by
          refine Quotient.sound ⟨-1, ?_⟩
          dsimp only
          rw [neg_one_smul_eq, swap_inl]
        rw [hrel]
        simpa only [foldMap, lift_inl, lift_inr, Sum.elim_inl, Sum.elim_inr, id_eq, dist_inl_inl]
          using
            PaperLib.MulAction.orbitDist_mk_le_dist (G := ℤˣ) (inl Y Z x) (inl Y Z y)
      · simpa only [foldMap, lift_inr, Sum.elim_inr, id_eq, dist_inr_inr] using
          PaperLib.MulAction.orbitDist_mk_le_dist (G := ℤˣ) (inr Y Z x) (inr Y Z y)

end QuotientIsometry

section QuotientIsometrySimp

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- Evaluation of `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv` on the left sheet. -/
@[simp]
theorem orbitQuotientIsometryEquiv_mk_inl (y : Y) :
    orbitQuotientIsometryEquiv Y Z
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y)) = y :=
  (orbitQuotientIsometryEquiv Y Z).right_inv y

/-- Evaluation of `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv` on the right sheet. -/
@[simp]
theorem orbitQuotientIsometryEquiv_mk_inr (y : Y) :
    orbitQuotientIsometryEquiv Y Z
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y)) = y := by
  have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) =
      Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) := by
    refine Quotient.sound ⟨-1, ?_⟩
    dsimp only
    rw [neg_one_smul_eq, swap_inl]
  rw [hrel, orbitQuotientIsometryEquiv_mk_inl]

/-- Evaluation of the inverse of `Metric.DoubleGluedSpace.orbitQuotientIsometryEquiv`. -/
@[simp]
theorem orbitQuotientIsometryEquiv_symm_apply (y : Y) :
    (orbitQuotientIsometryEquiv Y Z).symm y =
      Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) := rfl

end QuotientIsometrySimp

/-! ### Signed boundary distance on `DoubleGluedSpace` -/

section SignedInfDist

/-- The canonical signed distance to a nonempty gluing locus $Z \subseteq Y$ on
`Metric.DoubleGluedSpace Y Z`, sending `inl y ↦ infDist y Z` and `inr y ↦ -infDist y Z`. -/
@[expose]
noncomputable def signedInfDist (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    DoubleGluedSpace Y Z → ℝ :=
  lift (Y := Y) (Z := Z)
    (Sum.elim (fun y ↦ Metric.infDist y Z) (fun y ↦ -Metric.infDist y Z))
    fun a b ↦ by
      rcases a with x | x <;> rcases b with y | y
      · simp only [Sum.elim_inl, glueDist]
        simpa only [NNReal.coe_one, one_mul] using
          (Metric.lipschitz_infDist_pt Z).dist_le_mul x y
      · simp only [Sum.elim_inl, Sum.elim_inr, Real.dist_eq, sub_neg_eq_add, glueDist, add_zero]
        rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        refine le_ciInf fun z ↦ ?_
        exact add_le_add (Metric.infDist_le_dist_of_mem z.2) (Metric.infDist_le_dist_of_mem z.2)
      · simp only [Sum.elim_inl, Sum.elim_inr, Real.dist_eq, sub_eq_add_neg, glueDist, add_zero]
        rw [← neg_add (Metric.infDist x Z) (Metric.infDist y Z), abs_neg,
          abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        refine le_ciInf fun z ↦ ?_
        rw [add_comm]
        exact add_le_add (Metric.infDist_le_dist_of_mem z.2) (Metric.infDist_le_dist_of_mem z.2)
      · simp only [Sum.elim_inr, Real.dist_eq, neg_sub_neg, glueDist]
        rw [dist_comm x y]
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          (Metric.lipschitz_infDist_pt Z).dist_le_mul y x

/-- Definitional unfolding of `Metric.DoubleGluedSpace.signedInfDist`. -/
theorem signedInfDist_def (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    signedInfDist Y Z =
      lift (Y := Y) (Z := Z)
        (Sum.elim (fun y ↦ Metric.infDist y Z) (fun y ↦ -Metric.infDist y Z))
        fun a b ↦ by
          rcases a with x | x <;> rcases b with y | y
          · simp only [Sum.elim_inl, glueDist]
            simpa only [NNReal.coe_one, one_mul] using
              (Metric.lipschitz_infDist_pt Z).dist_le_mul x y
          · simp only [Sum.elim_inl, Sum.elim_inr, Real.dist_eq, sub_neg_eq_add, glueDist,
              add_zero]
            rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
            refine le_ciInf fun z ↦ ?_
            exact add_le_add (Metric.infDist_le_dist_of_mem z.2)
              (Metric.infDist_le_dist_of_mem z.2)
          · simp only [Sum.elim_inl, Sum.elim_inr, Real.dist_eq, sub_eq_add_neg, glueDist,
              add_zero]
            rw [← neg_add (Metric.infDist x Z) (Metric.infDist y Z), abs_neg,
              abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
            refine le_ciInf fun z ↦ ?_
            rw [add_comm]
            exact add_le_add (Metric.infDist_le_dist_of_mem z.2)
              (Metric.infDist_le_dist_of_mem z.2)
          · simp only [Sum.elim_inr, Real.dist_eq, neg_sub_neg, glueDist]
            rw [dist_comm x y]
            simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
              (Metric.lipschitz_infDist_pt Z).dist_le_mul y x := rfl

end SignedInfDist

section SignedInfDistProperties

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- On the left sheet `inl y`, `Metric.DoubleGluedSpace.signedInfDist` evaluates to
`Metric.infDist y Z`. -/
@[simp]
theorem signedInfDist_inl (y : Y) :
    signedInfDist Y Z (inl Y Z y) = Metric.infDist y Z := by
  rw [signedInfDist_def, lift_inl, Sum.elim_inl]

/-- On the right sheet `inr y`, `Metric.DoubleGluedSpace.signedInfDist` evaluates to
`-Metric.infDist y Z`. -/
@[simp]
theorem signedInfDist_inr (y : Y) :
    signedInfDist Y Z (inr Y Z y) = -Metric.infDist y Z := by
  rw [signedInfDist_def, lift_inr, Sum.elim_inr]

/-- The sheet-swap involution negates `Metric.DoubleGluedSpace.signedInfDist`. -/
@[simp]
theorem signedInfDist_swap (q : DoubleGluedSpace Y Z) :
    signedInfDist Y Z (swap Y Z q) = -signedInfDist Y Z q := by
  refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
  · simp
  · simp

/-- `Metric.DoubleGluedSpace.signedInfDist` is $1$-Lipschitz on `Metric.DoubleGluedSpace Y Z`. -/
theorem lipschitzWith_signedInfDist :
    LipschitzWith 1 (signedInfDist Y Z) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
    refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
  · rw [signedInfDist_inl, signedInfDist_inl, dist_inl_inl]
    simpa only [NNReal.coe_one, one_mul] using (Metric.lipschitz_infDist_pt Z).dist_le_mul x y
  · rw [signedInfDist_inl, signedInfDist_inr, dist_inl_inr, Real.dist_eq, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    refine le_ciInf fun z ↦ ?_
    exact add_le_add (Metric.infDist_le_dist_of_mem z.2) (Metric.infDist_le_dist_of_mem z.2)
  · rw [signedInfDist_inr, signedInfDist_inl, dist_inr_inl, Real.dist_eq, sub_eq_add_neg,
      ← neg_add (Metric.infDist x Z) (Metric.infDist y Z), abs_neg,
      abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    refine le_ciInf fun z ↦ ?_
    exact add_le_add (Metric.infDist_le_dist_of_mem z.2) (Metric.infDist_le_dist_of_mem z.2)
  · rw [signedInfDist_inr, signedInfDist_inr, dist_inr_inr, Real.dist_eq, neg_sub_neg,
      dist_comm x y]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt Z).dist_le_mul y x

/-- For every point $q$ in `Metric.DoubleGluedSpace Y Z`, the distance between $q$ and
`swap Y Z q` equals $2\,|\mathrm{signedInfDist}(q)|$. -/
theorem dist_swap_eq_two_abs_signedInfDist (q : DoubleGluedSpace Y Z) :
    dist q (swap Y Z q) = 2 * |signedInfDist Y Z q| := by
  have htwo (y : Y) :
      (⨅ z : Z, (dist y (z : Y) + dist y (z : Y))) = 2 * Metric.infDist y Z := by
    have h1 : (⨅ z : Z, (dist y (z : Y) + dist y (z : Y))) ≤ 2 * Metric.infDist y Z := by
      have hhalf : (⨅ z : Z, (dist y (z : Y) + dist y (z : Y))) / 2 ≤ Metric.infDist y Z := by
        rw [Metric.infDist_eq_iInf]
        refine le_ciInf fun z ↦ ?_
        have hz : (⨅ w : Z, (dist y (w : Y) + dist y (w : Y))) ≤
            dist y (z : Y) + dist y (z : Y) :=
          ciInf_le ⟨(0 : ℝ), Set.forall_mem_range.2 fun _ ↦ add_nonneg dist_nonneg dist_nonneg⟩ z
        linarith
      linarith
    have h2 : 2 * Metric.infDist y Z ≤ ⨅ z : Z, (dist y (z : Y) + dist y (z : Y)) := by
      refine le_ciInf fun z ↦ ?_
      have hz : Metric.infDist y Z ≤ dist y (z : Y) := Metric.infDist_le_dist_of_mem z.2
      linarith
    exact le_antisymm h1 h2
  refine indOn q (fun y ↦ ?_) (fun y ↦ ?_)
  · rw [swap_inl, dist_inl_inr, signedInfDist_inl, abs_of_nonneg Metric.infDist_nonneg, htwo]
  · rw [swap_inr, dist_inr_inl, signedInfDist_inr, abs_neg,
      abs_of_nonneg Metric.infDist_nonneg, htwo]

/-- For every point $q$ in `Metric.DoubleGluedSpace Y Z`, the distance between $q$ and
`swap Y Z q` is bounded above by $2\,|\mathrm{signedInfDist}(q)|$. -/
theorem dist_swap_le_two_abs_signedInfDist (q : DoubleGluedSpace Y Z) :
    dist q (swap Y Z q) ≤ 2 * |signedInfDist Y Z q| :=
  (dist_swap_eq_two_abs_signedInfDist q).le

private theorem dist_le_dist_inl_inr (x y : Y) : dist x y ≤ dist (inl Y Z x) (inr Y Z y) := by
  rw [dist_inl_inr]
  refine le_ciInf fun z ↦ ?_
  simpa only [dist_comm y (z : Y)] using dist_triangle x (z : Y) y

private theorem orbitDist_same_sheet (q₁ q₂ : DoubleGluedSpace Y Z)
    (h : dist q₁ q₂ ≤ dist q₁ (swap Y Z q₂)) :
    PaperLib.MulAction.orbitDist ℤˣ
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₁)
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₂) = dist q₁ q₂ := by
  refine le_antisymm ?_ ?_
  · simpa only [one_smul_eq] using PaperLib.MulAction.orbitDist_mk_le_dist_smul (1 : ℤˣ) q₁ q₂
  · rw [PaperLib.MulAction.orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul_eq]
    · rw [neg_one_smul_eq, ← dist_swap_swap (swap Y Z q₁) q₂, swap_swap]
      exact h

/-- For any two points $q_1, q_2 \in \mathrm{DoubleGluedSpace}(Y, Z)$, there exists a sign
$u \in \mathbb{Z}^\times$ that simultaneously attains the orbital distance between $[q_1]$ and
$[q_2]$ and does not increase $|s_Z(q_1) - s_Z(u \cdot q_2)|$. -/
theorem exists_smul_simultaneous_min_signedInfDist
    (q₁ q₂ : DoubleGluedSpace Y Z) :
    ∃ u : ℤˣ,
      dist q₁ (u • q₂) =
        PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₁)
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₂) ∧
      |signedInfDist Y Z q₁ - signedInfDist Y Z (u • q₂)| ≤
        |signedInfDist Y Z q₁ - signedInfDist Y Z q₂| := by
  refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
    refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
  · refine ⟨1, ?_, by simp⟩
    rw [one_smul_eq]
    refine (orbitDist_same_sheet (inl Y Z x) (inl Y Z y) ?_).symm
    rw [swap_inl, dist_inl_inl]
    exact dist_le_dist_inl_inr (Z := Z) x y
  · refine ⟨-1, ?_, ?_⟩
    · rw [neg_one_smul_eq, swap_inr]
      have hmin : PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z x))
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y)) =
          dist (inl Y Z x) (inl Y Z y) := by
        refine orbitDist_same_sheet (inl Y Z x) (inl Y Z y) ?_
        rw [swap_inl, dist_inl_inl]
        exact dist_le_dist_inl_inr (Z := Z) x y
      have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) =
          Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) := by
        refine Quotient.sound ⟨-1, ?_⟩
        dsimp only
        rw [neg_one_smul_eq, swap_inl]
      rw [hrel, hmin]
    · simp only [neg_one_smul_eq, swap_inr, signedInfDist_inl, signedInfDist_inr, sub_neg_eq_add]
      rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
      calc
        |Metric.infDist x Z - Metric.infDist y Z|
          ≤ |Metric.infDist x Z| + |Metric.infDist y Z| := abs_sub _ _
        _ = Metric.infDist x Z + Metric.infDist y Z := by
          rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
  · refine ⟨-1, ?_, ?_⟩
    · rw [neg_one_smul_eq, swap_inl]
      have hmin : PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z x))
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y)) =
          dist (inr Y Z x) (inr Y Z y) := by
        refine orbitDist_same_sheet (inr Y Z x) (inr Y Z y) ?_
        rw [swap_inr, dist_inr_inr, dist_inr_inl, ← dist_inl_inr]
        exact dist_le_dist_inl_inr (Z := Z) x y
      have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) =
          Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) := by
        refine Quotient.sound ⟨-1, ?_⟩
        dsimp only
        rw [neg_one_smul_eq, swap_inr]
      rw [hrel, hmin]
    · simp only [neg_one_smul_eq, swap_inl, signedInfDist_inr, signedInfDist_inl, neg_sub_neg]
      rw [sub_eq_add_neg, ← neg_add', abs_neg,
        abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
      calc
        |Metric.infDist y Z - Metric.infDist x Z|
          ≤ |Metric.infDist y Z| + |Metric.infDist x Z| := abs_sub _ _
        _ = Metric.infDist x Z + Metric.infDist y Z := by
          rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg, add_comm]
  · refine ⟨1, ?_, by simp⟩
    rw [one_smul_eq]
    refine (orbitDist_same_sheet (inr Y Z x) (inr Y Z y) ?_).symm
    rw [swap_inr, dist_inr_inr, dist_inr_inl, ← dist_inl_inr]
    exact dist_le_dist_inl_inr (Z := Z) x y

/-- For any two points $q_1, q_2 \in \mathrm{DoubleGluedSpace}(Y, Z)$, there exists a sign
$u \in \mathbb{Z}^\times$ that simultaneously attains the orbital distance between $[q_1]$ and
$[q_2]$ and minimizes $|s_Z(q_1) - s_Z(v \cdot q_2)|$ over all $v \in \mathbb{Z}^\times$. -/
theorem exists_smul_simultaneous_argmin_signedInfDist
    (q₁ q₂ : DoubleGluedSpace Y Z) :
    ∃ u : ℤˣ,
      dist q₁ (u • q₂) =
        PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₁)
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₂) ∧
      ∀ v : ℤˣ,
        |signedInfDist Y Z q₁ - signedInfDist Y Z (u • q₂)| ≤
          |signedInfDist Y Z q₁ - signedInfDist Y Z (v • q₂)| := by
  have habs (x y : Y) :
      |Metric.infDist x Z - Metric.infDist y Z| ≤ Metric.infDist x Z + Metric.infDist y Z := by
    calc
      |Metric.infDist x Z - Metric.infDist y Z|
        ≤ |Metric.infDist x Z| + |Metric.infDist y Z| := abs_sub _ _
      _ = Metric.infDist x Z + Metric.infDist y Z := by
        rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
  refine indOn q₁ (fun x ↦ ?_) (fun x ↦ ?_) <;>
    refine indOn q₂ (fun y ↦ ?_) (fun y ↦ ?_)
  · refine ⟨1, ?_, fun v ↦ ?_⟩
    · rw [one_smul_eq]
      refine (orbitDist_same_sheet (inl Y Z x) (inl Y Z y) ?_).symm
      rw [swap_inl, dist_inl_inl]
      exact dist_le_dist_inl_inr (Z := Z) x y
    · rcases Int.units_eq_one_or v with rfl | rfl
      · exact le_rfl
      · simp only [one_smul_eq, neg_one_smul_eq, swap_inl, signedInfDist_inl, signedInfDist_inr,
          sub_neg_eq_add]
        rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        exact habs x y
  · refine ⟨-1, ?_, fun v ↦ ?_⟩
    · rw [neg_one_smul_eq, swap_inr]
      have hmin : PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z x))
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y)) =
          dist (inl Y Z x) (inl Y Z y) := by
        refine orbitDist_same_sheet (inl Y Z x) (inl Y Z y) ?_
        rw [swap_inl, dist_inl_inl]
        exact dist_le_dist_inl_inr (Z := Z) x y
      have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) =
          Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) := by
        refine Quotient.sound ⟨-1, ?_⟩
        dsimp only
        rw [neg_one_smul_eq, swap_inl]
      rw [hrel, hmin]
    · rcases Int.units_eq_one_or v with rfl | rfl
      · simp only [neg_one_smul_eq, one_smul_eq, swap_inr, signedInfDist_inl, signedInfDist_inr,
          sub_neg_eq_add]
        rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        exact habs x y
      · exact le_rfl
  · refine ⟨-1, ?_, fun v ↦ ?_⟩
    · rw [neg_one_smul_eq, swap_inl]
      have hmin : PaperLib.MulAction.orbitDist ℤˣ
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z x))
          (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y)) =
          dist (inr Y Z x) (inr Y Z y) := by
        refine orbitDist_same_sheet (inr Y Z x) (inr Y Z y) ?_
        rw [swap_inr, dist_inr_inr, dist_inr_inl, ← dist_inl_inr]
        exact dist_le_dist_inl_inr (Z := Z) x y
      have hrel : Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inl Y Z y) =
          Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (inr Y Z y) := by
        refine Quotient.sound ⟨-1, ?_⟩
        dsimp only
        rw [neg_one_smul_eq, swap_inr]
      rw [hrel, hmin]
    · rcases Int.units_eq_one_or v with rfl | rfl
      · simp only [neg_one_smul_eq, one_smul_eq, swap_inl, signedInfDist_inr, signedInfDist_inl]
        have hlhs :
            |-Metric.infDist x Z - -Metric.infDist y Z| =
              |Metric.infDist y Z - Metric.infDist x Z| := by
          rw [sub_neg_eq_add, neg_add_eq_sub]
        have hrhs :
            |-Metric.infDist x Z - Metric.infDist y Z| =
              Metric.infDist x Z + Metric.infDist y Z := by
          rw [← neg_add', abs_neg,
            abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        rw [hlhs, hrhs, add_comm]
        exact habs y x
      · exact le_rfl
  · refine ⟨1, ?_, fun v ↦ ?_⟩
    · rw [one_smul_eq]
      refine (orbitDist_same_sheet (inr Y Z x) (inr Y Z y) ?_).symm
      rw [swap_inr, dist_inr_inr, dist_inr_inl, ← dist_inl_inr]
      exact dist_le_dist_inl_inr (Z := Z) x y
    · rcases Int.units_eq_one_or v with rfl | rfl
      · exact le_rfl
      · simp only [one_smul_eq, neg_one_smul_eq, swap_inr, signedInfDist_inr, signedInfDist_inl]
        have hlhs :
            |-Metric.infDist x Z - -Metric.infDist y Z| =
              |Metric.infDist y Z - Metric.infDist x Z| := by
          rw [sub_neg_eq_add, neg_add_eq_sub]
        have hrhs :
            |-Metric.infDist x Z - Metric.infDist y Z| =
              Metric.infDist x Z + Metric.infDist y Z := by
          rw [← neg_add', abs_neg,
            abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
        rw [hlhs, hrhs, add_comm]
        exact habs y x

end SignedInfDistProperties

/-! ### Concrete witnesses on $(\mathbb{R}, \{0\})$ -/

section RealWitness

/-- On $\mathrm{DoubleGluedSpace}(\mathbb{R}, \{0\})$, the two sheet images of $0$ coincide. -/
theorem inl_eq_inr_real_singleton_zero :
    inl ℝ ({0} : Set ℝ) 0 = inr ℝ ({0} : Set ℝ) 0 :=
  inl_eq_inr_of_mem (Set.mem_singleton 0)

/-- On $\mathrm{DoubleGluedSpace}(\mathbb{R}, \{0\})$, the cross-sheet distance between the two
copies of $1$ equals $2$. -/
theorem dist_inl_inr_real_singleton_zero :
    dist (inl ℝ ({0} : Set ℝ) 1) (inr ℝ ({0} : Set ℝ) 1) = 2 := by
  rw [dist_inl_inr]
  have huniq : ∀ z : ({0} : Set ℝ), z = ⟨0, Set.mem_singleton 0⟩ := fun ⟨x, hx⟩ ↦ by
    ext; exact Set.mem_singleton_iff.mp hx
  have hconst : (fun z : ({0} : Set ℝ) ↦ dist (1 : ℝ) (z : ℝ) + dist (1 : ℝ) (z : ℝ)) =
      fun _ ↦ (2 : ℝ) := by
    ext z
    rw [huniq z]
    simp only [Real.dist_eq, sub_zero, abs_one]
    norm_num
  rw [hconst, ciInf_const]

/-- On $\mathrm{DoubleGluedSpace}(\mathbb{R}, \{0\})$, the two sheet images of $1$ are distinct. -/
theorem inl_ne_inr_real_singleton_zero :
    inl ℝ ({0} : Set ℝ) 1 ≠ inr ℝ ({0} : Set ℝ) 1 := by
  intro h
  have hd := dist_inl_inr_real_singleton_zero
  rw [h, dist_self] at hd
  norm_num at hd

end RealWitness

end DoubleGluedSpace

end Metric
