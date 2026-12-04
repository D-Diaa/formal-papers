module

public import TauCeti.Geometry.Sphere.Equator
public import TauCeti.Geometry.Sphere.HemisphereGraph

/-!
# Hemisphere Graphs as Explicit Homeomorphisms

For a seminormed additive commutative group `E` and a sign `c : ℝ` satisfying `c ^ 2 = 1`, the
hemisphere graph `TauCeti.prodHemisphereGraph hc` sends `u : closedBall (0 : E) 1` to
`(u, c * √(1 - ‖u‖ ^ 2))` on the unit sphere of `WithLp 2 (E × ℝ)`. This module introduces the
signed coordinate hemisphere `TauCeti.prodCoordHemisphere E c = {x | 0 ≤ c * x.snd}`, proves that
it coincides with the range of `TauCeti.prodHemisphereGraph hc`, upgrades the graph parametrization
to an explicit choice-free homeomorphism `TauCeti.prodHemisphereGraphHomeomorph hc` at
`[SeminormedAddCommGroup E]` generality with first-coordinate projection inverse, characterizes the
equatorial boundary (`‖u‖ = 1`) and open coordinate hemisphere (`‖u‖ < 1`), and establishes the
antipodal conjugation `-prodHemisphereGraph hc (-u) = prodHemisphereGraph hc' u`.

Specializing along `TauCeti.complexProdRealLinearIsometryEquiv : WithLp 2 (ℂ × ℝ) ≃ₗᵢ[ℝ] ℝ³`, we
introduce the signed coordinate hemisphere `TauCeti.euclideanCoordHemisphere c` on the unit
`2`-sphere of `EuclideanSpace ℝ (Fin 3)`, prove that `TauCeti.hemisphereGraph hc` is a closed
topological embedding with range `TauCeti.euclideanCoordHemisphere c`, construct the explicit
homeomorphism `TauCeti.hemisphereGraphHomeomorph hc` with inverse `x ↦ ⟨x 0, x 1⟩`, identify the
intersection of the upper and lower hemispheres with `TauCeti.sphereEquator (single 2 1)`, and
evaluate the graph at the origin to locate the north and south poles on `S²`.

## Main declarations

- `TauCeti.prodCoordHemisphere`, `TauCeti.prodCoordHemisphere_def`,
  `TauCeti.mem_prodCoordHemisphere`, `TauCeti.isClosed_prodCoordHemisphere`,
  `TauCeti.neg_mem_prodCoordHemisphere_iff`: signed coordinate hemispheres of the unit sphere of
  `WithLp 2 (E × ℝ)`, closedness, and antipodal sign reversal.
- `TauCeti.prodHemisphereGraph_mem_prodCoordHemisphere`, `TauCeti.range_prodHemisphereGraph`,
  `TauCeti.prodCoordHemisphere_one_union_neg_one`,
  `TauCeti.prodCoordHemisphere_one_inter_neg_one`: range of `TauCeti.prodHemisphereGraph`, sphere
  cover by opposite coordinate hemispheres, and equatorial slice `x.snd = 0`.
- `TauCeti.prodHemisphereGraphHomeomorph`, `TauCeti.prodHemisphereGraphHomeomorph_def`,
  `TauCeti.coe_prodHemisphereGraphHomeomorph_apply`,
  `TauCeti.coe_prodHemisphereGraphHomeomorph_symm_apply`: explicit homeomorphism
  `closedBall (0 : E) 1 ≃ₜ prodCoordHemisphere E c` with first-projection inverse.
- `TauCeti.prodHemisphereGraph_snd_eq_zero_iff`, `TauCeti.prodHemisphereGraph_mul_snd_pos_iff`,
  `TauCeti.neg_prodHemisphereGraph_neg`, `TauCeti.prodHemisphereGraphPoint_zero`,
  `TauCeti.coe_prodHemisphereGraph_zero`: boundary and interior characterizations, antipodal
  conjugation, and pole evaluation on `WithLp 2 (E × ℝ)`.
- `TauCeti.euclideanCoordHemisphere`, `TauCeti.euclideanCoordHemisphere_def`,
  `TauCeti.mem_euclideanCoordHemisphere`, `TauCeti.isClosed_euclideanCoordHemisphere`,
  `TauCeti.neg_mem_euclideanCoordHemisphere_iff`: signed coordinate hemispheres on `S² ⊆ ℝ³`.
- `TauCeti.hemisphereGraph_mem_euclideanCoordHemisphere`, `TauCeti.hemisphereGraph_injective`,
  `TauCeti.isClosedEmbedding_hemisphereGraph`, `TauCeti.range_hemisphereGraph`: injectivity,
  closed topological embedding, and range of `TauCeti.hemisphereGraph`.
- `TauCeti.hemisphereGraphHomeomorph`, `TauCeti.hemisphereGraphHomeomorph_def`,
  `TauCeti.coe_hemisphereGraphHomeomorph_apply`,
  `TauCeti.coe_hemisphereGraphHomeomorph_symm_apply`: explicit homeomorphism
  `closedBall (0 : ℂ) 1 ≃ₜ euclideanCoordHemisphere c` with inverse `x ↦ ⟨x 0, x 1⟩`.
- `TauCeti.hemisphereGraph_apply_two_eq_zero_iff`,
  `TauCeti.hemisphereGraph_mul_apply_two_pos_iff`, `TauCeti.neg_hemisphereGraph_neg`,
  `TauCeti.euclideanCoordHemisphere_one_union_neg_one`,
  `TauCeti.euclideanCoordHemisphere_one_inter_neg_one`: boundary and interior characterizations,
  antipodal conjugation, cover, and equator identification on `S²`.
- `TauCeti.hemisphereGraphPoint_zero`, `TauCeti.coe_hemisphereGraph_zero`,
  `TauCeti.hemisphereGraph_zero_mem_euclideanCoordHemisphere_one`,
  `TauCeti.neg_hemisphereGraph_zero_not_mem_euclideanCoordHemisphere_one`,
  `TauCeti.exists_mem_and_not_mem_euclideanCoordHemisphere_one`: pole evaluation and
  nonemptiness of the upper and lower hemispheres on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

public section

noncomputable section

open Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

section ProdHemisphereGraph

variable {E : Type*} [SeminormedAddCommGroup E]

variable (E) in
/-- The signed coordinate hemisphere `{x ∈ S(E ⊕₂ ℝ, 1) | 0 ≤ c * x.snd}` of the unit sphere of
`WithLp 2 (E × ℝ)`. For `c = 1` and `c = -1`, this gives the closed upper and lower coordinate
hemispheres. -/
def prodCoordHemisphere (c : ℝ) : Set (sphere (0 : WithLp 2 (E × ℝ)) 1) :=
  {x : sphere (0 : WithLp 2 (E × ℝ)) 1 | 0 ≤ c * (x : WithLp 2 (E × ℝ)).snd}

variable (E) in
/-- Explicit set-builder formula for `TauCeti.prodCoordHemisphere`. -/
theorem prodCoordHemisphere_def (c : ℝ) :
    prodCoordHemisphere E c =
      {x : sphere (0 : WithLp 2 (E × ℝ)) 1 | 0 ≤ c * (x : WithLp 2 (E × ℝ)).snd} :=
  (rfl)

/-- Membership in `TauCeti.prodCoordHemisphere E c` is `0 ≤ c * x.snd`. -/
@[simp, grind =]
theorem mem_prodCoordHemisphere {c : ℝ} {x : sphere (0 : WithLp 2 (E × ℝ)) 1} :
    x ∈ prodCoordHemisphere E c ↔ 0 ≤ c * (x : WithLp 2 (E × ℝ)).snd :=
  Iff.rfl

variable (E) in
/-- Every signed coordinate hemisphere of the unit sphere of `WithLp 2 (E × ℝ)` is closed. -/
theorem isClosed_prodCoordHemisphere (c : ℝ) : IsClosed (prodCoordHemisphere E c) :=
  isClosed_le continuous_const <| by
    have hsnd : Continuous (fun w : WithLp 2 (E × ℝ) ↦ w.snd) :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ)
    exact continuous_const.mul (hsnd.comp continuous_subtype_val)

/-- Antipodal reflection on the unit sphere of `WithLp 2 (E × ℝ)` negates the sign of the
coordinate hemisphere. -/
theorem neg_mem_prodCoordHemisphere_iff {c : ℝ} {x : sphere (0 : WithLp 2 (E × ℝ)) 1} :
    -x ∈ prodCoordHemisphere E c ↔ x ∈ prodCoordHemisphere E (-c) := by
  simp only [mem_prodCoordHemisphere, coe_neg_sphere, WithLp.neg_snd, mul_neg, neg_mul]

/-- For a sign `c` (`c ^ 2 = 1`), every point in the image of `TauCeti.prodHemisphereGraph hc`
belongs to the signed coordinate hemisphere `TauCeti.prodCoordHemisphere E c`. -/
theorem prodHemisphereGraph_mem_prodCoordHemisphere {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    prodHemisphereGraph hc u ∈ prodCoordHemisphere E c := by
  rw [mem_prodCoordHemisphere, coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_snd,
    ← mul_assoc, ← sq, hc, one_mul]
  exact Real.sqrt_nonneg _

/-- For a sign `c` (`c ^ 2 = 1`), the range of `TauCeti.prodHemisphereGraph hc` over the closed
unit ball of `E` equals `TauCeti.prodCoordHemisphere E c`. -/
theorem range_prodHemisphereGraph {c : ℝ} (hc : c ^ 2 = 1) :
    Set.range (prodHemisphereGraph (E := E) hc) = prodCoordHemisphere E c := by
  ext x
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ prodHemisphereGraph_mem_prodCoordHemisphere hc u,
    fun hx ↦ exists_prodHemisphereGraph_eq hc x (mem_prodCoordHemisphere.mp hx)⟩

/-- The upper and lower closed coordinate hemispheres `TauCeti.prodCoordHemisphere E 1` and
`TauCeti.prodCoordHemisphere E (-1)` cover the unit sphere of `WithLp 2 (E × ℝ)`. -/
theorem prodCoordHemisphere_one_union_neg_one :
    prodCoordHemisphere E 1 ∪ prodCoordHemisphere E (-1) = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_prodCoordHemisphere, one_mul, neg_one_mul, neg_nonneg,
    Set.mem_univ, iff_true]
  exact le_total 0 (x : WithLp 2 (E × ℝ)).snd

/-- The upper and lower closed coordinate hemispheres of `WithLp 2 (E × ℝ)` intersect precisely in
the equatorial slice `{x | x.snd = 0}`. -/
theorem prodCoordHemisphere_one_inter_neg_one :
    prodCoordHemisphere E 1 ∩ prodCoordHemisphere E (-1) =
      {x : sphere (0 : WithLp 2 (E × ℝ)) 1 | (x : WithLp 2 (E × ℝ)).snd = 0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_prodCoordHemisphere, one_mul, neg_one_mul, neg_nonneg,
    Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ le_antisymm hx.2 hx.1, fun hx ↦ ⟨hx.ge, hx.le⟩⟩

private lemma fst_mem_closedBall_of_mem_sphere (x : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    (x : WithLp 2 (E × ℝ)).fst ∈ closedBall (0 : E) 1 :=
  mem_closedBall_zero_iff.mpr
    ((WithLp.norm_fst_le E (x : WithLp 2 (E × ℝ))).trans (norm_eq_of_mem_sphere x).le)

/-- Explicit choice-free homeomorphism from the closed unit ball of a seminormed additive
commutative group `E` onto the signed coordinate hemisphere `TauCeti.prodCoordHemisphere E c` for
`c ^ 2 = 1`, given in the forward direction by `TauCeti.prodHemisphereGraph hc` and in the inverse
direction by projecting onto the first coordinate. -/
def prodHemisphereGraphHomeomorph {c : ℝ} (hc : c ^ 2 = 1) :
    closedBall (0 : E) 1 ≃ₜ prodCoordHemisphere E c where
  toFun u := ⟨prodHemisphereGraph hc u, prodHemisphereGraph_mem_prodCoordHemisphere hc u⟩
  invFun x := ⟨((x : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst,
    fst_mem_closedBall_of_mem_sphere (x : sphere (0 : WithLp 2 (E × ℝ)) 1)⟩
  left_inv u := Subtype.ext <| by
    simp only [coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_fst]
  right_inv x := by
    obtain ⟨u, hu⟩ := exists_prodHemisphereGraph_eq hc x.1 (mem_prodCoordHemisphere.mp x.2)
    have hfst : (⟨((x : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst,
        fst_mem_closedBall_of_mem_sphere x.1⟩ : closedBall (0 : E) 1) = u := by
      apply Subtype.ext
      simp only [← hu, coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_fst]
    exact Subtype.ext ((congrArg (prodHemisphereGraph hc) hfst).trans hu)
  continuous_toFun := (continuous_prodHemisphereGraph hc).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hfst : Continuous (fun w : WithLp 2 (E × ℝ) ↦ w.fst) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ)
    exact hfst.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Subtype evaluation formula for `TauCeti.prodHemisphereGraphHomeomorph`. -/
theorem prodHemisphereGraphHomeomorph_def {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    prodHemisphereGraphHomeomorph hc u =
      ⟨prodHemisphereGraph hc u, prodHemisphereGraph_mem_prodCoordHemisphere hc u⟩ :=
  (rfl)

/-- Coercing `TauCeti.prodHemisphereGraphHomeomorph hc u` to the ambient unit sphere equals
`TauCeti.prodHemisphereGraph hc u`. -/
@[simp, grind =]
theorem coe_prodHemisphereGraphHomeomorph_apply {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    (prodHemisphereGraphHomeomorph hc u : sphere (0 : WithLp 2 (E × ℝ)) 1) =
      prodHemisphereGraph hc u :=
  (rfl)

/-- Coercing `(TauCeti.prodHemisphereGraphHomeomorph hc).symm x` to `E` gives the first coordinate
of `x`. -/
@[simp, grind =]
theorem coe_prodHemisphereGraphHomeomorph_symm_apply {c : ℝ} (hc : c ^ 2 = 1)
    (x : prodCoordHemisphere E c) :
    ((prodHemisphereGraphHomeomorph hc).symm x : E) =
      ((x : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst :=
  (rfl)

/-- Under `TauCeti.prodHemisphereGraph hc` (`c ^ 2 = 1`), a point `u` in `closedBall (0 : E) 1`
lands in the equatorial slice `x.snd = 0` if and only if `‖(u : E)‖ = 1`. -/
theorem prodHemisphereGraph_snd_eq_zero_iff {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    (prodHemisphereGraph hc u : WithLp 2 (E × ℝ)).snd = 0 ↔ ‖(u : E)‖ = 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  rw [coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_snd, mul_eq_zero_iff_left hc0,
    Real.sqrt_eq_zero', sub_nonpos, one_le_sq_iff₀ (norm_nonneg _)]
  exact ⟨le_antisymm (mem_closedBall_zero_iff.mp u.2), fun h ↦ h.ge⟩

/-- Under `TauCeti.prodHemisphereGraph hc` (`c ^ 2 = 1`), a point `u` in `closedBall (0 : E) 1`
maps into the open signed coordinate hemisphere `0 < c * x.snd` if and only if `‖(u : E)‖ < 1`. -/
theorem prodHemisphereGraph_mul_snd_pos_iff {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    0 < c * (prodHemisphereGraph hc u : WithLp 2 (E × ℝ)).snd ↔ ‖(u : E)‖ < 1 := by
  rw [coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_snd, ← mul_assoc, ← sq, hc, one_mul,
    Real.sqrt_pos, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]

/-- Antipodal conjugation of `TauCeti.prodHemisphereGraph`: negating both the ball argument and the
ambient sphere point flips the hemisphere sign from `c` to `-c`. -/
theorem neg_prodHemisphereGraph_neg {c : ℝ} (hc : c ^ 2 = 1) (hc' : (-c) ^ 2 = 1)
    (u : closedBall (0 : E) 1) :
    -prodHemisphereGraph hc (-u) = prodHemisphereGraph hc' u := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  ext
  · simp only [coe_neg_sphere, WithLp.ofLp_neg, Prod.fst_neg, WithLp.ofLp_fst,
      coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_fst, coe_neg_closedBall, neg_neg]
  · simp only [coe_neg_sphere, WithLp.ofLp_neg, Prod.snd_neg, WithLp.ofLp_snd,
      coe_prodHemisphereGraph_apply, prodHemisphereGraphPoint_snd, coe_neg_closedBall, norm_neg,
      neg_mul]

/-- At `0 : E`, `TauCeti.prodHemisphereGraphPoint c 0` is `(0, c)` in `WithLp 2 (E × ℝ)`. -/
@[simp, grind =]
theorem prodHemisphereGraphPoint_zero (c : ℝ) :
    prodHemisphereGraphPoint c (0 : E) = WithLp.toLp 2 (0, c) := by
  apply WithLp.ofLp_injective 2
  ext
  · simp
  · simp

/-- At the center `0` of `closedBall (0 : E) 1`, `TauCeti.prodHemisphereGraph hc` evaluates to the
coordinate pole `(0, c)` of `WithLp 2 (E × ℝ)`. -/
theorem coe_prodHemisphereGraph_zero {c : ℝ} (hc : c ^ 2 = 1) :
    (prodHemisphereGraph (E := E) hc 0 : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, c) := by
  simp

end ProdHemisphereGraph

section EuclideanHemisphereGraph

/-- The signed coordinate hemisphere `{x ∈ S(ℝ³, 1) | 0 ≤ c * x 2}` of the unit `2`-sphere in
`EuclideanSpace ℝ (Fin 3)`. For `c = 1` and `c = -1`, this gives the closed upper and lower
hemispheres of `S²`. -/
def euclideanCoordHemisphere (c : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 ≤ c * (x : EuclideanSpace ℝ (Fin 3)) 2}

/-- Explicit set-builder formula for `TauCeti.euclideanCoordHemisphere`. -/
theorem euclideanCoordHemisphere_def (c : ℝ) :
    euclideanCoordHemisphere c =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 ≤ c * (x : EuclideanSpace ℝ (Fin 3)) 2} :=
  (rfl)

/-- Membership in `TauCeti.euclideanCoordHemisphere c` is `0 ≤ c * x 2`. -/
@[simp, grind =]
theorem mem_euclideanCoordHemisphere {c : ℝ} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ euclideanCoordHemisphere c ↔ 0 ≤ c * (x : EuclideanSpace ℝ (Fin 3)) 2 :=
  Iff.rfl

/-- Every signed coordinate hemisphere of the unit `2`-sphere in `ℝ³` is closed. -/
theorem isClosed_euclideanCoordHemisphere (c : ℝ) : IsClosed (euclideanCoordHemisphere c) :=
  isClosed_le continuous_const <|
    continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)

/-- Antipodal reflection on `S²` negates the sign of `TauCeti.euclideanCoordHemisphere`. -/
theorem neg_mem_euclideanCoordHemisphere_iff {c : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    -x ∈ euclideanCoordHemisphere c ↔ x ∈ euclideanCoordHemisphere (-c) := by
  simp only [mem_euclideanCoordHemisphere, coe_neg_sphere, PiLp.neg_apply, mul_neg, neg_mul]

/-- For `c ^ 2 = 1`, every point in the image of `TauCeti.hemisphereGraph hc` belongs to
`TauCeti.euclideanCoordHemisphere c`. -/
theorem hemisphereGraph_mem_euclideanCoordHemisphere {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    hemisphereGraph hc u ∈ euclideanCoordHemisphere c := by
  rw [mem_euclideanCoordHemisphere, coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_two,
    ← mul_assoc, ← sq, hc, one_mul]
  exact Real.sqrt_nonneg _

/-- For `c ^ 2 = 1`, the hemisphere graph `TauCeti.hemisphereGraph hc` over the complex closed unit
disc is injective. -/
theorem hemisphereGraph_injective {c : ℝ} (hc : c ^ 2 = 1) :
    Function.Injective (hemisphereGraph hc) :=
  fun _ _ h ↦ eq_of_hemisphereGraph_eq h

/-- For `c ^ 2 = 1`, the range of `TauCeti.hemisphereGraph hc` over `closedBall (0 : ℂ) 1` equals
`TauCeti.euclideanCoordHemisphere c`. -/
theorem range_hemisphereGraph {c : ℝ} (hc : c ^ 2 = 1) :
    Set.range (hemisphereGraph hc) = euclideanCoordHemisphere c := by
  ext x
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ hemisphereGraph_mem_euclideanCoordHemisphere hc u,
    fun hx ↦ exists_hemisphereGraph_eq hc x (mem_euclideanCoordHemisphere.mp hx)⟩

private lemma mk_coord_zero_one_mem_closedBall (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈
      closedBall (0 : ℂ) 1 := by
  have hfst : (complexProdRealLinearIsometryEquiv.symm (x : EuclideanSpace ℝ (Fin 3))).fst =
      (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) := by
    rw [complexProdRealLinearIsometryEquiv_symm_apply, WithLp.toLp_fst]
  rw [mem_closedBall_zero_iff, ← hfst]
  exact (WithLp.norm_fst_le ℂ _).trans
    ((complexProdRealLinearIsometryEquiv.symm.norm_map _).trans (norm_eq_of_mem_sphere x)).le

/-- Explicit choice-free homeomorphism from the complex closed unit disc `closedBall (0 : ℂ) 1`
onto `TauCeti.euclideanCoordHemisphere c` for `c ^ 2 = 1`, given in the forward direction by
`TauCeti.hemisphereGraph hc` and in the inverse direction by sending `x` to `x 0 + i * x 1`. -/
def hemisphereGraphHomeomorph {c : ℝ} (hc : c ^ 2 = 1) :
    closedBall (0 : ℂ) 1 ≃ₜ euclideanCoordHemisphere c where
  toFun u := ⟨hemisphereGraph hc u, hemisphereGraph_mem_euclideanCoordHemisphere hc u⟩
  invFun x := ⟨⟨((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0,
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 1⟩,
    mk_coord_zero_one_mem_closedBall (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)⟩
  left_inv u := Subtype.ext <| Complex.ext
    (by simp only [coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_zero])
    (by simp only [coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_one])
  right_inv x := by
    obtain ⟨u, hu⟩ := exists_hemisphereGraph_eq hc x.1 (mem_euclideanCoordHemisphere.mp x.2)
    have hfst : (⟨⟨((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0,
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 1⟩,
        mk_coord_zero_one_mem_closedBall x.1⟩ : closedBall (0 : ℂ) 1) = u := by
      apply Subtype.ext
      exact Complex.ext
        (by simp only [← hu, coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_zero])
        (by simp only [← hu, coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_one])
    exact Subtype.ext ((congrArg (hemisphereGraph hc) hfst).trans hu)
  continuous_toFun := (continuous_hemisphereGraph hc).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hfst : Continuous (fun w : WithLp 2 (ℂ × ℝ) ↦ w.fst) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℂ ℝ)
    have heq : (fun x : euclideanCoordHemisphere c ↦
        (⟨((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0,
          ((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)) =
        fun x : euclideanCoordHemisphere c ↦
          (complexProdRealLinearIsometryEquiv.symm
            ((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))).fst := by
      funext x
      simp only [complexProdRealLinearIsometryEquiv_symm_apply, WithLp.toLp_fst]
    rw [heq]
    exact hfst.comp (complexProdRealLinearIsometryEquiv.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))

/-- Subtype evaluation formula for `TauCeti.hemisphereGraphHomeomorph`. -/
theorem hemisphereGraphHomeomorph_def {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    hemisphereGraphHomeomorph hc u =
      ⟨hemisphereGraph hc u, hemisphereGraph_mem_euclideanCoordHemisphere hc u⟩ :=
  (rfl)

/-- Coercing `TauCeti.hemisphereGraphHomeomorph hc u` to the unit `2`-sphere equals
`TauCeti.hemisphereGraph hc u`. -/
@[simp, grind =]
theorem coe_hemisphereGraphHomeomorph_apply {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    (hemisphereGraphHomeomorph hc u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      hemisphereGraph hc u :=
  (rfl)

/-- Coercing `(TauCeti.hemisphereGraphHomeomorph hc).symm x` to `ℂ` gives `⟨x 0, x 1⟩`. -/
@[simp, grind =]
theorem coe_hemisphereGraphHomeomorph_symm_apply {c : ℝ} (hc : c ^ 2 = 1)
    (x : euclideanCoordHemisphere c) :
    ((hemisphereGraphHomeomorph hc).symm x : ℂ) =
      ⟨((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0,
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 1⟩ :=
  (rfl)

/-- For `c ^ 2 = 1`, the hemisphere graph `TauCeti.hemisphereGraph hc` is a closed topological
embedding of `closedBall (0 : ℂ) 1` into `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem isClosedEmbedding_hemisphereGraph {c : ℝ} (hc : c ^ 2 = 1) :
    IsClosedEmbedding (hemisphereGraph hc) :=
  (isClosed_euclideanCoordHemisphere c).isClosedEmbedding_subtypeVal.comp
    (hemisphereGraphHomeomorph hc).isClosedEmbedding

/-- Under `TauCeti.hemisphereGraph hc` (`c ^ 2 = 1`), a point `u` in `closedBall (0 : ℂ) 1` has
vanishing vertical coordinate `x 2 = 0` if and only if `‖(u : ℂ)‖ = 1`. -/
theorem hemisphereGraph_apply_two_eq_zero_iff {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    (hemisphereGraph hc u : EuclideanSpace ℝ (Fin 3)) 2 = 0 ↔ ‖(u : ℂ)‖ = 1 := by
  rw [coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_two,
    ← prodHemisphereGraphPoint_snd c (u : ℂ), ← coe_prodHemisphereGraph_apply hc u,
    prodHemisphereGraph_snd_eq_zero_iff hc u]

/-- Under `TauCeti.hemisphereGraph hc` (`c ^ 2 = 1`), a point `u` in `closedBall (0 : ℂ) 1` maps
into the open signed coordinate hemisphere `0 < c * x 2` if and only if `‖(u : ℂ)‖ < 1`. -/
theorem hemisphereGraph_mul_apply_two_pos_iff {c : ℝ} (hc : c ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    0 < c * (hemisphereGraph hc u : EuclideanSpace ℝ (Fin 3)) 2 ↔ ‖(u : ℂ)‖ < 1 := by
  rw [coe_hemisphereGraph_apply, hemisphereGraphPoint_apply_two,
    ← prodHemisphereGraphPoint_snd c (u : ℂ), ← coe_prodHemisphereGraph_apply hc u,
    prodHemisphereGraph_mul_snd_pos_iff hc u]

/-- Antipodal conjugation of `TauCeti.hemisphereGraph`: negating both the disc argument and the
ambient point on `S²` flips the hemisphere sign from `c` to `-c`. -/
theorem neg_hemisphereGraph_neg {c : ℝ} (hc : c ^ 2 = 1) (hc' : (-c) ^ 2 = 1)
    (u : closedBall (0 : ℂ) 1) :
    -hemisphereGraph hc (-u) = hemisphereGraph hc' u := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp

/-- The upper and lower closed coordinate hemispheres `TauCeti.euclideanCoordHemisphere 1` and
`TauCeti.euclideanCoordHemisphere (-1)` cover `S²`. -/
theorem euclideanCoordHemisphere_one_union_neg_one :
    euclideanCoordHemisphere 1 ∪ euclideanCoordHemisphere (-1) = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_euclideanCoordHemisphere, one_mul, neg_one_mul, neg_nonneg,
    Set.mem_univ, iff_true]
  exact le_total 0 ((x : EuclideanSpace ℝ (Fin 3)) 2)

/-- The upper and lower closed coordinate hemispheres of `S²` intersect precisely in the equator
`TauCeti.sphereEquator (EuclideanSpace.single 2 1)` orthogonal to `(0, 0, 1)`. -/
theorem euclideanCoordHemisphere_one_inter_neg_one :
    euclideanCoordHemisphere 1 ∩ euclideanCoordHemisphere (-1) =
      sphereEquator (EuclideanSpace.single 2 (1 : ℝ)) := by
  ext x
  simp only [Set.mem_inter_iff, mem_euclideanCoordHemisphere, one_mul, neg_one_mul, neg_nonneg,
    mem_sphereEquator, EuclideanSpace.inner_single_right, conj_trivial]
  exact ⟨fun hx ↦ le_antisymm hx.2 hx.1, fun hx ↦ ⟨hx.ge, hx.le⟩⟩

/-- At `0 : ℂ`, `TauCeti.hemisphereGraphPoint c 0` is the vertical vector
`EuclideanSpace.single 2 c`. -/
@[simp, grind =]
theorem hemisphereGraphPoint_zero (c : ℝ) :
    hemisphereGraphPoint c 0 = EuclideanSpace.single 2 c := by
  ext i
  fin_cases i <;> simp

/-- At the center `0` of `closedBall (0 : ℂ) 1`, `TauCeti.hemisphereGraph hc` evaluates to the
vertical pole `(0, 0, c) = EuclideanSpace.single 2 c`. -/
theorem coe_hemisphereGraph_zero {c : ℝ} (hc : c ^ 2 = 1) :
    (hemisphereGraph hc 0 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 c := by
  simp

/-- The north pole `TauCeti.hemisphereGraph (one_pow 2) 0` lies in the upper hemisphere
`TauCeti.euclideanCoordHemisphere 1` and not in the lower hemisphere
`TauCeti.euclideanCoordHemisphere (-1)`. -/
theorem hemisphereGraph_zero_mem_euclideanCoordHemisphere_one :
    hemisphereGraph (one_pow 2) 0 ∈ euclideanCoordHemisphere 1 ∧
      hemisphereGraph (one_pow 2) 0 ∉ euclideanCoordHemisphere (-1) := by
  simp

/-- The south pole `-TauCeti.hemisphereGraph (one_pow 2) 0` lies in the lower hemisphere
`TauCeti.euclideanCoordHemisphere (-1)` and not in the upper hemisphere
`TauCeti.euclideanCoordHemisphere 1`. -/
theorem neg_hemisphereGraph_zero_not_mem_euclideanCoordHemisphere_one :
    -hemisphereGraph (one_pow 2) 0 ∈ euclideanCoordHemisphere (-1) ∧
      -hemisphereGraph (one_pow 2) 0 ∉ euclideanCoordHemisphere 1 := by
  simp

/-- The unit `2`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is nontrivial, and both the
upper coordinate hemisphere `TauCeti.euclideanCoordHemisphere 1` and its complement in `S²` are
nonempty. -/
theorem exists_mem_and_not_mem_euclideanCoordHemisphere_one :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ∈ euclideanCoordHemisphere 1) ∧
      (∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ∉ euclideanCoordHemisphere 1) := by
  have hpos := hemisphereGraph_zero_mem_euclideanCoordHemisphere_one
  have hneg := neg_hemisphereGraph_zero_not_mem_euclideanCoordHemisphere_one
  refine ⟨⟨⟨hemisphereGraph (one_pow 2) 0, -hemisphereGraph (one_pow 2) 0, fun h ↦ ?_⟩⟩,
    ⟨hemisphereGraph (one_pow 2) 0, hpos.1⟩,
    ⟨-hemisphereGraph (one_pow 2) 0, hneg.2⟩⟩
  exact hneg.2 (h ▸ hpos.1)

end EuclideanHemisphereGraph

end TauCeti
