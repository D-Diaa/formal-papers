module

public import PaperLib.Analysis.CStarCategory.Ideal
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Multiplier $C^*$-Categories and the Ultrastrong Topology

This module develops the double-centralizer multiplier category `CStarCategory.multiplier A` of a
(possibly non-unital) complex $C^*$-category `A`, its equivalence with double-centralizer arrays,
the canonical isometric essential-ideal embedding `CStarCategory.kappa A`, the universal property
and uniqueness of `CStarCategory.multiplier A`, the ultrastrong topology, and non-vacuity witnesses.

## Main declarations

* `MultiplierHom`, `MultiplierHom.ofPair`, `MultiplierHom.left_comp`, `MultiplierHom.right_comp`,
  `MultiplierHom.norm_left_eq_norm_right`, `MultiplierHom.actLeft`, `MultiplierHom.actRight`,
  `MultiplierHom.central_gen`, `MultiplierArray`, `CStarCategory.multiplierArrayEquiv`
* `CStarCategory.multiplier`, `CStarCategory.instHasIdentitiesMultiplier`, `CStarCategory.kappa`,
  `CStarCategory.kappa_isFaithful`, `CStarCategory.kappaIdeal`, `CStarCategory.kappa_isFull`,
  `CStarCategory.kappaIdeal_isEssential`, `CStarCategory.kappa_isFull_iff_isUnital`,
  `CStarCategory.multiplierEquivOfHasIdentities`
* `CStarIdeal.multiplierLift`, `CStarIdeal.multiplierLift_comp_incl`,
  `CStarIdeal.multiplierLift_unique`, `CStarIdeal.multiplierLift_isFaithful_iff`,
  `CStarIdeal.isometry_multiplierLift_iff`, `CStarIdeal.multiplier_unique_iso`
* `CStarCategory.ultrastrongTopology`, `CStarCategory.t2Space_ultrastrongTopology`,
  `CStarCategory.tendsto_ultrastrong_iff`, `CStarCategory.tendsto_ultrastrong_iff_end`,
  `CStarCategory.continuous_comp_left_ultrastrongTopology`,
  `CStarCategory.continuous_comp_right_ultrastrongTopology`,
  `CStarCategory.continuous_starHom_ultrastrongTopology`,
  `CStarCategory.tendsto_comp_ultrastrong_of_bdd`, `CStarCategory.dense_kappa_ultrastrong`,
  `CStarCategory.continuousOn_comp_ultrastrongTopology`,
  `CStarCategory.tendsto_kappa_approxUnit_idObj_ultrastrong`
* `CStarCategory.kappa_isFull_ofCStarAlgebra_complex`,
  `CStarCategory.not_kappa_isFull_ofCStarAlgebra_zeroAtInfty_nat`
-/

@[expose] public section

universe u v

open Filter Topology

/-! ### Single-variable multiplier morphisms -/

/-- A single-variable multiplier morphism (double centralizer) from `x` to `y` in a $C^*$-category
`A` consists of continuous complex linear maps `left : A.Hom x x →L[ℂ] A.Hom x y` and
`right : A.Hom y y →L[ℂ] A.Hom x y` satisfying `A.comp (right g) f = A.comp g (left f)` for all
`f : A.Hom x x` and `g : A.Hom y y`. -/
@[ext]
structure MultiplierHom (A : CStarCategory.{u, v}) (x y : A.Obj) where
  /-- Left multiplier map `A.Hom x x →L[ℂ] A.Hom x y`. -/
  left : A.Hom x x →L[ℂ] A.Hom x y
  /-- Right multiplier map `A.Hom y y →L[ℂ] A.Hom x y`. -/
  right : A.Hom y y →L[ℂ] A.Hom x y
  /-- Double-centralizer balancing identity `R(g) ∘ f = g ∘ L(f)`. -/
  central : ∀ (f : A.Hom x x) (g : A.Hom y y), A.comp (right g) f = A.comp g (left f)

namespace MultiplierHom

variable {A : CStarCategory.{u, v}}

/-- Morphisms in `A.Hom x y` are determined by left composition with all endomorphisms of `y`. -/
theorem eq_of_forall_comp_left_end {x y : A.Obj} {a b : A.Hom x y}
    (h : ∀ g : A.Hom y y, A.comp g a = A.comp g b) : a = b := by
  have hl := (CStarAlgebra.increasingApproximateUnit (A.Hom y y)).toIsApproximateUnit
  exact tendsto_nhds_unique (A.tendsto_comp_approxUnit_left a hl)
    ((A.tendsto_comp_approxUnit_left b hl).congr fun g ↦ (h g).symm)

/-- Morphisms in `A.Hom x y` are determined by right composition with all endomorphisms of `x`. -/
theorem eq_of_forall_comp_right_end {x y : A.Obj} {a b : A.Hom x y}
    (h : ∀ f : A.Hom x x, A.comp a f = A.comp b f) : a = b := by
  have hl := (CStarAlgebra.increasingApproximateUnit (A.Hom x x)).toIsApproximateUnit
  exact tendsto_nhds_unique (A.tendsto_comp_approxUnit_right a hl)
    ((A.tendsto_comp_approxUnit_right b hl).congr fun f ↦ (h f).symm)

/-- Automatic linearity and boundedness of a double centralizer: any pair of bare functions
`L : A.Hom x x → A.Hom x y` and `R : A.Hom y y → A.Hom x y` satisfying the balancing identity
`A.comp (R g) f = A.comp g (L f)` is automatically $\mathbb{C}$-linear and continuous (via
endomorphism approximate units and the closed graph theorem). -/
noncomputable def ofPair {x y : A.Obj} (L : A.Hom x x → A.Hom x y) (R : A.Hom y y → A.Hom x y)
    (h : ∀ (f : A.Hom x x) (g : A.Hom y y), A.comp (R g) f = A.comp g (L f)) :
    MultiplierHom A x y :=
  let L_lin : A.Hom x x →ₗ[ℂ] A.Hom x y :=
    { toFun := L
      map_add' := fun f₁ f₂ ↦ eq_of_forall_comp_left_end fun g ↦ by
        rw [← h, A.comp_add, h, h, A.comp_add]
      map_smul' := fun c f ↦ eq_of_forall_comp_left_end fun g ↦ by
        simp only [RingHom.id_apply]; rw [← h, A.comp_smul, h, A.comp_smul] }
  let R_lin : A.Hom y y →ₗ[ℂ] A.Hom x y :=
    { toFun := R
      map_add' := fun g₁ g₂ ↦ eq_of_forall_comp_right_end fun f ↦ by
        rw [h, A.add_comp, ← h, ← h, A.add_comp]
      map_smul' := fun c g ↦ eq_of_forall_comp_right_end fun f ↦ by
        simp only [RingHom.id_apply]; rw [h, A.smul_comp, ← h, A.smul_comp] }
  { left := ContinuousLinearMap.ofSeqClosedGraph (g := L_lin) fun u f m hu hLu ↦
      eq_of_forall_comp_left_end fun g ↦ tendsto_nhds_unique
        (((A.compCLM (x := x) g).continuous.tendsto m).comp hLu) (by
          change Tendsto _ _ (𝓝 (A.comp g (L f))); rw [← h f g]
          exact (((A.compCLM (x := x) (R g)).continuous.tendsto f).comp hu).congr fun n ↦ h (u n) g)
    right := ContinuousLinearMap.ofSeqClosedGraph (g := R_lin) fun u g m hu hRu ↦
      eq_of_forall_comp_right_end fun f ↦ tendsto_nhds_unique
        ((((A.compCLM (x := x) (y := x) (z := y)).flip f).continuous.tendsto m).comp hRu) (by
          change Tendsto _ _ (𝓝 (A.comp (R g) f)); rw [h f g]
          exact ((((A.compCLM (x := x) (y := y) (z := y)).flip (L f)).continuous.tendsto g).comp
            hu).congr fun n ↦ (h f (u n)).symm)
    central := h }

@[simp, grind =] lemma ofPair_left {x y : A.Obj} (L : A.Hom x x → A.Hom x y)
    (R : A.Hom y y → A.Hom x y) (h : ∀ f g, A.comp (R g) f = A.comp g (L f)) (f : A.Hom x x) :
    (ofPair L R h).left f = L f := rfl
@[simp, grind =] lemma ofPair_right {x y : A.Obj} (L : A.Hom x x → A.Hom x y)
    (R : A.Hom y y → A.Hom x y) (h : ∀ f g, A.comp (R g) f = A.comp g (L f)) (g : A.Hom y y) :
    (ofPair L R h).right g = R g := rfl

/-- The left map of a multiplier morphism is automatically right `A.Hom x x`-linear. -/
theorem left_comp {x y : A.Obj} (m : MultiplierHom A x y) (f₁ f₂ : A.Hom x x) :
    m.left (A.comp f₁ f₂) = A.comp (m.left f₁) f₂ :=
  eq_of_forall_comp_left_end fun g ↦ by rw [← m.central, ← A.comp_assoc, m.central, A.comp_assoc]

/-- The right map of a multiplier morphism is automatically left `A.Hom y y`-linear. -/
theorem right_comp {x y : A.Obj} (m : MultiplierHom A x y) (g₁ g₂ : A.Hom y y) :
    m.right (A.comp g₁ g₂) = A.comp g₁ (m.right g₂) :=
  eq_of_forall_comp_right_end fun f ↦ by rw [m.central, A.comp_assoc, ← m.central, ← A.comp_assoc]

/-- A multiplier morphism is uniquely determined by its left map. -/
theorem ext_left {x y : A.Obj} {m₁ m₂ : MultiplierHom A x y} (h : m₁.left = m₂.left) : m₁ = m₂ :=
  MultiplierHom.ext h (ContinuousLinearMap.ext fun g ↦
    eq_of_forall_comp_right_end fun a ↦ by rw [m₁.central, m₂.central, h])

/-- A multiplier morphism is uniquely determined by its right map. -/
theorem ext_right {x y : A.Obj} {m₁ m₂ : MultiplierHom A x y} (h : m₁.right = m₂.right) :
    m₁ = m₂ :=
  MultiplierHom.ext (ContinuousLinearMap.ext fun f ↦
    eq_of_forall_comp_left_end fun b ↦ by rw [← m₁.central, ← m₂.central, h]) h

/-- The operator norms of the left and right components of a multiplier morphism are equal. -/
theorem norm_left_eq_norm_right {x y : A.Obj} (m : MultiplierHom A x y) :
    ‖m.left‖ = ‖m.right‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound m.left (norm_nonneg m.right) fun f ↦ ?_
    have hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
    refine le_of_tendsto ((continuous_norm.tendsto _).comp
      (A.tendsto_comp_approxUnit_left (m.left f) hl.toIsApproximateUnit)) ?_
    filter_upwards [hl.eventually_norm] with g hg
    change ‖A.comp g (m.left f)‖ ≤ ‖m.right‖ * ‖f‖; rw [← m.central]
    exact (A.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((m.right.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)) (norm_nonneg f))
  · refine ContinuousLinearMap.opNorm_le_bound m.right (norm_nonneg m.left) fun g ↦ ?_
    have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
    refine le_of_tendsto ((continuous_norm.tendsto _).comp
      (A.tendsto_comp_approxUnit_right (m.right g) hl.toIsApproximateUnit)) ?_
    filter_upwards [hl.eventually_norm] with f hf
    change ‖A.comp (m.right g) f‖ ≤ ‖m.left‖ * ‖g‖; rw [m.central, mul_comm]
    exact (A.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((m.left.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)) (norm_nonneg g))

end MultiplierHom

/-! ### Double-centralizer arrays and equivalence with single-variable multipliers -/

/-- Double-centralizer array representation of a multiplier morphism from `x` to `y` in `A`,
consisting of bounded linear families `left w : A.Hom w x →L[ℂ] A.Hom w y` and
`right z : A.Hom y z →L[ℂ] A.Hom x z` compatible with composition and balancing. -/
@[ext]
structure MultiplierArray (A : CStarCategory.{u, v}) (x y : A.Obj) where
  /-- Left multiplier family `A.Hom w x →L[ℂ] A.Hom w y`. -/
  left : ∀ w : A.Obj, A.Hom w x →L[ℂ] A.Hom w y
  /-- Right multiplier family `A.Hom y z →L[ℂ] A.Hom x z`. -/
  right : ∀ z : A.Obj, A.Hom y z →L[ℂ] A.Hom x z
  /-- Compatibility of `left` with precomposition. -/
  left_comp : ∀ {w' w : A.Obj} (f : A.Hom w x) (h : A.Hom w' w),
    left w' (A.comp f h) = A.comp (left w f) h
  /-- Compatibility of `right` with postcomposition. -/
  right_comp : ∀ {z z' : A.Obj} (h : A.Hom z z') (g : A.Hom y z),
    right z' (A.comp h g) = A.comp h (right z g)
  /-- Array balancing identity `R_z(g) ∘ f = g ∘ L_w(f)`. -/
  central : ∀ {w z : A.Obj} (f : A.Hom w x) (g : A.Hom y z),
    A.comp (right z g) f = A.comp g (left w f)

namespace MultiplierArray

variable {A : CStarCategory.{u, v}}

/-- Restrict a `MultiplierArray A x y` to the single-variable `MultiplierHom A x y` at `(x, y)`. -/
def toMultiplierHom {x y : A.Obj} (arr : MultiplierArray A x y) : MultiplierHom A x y :=
  ⟨arr.left x, arr.right y, fun f g ↦ arr.central f g⟩

lemma toMultiplierHom_def {x y : A.Obj} (arr : MultiplierArray A x y) :
    arr.toMultiplierHom = ⟨arr.left x, arr.right y, fun f g ↦ arr.central f g⟩ := rfl
@[simp, grind =] lemma toMultiplierHom_left {x y : A.Obj} (arr : MultiplierArray A x y) :
    arr.toMultiplierHom.left = arr.left x := rfl
@[simp, grind =] lemma toMultiplierHom_right {x y : A.Obj} (arr : MultiplierArray A x y) :
    arr.toMultiplierHom.right = arr.right y := rfl

end MultiplierArray

namespace CStarCategory

variable {A : CStarCategory.{u, v}}

/-- Along the approximate unit of `A.Hom x x`, `m.left e ∘ f` converges to `m.left s ∘ t` for any
factorization `f = s ∘ t`. -/
theorem tendsto_multiplier_left_factor {x y w : A.Obj} (m : MultiplierHom A x y)
    (f : A.Hom w x) (s : A.Hom x x) (t : A.Hom w x) (hf : f = A.comp s t) :
    Tendsto (fun e : A.Hom x x ↦ A.comp (m.left e) f)
      (CStarAlgebra.approximateUnit (A.Hom x x)) (𝓝 (A.comp (m.left s) t)) := by
  have hs := (CStarAlgebra.increasingApproximateUnit (A.Hom x x)).tendsto_mul_right s
  refine ((((A.compCLM (x := w) (y := x) (z := y)).flip t).continuous.tendsto (m.left s)).comp
    ((m.left.continuous.tendsto s).comp hs)).congr fun e ↦ ?_
  change A.comp (m.left (A.comp e s)) t = A.comp (m.left e) f; rw [m.left_comp, A.comp_assoc, ← hf]

/-- Along the approximate unit of `A.Hom y y`, `g ∘ m.right e` converges to `v ∘ m.right u` for
any factorization `g = v ∘ u`. -/
theorem tendsto_multiplier_right_factor {x y z : A.Obj} (m : MultiplierHom A x y)
    (g : A.Hom y z) (v : A.Hom y z) (u : A.Hom y y) (hg : g = A.comp v u) :
    Tendsto (fun e : A.Hom y y ↦ A.comp g (m.right e))
      (CStarAlgebra.approximateUnit (A.Hom y y)) (𝓝 (A.comp v (m.right u))) := by
  have hu := (CStarAlgebra.increasingApproximateUnit (A.Hom y y)).tendsto_mul_left u
  refine (((A.compCLM (x := x) v).continuous.tendsto (m.right u)).comp
    ((m.right.continuous.tendsto u).comp hu)).congr fun e ↦ ?_
  change A.comp v (m.right (A.comp u e)) = A.comp g (m.right e)
  rw [m.right_comp, ← A.comp_assoc, ← hg]

lemma tendsto_multiplier_left_choose {x y w : A.Obj} (m : MultiplierHom A x y) (f : A.Hom w x) :
    Tendsto (fun e : A.Hom x x ↦ A.comp (m.left e) f) (CStarAlgebra.approximateUnit (A.Hom x x))
      (𝓝 (A.comp (m.left (A.exists_comp_left_eq f).choose)
        (A.exists_comp_left_eq f).choose_spec.choose)) :=
  tendsto_multiplier_left_factor m f _ _ (A.exists_comp_left_eq f).choose_spec.choose_spec.2.2.1

/-- Left array component `A.Hom w x →L[ℂ] A.Hom w y` induced by `m : MultiplierHom A x y`. -/
noncomputable def multiplierLeftExt {x y : A.Obj} (m : MultiplierHom A x y) (w : A.Obj) :
    A.Hom w x →L[ℂ] A.Hom w y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ A.comp (m.left (A.exists_comp_left_eq f).choose)
        (A.exists_comp_left_eq f).choose_spec.choose
      map_add' := fun f₁ f₂ ↦ tendsto_nhds_unique (tendsto_multiplier_left_choose m (f₁ + f₂))
        (((tendsto_multiplier_left_choose m f₁).add (tendsto_multiplier_left_choose m f₂)).congr
          fun _ ↦ (A.comp_add _ _ _).symm)
      map_smul' := fun c f ↦ tendsto_nhds_unique (tendsto_multiplier_left_choose m (c • f))
        (((tendsto_multiplier_left_choose m f).const_smul c).congr
          fun _ ↦ (A.comp_smul _ _ _).symm) }
    ‖m.left‖ fun f ↦ by
      have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
      refine le_of_tendsto ((continuous_norm.tendsto _).comp
        (tendsto_multiplier_left_choose m f)) ?_
      filter_upwards [hl.eventually_norm] with e he
      exact (A.norm_comp_le (m.left e) f).trans (mul_le_mul_of_nonneg_right
        ((m.left.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)) (norm_nonneg f))

lemma multiplierLeftExt_eq_comp {x y w : A.Obj} (m : MultiplierHom A x y)
    (s : A.Hom x x) (t : A.Hom w x) :
    multiplierLeftExt m w (A.comp s t) = A.comp (m.left s) t :=
  tendsto_nhds_unique (tendsto_multiplier_left_choose m (A.comp s t))
    (tendsto_multiplier_left_factor m (A.comp s t) s t rfl)

lemma tendsto_multiplier_right_choose {x y z : A.Obj} (m : MultiplierHom A x y) (g : A.Hom y z) :
    Tendsto (fun e : A.Hom y y ↦ A.comp g (m.right e)) (CStarAlgebra.approximateUnit (A.Hom y y))
      (𝓝 (A.comp (A.exists_comp_right_eq g).choose
        (m.right (A.exists_comp_right_eq g).choose_spec.choose))) :=
  tendsto_multiplier_right_factor m g _ _ (A.exists_comp_right_eq g).choose_spec.choose_spec.2.2.1

/-- Right array component `A.Hom y z →L[ℂ] A.Hom x z` induced by `m : MultiplierHom A x y`. -/
noncomputable def multiplierRightExt {x y : A.Obj} (m : MultiplierHom A x y) (z : A.Obj) :
    A.Hom y z →L[ℂ] A.Hom x z :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ A.comp (A.exists_comp_right_eq g).choose
        (m.right (A.exists_comp_right_eq g).choose_spec.choose)
      map_add' := fun g₁ g₂ ↦ tendsto_nhds_unique (tendsto_multiplier_right_choose m (g₁ + g₂))
        (((tendsto_multiplier_right_choose m g₁).add (tendsto_multiplier_right_choose m g₂)).congr
          fun _ ↦ (A.add_comp _ _ _).symm)
      map_smul' := fun c g ↦ tendsto_nhds_unique (tendsto_multiplier_right_choose m (c • g))
        (((tendsto_multiplier_right_choose m g).const_smul c).congr
          fun _ ↦ (A.smul_comp _ _ _).symm) }
    ‖m.right‖ fun g ↦ by
      have hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
      refine le_of_tendsto ((continuous_norm.tendsto _).comp
        (tendsto_multiplier_right_choose m g)) ?_
      filter_upwards [hl.eventually_norm] with e he
      exact ((A.norm_comp_le g (m.right e)).trans_eq (mul_comm _ _)).trans
        (mul_le_mul_of_nonneg_right
          ((m.right.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)) (norm_nonneg g))

lemma multiplierRightExt_eq_comp {x y z : A.Obj} (m : MultiplierHom A x y)
    (v : A.Hom y z) (u : A.Hom y y) :
    multiplierRightExt m z (A.comp v u) = A.comp v (m.right u) :=
  tendsto_nhds_unique (tendsto_multiplier_right_choose m (A.comp v u))
    (tendsto_multiplier_right_factor m (A.comp v u) v u rfl)

/-- Canonical bijection between single-variable multiplier morphisms `MultiplierHom A x y` and
double-centralizer arrays `MultiplierArray A x y`. -/
noncomputable def multiplierArrayEquiv {x y : A.Obj} :
    MultiplierHom A x y ≃ MultiplierArray A x y where
  toFun m :=
    { left := multiplierLeftExt m, right := multiplierRightExt m
      left_comp := fun {_ _} f h ↦ by
        obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f
        rw [A.comp_assoc, multiplierLeftExt_eq_comp, multiplierLeftExt_eq_comp, A.comp_assoc]
      right_comp := fun {_ _} h g ↦ by
        obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g
        rw [← A.comp_assoc, multiplierRightExt_eq_comp, multiplierRightExt_eq_comp, A.comp_assoc]
      central := fun {_ _} f g ↦ by
        obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f
        obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g
        rw [multiplierRightExt_eq_comp, multiplierLeftExt_eq_comp, A.comp_assoc,
          ← A.comp_assoc (m.right u) s t, m.central, A.comp_assoc, ← A.comp_assoc v u] }
  invFun := MultiplierArray.toMultiplierHom
  left_inv m := by
    ext f
    · obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f
      exact (multiplierLeftExt_eq_comp m s t).trans (m.left_comp s t).symm
    · obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq f
      exact (multiplierRightExt_eq_comp m v u).trans (m.right_comp v u).symm
  right_inv arr := by
    ext w f
    · obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f
      exact (multiplierLeftExt_eq_comp arr.toMultiplierHom s t).trans (arr.left_comp s t).symm
    · obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq f
      exact (multiplierRightExt_eq_comp arr.toMultiplierHom v u).trans (arr.right_comp v u).symm

@[simp, grind =] lemma multiplierArrayEquiv_left_self {x y : A.Obj} (m : MultiplierHom A x y) :
    (multiplierArrayEquiv m).left x = m.left :=
  congrArg MultiplierHom.left (multiplierArrayEquiv.symm_apply_apply m)
@[simp, grind =] lemma multiplierArrayEquiv_right_self {x y : A.Obj} (m : MultiplierHom A x y) :
    (multiplierArrayEquiv m).right y = m.right :=
  congrArg MultiplierHom.right (multiplierArrayEquiv.symm_apply_apply m)
@[simp, grind =] lemma multiplierArrayEquiv_symm_apply {x y : A.Obj}
    (arr : MultiplierArray A x y) : multiplierArrayEquiv.symm arr = arr.toMultiplierHom := rfl

/-- Each component of the left array has operator norm at most `‖m.left‖`. -/
theorem norm_multiplierArrayEquiv_left_le {x y : A.Obj} (m : MultiplierHom A x y) (w : A.Obj) :
    ‖(multiplierArrayEquiv m).left w‖ ≤ ‖m.left‖ := by
  change ‖multiplierLeftExt m w‖ ≤ ‖m.left‖; unfold multiplierLeftExt
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg m.left) _

/-- Each component of the right array has operator norm at most `‖m.right‖`. -/
theorem norm_multiplierArrayEquiv_right_le {x y : A.Obj} (m : MultiplierHom A x y) (z : A.Obj) :
    ‖(multiplierArrayEquiv m).right z‖ ≤ ‖m.right‖ := by
  change ‖multiplierRightExt m z‖ ≤ ‖m.right‖; unfold multiplierRightExt
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg m.right) _

end CStarCategory

namespace MultiplierArray

variable {A : CStarCategory.{u, v}}

/-- Norm bound `‖arr.left w‖ ≤ ‖arr.left x‖` for every object `w`. -/
theorem norm_left_le {x y : A.Obj} (arr : MultiplierArray A x y) (w : A.Obj) :
    ‖arr.left w‖ ≤ ‖arr.left x‖ := by
  have h := CStarCategory.norm_multiplierArrayEquiv_left_le arr.toMultiplierHom w
  rwa [← CStarCategory.multiplierArrayEquiv_symm_apply,
    CStarCategory.multiplierArrayEquiv.apply_symm_apply] at h

/-- Norm bound `‖arr.right z‖ ≤ ‖arr.right y‖` for every object `z`. -/
theorem norm_right_le {x y : A.Obj} (arr : MultiplierArray A x y) (z : A.Obj) :
    ‖arr.right z‖ ≤ ‖arr.right y‖ := by
  have h := CStarCategory.norm_multiplierArrayEquiv_right_le arr.toMultiplierHom z
  rwa [← CStarCategory.multiplierArrayEquiv_symm_apply,
    CStarCategory.multiplierArrayEquiv.apply_symm_apply] at h

/-- Equal diagonal operator norms `‖arr.left x‖ = ‖arr.right y‖`. -/
theorem norm_left_eq_norm_right {x y : A.Obj} (arr : MultiplierArray A x y) :
    ‖arr.left x‖ = ‖arr.right y‖ := arr.toMultiplierHom.norm_left_eq_norm_right

/-- The supremum of `‖arr.left w‖` over all objects `w` equals `‖arr.left x‖`. -/
theorem iSup_norm_left_eq {x y : A.Obj} (arr : MultiplierArray A x y) :
    (⨆ w : A.Obj, ‖arr.left w‖) = ‖arr.left x‖ := by
  have : Nonempty A.Obj := ⟨x⟩
  exact le_antisymm (ciSup_le fun w ↦ arr.norm_left_le w)
    (le_ciSup ⟨‖arr.left x‖, by rintro _ ⟨w, rfl⟩; exact arr.norm_left_le w⟩ x)

/-- The supremum of `‖arr.right z‖` over all objects `z` equals `‖arr.right y‖`. -/
theorem iSup_norm_right_eq {x y : A.Obj} (arr : MultiplierArray A x y) :
    (⨆ z : A.Obj, ‖arr.right z‖) = ‖arr.right y‖ := by
  have : Nonempty A.Obj := ⟨y⟩
  exact le_antisymm (ciSup_le fun z ↦ arr.norm_right_le z)
    (le_ciSup ⟨‖arr.right y‖, by rintro _ ⟨z, rfl⟩; exact arr.norm_right_le z⟩ y)

end MultiplierArray

/-! ### Banach space, composition, involution, and multiplier $C^*$-category -/

namespace MultiplierHom

variable {A : CStarCategory.{u, v}}

/-- Left action of a multiplier `m : MultiplierHom A y z` on any morphism `b : A.Hom x y`. -/
noncomputable def actLeft {x y z : A.Obj} (m : MultiplierHom A y z) (b : A.Hom x y) : A.Hom x z :=
  (CStarCategory.multiplierArrayEquiv m).left x b
/-- Right action of a multiplier `m : MultiplierHom A x y` on any morphism `b : A.Hom y z`. -/
noncomputable def actRight {x y z : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y z) : A.Hom x z :=
  (CStarCategory.multiplierArrayEquiv m).right z b

lemma actLeft_def {x y z : A.Obj} (m : MultiplierHom A y z) (b : A.Hom x y) :
    m.actLeft b = (CStarCategory.multiplierArrayEquiv m).left x b := rfl
lemma actRight_def {x y z : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y z) :
    m.actRight b = (CStarCategory.multiplierArrayEquiv m).right z b := rfl
@[simp, grind =] lemma actLeft_eq_left {x y : A.Obj} (m : MultiplierHom A x y) (a : A.Hom x x) :
    m.actLeft a = m.left a := by simp [actLeft]
@[simp, grind =] lemma actRight_eq_right {x y : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y y) :
    m.actRight b = m.right b := by simp [actRight]

/-- Compatibility of `actLeft` with precomposition in `A`. -/
theorem actLeft_comp {w' w x y : A.Obj} (m : MultiplierHom A x y) (f : A.Hom w x)
    (h : A.Hom w' w) : m.actLeft (A.comp f h) = A.comp (m.actLeft f) h :=
  (CStarCategory.multiplierArrayEquiv m).left_comp f h
/-- Compatibility of `actRight` with postcomposition in `A`. -/
theorem actRight_comp {x y z z' : A.Obj} (m : MultiplierHom A x y) (h : A.Hom z z')
    (g : A.Hom y z) : m.actRight (A.comp h g) = A.comp h (m.actRight g) :=
  (CStarCategory.multiplierArrayEquiv m).right_comp h g
/-- Generalized double-centralizer balancing identity across arbitrary objects:
`A.comp (m.actRight g) f = A.comp g (m.actLeft f)`. -/
theorem central_gen {w x y z : A.Obj} (m : MultiplierHom A x y) (f : A.Hom w x) (g : A.Hom y z) :
    A.comp (m.actRight g) f = A.comp g (m.actLeft f) :=
  (CStarCategory.multiplierArrayEquiv m).central f g

@[simp, grind =] lemma actLeft_add {x y z : A.Obj} (m : MultiplierHom A y z) (b₁ b₂ : A.Hom x y) :
    m.actLeft (b₁ + b₂) = m.actLeft b₁ + m.actLeft b₂ := map_add _ b₁ b₂
@[simp, grind =] lemma actLeft_smul {x y z : A.Obj} (m : MultiplierHom A y z) (c : ℂ)
    (b : A.Hom x y) : m.actLeft (c • b) = c • m.actLeft b := map_smul _ c b
@[simp, grind =] lemma actLeft_zero {x y z : A.Obj} (m : MultiplierHom A y z) :
    m.actLeft (0 : A.Hom x y) = 0 := map_zero _
@[simp, grind =] lemma actLeft_neg {x y z : A.Obj} (m : MultiplierHom A y z) (b : A.Hom x y) :
    m.actLeft (-b) = -m.actLeft b := map_neg _ b
@[simp, grind =] lemma actLeft_sub {x y z : A.Obj} (m : MultiplierHom A y z) (b₁ b₂ : A.Hom x y) :
    m.actLeft (b₁ - b₂) = m.actLeft b₁ - m.actLeft b₂ := map_sub _ b₁ b₂
@[simp, grind =] lemma actRight_add {x y z : A.Obj} (m : MultiplierHom A x y) (b₁ b₂ : A.Hom y z) :
    m.actRight (b₁ + b₂) = m.actRight b₁ + m.actRight b₂ := map_add _ b₁ b₂
@[simp, grind =] lemma actRight_smul {x y z : A.Obj} (m : MultiplierHom A x y) (c : ℂ)
    (b : A.Hom y z) : m.actRight (c • b) = c • m.actRight b := map_smul _ c b
@[simp, grind =] lemma actRight_zero {x y z : A.Obj} (m : MultiplierHom A x y) :
    m.actRight (0 : A.Hom y z) = 0 := map_zero _
@[simp, grind =] lemma actRight_neg {x y z : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y z) :
    m.actRight (-b) = -m.actRight b := map_neg _ b
@[simp, grind =] lemma actRight_sub {x y z : A.Obj} (m : MultiplierHom A x y) (b₁ b₂ : A.Hom y z) :
    m.actRight (b₁ - b₂) = m.actRight b₁ - m.actRight b₂ := map_sub _ b₁ b₂

/-- Zero multiplier morphism from `x` to `y`. -/
noncomputable instance instZero (x y : A.Obj) : Zero (MultiplierHom A x y) :=
  ⟨⟨0, 0, fun _ _ ↦ by simp⟩⟩
/-- Componentwise addition of multiplier morphisms. -/
noncomputable instance instAdd (x y : A.Obj) : Add (MultiplierHom A x y) :=
  ⟨fun m₁ m₂ ↦ ⟨m₁.left + m₂.left, m₁.right + m₂.right,
    fun f g ↦ by simp [A.add_comp, A.comp_add, m₁.central, m₂.central]⟩⟩
/-- Componentwise negation of multiplier morphisms. -/
noncomputable instance instNeg (x y : A.Obj) : Neg (MultiplierHom A x y) :=
  ⟨fun m ↦ ⟨-m.left, -m.right, fun f g ↦ by simp [m.central]⟩⟩
/-- Componentwise subtraction of multiplier morphisms. -/
noncomputable instance instSub (x y : A.Obj) : Sub (MultiplierHom A x y) :=
  ⟨fun m₁ m₂ ↦ ⟨m₁.left - m₂.left, m₁.right - m₂.right,
    fun f g ↦ by simp [A.sub_comp, A.comp_sub, m₁.central, m₂.central]⟩⟩
/-- Scalar multiplication by `ℕ` on multiplier morphisms. -/
noncomputable instance instSMulNat (x y : A.Obj) : SMul ℕ (MultiplierHom A x y) :=
  ⟨fun n m ↦ ⟨n • m.left, n • m.right, fun f g ↦ by
    rw [smul_apply, smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
      A.smul_comp, A.comp_smul, m.central]⟩⟩
/-- Scalar multiplication by `ℤ` on multiplier morphisms. -/
noncomputable instance instSMulInt (x y : A.Obj) : SMul ℤ (MultiplierHom A x y) :=
  ⟨fun n m ↦ ⟨n • m.left, n • m.right, fun f g ↦ by
    rw [smul_apply, smul_apply, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
      A.smul_comp, A.comp_smul, m.central]⟩⟩
/-- Scalar multiplication by `ℂ` on multiplier morphisms. -/
noncomputable instance instSMulComplex (x y : A.Obj) : SMul ℂ (MultiplierHom A x y) :=
  ⟨fun c m ↦ ⟨c • m.left, c • m.right, fun f g ↦ by simp [A.smul_comp, A.comp_smul, m.central]⟩⟩

@[simp, grind =] lemma zero_left {x y : A.Obj} : (0 : MultiplierHom A x y).left = 0 := rfl
@[simp, grind =] lemma zero_right {x y : A.Obj} : (0 : MultiplierHom A x y).right = 0 := rfl
@[simp, grind =] lemma add_left {x y : A.Obj} (m₁ m₂ : MultiplierHom A x y) :
    (m₁ + m₂).left = m₁.left + m₂.left := rfl
@[simp, grind =] lemma add_right {x y : A.Obj} (m₁ m₂ : MultiplierHom A x y) :
    (m₁ + m₂).right = m₁.right + m₂.right := rfl
@[simp, grind =] lemma neg_left {x y : A.Obj} (m : MultiplierHom A x y) : (-m).left = -m.left := rfl
@[simp, grind =] lemma neg_right {x y : A.Obj} (m : MultiplierHom A x y) :
    (-m).right = -m.right := rfl
@[simp, grind =] lemma sub_left {x y : A.Obj} (m₁ m₂ : MultiplierHom A x y) :
    (m₁ - m₂).left = m₁.left - m₂.left := rfl
@[simp, grind =] lemma sub_right {x y : A.Obj} (m₁ m₂ : MultiplierHom A x y) :
    (m₁ - m₂).right = m₁.right - m₂.right := rfl
@[simp, grind =] lemma smul_left {x y : A.Obj} (c : ℂ) (m : MultiplierHom A x y) :
    (c • m).left = c • m.left := rfl
@[simp, grind =] lemma smul_right {x y : A.Obj} (c : ℂ) (m : MultiplierHom A x y) :
    (c • m).right = c • m.right := rfl

/-- Componentwise additive group structure on `MultiplierHom A x y`. -/
noncomputable instance instAddCommGroup (x y : A.Obj) : AddCommGroup (MultiplierHom A x y) :=
  Function.Injective.addCommGroup MultiplierHom.left (fun _ _ ↦ ext_left) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Componentwise complex vector space structure on `MultiplierHom A x y`. -/
noncomputable instance instModuleComplex (x y : A.Obj) : Module ℂ (MultiplierHom A x y) :=
  Function.Injective.module ℂ
    { toFun := MultiplierHom.left, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ext_left) (fun _ _ ↦ rfl)
/-- Normed additive commutative group structure on `MultiplierHom A x y`, with `‖m‖ = ‖m.left‖`. -/
noncomputable instance instNormedAddCommGroup (x y : A.Obj) :
    NormedAddCommGroup (MultiplierHom A x y) :=
  NormedAddCommGroup.induced (MultiplierHom A x y) (A.Hom x x →L[ℂ] A.Hom x y)
    ({ toFun := MultiplierHom.left, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      MultiplierHom A x y →+ (A.Hom x x →L[ℂ] A.Hom x y)) (fun _ _ h ↦ ext_left h)

lemma norm_def {x y : A.Obj} (m : MultiplierHom A x y) : ‖m‖ = ‖m.left‖ := rfl
/-- The norm of a multiplier morphism equals the operator norm of its right map. -/
theorem norm_eq_norm_right {x y : A.Obj} (m : MultiplierHom A x y) : ‖m‖ = ‖m.right‖ :=
  m.norm_left_eq_norm_right

/-- Submultiplicativity of `actLeft` in norm: `‖m.actLeft b‖ ≤ ‖m‖ * ‖b‖`. -/
theorem norm_actLeft_le {x y z : A.Obj} (m : MultiplierHom A y z) (b : A.Hom x y) :
    ‖m.actLeft b‖ ≤ ‖m‖ * ‖b‖ :=
  (((CStarCategory.multiplierArrayEquiv m).left x).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (CStarCategory.norm_multiplierArrayEquiv_left_le m x)
      (norm_nonneg b))
/-- Submultiplicativity of `actRight` in norm: `‖m.actRight b‖ ≤ ‖m‖ * ‖b‖`. -/
theorem norm_actRight_le {x y z : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y z) :
    ‖m.actRight b‖ ≤ ‖m‖ * ‖b‖ := by
  rw [norm_eq_norm_right]
  exact (((CStarCategory.multiplierArrayEquiv m).right z).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (CStarCategory.norm_multiplierArrayEquiv_right_le m z)
      (norm_nonneg b))

/-- Complex normed space structure on `MultiplierHom A x y`. -/
noncomputable instance instNormedSpaceComplex (x y : A.Obj) :
    NormedSpace ℂ (MultiplierHom A x y) := ⟨fun c m ↦ norm_smul_le c m.left⟩

/-- Every multiplier hom-space `MultiplierHom A x y` is a complex Banach space. -/
noncomputable instance instCompleteSpace (x y : A.Obj) : CompleteSpace (MultiplierHom A x y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hL : CauchySeq (fun n ↦ (u n).left) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; simpa [dist_eq_norm, norm_def] using hu
  have hR : CauchySeq (fun n ↦ (u n).right) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm, norm_eq_norm_right] using hN m hm n hn⟩
  obtain ⟨L, hLlim⟩ := cauchySeq_tendsto_of_complete hL
  obtain ⟨R, hRlim⟩ := cauchySeq_tendsto_of_complete hR
  refine ⟨⟨L, R, fun f g ↦ tendsto_nhds_unique
    ((((A.compCLM (x := x) (y := x) (z := y)).flip f).continuous.tendsto (R g)).comp
      (((ContinuousLinearMap.apply ℂ (A.Hom x y) g).continuous.tendsto R).comp hRlim))
    ((((A.compCLM (x := x) g).continuous.tendsto (L f)).comp
      (((ContinuousLinearMap.apply ℂ (A.Hom x y) f).continuous.tendsto L).comp hLlim)).congr
      fun n ↦ ((u n).central f g).symm)⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hLlim ⊢; intro ε hε; obtain ⟨N, hN⟩ := hLlim ε hε
  exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm, norm_def] using hN n hn⟩

/-- Identity multiplier morphism on `x`. -/
noncomputable def id (x : A.Obj) : MultiplierHom A x x :=
  ⟨ContinuousLinearMap.id ℂ (A.Hom x x), ContinuousLinearMap.id ℂ (A.Hom x x), fun _ _ ↦ rfl⟩

@[simp, grind =] lemma id_left (x : A.Obj) :
    (id (A := A) x).left = ContinuousLinearMap.id ℂ _ := rfl
@[simp, grind =] lemma id_right (x : A.Obj) :
    (id (A := A) x).right = ContinuousLinearMap.id ℂ _ := rfl
@[simp, grind =] lemma actLeft_id {w x : A.Obj} (f : A.Hom w x) :
    (id (A := A) x).actLeft f = f := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp]
@[simp, grind =] lemma actRight_id {x z : A.Obj} (g : A.Hom x z) :
    (id (A := A) x).actRight g = g := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp]

/-- Composition of multiplier morphisms `m₂` and `m₁`. -/
noncomputable def comp {x y z : A.Obj} (m₂ : MultiplierHom A y z) (m₁ : MultiplierHom A x y) :
    MultiplierHom A x z where
  left := ((CStarCategory.multiplierArrayEquiv m₂).left x).comp m₁.left
  right := ((CStarCategory.multiplierArrayEquiv m₁).right z).comp m₂.right
  central f g := by
    change A.comp (m₁.actRight (m₂.right g)) f = A.comp g (m₂.actLeft (m₁.left f))
    rw [m₁.central_gen, actLeft_eq_left, ← m₂.central_gen, actRight_eq_right]

@[simp, grind =] lemma comp_left {x y z : A.Obj} (m₂ : MultiplierHom A y z)
    (m₁ : MultiplierHom A x y) (f : A.Hom x x) : (m₂.comp m₁).left f = m₂.actLeft (m₁.left f) := rfl
@[simp, grind =] lemma comp_right {x y z : A.Obj} (m₂ : MultiplierHom A y z)
    (m₁ : MultiplierHom A x y) (g : A.Hom z z) :
    (m₂.comp m₁).right g = m₁.actRight (m₂.right g) := rfl
@[simp, grind =] lemma actLeft_comp_multiplier {w x y z : A.Obj} (m₂ : MultiplierHom A y z)
    (m₁ : MultiplierHom A x y) (f : A.Hom w x) :
    (m₂.comp m₁).actLeft f = m₂.actLeft (m₁.actLeft f) := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp]
@[simp, grind =] lemma actRight_comp_multiplier {x y z u : A.Obj} (m₂ : MultiplierHom A y z)
    (m₁ : MultiplierHom A x y) (g : A.Hom z u) :
    (m₂.comp m₁).actRight g = m₁.actRight (m₂.actRight g) := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp]
@[simp, grind =] lemma actLeft_add_multiplier {w x y : A.Obj} (m₁ m₂ : MultiplierHom A x y)
    (f : A.Hom w x) : (m₁ + m₂).actLeft f = m₁.actLeft f + m₂.actLeft f := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp, A.add_comp]
@[simp, grind =] lemma actLeft_smul_multiplier {w x y : A.Obj} (c : ℂ) (m : MultiplierHom A x y)
    (f : A.Hom w x) : (c • m).actLeft f = c • m.actLeft f := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp, A.smul_comp]
@[simp, grind =] lemma actLeft_zero_multiplier {w x y : A.Obj} (f : A.Hom w x) :
    (0 : MultiplierHom A x y).actLeft f = 0 := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp]
@[simp, grind =] lemma actLeft_neg_multiplier {w x y : A.Obj} (m : MultiplierHom A x y)
    (f : A.Hom w x) : (-m).actLeft f = -m.actLeft f := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp]
@[simp, grind =] lemma actLeft_sub_multiplier {w x y : A.Obj} (m₁ m₂ : MultiplierHom A x y)
    (f : A.Hom w x) : (m₁ - m₂).actLeft f = m₁.actLeft f - m₂.actLeft f := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq f; simp [actLeft_comp, A.sub_comp]
@[simp, grind =] lemma actRight_add_multiplier {x y z : A.Obj} (m₁ m₂ : MultiplierHom A x y)
    (g : A.Hom y z) : (m₁ + m₂).actRight g = m₁.actRight g + m₂.actRight g := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp, A.comp_add]
@[simp, grind =] lemma actRight_smul_multiplier {x y z : A.Obj} (c : ℂ) (m : MultiplierHom A x y)
    (g : A.Hom y z) : (c • m).actRight g = c • m.actRight g := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp, A.comp_smul]
@[simp, grind =] lemma actRight_zero_multiplier {x y z : A.Obj} (g : A.Hom y z) :
    (0 : MultiplierHom A x y).actRight g = 0 := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp]
@[simp, grind =] lemma actRight_neg_multiplier {x y z : A.Obj} (m : MultiplierHom A x y)
    (g : A.Hom y z) : (-m).actRight g = -m.actRight g := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp]
@[simp, grind =] lemma actRight_sub_multiplier {x y z : A.Obj} (m₁ m₂ : MultiplierHom A x y)
    (g : A.Hom y z) : (m₁ - m₂).actRight g = m₁.actRight g - m₂.actRight g := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq g; simp [actRight_comp, A.comp_sub]

/-- Finite-sum linearity of `actLeft` in the multiplier argument. -/
theorem actLeft_sum_multiplier {ι : Type*} {w x y : A.Obj} (s : Finset ι)
    (m : ι → MultiplierHom A x y) (f : A.Hom w x) :
    (∑ i ∈ s, m i).actLeft f = ∑ i ∈ s, (m i).actLeft f := by
  induction s using Finset.cons_induction <;> simp [*]

/-- Finite-sum linearity of `actRight` in the multiplier argument. -/
theorem actRight_sum_multiplier {ι : Type*} {x y z : A.Obj} (s : Finset ι)
    (m : ι → MultiplierHom A x y) (g : A.Hom y z) :
    (∑ i ∈ s, m i).actRight g = ∑ i ∈ s, (m i).actRight g := by
  induction s using Finset.cons_induction <;> simp [*]

/-- Associativity of composition of multiplier morphisms. -/
theorem comp_assoc {w x y z : A.Obj} (m₃ : MultiplierHom A y z) (m₂ : MultiplierHom A x y)
    (m₁ : MultiplierHom A w x) : (m₃.comp m₂).comp m₁ = m₃.comp (m₂.comp m₁) :=
  ext_left (by ext f; simp)

@[simp, grind =] lemma id_comp {x y : A.Obj} (m : MultiplierHom A x y) : (id y).comp m = m :=
  ext_left (by ext f; simp)
@[simp, grind =] lemma comp_id {x y : A.Obj} (m : MultiplierHom A x y) : m.comp (id x) = m :=
  ext_left (by ext f; simp)

/-- Left distributivity of multiplier composition over addition. -/
theorem add_comp {x y z : A.Obj} (m₁ m₂ : MultiplierHom A y z) (m : MultiplierHom A x y) :
    (m₁ + m₂).comp m = m₁.comp m + m₂.comp m := ext_left (by ext f; simp)
/-- Right distributivity of multiplier composition over addition. -/
theorem comp_add {x y z : A.Obj} (m : MultiplierHom A y z) (m₁ m₂ : MultiplierHom A x y) :
    m.comp (m₁ + m₂) = m.comp m₁ + m.comp m₂ := ext_left (by ext f; simp)
/-- Left scalar linearity of multiplier composition. -/
theorem smul_comp {x y z : A.Obj} (c : ℂ) (m₂ : MultiplierHom A y z) (m₁ : MultiplierHom A x y) :
    (c • m₂).comp m₁ = c • m₂.comp m₁ := ext_left (by ext f; simp)
/-- Right scalar linearity of multiplier composition. -/
theorem comp_smul {x y z : A.Obj} (c : ℂ) (m₂ : MultiplierHom A y z) (m₁ : MultiplierHom A x y) :
    m₂.comp (c • m₁) = c • m₂.comp m₁ := ext_left (by ext f; simp)

/-- Submultiplicativity of multiplier composition in norm. -/
theorem norm_comp_le {x y z : A.Obj} (m₂ : MultiplierHom A y z) (m₁ : MultiplierHom A x y) :
    ‖m₂.comp m₁‖ ≤ ‖m₂‖ * ‖m₁‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ m₁.left).trans
    (mul_le_mul_of_nonneg_right (CStarCategory.norm_multiplierArrayEquiv_left_le m₂ x)
      (norm_nonneg _))

/-- Involution on multiplier morphisms: `m.starHom.left g = (m.right g^*)^*` and
`m.starHom.right f = (m.left f^*)^*`. -/
noncomputable def starHom {x y : A.Obj} (m : MultiplierHom A x y) : MultiplierHom A y x where
  left := LinearMap.mkContinuous
    ⟨⟨fun g ↦ A.starHom (m.right (A.starHom g)), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    ‖m.right‖ fun g ↦ by simpa [A.norm_starHom] using m.right.le_opNorm (A.starHom g)
  right := LinearMap.mkContinuous
    ⟨⟨fun f ↦ A.starHom (m.left (A.starHom f)), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    ‖m.left‖ fun f ↦ by simpa [A.norm_starHom] using m.left.le_opNorm (A.starHom f)
  central g f := A.starHom_injective (by
    change A.starHom (A.comp (A.starHom (m.left (A.starHom f))) g) =
      A.starHom (A.comp f (A.starHom (m.right (A.starHom g))))
    simpa [A.starHom_comp] using (m.central (A.starHom f) (A.starHom g)).symm)

@[simp, grind =] lemma starHom_left {x y : A.Obj} (m : MultiplierHom A x y) (g : A.Hom y y) :
    m.starHom.left g = A.starHom (m.right (A.starHom g)) := rfl
@[simp, grind =] lemma starHom_right {x y : A.Obj} (m : MultiplierHom A x y) (f : A.Hom x x) :
    m.starHom.right f = A.starHom (m.left (A.starHom f)) := rfl
@[simp, grind =] lemma actLeft_starHom {w x y : A.Obj} (m : MultiplierHom A x y) (g : A.Hom w y) :
    m.starHom.actLeft g = A.starHom (m.actRight (A.starHom g)) := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq g
  rw [actLeft_comp, actLeft_eq_left, starHom_left, A.starHom_comp, m.actRight_comp,
    actRight_eq_right, A.starHom_comp, A.starHom_involutive]
@[simp, grind =] lemma actRight_starHom {x y z : A.Obj} (m : MultiplierHom A x y) (f : A.Hom x z) :
    m.starHom.actRight f = A.starHom (m.actLeft (A.starHom f)) := by
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq f
  rw [actRight_comp, actRight_eq_right, starHom_right, A.starHom_comp, m.actLeft_comp,
    actLeft_eq_left, A.starHom_comp, A.starHom_involutive]

/-- Adjoint of `m.actLeft b` in `A`. -/
theorem starHom_actLeft {x y z : A.Obj} (m : MultiplierHom A y z) (b : A.Hom x y) :
    A.starHom (m.actLeft b) = m.starHom.actRight (A.starHom b) := by simp
/-- Adjoint of `m.actRight b` in `A`. -/
theorem starHom_actRight {x y z : A.Obj} (m : MultiplierHom A x y) (b : A.Hom y z) :
    A.starHom (m.actRight b) = m.starHom.actLeft (A.starHom b) := by simp

@[simp, grind =] lemma starHom_involutive {x y : A.Obj} (m : MultiplierHom A x y) :
    m.starHom.starHom = m := by ext f <;> simp
@[simp, grind =] lemma starHom_add {x y : A.Obj} (m₁ m₂ : MultiplierHom A x y) :
    (m₁ + m₂).starHom = m₁.starHom + m₂.starHom := by ext f <;> simp
@[simp, grind =] lemma starHom_smul {x y : A.Obj} (c : ℂ) (m : MultiplierHom A x y) :
    (c • m).starHom = star c • m.starHom := by ext f <;> simp
@[simp, grind =] lemma starHom_comp {x y z : A.Obj} (m₂ : MultiplierHom A y z)
    (m₁ : MultiplierHom A x y) : (m₂.comp m₁).starHom = m₁.starHom.comp m₂.starHom :=
  ext_left (by ext g; simp)

@[simp, grind =] theorem norm_starHom {x y : A.Obj} (m : MultiplierHom A x y) :
    ‖m.starHom‖ = ‖m‖ := by
  have hle : ∀ {u' v' : A.Obj} (t : MultiplierHom A u' v'), ‖t.starHom‖ ≤ ‖t‖ := fun t ↦ by
    rw [norm_def, t.norm_eq_norm_right]
    refine ContinuousLinearMap.opNorm_le_bound t.starHom.left (norm_nonneg t.right) fun g ↦ ?_
    simpa [A.norm_starHom] using t.right.le_opNorm (A.starHom g)
  exact le_antisymm (hle m) (by simpa [starHom_involutive] using hle m.starHom)

/-- Quadratic adjoint identity `a^* ∘ (m^* ∘ n)(a) = (m(a))^* ∘ n(a)`. -/
theorem star_comp_starHom_comp_left {x y : A.Obj} (m n : MultiplierHom A x y) (a : A.Hom x x) :
    A.comp (A.starHom a) ((m.starHom.comp n).left a) =
      A.comp (A.starHom (m.left a)) (n.left a) := by
  rw [comp_left, actLeft_starHom, ← A.starHom_comp,
    m.central_gen a (A.starHom (n.left a)), actLeft_eq_left, A.starHom_comp, A.starHom_involutive]

/-- Quadratic adjoint identity for `actLeft`: `b^* ∘ (m^* ∘ n)(b) = (m(b))^* ∘ n(b)`. -/
theorem star_comp_starHom_comp_actLeft {w x y : A.Obj} (m n : MultiplierHom A x y) (b : A.Hom w x) :
    A.comp (A.starHom b) ((m.starHom.comp n).actLeft b) =
      A.comp (A.starHom (m.actLeft b)) (n.actLeft b) := by
  rw [actLeft_comp_multiplier, actLeft_starHom, ← A.starHom_comp,
    m.central_gen b (A.starHom (n.actLeft b)), A.starHom_comp, A.starHom_involutive]

/-- The $C^*$-identity on multiplier morphisms: `‖m^* ∘ m‖ = ‖m‖ ^ 2`. -/
theorem norm_starHom_comp_self {x y : A.Obj} (m : MultiplierHom A x y) :
    ‖m.starHom.comp m‖ = ‖m‖ ^ 2 := by
  refine le_antisymm ((norm_comp_le _ _).trans_eq (by rw [norm_starHom, sq])) ?_
  have h_bound : ‖m.left‖ ≤ Real.sqrt ‖m.starHom.comp m‖ := by
    refine ContinuousLinearMap.opNorm_le_bound m.left (Real.sqrt_nonneg _) fun a ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (norm_nonneg _), ← A.norm_star_comp_self (m.left a),
      ← star_comp_starHom_comp_left]
    exact (A.norm_comp_le _ _).trans (by
      rw [A.norm_starHom]
      exact (mul_le_mul_of_nonneg_left ((m.starHom.comp m).left.le_opNorm a)
        (norm_nonneg a)).trans_eq (by rw [← norm_def]; ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) h_bound 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

/-- The Banach $*$-category underlying the multiplier category of `A`. -/
@[reducible] noncomputable def toBanachStarCategory (A : CStarCategory.{u, v}) :
    BanachStarCategory.{u, v} :=
  { Obj := A.Obj, Hom := MultiplierHom A, comp := comp, comp_assoc := comp_assoc,
    add_comp := add_comp, comp_add := comp_add, smul_comp := smul_comp, comp_smul := comp_smul,
    norm_comp_le := norm_comp_le, starHom := starHom, starHom_involutive := starHom_involutive,
    starHom_add := starHom_add, starHom_smul := starHom_smul, starHom_comp := starHom_comp }

open scoped CStarAlgebra in
/-- Positivity of `m^* ∘ m` in the endomorphism $C^*$-algebra `MultiplierHom A x x`, proved
elementarily via the negative part `T⁻`. -/
theorem exists_starHom_comp_self {x y : A.Obj} (m : MultiplierHom A x y) :
    ∃ b : MultiplierHom A x x, m.starHom.comp m = b.starHom.comp b := by
  let _ : NormedRing (MultiplierHom A x x) :=
    { instNormedAddCommGroup x x with
      mul := comp, mul_assoc := comp_assoc, one := id x, one_mul := id_comp, mul_one := comp_id
      zero_mul := fun u ↦ ext_left (ContinuousLinearMap.ext fun f ↦
        actLeft_zero_multiplier (u.left f))
      mul_zero := fun u ↦ ext_left (ContinuousLinearMap.ext fun _ ↦
        map_zero ((CStarCategory.multiplierArrayEquiv u).left x))
      left_distrib := comp_add, right_distrib := add_comp, norm_mul_le := norm_comp_le
      natCast := fun n ↦ (n : ℂ) • id x, natCast_zero := by rw [Nat.cast_zero, zero_smul]
      natCast_succ := fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) • id x = (n : ℂ) • id x + id x
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      intCast := fun n ↦ (n : ℂ) • id x
      intCast_ofNat := fun n ↦ by
        change (((n : ℕ) : ℤ) : ℂ) • id x = (n : ℂ) • id x; rw [Int.cast_natCast]
      intCast_negSucc := fun n ↦ by
        change (Int.negSucc n : ℂ) • id x = -(((n + 1 : ℕ) : ℂ) • id x)
        rw [Int.cast_negSucc, neg_smul] }
  let _ : StarRing (MultiplierHom A x x) :=
    { star := starHom, star_involutive := starHom_involutive,
      star_mul := starHom_comp, star_add := starHom_add }
  let _ : NormedAlgebra ℂ (MultiplierHom A x x) :=
    { Algebra.ofModule (fun c f g ↦ smul_comp c f g) (fun c f g ↦ comp_smul c f g) with
      norm_smul_le := norm_smul_le }
  let _ : StarModule ℂ (MultiplierHom A x x) := ⟨starHom_smul⟩
  let _ : CStarRing (MultiplierHom A x x) :=
    ⟨fun f ↦ by change ‖f‖ * ‖f‖ ≤ ‖f.starHom.comp f‖; rw [norm_starHom_comp_self, sq]⟩
  let _ : CStarAlgebra (MultiplierHom A x x) := {}
  let _ : PartialOrder (MultiplierHom A x x) := CStarAlgebra.spectralOrder (MultiplierHom A x x)
  let _ : StarOrderedRing (MultiplierHom A x x) :=
    CStarAlgebra.spectralOrderedRing (MultiplierHom A x x)
  let T : MultiplierHom A x x := m.starHom.comp m
  have hTsa : IsSelfAdjoint T := by change T.starHom = T; simp [T]
  let N : MultiplierHom A x x := T⁻
  have hN_nonneg : 0 ≤ N := CFC.negPart_nonneg T
  have hN_sa : N.starHom = N := (IsSelfAdjoint.of_nonneg hN_nonneg).star_eq
  let R : MultiplierHom A x x := CFC.sqrt N
  have hR_sa : R.starHom = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg N)).star_eq
  have hRR : R.comp R = N := CFC.sqrt_mul_sqrt_self N hN_nonneg
  let S : MultiplierHom A x x := R.comp N; let U : MultiplierHom A x y := m.comp N
  have hSS : S.starHom.comp S = N.comp (N.comp N) := by
    simp only [S, starHom_comp, hN_sa, hR_sa]; rw [comp_assoc, ← comp_assoc R R N, hRR]
  have hUU : U.starHom.comp U = N.comp (T.comp N) := by
    simp only [U, T, starHom_comp, hN_sa, comp_assoc]
  have hSU : S.starHom.comp S = -(U.starHom.comp U) := by
    rw [hSS, hUU]; change N * (N * N) = -(N * (T * N))
    nth_rw 1 [← CFC.posPart_sub_negPart T hTsa]
    simp only [N, sub_mul, CFC.posPart_mul_negPart, zero_sub, mul_neg, neg_neg]
  have hS0 : S = 0 := ext_left (ContinuousLinearMap.ext fun a ↦ by
    have h3 := congrArg (fun X : MultiplierHom A x x ↦ A.comp (A.starHom a) (X.left a)) hSU
    simp only [neg_left, FunLike.coe_neg, Pi.neg_apply, A.comp_neg,
      star_comp_starHom_comp_left] at h3
    exact A.star_comp_self_eq_zero_iff.mp (le_antisymm
      (h3 ▸ neg_nonpos.mpr (A.star_comp_self_nonneg _)) (A.star_comp_self_nonneg _)))
  have hNsq : N.comp N = 0 := by
    nth_rw 1 [← hRR]; rw [comp_assoc]; change R * S = 0; rw [hS0, mul_zero]
  have hN0 : N = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← norm_starHom_comp_self, hN_sa, hNsq, norm_zero]
  have hT_nonneg : 0 ≤ T := by
    rw [← CFC.posPart_sub_negPart T hTsa]; change 0 ≤ T⁺ - N; rw [hN0, sub_zero]
    exact CFC.posPart_nonneg T
  have hsq_sa : (CFC.sqrt T).starHom = CFC.sqrt T :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  exact ⟨CFC.sqrt T, by rw [hsq_sa]; exact (CFC.sqrt_mul_sqrt_self T hT_nonneg).symm⟩

end MultiplierHom

namespace CStarCategory

/-- The multiplier $C^*$-category `A.multiplier` of a (possibly non-unital) $C^*$-category `A`. -/
@[reducible] noncomputable def multiplier (A : CStarCategory.{u, v}) : CStarCategory.{u, v} :=
  ⟨MultiplierHom.toBanachStarCategory A, MultiplierHom.norm_starHom_comp_self,
    MultiplierHom.exists_starHom_comp_self⟩

lemma multiplier_obj (A : CStarCategory.{u, v}) : A.multiplier.Obj = A.Obj := rfl
lemma multiplier_hom (A : CStarCategory.{u, v}) (x y : A.Obj) :
    A.multiplier.Hom x y = MultiplierHom A x y := rfl
lemma multiplier_comp (A : CStarCategory.{u, v}) {x y z : A.Obj}
    (m₂ : MultiplierHom A y z) (m₁ : MultiplierHom A x y) :
    A.multiplier.comp m₂ m₁ = m₂.comp m₁ := rfl
lemma multiplier_starHom (A : CStarCategory.{u, v}) {x y : A.Obj}
    (m : MultiplierHom A x y) : A.multiplier.starHom m = m.starHom := rfl

/-- The multiplier $C^*$-category `A.multiplier` is always unital. -/
noncomputable instance instHasIdentitiesMultiplier (A : CStarCategory.{u, v}) :
    A.multiplier.HasIdentities :=
  ⟨MultiplierHom.id (A := A), fun m ↦ MultiplierHom.id_comp m, fun m ↦ MultiplierHom.comp_id m⟩

@[simp, grind =] lemma multiplier_idObj (A : CStarCategory.{u, v}) (x : A.Obj) :
    A.multiplier.idObj x = MultiplierHom.id x := rfl

/-! ### Canonical embedding `kappa`, essential ideal `kappaIdeal`, and unital characterization -/

/-- Canonical $C^*$-functor `κ_A : A → A.multiplier` sending `a : A.Hom x y` to left and right
composition by `a`. -/
noncomputable def kappa (A : CStarCategory.{u, v}) : CStarFunctor A A.multiplier where
  obj x := x
  map a := ⟨A.compCLM a, A.compCLM.flip a, fun f g ↦ by simp [A.comp_assoc]⟩
  map_add a₁ a₂ := MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ by simp)
  map_smul c a := MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ by simp)
  map_comp {x _ _} a b := MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ by
    obtain ⟨s, t, -, -, hbf, -⟩ := A.exists_comp_left_eq (A.comp b f)
    change (A.compCLM (A.comp a b)) f =
      multiplierLeftExt ⟨A.compCLM a, A.compCLM.flip a, _⟩ x ((A.compCLM b) f)
    simp only [BanachStarCategory.compCLM_apply]; rw [hbf, multiplierLeftExt_eq_comp]
    simp only [BanachStarCategory.compCLM_apply]; rw [A.comp_assoc a b f, hbf, A.comp_assoc])
  map_starHom a := MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ by simp [A.starHom_comp])

@[simp, grind =] lemma kappa_obj (A : CStarCategory.{u, v}) (x : A.Obj) : (kappa A).obj x = x := rfl
@[simp, grind =] lemma kappa_map_left (A : CStarCategory.{u, v}) {x y : A.Obj} (a : A.Hom x y)
    (f : A.Hom x x) :
    DFunLike.coe (F := A.Hom x x →L[ℂ] A.Hom x y) ((kappa A).map a).left f = A.comp a f := rfl
@[simp, grind =] lemma kappa_map_right (A : CStarCategory.{u, v}) {x y : A.Obj} (a : A.Hom x y)
    (g : A.Hom y y) :
    DFunLike.coe (F := A.Hom y y →L[ℂ] A.Hom x y) ((kappa A).map a).right g = A.comp g a := rfl
@[simp, grind =] lemma actLeft_kappa (A : CStarCategory.{u, v}) {x y z : A.Obj} (a : A.Hom y z)
    (b : A.Hom x y) : ((kappa A).map a).actLeft b = A.comp a b := by
  let m : MultiplierHom A y z := (kappa A).map a; change m.actLeft b = A.comp a b
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq b
  rw [m.actLeft_comp, m.actLeft_eq_left]; exact A.comp_assoc a s t
@[simp, grind =] lemma actRight_kappa (A : CStarCategory.{u, v}) {x y z : A.Obj} (a : A.Hom x y)
    (b : A.Hom y z) : ((kappa A).map a).actRight b = A.comp b a := by
  let m : MultiplierHom A x y := (kappa A).map a; change m.actRight b = A.comp b a
  obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq b
  rw [m.actRight_comp, m.actRight_eq_right]; exact (A.comp_assoc v u a).symm

/-- Absorption of `kappa` on the right: `m ∘ κ(a) = κ(m.actLeft a)`. -/
@[simp, grind =] lemma comp_kappa_map (A : CStarCategory.{u, v}) {x y z : A.Obj}
    (m : MultiplierHom A y z) (a : A.Hom x y) :
    m.comp ((kappa A).map a : MultiplierHom A x y) =
      ((kappa A).map (m.actLeft a) : MultiplierHom A x z) :=
  MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ m.actLeft_comp a f)

/-- Absorption of `kappa` on the left: `κ(b) ∘ m = κ(m.actRight b)`. -/
@[simp, grind =] lemma kappa_map_comp (A : CStarCategory.{u, v}) {x y z : A.Obj}
    (b : A.Hom y z) (m : MultiplierHom A x y) :
    ((kappa A).map b : MultiplierHom A y z).comp m =
      ((kappa A).map (m.actRight b) : MultiplierHom A x z) :=
  MultiplierHom.ext_right (ContinuousLinearMap.ext fun g ↦ m.actRight_comp g b)

/-- The canonical embedding `kappa A : A → A.multiplier` is faithful. -/
theorem kappa_isFaithful (A : CStarCategory.{u, v}) : (kappa A).IsFaithful :=
  fun _ _ _ _ h ↦ MultiplierHom.eq_of_forall_comp_right_end fun f ↦ congrArg (fun m ↦ m.left f) h

/-- The canonical embedding `kappa A` preserves norms on all morphisms. -/
@[simp, grind =] theorem norm_kappa_map (A : CStarCategory.{u, v}) {x y : A.Obj} (a : A.Hom x y) :
    ‖(kappa A).map a‖ = ‖a‖ := (kappa A).norm_map_eq_of_faithful (kappa_isFaithful A) a

/-- The canonical embedding `kappa A` is an isometry on every morphism space. -/
theorem isometry_kappa_map (A : CStarCategory.{u, v}) (x y : A.Obj) :
    Isometry (@(kappa A).map x y) := (kappa A).isometry_map_of_faithful (kappa_isFaithful A) x y

/-- The image of `kappa A` forms a two-sided $C^*$-ideal in `A.multiplier`. -/
noncomputable def kappaIdeal (A : CStarCategory.{u, v}) : CStarIdeal A.multiplier where
  hom x y :=
    { carrier := Set.range fun a : A.Hom x y ↦ ((kappa A).map a : A.multiplier.Hom x y)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (kappa A).map_add a b⟩
      zero_mem' := ⟨0, (kappa A).map_zero⟩
      smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, (kappa A).map_smul c a⟩ }
  isClosed_hom x y := (isometry_kappa_map A x y).isClosedEmbedding.isClosed_range
  comp_mem_left := fun {x y z} m {g} ⟨a, ha⟩ ↦
    ⟨m.actLeft a, (comp_kappa_map A (x := x) (y := y) (z := z) m a).symm.trans
      (congrArg (A.multiplier.comp m) ha)⟩
  comp_mem_right := fun {x y z} {g} m ⟨b, hb⟩ ↦
    ⟨m.actRight b, (kappa_map_comp A (x := x) (y := y) (z := z) b m).symm.trans
      (congrArg (fun u ↦ A.multiplier.comp u m) hb)⟩
  starHom_mem := fun {x y} {f} ⟨a, ha⟩ ↦
    ⟨A.starHom a, ((kappa A).map_starHom (x := x) (y := y) a).trans
      (congrArg A.multiplier.starHom ha)⟩

lemma kappaIdeal_hom_carrier (A : CStarCategory.{u, v}) (x y : A.Obj) :
    ((kappaIdeal A).hom x y : Set (A.multiplier.Hom x y)) =
      Set.range fun a : A.Hom x y ↦ ((kappa A).map a : A.multiplier.Hom x y) := rfl
@[simp, grind =] lemma mem_kappaIdeal_iff (A : CStarCategory.{u, v}) {x y : A.Obj}
    (m : A.multiplier.Hom x y) :
    m ∈ (kappaIdeal A).hom x y ↔ ∃ a : A.Hom x y, ((kappa A).map a : A.multiplier.Hom x y) = m :=
  Iff.rfl

/-- `A` embeds via `kappa A` as an essential $C^*$-ideal in `A.multiplier`. -/
theorem kappaIdeal_isEssential (A : CStarCategory.{u, v}) : (kappaIdeal A).IsEssential := by
  intro x y m hm
  refine MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ ?_)
  have h0 : m.comp ((kappa A).map f : MultiplierHom A x x) = 0 := hm x ((kappa A).map f) ⟨f, rfl⟩
  rw [comp_kappa_map, MultiplierHom.actLeft_eq_left] at h0
  exact kappa_isFaithful A (h0.trans (kappa A).map_zero.symm)

@[simp, grind =] lemma kappa_map_left_idObj (A : CStarCategory.{u, v}) [A.HasIdentities]
    {x y : A.Obj} (m : MultiplierHom A x y) : (kappa A).map (m.left (A.idObj x)) = m := by
  let km : MultiplierHom A x y := (kappa A).map (m.left (A.idObj x))
  change km = m
  refine MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ ?_)
  change A.comp (m.left (A.idObj x)) f = m.left f; rw [← m.left_comp, A.idObj_comp]

/-- If `A` has identities, then `kappa A : A → A.multiplier` is full. -/
theorem kappa_isFull (A : CStarCategory.{u, v}) [A.HasIdentities] : (kappa A).IsFull :=
  fun x _ m ↦ ⟨m.left (A.idObj x), kappa_map_left_idObj A m⟩

/-- `kappa A : A → A.multiplier` is full if and only if `A` is unital. -/
theorem kappa_isFull_iff_isUnital (A : CStarCategory.{u, v}) : (kappa A).IsFull ↔ A.IsUnital := by
  refine ⟨fun hfull ↦ ?_, fun ⟨_⟩ ↦ kappa_isFull A⟩
  rw [A.isUnital_iff_exists]
  choose idf hidf using fun x : A.Obj ↦ hfull (x := x) (y := x) (A.multiplier.idObj x)
  exact ⟨idf, fun {x y} f ↦ kappa_isFaithful A
      (by rw [(kappa A).map_comp, hidf y]; exact A.multiplier.idObj_comp ((kappa A).map f)),
    fun {x y} f ↦ kappa_isFaithful A
      (by rw [(kappa A).map_comp, hidf x]; exact A.multiplier.comp_idObj ((kappa A).map f))⟩

/-- When `A` is unital, `kappa A` is part of a unitary equivalence `A ≃ A.multiplier`. -/
noncomputable def multiplierEquivOfHasIdentities (A : CStarCategory.{u, v}) [A.HasIdentities] :
    UnitaryEquivalence A A.multiplier where
  functor := kappa A
  inverse :=
    { obj := fun x ↦ x, map := fun {x _} m ↦ m.left (A.idObj x)
      map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
      map_comp := fun {x y _} m₂ m₁ ↦ by
        change m₂.actLeft (m₁.left (A.idObj x)) = A.comp (m₂.left (A.idObj y)) (m₁.left (A.idObj x))
        rw [← A.idObj_comp (m₁.left (A.idObj x)), m₂.actLeft_comp, MultiplierHom.actLeft_eq_left,
          A.idObj_comp]
      map_starHom := fun {x y} m ↦ by
        have hc := m.central (A.idObj x) (A.idObj y); rw [A.comp_idObj, A.idObj_comp] at hc
        change A.starHom (m.right (A.starHom (A.idObj y))) = A.starHom (m.left (A.idObj x))
        rw [A.starHom_idObj, hc] }
  isUnital_functor x := by
    change ((kappa A).map (A.idObj x) : MultiplierHom A x x) = MultiplierHom.id x
    exact MultiplierHom.ext_left (ContinuousLinearMap.ext fun f ↦ A.idObj_comp f)
  isUnital_inverse _ := rfl
  unitIso x := UnitaryIso.refl A x
  unitIso_naturality {x y} f := by
    change A.comp (A.idObj y) f = A.comp (A.comp f (A.idObj x)) (A.idObj x); simp
  counitIso y := UnitaryIso.refl A.multiplier y
  counitIso_naturality {x y} m :=
    (congrArg (fun n : MultiplierHom A x y ↦ (MultiplierHom.id (A := A) y).comp n)
      (kappa_map_left_idObj A m)).trans
      ((MultiplierHom.id_comp m).trans (MultiplierHom.comp_id m).symm)

@[simp, grind =] lemma multiplierEquivOfHasIdentities_functor (A : CStarCategory.{u, v})
    [A.HasIdentities] : (multiplierEquivOfHasIdentities A).functor = kappa A := rfl
@[simp, grind =] lemma multiplierEquivOfHasIdentities_inverse_obj (A : CStarCategory.{u, v})
    [A.HasIdentities] (x : A.Obj) : (multiplierEquivOfHasIdentities A).inverse.obj x = x := rfl
@[simp, grind =] lemma multiplierEquivOfHasIdentities_inverse_map (A : CStarCategory.{u, v})
    [A.HasIdentities] {x y : A.Obj} (m : A.multiplier.Hom x y) :
    (multiplierEquivOfHasIdentities A).inverse.map m = m.left (A.idObj x) := rfl

end CStarCategory

/-! ### Universal property of the multiplier category -/

namespace CStarIdeal

variable {D : CStarCategory.{u, v}}

/-- Left ideal-multiplication continuous linear map induced by `d : D.Hom x y`. -/
noncomputable def liftLeftCLM (I : CStarIdeal D) {x y : I.toCStarCategory.Obj}
    (d : D.Hom (x : D.Obj) (y : D.Obj)) (w : I.toCStarCategory.Obj) :
    I.toCStarCategory.Hom w x →L[ℂ] I.toCStarCategory.Hom w y :=
  LinearMap.mkContinuous ⟨⟨fun f ↦ ⟨D.comp d f.1, I.comp_mem_left d f.2⟩,
      fun f₁ f₂ ↦ Subtype.ext (D.comp_add d f₁.1 f₂.1)⟩,
      fun c f ↦ Subtype.ext (D.comp_smul c d f.1)⟩
    (@Norm.norm _ (D.instNormedAddCommGroup x y).toNorm d) fun f ↦ D.norm_comp_le d f.1

/-- Right ideal-multiplication continuous linear map induced by `d : D.Hom x y`. -/
noncomputable def liftRightCLM (I : CStarIdeal D) {x y : I.toCStarCategory.Obj}
    (d : D.Hom (x : D.Obj) (y : D.Obj)) (z : I.toCStarCategory.Obj) :
    I.toCStarCategory.Hom y z →L[ℂ] I.toCStarCategory.Hom x z :=
  LinearMap.mkContinuous ⟨⟨fun g ↦ ⟨D.comp g.1 d, I.comp_mem_right d g.2⟩,
      fun g₁ g₂ ↦ Subtype.ext (D.add_comp g₁.1 g₂.1 d)⟩,
      fun c g ↦ Subtype.ext (D.smul_comp c g.1 d)⟩
    (@Norm.norm _ (D.instNormedAddCommGroup x y).toNorm d) fun g ↦
    (D.norm_comp_le g.1 d).trans_eq (mul_comm _ _)

/-- Canonical lift `D → I.toCStarCategory.multiplier` of a $C^*$-ideal `I : CStarIdeal D`,
acting by left and right composition inside `D`. -/
noncomputable def multiplierLift (I : CStarIdeal D) :
    CStarFunctor D I.toCStarCategory.multiplier where
  obj x := x
  map {x y} d :=
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    ⟨I.liftLeftCLM (x := x') (y := y') d x', I.liftRightCLM (x := x') (y := y') d y',
      fun f g ↦ Subtype.ext (D.comp_assoc g.1 d f.1)⟩
  map_add {x y} d₁ d₂ :=
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    MultiplierHom.ext_left (A := I.toCStarCategory) (x := x') (y := y')
      (ContinuousLinearMap.ext fun f ↦ Subtype.ext (D.add_comp d₁ d₂ f.1))
  map_smul {x y} c d :=
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    MultiplierHom.ext_left (A := I.toCStarCategory) (x := x') (y := y')
      (ContinuousLinearMap.ext fun f ↦ Subtype.ext (D.smul_comp c d f.1))
  map_comp {x y z} d₂ d₁ :=
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    let z' : I.toCStarCategory.Obj := z
    MultiplierHom.ext_left (A := I.toCStarCategory) (x := x') (y := z')
      (ContinuousLinearMap.ext fun f ↦ by
        let m₂ : MultiplierHom I.toCStarCategory y' z' :=
          ⟨I.liftLeftCLM (x := y') (y := z') d₂ y', I.liftRightCLM (x := y') (y := z') d₂ z',
            fun a b ↦ Subtype.ext (D.comp_assoc b.1 d₂ a.1)⟩
        let m₁ : MultiplierHom I.toCStarCategory x' y' :=
          ⟨I.liftLeftCLM (x := x') (y := y') d₁ x', I.liftRightCLM (x := x') (y := y') d₁ y',
            fun a b ↦ Subtype.ext (D.comp_assoc b.1 d₁ a.1)⟩
        obtain ⟨s, t, -, -, hdf, -⟩ := I.toCStarCategory.exists_comp_left_eq (m₁.left f)
        have hdf1 : D.comp d₁ f.1 = D.comp s.1 t.1 := congrArg Subtype.val hdf
        change I.liftLeftCLM (x := x') (y := z') (D.comp d₂ d₁) x' f = m₂.actLeft (m₁.left f)
        rw [hdf, m₂.actLeft_comp, m₂.actLeft_eq_left]
        exact Subtype.ext (by
          change D.comp (D.comp d₂ d₁) f.1 = D.comp (D.comp d₂ s.1) t.1
          rw [D.comp_assoc d₂ d₁ f.1, hdf1, D.comp_assoc]))
  map_starHom {x y} d :=
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    MultiplierHom.ext_left (A := I.toCStarCategory) (x := y') (y := x')
      (ContinuousLinearMap.ext fun f ↦ Subtype.ext (by
        change D.comp (D.starHom d) f.1 = D.starHom (D.comp (D.starHom f.1) d)
        rw [D.starHom_comp, D.starHom_involutive]))

@[simp, grind =] lemma multiplierLift_obj (I : CStarIdeal D) (x : D.Obj) :
    I.multiplierLift.obj x = x := rfl
@[simp, grind =] lemma multiplierLift_map_left (I : CStarIdeal D) {x y : I.toCStarCategory.Obj}
    (d : D.Hom (x : D.Obj) (y : D.Obj)) (f : I.toCStarCategory.Hom x x) :
    DFunLike.coe (F := I.toCStarCategory.Hom x x →L[ℂ] I.toCStarCategory.Hom x y)
      (I.multiplierLift.map d).left f = ⟨D.comp d f.1, I.comp_mem_left d f.2⟩ := rfl
@[simp, grind =] lemma multiplierLift_map_right (I : CStarIdeal D) {x y : I.toCStarCategory.Obj}
    (d : D.Hom (x : D.Obj) (y : D.Obj)) (g : I.toCStarCategory.Hom y y) :
    DFunLike.coe (F := I.toCStarCategory.Hom y y →L[ℂ] I.toCStarCategory.Hom x y)
      (I.multiplierLift.map d).right g = ⟨D.comp g.1 d, I.comp_mem_right d g.2⟩ := rfl

@[simp, grind =] lemma actLeft_multiplierLift (I : CStarIdeal D) {x y : D.Obj}
    {w : I.toCStarCategory.Obj} (d : D.Hom x y)
    (f : I.toCStarCategory.Hom w (I.multiplierLift.obj x)) :
    (I.multiplierLift.map d).actLeft f = ⟨D.comp d f.1, I.comp_mem_left d f.2⟩ := by
  obtain ⟨s, t, -, -, rfl, -⟩ := I.toCStarCategory.exists_comp_left_eq f
  exact Subtype.ext (by
    rw [MultiplierHom.actLeft_comp, MultiplierHom.actLeft_eq_left]; exact D.comp_assoc d s.1 t.1)

@[simp, grind =] lemma actRight_multiplierLift (I : CStarIdeal D) {x y : D.Obj}
    {z : I.toCStarCategory.Obj} (d : D.Hom x y)
    (g : I.toCStarCategory.Hom (I.multiplierLift.obj y) z) :
    (I.multiplierLift.map d).actRight g = ⟨D.comp g.1 d, I.comp_mem_right d g.2⟩ := by
  obtain ⟨v, u, -, -, rfl, -⟩ := I.toCStarCategory.exists_comp_right_eq g
  exact Subtype.ext (by
    rw [MultiplierHom.actRight_comp, MultiplierHom.actRight_eq_right]
    exact (D.comp_assoc v.1 u.1 d).symm)

/-- When `D` is unital, `I.multiplierLift` is a unital $C^*$-functor. -/
theorem multiplierLift_isUnital (I : CStarIdeal D) [D.HasIdentities] :
    I.multiplierLift.IsUnitalFunctor := fun x ↦
  let x' : I.toCStarCategory.Obj := x
  MultiplierHom.ext_left (A := I.toCStarCategory) (x := x') (y := x')
    (ContinuousLinearMap.ext fun f ↦ Subtype.ext (D.idObj_comp (x := x) f.1))

/-- `I.multiplierLift` extends the canonical embedding `kappa I.toCStarCategory`. -/
@[simp, grind =] theorem multiplierLift_comp_incl (I : CStarIdeal D) :
    I.multiplierLift.comp I.incl = CStarCategory.kappa I.toCStarCategory :=
  CStarFunctor.ext (funext fun _ ↦ rfl) (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun _ ↦
    MultiplierHom.ext_left (A := I.toCStarCategory) (x := x) (y := y)
      (ContinuousLinearMap.ext fun _ ↦ rfl)))

/-- Uniqueness of the universal multiplier extension: any $C^*$-functor
`F : CStarFunctor D I.toCStarCategory.multiplier` satisfying `F ∘ I.incl = κ_I` equals
`I.multiplierLift`. -/
theorem multiplierLift_unique (I : CStarIdeal D)
    (F : CStarFunctor D I.toCStarCategory.multiplier)
    (hF : F.comp I.incl = CStarCategory.kappa I.toCStarCategory) : F = I.multiplierLift := by
  let A := I.toCStarCategory
  have hobj : F.obj = fun (x : D.Obj) ↦ (x : A.Obj) :=
    funext fun x ↦ congr_fun (congrArg CStarFunctor.obj hF) x
  cases F with | mk obj map map_add map_smul map_comp map_starHom =>
  dsimp only at hobj; subst hobj
  have hmap_incl : ∀ {x y : A.Obj} (a : A.Hom x y),
      (map (a.1 : D.Hom (x : D.Obj) (y : D.Obj)) : MultiplierHom A x y) =
        (CStarCategory.kappa A).map a :=
    fun {x y} a ↦ congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp hF).2) x) y) a
  refine CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun d ↦ ?_))
  let x' : A.Obj := x; let y' : A.Obj := y
  refine MultiplierHom.ext_left (A := A) (x := x') (y := y') (ContinuousLinearMap.ext fun f ↦ ?_)
  let md : MultiplierHom A x' y' := map d
  let kf : MultiplierHom A x' x' := (CStarCategory.kappa A).map f
  let df : A.Hom x' y' := ⟨D.comp d f.1, I.comp_mem_left d f.2⟩
  let kdf : MultiplierHom A x' y' := (CStarCategory.kappa A).map df
  have hf1 : (map f.1 : MultiplierHom A x' x') = kf := hmap_incl f
  have hdf1 : (map (D.comp d f.1) : MultiplierHom A x' y') = kdf := hmap_incl df
  have hmc : (map (D.comp d f.1) : MultiplierHom A x' y') =
      md.comp (map f.1 : MultiplierHom A x' x') := map_comp d f.1
  have hck : (md.comp kf : MultiplierHom A x' y') = (CStarCategory.kappa A).map (md.left f) := by
    rw [← md.actLeft_eq_left f]; exact CStarCategory.comp_kappa_map A md f
  have h1 : ((CStarCategory.kappa A).map (md.left f) : MultiplierHom A x' y') = kdf := by
    rw [← hck, ← hf1, ← hmc, hdf1]
  exact CStarCategory.kappa_isFaithful A h1

/-- `I.multiplierLift` is faithful if and only if `I` is an essential ideal of `D`. -/
theorem multiplierLift_isFaithful_iff (I : CStarIdeal D) :
    I.multiplierLift.IsFaithful ↔ I.IsEssential := by
  rw [I.isEssential_iff_end]
  refine ⟨fun hfaith x y d hd ↦ hfaith (by
    let x' : I.toCStarCategory.Obj := x; let y' : I.toCStarCategory.Obj := y
    exact MultiplierHom.ext_left (A := I.toCStarCategory) (x := x') (y := y')
      (ContinuousLinearMap.ext fun f ↦ Subtype.ext ((hd f.1 f.2).trans (D.zero_comp f.1).symm))),
    fun hess x y d₁ d₂ h ↦ sub_eq_zero.mp (hess (d₁ - d₂) fun b hb ↦ ?_)⟩
  have h1 : D.comp d₁ b = D.comp d₂ b := congrArg (fun m ↦ (m.left ⟨b, hb⟩).1) h
  rw [D.sub_comp, h1, sub_self]

/-- `I.multiplierLift` is isometric on every morphism space if and only if `I` is an essential
ideal of `D`. -/
theorem isometry_multiplierLift_iff (I : CStarIdeal D) :
    (∀ x y : D.Obj, Isometry (@I.multiplierLift.map x y)) ↔ I.IsEssential :=
  ⟨fun h ↦ I.multiplierLift_isFaithful_iff.mp fun x y _ _ heq ↦ (h x y).injective heq,
   fun h ↦ I.multiplierLift.isometry_map_of_faithful (I.multiplierLift_isFaithful_iff.mpr h)⟩

/-- Any $C^*$-endofunctor of `D` restricting to the identity on an essential $C^*$-ideal `I` equals
`CStarFunctor.id D`. -/
theorem eq_id_of_comp_incl {I : CStarIdeal D} (hI : I.IsEssential) (H : CStarFunctor D D)
    (hH : H.comp I.incl = I.incl) : H = CStarFunctor.id D := by
  have hobj : H.obj = fun x ↦ x := funext fun x ↦ congr_fun (congrArg CStarFunctor.obj hH) x
  cases H with | mk obj map map_add map_smul map_comp map_starHom =>
  dsimp only at hobj; subst hobj
  have hmap_i : ∀ {u v : I.toCStarCategory.Obj} (a : I.toCStarCategory.Hom u v),
      map (a.1 : D.Hom (u : D.Obj) (v : D.Obj)) = a.1 := fun {u v} a ↦
    congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp hH).2) u) v) a
  refine CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun d ↦ ?_))
  change map d = d; rw [← sub_eq_zero]; refine hI (map d - d) fun w b hb ↦ ?_
  have hd : map (D.comp d b) = D.comp d b :=
    hmap_i (u := w) (v := y) ⟨D.comp d b, I.comp_mem_left d hb⟩
  rw [D.sub_comp, ← hd, map_comp, hmap_i (u := w) (v := x) ⟨b, hb⟩, sub_self]

/-- Uniqueness of the multiplier category up to unique $C^*$-isomorphism: if `I` is an essential
$C^*$-ideal of `D` and `G : I.toCStarCategory.multiplier → D` extends `I.incl` along `kappa`, then
`I.multiplierLift` and `G` are mutually inverse $C^*$-functors and `G` is unique. -/
theorem multiplier_unique_iso {I : CStarIdeal D} (hI : I.IsEssential)
    (G : CStarFunctor I.toCStarCategory.multiplier D)
    (hG : G.comp (CStarCategory.kappa I.toCStarCategory) = I.incl) :
    I.multiplierLift.comp G = CStarFunctor.id I.toCStarCategory.multiplier ∧
      G.comp I.multiplierLift = CStarFunctor.id D ∧
      ∀ G' : CStarFunctor I.toCStarCategory.multiplier D,
        G'.comp (CStarCategory.kappa I.toCStarCategory) = I.incl → G' = G := by
  let A := I.toCStarCategory
  have hinvL : I.multiplierLift.comp G = CStarFunctor.id A.multiplier := by
    have h1 : (I.multiplierLift.comp G).comp (CStarCategory.kappa A) = CStarCategory.kappa A := by
      calc (I.multiplierLift.comp G).comp (CStarCategory.kappa A)
          = I.multiplierLift.comp (G.comp (CStarCategory.kappa A)) := by ext <;> rfl
        _ = I.multiplierLift.comp I.incl := by rw [hG]
        _ = CStarCategory.kappa A := I.multiplierLift_comp_incl
    generalize I.multiplierLift.comp G = F at h1 ⊢
    have hobj : F.obj = fun x ↦ x := funext fun x ↦ congr_fun (congrArg CStarFunctor.obj h1) x
    cases F with | mk obj map map_add map_smul map_comp map_starHom =>
    dsimp only at hobj; subst hobj
    have hk : ∀ {x y : A.Obj} (a : A.Hom x y),
        (map ((CStarCategory.kappa A).map a) : MultiplierHom A x y) =
          (CStarCategory.kappa A).map a := fun {x y} a ↦
      congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp h1).2) x) y) a
    refine CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun m ↦
      MultiplierHom.ext_left (A := A) (x := x) (y := y) (ContinuousLinearMap.ext fun f ↦ ?_)))
    let mm : MultiplierHom A x y := map m
    let kf : MultiplierHom A x x := (CStarCategory.kappa A).map f
    have hkf : (map kf : MultiplierHom A x x) = kf := hk f
    have hmc : (map (m.comp kf) : MultiplierHom A x y) =
        mm.comp (map kf : MultiplierHom A x x) := map_comp m kf
    have hck1 : ((CStarCategory.kappa A).map (mm.left f) : MultiplierHom A x y) = mm.comp kf := by
      rw [← mm.actLeft_eq_left f]; exact (CStarCategory.comp_kappa_map A mm f).symm
    have hck2 : (m.comp kf : MultiplierHom A x y) = (CStarCategory.kappa A).map (m.left f) := by
      rw [← m.actLeft_eq_left f]; exact CStarCategory.comp_kappa_map A m f
    have h_eq : ((CStarCategory.kappa A).map (mm.left f) : MultiplierHom A x y) =
        (CStarCategory.kappa A).map (m.left f) := by
      rw [hck1, ← hkf, ← hmc]
      exact (congrArg (fun u ↦ (map u : MultiplierHom A x y)) hck2).trans (hk (m.left f))
    exact CStarCategory.kappa_isFaithful A h_eq
  have h_right : ∀ G' : CStarFunctor A.multiplier D,
      G'.comp (CStarCategory.kappa A) = I.incl → G'.comp I.multiplierLift = CStarFunctor.id D :=
    fun G' hG' ↦ eq_id_of_comp_incl hI (G'.comp I.multiplierLift) (by
      calc (G'.comp I.multiplierLift).comp I.incl
          = G'.comp (I.multiplierLift.comp I.incl) := by ext <;> rfl
        _ = G'.comp (CStarCategory.kappa A) := by rw [I.multiplierLift_comp_incl]
        _ = I.incl := hG')
  refine ⟨hinvL, h_right G hG, fun G' hG' ↦ ?_⟩
  calc G' = G'.comp (CStarFunctor.id A.multiplier) := by ext <;> rfl
    _ = G'.comp (I.multiplierLift.comp G) := by rw [hinvL]
    _ = (G'.comp I.multiplierLift).comp G := by ext <;> rfl
    _ = (CStarFunctor.id D).comp G := by rw [h_right G' hG']
    _ = G := by ext <;> rfl

end CStarIdeal

/-! ### Ultrastrong topology on `A.multiplier` and non-vacuity witnesses -/

namespace CStarCategory

section Ultrastrong

variable (A : CStarCategory.{u, v})

/-- The *ultrastrong topology* on `A.multiplier.Hom x y`, defined as the `(kappaIdeal A)`-relative
topology. -/
@[instance_reducible]
noncomputable def ultrastrongTopology (x y : A.Obj) : TopologicalSpace (A.multiplier.Hom x y) :=
  (kappaIdeal A).relativeTopology x y

lemma ultrastrongTopology_def (x y : A.Obj) :
    A.ultrastrongTopology x y = (kappaIdeal A).relativeTopology x y := rfl

/-- The ultrastrong topology on `A.multiplier.Hom x y` is Hausdorff (`T2Space`). -/
theorem t2Space_ultrastrongTopology (x y : A.Obj) :
    @T2Space (A.multiplier.Hom x y) (A.ultrastrongTopology x y) :=
  CStarIdeal.t2Space_relativeTopology_of_isEssential (kappaIdeal_isEssential A) x y

/-- The norm topology on `A.multiplier.Hom x y` is finer than the ultrastrong topology. -/
theorem norm_le_ultrastrongTopology (x y : A.Obj) :
    (inferInstance : TopologicalSpace (A.multiplier.Hom x y)) ≤ A.ultrastrongTopology x y :=
  (kappaIdeal A).norm_le_relativeTopology x y

/-- Norm convergence in `A.multiplier.Hom x y` implies ultrastrong convergence. -/
theorem tendsto_ultrastrong_of_norm {x y : A.Obj} {ι : Type*} {f : ι → A.multiplier.Hom x y}
    {l : Filter ι} {m : A.multiplier.Hom x y} (hf : Tendsto f l (𝓝 m)) :
    Tendsto f l (@nhds _ (A.ultrastrongTopology x y) m) :=
  (kappaIdeal A).tendsto_relativeTopology_of_norm hf

/-- Convergence in the ultrastrong topology characterized via left and right multiplier actions on
all morphisms of `A`. -/
theorem tendsto_ultrastrong_iff {x y : A.Obj} {ι : Type*} {f : ι → A.multiplier.Hom x y}
    {l : Filter ι} {m : A.multiplier.Hom x y} :
    Tendsto f l (@nhds _ (A.ultrastrongTopology x y) m) ↔
      (∀ (w : A.Obj) (a : A.Hom w x), Tendsto (fun i ↦ (f i).actLeft a) l (𝓝 (m.actLeft a))) ∧
      (∀ (z : A.Obj) (b : A.Hom y z), Tendsto (fun i ↦ (f i).actRight b) l (𝓝 (m.actRight b))) := by
  rw [ultrastrongTopology_def, (kappaIdeal A).tendsto_relativeTopology_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun w a ↦ ?_, fun z b ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun w b ↦ ?_, fun z c ↦ ?_⟩⟩
  · let ka : A.multiplier.Hom w x := (kappa A).map a
    have hka : ∀ n : A.multiplier.Hom x y, A.multiplier.comp n ka =
        ((kappa A).map (n.actLeft a) : A.multiplier.Hom w y) := fun n ↦ comp_kappa_map A n a
    have h1 := (hL w ⟨ka, ⟨a, rfl⟩⟩).congr fun i ↦ hka (f i); rw [hka m] at h1
    exact (isometry_kappa_map A w y).tendsto_nhds_iff.mpr h1
  · let kb : A.multiplier.Hom y z := (kappa A).map b
    have hkb : ∀ n : A.multiplier.Hom x y, A.multiplier.comp kb n =
        ((kappa A).map (n.actRight b) : A.multiplier.Hom x z) := fun n ↦ kappa_map_comp A b n
    have h1 := (hR z ⟨kb, ⟨b, rfl⟩⟩).congr fun i ↦ hkb (f i); rw [hkb m] at h1
    exact (isometry_kappa_map A x z).tendsto_nhds_iff.mpr h1
  · obtain ⟨a, ha⟩ := b.2
    have hka : ∀ n : A.multiplier.Hom x y, A.multiplier.comp n b.1 =
        ((kappa A).map (n.actLeft a) : A.multiplier.Hom w y) :=
      fun n ↦ (congrArg (A.multiplier.comp n) ha.symm).trans (comp_kappa_map A n a)
    have h1 : Tendsto (fun i ↦ ((kappa A).map ((f i).actLeft a) : A.multiplier.Hom w y)) l
        (𝓝 ((kappa A).map (m.actLeft a) : A.multiplier.Hom w y)) :=
      (((kappa A).continuous_map w y).tendsto (m.actLeft a)).comp (hL w a)
    rw [← hka m] at h1; exact h1.congr fun i ↦ (hka (f i)).symm
  · obtain ⟨b, hb⟩ := c.2
    have hkb : ∀ n : A.multiplier.Hom x y, A.multiplier.comp c.1 n =
        ((kappa A).map (n.actRight b) : A.multiplier.Hom x z) :=
      fun n ↦ (congrArg (fun u ↦ A.multiplier.comp u n) hb.symm).trans (kappa_map_comp A b n)
    have h1 : Tendsto (fun i ↦ ((kappa A).map ((f i).actRight b) : A.multiplier.Hom x z)) l
        (𝓝 ((kappa A).map (m.actRight b) : A.multiplier.Hom x z)) :=
      (((kappa A).continuous_map x z).tendsto (m.actRight b)).comp (hR z b)
    rw [← hkb m] at h1; exact h1.congr fun i ↦ (hkb (f i)).symm

/-- Endomorphism characterization of ultrastrong convergence. -/
theorem tendsto_ultrastrong_iff_end {x y : A.Obj} {ι : Type*} {f : ι → A.multiplier.Hom x y}
    {l : Filter ι} {m : A.multiplier.Hom x y} :
    Tendsto f l (@nhds _ (A.ultrastrongTopology x y) m) ↔
      (∀ a : A.Hom x x, Tendsto (fun i ↦ (f i).left a) l (𝓝 (m.left a))) ∧
      (∀ b : A.Hom y y, Tendsto (fun i ↦ (f i).right b) l (𝓝 (m.right b))) := by
  rw [A.tendsto_ultrastrong_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun a ↦ by simpa using hL x a, fun b ↦ by simpa using hR y b⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun w a ↦ ?_, fun z b ↦ ?_⟩⟩
  · obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq a
    have h := (((A.compCLM (x := w) (y := x) (z := y)).flip t).continuous.tendsto
      (m.left s)).comp (hL s)
    rw [MultiplierHom.actLeft_comp, MultiplierHom.actLeft_eq_left]
    exact h.congr fun i ↦ by simp [MultiplierHom.actLeft_comp]
  · obtain ⟨v, u, -, -, rfl, -⟩ := A.exists_comp_right_eq b
    have h := ((A.compCLM (x := x) v).continuous.tendsto (m.right u)).comp (hR u)
    rw [MultiplierHom.actRight_comp, MultiplierHom.actRight_eq_right]
    exact h.congr fun i ↦ by simp [MultiplierHom.actRight_comp]

/-- Left composition with a fixed multiplier is ultrastrongly continuous. -/
theorem continuous_comp_left_ultrastrongTopology {x y z : A.Obj} (m : A.multiplier.Hom y z) :
    @Continuous (A.multiplier.Hom x y) (A.multiplier.Hom x z)
      (A.ultrastrongTopology x y) (A.ultrastrongTopology x z) (fun n ↦ A.multiplier.comp m n) :=
  (kappaIdeal A).continuous_comp_left_relativeTopology m
/-- Right composition with a fixed multiplier is ultrastrongly continuous. -/
theorem continuous_comp_right_ultrastrongTopology {w x y : A.Obj} (n : A.multiplier.Hom w x) :
    @Continuous (A.multiplier.Hom x y) (A.multiplier.Hom w y)
      (A.ultrastrongTopology x y) (A.ultrastrongTopology w y) (fun m ↦ A.multiplier.comp m n) :=
  (kappaIdeal A).continuous_comp_right_relativeTopology n
/-- The involution `starHom` on `A.multiplier` is ultrastrongly continuous. -/
theorem continuous_starHom_ultrastrongTopology (x y : A.Obj) :
    @Continuous (A.multiplier.Hom x y) (A.multiplier.Hom y x)
      (A.ultrastrongTopology x y) (A.ultrastrongTopology y x) A.multiplier.starHom :=
  (kappaIdeal A).continuous_starHom_relativeTopology x y

/-- Joint ultrastrong convergence of composition along eventually norm-bounded nets. -/
theorem tendsto_comp_ultrastrong_of_bdd {x y z : A.Obj} {ι : Type*}
    {f : ι → A.multiplier.Hom y z} {g : ι → A.multiplier.Hom x y} {l : Filter ι}
    {m₂ : A.multiplier.Hom y z} {m₁ : A.multiplier.Hom x y}
    (hf : Tendsto f l (@nhds _ (A.ultrastrongTopology y z) m₂))
    (hg : Tendsto g l (@nhds _ (A.ultrastrongTopology x y) m₁))
    (hf_bdd : ∃ K : ℝ, ∀ᶠ i in l, ‖f i‖ ≤ K) (hg_bdd : ∃ L : ℝ, ∀ᶠ i in l, ‖g i‖ ≤ L) :
    Tendsto (fun i ↦ A.multiplier.comp (f i) (g i)) l
      (@nhds _ (A.ultrastrongTopology x z) (A.multiplier.comp m₂ m₁)) := by
  obtain ⟨K, hK⟩ := hf_bdd; obtain ⟨L, hL⟩ := hg_bdd
  rw [A.tendsto_ultrastrong_iff_end]; refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have hg_a : Tendsto (fun i ↦ (g i).left a - m₁.left a) l (𝓝 0) := by
      simpa [tendsto_sub_nhds_zero_iff] using (A.tendsto_ultrastrong_iff_end.mp hg).1 a
    have h1 : Tendsto (fun i ↦ (f i).actLeft ((g i).left a - m₁.left a)) l (𝓝 0) :=
      squeeze_zero_norm'
        (by filter_upwards [hK] with i hi; exact (MultiplierHom.norm_actLeft_le _ _).trans
              (mul_le_mul_of_nonneg_right (hi.trans (le_max_left K 0)) (norm_nonneg _)))
        (by simpa using ((continuous_norm.tendsto 0).comp hg_a).const_mul (max K 0))
    simpa [MultiplierHom.comp_left, MultiplierHom.actLeft_sub, sub_add_cancel] using
      h1.add ((A.tendsto_ultrastrong_iff.mp hf).1 x (m₁.left a))
  · have hf_b : Tendsto (fun i ↦ (f i).right b - m₂.right b) l (𝓝 0) := by
      simpa [tendsto_sub_nhds_zero_iff] using (A.tendsto_ultrastrong_iff_end.mp hf).2 b
    have h1 : Tendsto (fun i ↦ (g i).actRight ((f i).right b - m₂.right b)) l (𝓝 0) :=
      squeeze_zero_norm'
        (by filter_upwards [hL] with i hi; exact (MultiplierHom.norm_actRight_le _ _).trans
              (mul_le_mul_of_nonneg_right (hi.trans (le_max_left L 0)) (norm_nonneg _)))
        (by simpa using ((continuous_norm.tendsto 0).comp hf_b).const_mul (max L 0))
    simpa [MultiplierHom.comp_right, MultiplierHom.actRight_sub, sub_add_cancel] using
      h1.add ((A.tendsto_ultrastrong_iff.mp hg).2 z (m₂.right b))

/-- Composition in `A.multiplier` is jointly ultrastrongly continuous on products of norm-bounded
closed balls. -/
theorem continuousOn_comp_ultrastrongTopology (x y z : A.Obj) (R₁ R₂ : ℝ) :
    @ContinuousOn (A.multiplier.Hom y z × A.multiplier.Hom x y) (A.multiplier.Hom x z)
      (@instTopologicalSpaceProd _ _ (A.ultrastrongTopology y z) (A.ultrastrongTopology x y))
      (A.ultrastrongTopology x z) (fun p ↦ A.multiplier.comp p.1 p.2)
      (Metric.closedBall (0 : A.multiplier.Hom y z) R₁ ×ˢ
        Metric.closedBall (0 : A.multiplier.Hom x y) R₂) := by
  let τ₁ := A.ultrastrongTopology y z; let τ₂ := A.ultrastrongTopology x y
  let τProd : TopologicalSpace (A.multiplier.Hom y z × A.multiplier.Hom x y) :=
    @instTopologicalSpaceProd _ _ τ₁ τ₂
  intro p _
  have hid : Tendsto id
      (@nhdsWithin _ τProd p (Metric.closedBall (0 : A.multiplier.Hom y z) R₁ ×ˢ
        Metric.closedBall (0 : A.multiplier.Hom x y) R₂)) (@nhds _ τProd p) :=
    tendsto_id.mono_left (@nhdsWithin_le_nhds _ τProd _ _)
  refine A.tendsto_comp_ultrastrong_of_bdd
    ((@continuous_fst _ _ τ₁ τ₂).tendsto p |>.comp hid)
    ((@continuous_snd _ _ τ₁ τ₂).tendsto p |>.comp hid) ⟨R₁, ?_⟩ ⟨R₂, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
  · filter_upwards [self_mem_nhdsWithin] with q hq
    simpa [Metric.mem_closedBall, dist_zero_right] using hq.2

/-- Along the canonical approximate unit of `A.Hom x x`, `κ(m.left e)` converges ultrastrongly to
`m`. -/
theorem tendsto_kappa_left_approxUnit_ultrastrong {x y : A.Obj} (m : A.multiplier.Hom x y) :
    Tendsto (fun e : A.Hom x x ↦ (kappa A).map (m.left e))
      (CStarAlgebra.approximateUnit (A.Hom x x)) (@nhds _ (A.ultrastrongTopology x y) m) := by
  have hl := (CStarAlgebra.increasingApproximateUnit (A.Hom x x)).toIsApproximateUnit
  exact (A.tendsto_ultrastrong_iff_end (x := x) (y := y)).mpr
    ⟨fun a ↦ ((m.left.continuous.tendsto a).comp (hl.tendsto_mul_right a)).congr
      fun e ↦ m.left_comp e a,
     fun b ↦ (A.tendsto_comp_approxUnit_right (m.right b) hl).congr fun e ↦ m.central e b⟩

/-- `A` (embedded via `kappa A`) is ultrastrongly dense in `A.multiplier`. -/
theorem dense_kappa_ultrastrong (x y : A.Obj) :
    @Dense _ (A.ultrastrongTopology x y) (Set.range (@(kappa A).map x y)) := by
  intro m; let _ : TopologicalSpace (A.multiplier.Hom x y) := A.ultrastrongTopology x y
  exact mem_closure_of_tendsto (A.tendsto_kappa_left_approxUnit_ultrastrong m)
    (Eventually.of_forall fun e ↦ ⟨m.left e, rfl⟩)

/-- Every approximate unit of `A.Hom x x` converges ultrastrongly via `kappa A` to
`A.multiplier.idObj x`. -/
theorem tendsto_kappa_approxUnit_idObj_ultrastrong {x : A.Obj} {l : Filter (A.Hom x x)}
    (hl : l.IsApproximateUnit) :
    Tendsto (fun e : A.Hom x x ↦ (kappa A).map e) l
      (@nhds _ (A.ultrastrongTopology x x) (A.multiplier.idObj x)) :=
  A.tendsto_ultrastrong_iff_end.mpr ⟨fun a ↦ hl.tendsto_mul_right a, fun b ↦ hl.tendsto_mul_left b⟩

end Ultrastrong

open scoped ZeroAtInfty

/-- Positive non-vacuity witness: on `ofCStarAlgebra ℂ`, the canonical embedding `kappa` is full
(surjective on hom-spaces) on nontrivial morphism spaces. -/
theorem kappa_isFull_ofCStarAlgebra_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (kappa (ofCStarAlgebra.{0, 0} ℂ)).IsFull :=
  ⟨inferInstanceAs (Nontrivial ℂ), kappa_isFull (ofCStarAlgebra.{0, 0} ℂ)⟩

/-- Negative non-vacuity witness: on `ofCStarAlgebra C₀(ℕ, ℂ)`, the canonical embedding `kappa` is
not full (the multiplier identity is not in the image of `kappa`), so `M(C₀(ℕ, ℂ))` strictly
extends `C₀(ℕ, ℂ)`. -/
theorem not_kappa_isFull_ofCStarAlgebra_zeroAtInfty_nat :
    Nontrivial ((ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Hom PUnit.unit PUnit.unit) ∧
      ¬ (kappa (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ))).IsFull := by
  have ⟨hnt, hnu⟩ := not_isUnital_ofCStarAlgebra_zeroAtInfty_nat
  exact ⟨hnt, (kappa_isFull_iff_isUnital _).not.mpr hnu⟩

end CStarCategory
