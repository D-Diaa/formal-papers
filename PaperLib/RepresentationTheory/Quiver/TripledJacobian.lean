module

public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import PaperLib.RepresentationTheory.Quiver.TripledPotential
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Homology.Ginzburg.LoopGrading

import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# Central Loop Sum, Preprojective Retraction, and Moduli Dimensions in the Tripled Jacobian Algebra

This module develops the algebraic core of the tripled Jacobian algebra
$\mathcal{P}_k(\widetilde{Q}, \widetilde{W}) =
\mathrm{JacobianAlgebra}\ k\ (\mathrm{tripledPotential}\ k\ Q)$
together with its preprojective embedding/retraction, Schur-lemma nilpotency vanishing on simple
and semisimple modules, and preprojective/doubled-stack dimension and codimension inequalities:

1. **Canonical central loop sum and preprojective retraction**:
   - `TauCeti.tripledLoopSum` ($\theta = \sum_{i \in Q_0} t_i$) and its quotient image
     `TauCeti.jacobianTripledLoopSum`, commutation with original and reverse arrows from the
     cyclic derivatives of `TauCeti.tripledPotential`, centrality
     `TauCeti.jacobianTripledLoopSum_mem_center`, and vertex-idempotent absorption
     `TauCeti.vertexIdempotent_mul_jacobianTripledLoopSum`.
   - The canonical `k`-algebra embedding `TauCeti.preprojectiveToTripledJacobian` from
     `preprojectiveAlgebra k Q` to `JacobianAlgebra k (tripledPotential k Q)` and zero-loop
     retraction `TauCeti.tripledJacobianZeroLoopRetraction`, proving
     `tripledJacobianZeroLoopRetraction_comp_preprojectiveToTripledJacobian = AlgHom.id`,
     injectivity, surjectivity, and vanishing on `jacobianTripledLoopSum`.
2. **Schur-lemma centrality and nilpotency vanishing on simple and semisimple modules**:
   - Over an algebraically closed field `k`, `jacobianTripledLoopSum k Q` acts by a unique scalar
     on every finite-dimensional simple `JacobianAlgebra k (tripledPotential k Q)`-module.
   - If `jacobianTripledLoopSum k Q` acts nilpotently on a finite-dimensional simple or semisimple
     module `M`, then both `jacobianTripledLoopSum k Q` and every adjoined loop `GinzburgHom.loop i`
     act as `0` on `M`.
3. **Doubled-stack and preprojective moduli dimension and codimension bounds**:
   - `TauCeti.doubledStackDim`, `TauCeti.preprojectiveModuliDim`, and `TauCeti.twoBlockCodim` built
     on `Quiver.doubledRepDim` and `Quiver.gaugeDim`.
   - Sharp lower bounds for `twoBlockCodim` and the moduli dimension gap
     `preprojectiveModuliDim Q (d₁ + d₂) - preprojectiveModuliDim Q d₁ -`
     `preprojectiveModuliDim Q d₂`, plus the sharpness counterexample
     `TauCeti.exists_twoBlockCodim_lt_two_mul_alpha` (`2 < 4` at `α = 2`).
4. **Domain-authentic `[Nontrivial]` witness over `ℚ`**:
   - Parametric evaluation homomorphism `TauCeti.oneLoopTripledJacobianToRat` and nonzero central
     witness `TauCeti.jacobianTripledLoopSum_oneLoop_ne_zero` killed by the zero-loop retraction.

## Main declarations

* `TauCeti.tripledLoopSum`, `TauCeti.jacobianTripledLoopSum`,
  `TauCeti.jacobianTripledLoopSum_mem_center`,
  `TauCeti.vertexIdempotent_mul_jacobianTripledLoopSum`,
  `TauCeti.preprojectiveToTripledJacobian`, `TauCeti.tripledJacobianZeroLoopRetraction`,
  `TauCeti.tripledJacobianZeroLoopRetraction_comp_preprojectiveToTripledJacobian`,
  `TauCeti.preprojectiveToTripledJacobian_injective`,
  `TauCeti.tripledJacobianZeroLoopRetraction_surjective`,
  `TauCeti.tripledJacobianZeroLoopRetraction_jacobianTripledLoopSum`.
* `TauCeti.existsUnique_smul_jacobianTripledLoopSum_of_isSimpleModule`,
  `TauCeti.jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSimpleModule`,
  `TauCeti.jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSemisimpleModule`,
  `TauCeti.loop_smul_eq_zero_of_isNilpotent_of_isSemisimpleModule`.
* `TauCeti.doubledStackDim`, `TauCeti.preprojectiveModuliDim`, `TauCeti.twoBlockCodim`,
  `TauCeti.preprojectiveModuliDim_eq_two_add_sum`, `TauCeti.le_twoBlockCodim`,
  `TauCeti.two_le_twoBlockCodim`, `TauCeti.preprojectiveModuliDim_add_sub_sub`,
  `TauCeti.le_preprojectiveModuliDim_add_sub_sub`, `TauCeti.exists_twoBlockCodim_lt_two_mul_alpha`.
* `TauCeti.oneLoopTripledJacobianToRat`, `TauCeti.oneLoopTripledJacobianToRat_pow`,
  `TauCeti.jacobianTripledLoopSum_oneLoop_ne_zero`.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra
open scoped BigOperators

universe u v w t

/-! ### 1. Canonical central loop sum and preprojective retraction -/

section CentralLoopSum

variable (k : Type u) [CommRing k] (Q : Type v) [Quiver.{w} Q] [Fintype Q]

/-- The **tripled loop sum** $\theta = \sum_{i \in Q_0} t_i \in k\widetilde{Q}$ summing the
adjoined vertex loops in the Ginzburg path algebra. -/
@[expose] noncomputable def tripledLoopSum : pathAlgebra k (GinzburgQuiver Q) :=
  ∑ i : Q, ofArrow (GinzburgHom.loop i)

/-- Definitional expansion of `TauCeti.tripledLoopSum`. -/
theorem tripledLoopSum_def :
    tripledLoopSum k Q = ∑ i : Q, ofArrow (GinzburgHom.loop i) := rfl

private theorem vertexIdempotent_mul_tripledLoopSum (i : GinzburgQuiver Q) :
    vertexIdempotent (Q := GinzburgQuiver Q) k i * tripledLoopSum k Q =
      ofArrow (Q := GinzburgQuiver Q) (a := i) (b := i) (GinzburgHom.loop (Q := Q) i) := by
  classical
  change vertexIdempotent (Q := GinzburgQuiver Q) k i *
      (∑ v : GinzburgQuiver Q,
        ofArrow (Q := GinzburgQuiver Q) (a := v) (b := v) (GinzburgHom.loop (Q := Q) v)) =
    ofArrow (Q := GinzburgQuiver Q) (a := i) (b := i) (GinzburgHom.loop (Q := Q) i)
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact vertexIdempotent_mul_ofArrow_self (Q := GinzburgQuiver Q) _
  · intro v _ hv; rw [ofArrow_eq_ofPath, vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hv)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem tripledLoopSum_mul_vertexIdempotent (i : GinzburgQuiver Q) :
    tripledLoopSum k Q * vertexIdempotent (Q := GinzburgQuiver Q) k i =
      ofArrow (Q := GinzburgQuiver Q) (a := i) (b := i) (GinzburgHom.loop (Q := Q) i) := by
  classical
  change (∑ v : GinzburgQuiver Q,
        ofArrow (Q := GinzburgQuiver Q) (a := v) (b := v) (GinzburgHom.loop (Q := Q) v)) *
      vertexIdempotent (Q := GinzburgQuiver Q) k i =
    ofArrow (Q := GinzburgQuiver Q) (a := i) (b := i) (GinzburgHom.loop (Q := Q) i)
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · exact ofArrow_mul_vertexIdempotent_self (Q := GinzburgQuiver Q) _
  · intro v _ hv; rw [ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hv)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The **canonical central loop sum** $\theta \in \mathcal{P}_k(\widetilde{Q}, \widetilde{W})$
defined as the image of `tripledLoopSum k Q` in the tripled Jacobian algebra. -/
@[expose] noncomputable def jacobianTripledLoopSum : JacobianAlgebra k (tripledPotential k Q) :=
  mkJacobianAlgHom k (tripledPotential k Q) (tripledLoopSum k Q)

/-- Definitional formula for `TauCeti.jacobianTripledLoopSum`. -/
theorem jacobianTripledLoopSum_def :
    jacobianTripledLoopSum k Q =
      mkJacobianAlgHom k (tripledPotential k Q) (tripledLoopSum k Q) := rfl

variable {k Q}

/-- In `JacobianAlgebra k (tripledPotential k Q)`, an adjoined vertex loop commutes across every
original arrow `ι(a)` (`a : i ⟶ j`) according to $t_j \, \iota(a) = \iota(a) \, t_i$. -/
theorem mkJacobianAlgHom_loop_mul_double_inl {i j : Q} (a : i ⟶ j) :
    mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop j)) *
        mkJacobianAlgHom k (tripledPotential k Q)
          (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)) =
      mkJacobianAlgHom k (tripledPotential k Q)
          (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)) *
        mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) := by
  have h := mkJacobianAlgHom_cyclicDerivative k (tripledPotential k Q)
    (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)
  rw [cyclicDerivative_double_inr_tripledPotential, map_sub, map_mul, map_mul, sub_eq_zero] at h
  exact h

/-- In `JacobianAlgebra k (tripledPotential k Q)`, an adjoined vertex loop commutes across every
formal reverse arrow `ι*(a)` (`a : i ⟶ j`) according to
$\iota^*(a) \, t_j = t_i \, \iota^*(a)$. -/
theorem mkJacobianAlgHom_double_inr_mul_loop {i j : Q} (a : i ⟶ j) :
    mkJacobianAlgHom k (tripledPotential k Q)
          (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)) *
        mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop j)) =
      mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) *
        mkJacobianAlgHom k (tripledPotential k Q)
          (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)) := by
  have h := mkJacobianAlgHom_cyclicDerivative k (tripledPotential k Q)
    (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)
  rw [cyclicDerivative_double_inl_tripledPotential, map_sub, map_mul, map_mul, sub_eq_zero] at h
  exact h

variable (k Q)

/-- Multiplying `jacobianTripledLoopSum k Q` on the left by the vertex idempotent at `i`
isolates the class of the vertex loop `GinzburgHom.loop i`. -/
@[simp, grind =]
theorem vertexIdempotent_mul_jacobianTripledLoopSum (i : Q) :
    mkJacobianAlgHom k (tripledPotential k Q)
          (vertexIdempotent (Q := GinzburgQuiver Q) k (i : GinzburgQuiver Q)) *
        jacobianTripledLoopSum k Q =
      mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) := by
  rw [jacobianTripledLoopSum_def, ← map_mul,
    vertexIdempotent_mul_tripledLoopSum k Q (i : GinzburgQuiver Q)]

/-- Multiplying `jacobianTripledLoopSum k Q` on the right by the vertex idempotent at `i`
isolates the class of the vertex loop `GinzburgHom.loop i`. -/
@[simp, grind =]
theorem jacobianTripledLoopSum_mul_vertexIdempotent (i : Q) :
    jacobianTripledLoopSum k Q *
        mkJacobianAlgHom k (tripledPotential k Q)
          (vertexIdempotent (Q := GinzburgQuiver Q) k (i : GinzburgQuiver Q)) =
      mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) := by
  rw [jacobianTripledLoopSum_def, ← map_mul,
    tripledLoopSum_mul_vertexIdempotent k Q (i : GinzburgQuiver Q)]

private theorem commute_jacobianTripledLoopSum_ofArrow {x y : GinzburgQuiver Q} (e : x ⟶ y) :
    Commute (mkJacobianAlgHom k (tripledPotential k Q) (ofArrow e))
      (jacobianTripledLoopSum k Q) := by
  change mkJacobianAlgHom k (tripledPotential k Q) (ofArrow e) * jacobianTripledLoopSum k Q =
    jacobianTripledLoopSum k Q * mkJacobianAlgHom k (tripledPotential k Q) (ofArrow e)
  have hl : (ofArrow e : pathAlgebra k (GinzburgQuiver Q)) * tripledLoopSum k Q =
      ofArrow e * ofArrow (Q := GinzburgQuiver Q) (a := x) (b := x)
        (GinzburgHom.loop (Q := Q) x) := by
    nth_rw 1 [← ofArrow_mul_vertexIdempotent_self (Q := GinzburgQuiver Q) e]
    rw [mul_assoc, vertexIdempotent_mul_tripledLoopSum]
  have hr : tripledLoopSum k Q * (ofArrow e : pathAlgebra k (GinzburgQuiver Q)) =
      ofArrow (Q := GinzburgQuiver Q) (a := y) (b := y) (GinzburgHom.loop (Q := Q) y) *
        ofArrow e := by
    nth_rw 1 [← vertexIdempotent_mul_ofArrow_self (Q := GinzburgQuiver Q) e]
    rw [← mul_assoc, tripledLoopSum_mul_vertexIdempotent]
  rw [jacobianTripledLoopSum_def, ← map_mul, ← map_mul, hl, hr, map_mul, map_mul]
  induction e using GinzburgQuiver.hom_induction with
  | double a =>
      rcases a with a | a
      · exact (mkJacobianAlgHom_loop_mul_double_inl a).symm
      · exact mkJacobianAlgHom_double_inr_mul_loop a
  | loop v => rfl

/-- **Centrality of the tripled loop sum**: `jacobianTripledLoopSum k Q` lies in the center of
`JacobianAlgebra k (tripledPotential k Q)`. -/
theorem jacobianTripledLoopSum_mem_center :
    jacobianTripledLoopSum k Q ∈ Subring.center (JacobianAlgebra k (tripledPotential k Q)) := by
  rw [Subring.mem_center_iff]
  intro z
  obtain ⟨f, rfl⟩ := mkJacobianAlgHom_surjective k (tripledPotential k Q) z
  induction f using PathAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
  | single p c =>
      obtain ⟨a, b, q⟩ := p
      rw [single_eq_smul_ofPath, map_smul, smul_mul_assoc, mul_smul_comm]; congr 1
      induction q with
      | nil =>
          let a₀ : Q := a
          change mkJacobianAlgHom k (tripledPotential k Q)
                (ofPath (Q := GinzburgQuiver Q) ⟨a, a, _root_.Quiver.Path.nil⟩) *
              jacobianTripledLoopSum k Q =
            jacobianTripledLoopSum k Q *
              mkJacobianAlgHom k (tripledPotential k Q)
                (ofPath (Q := GinzburgQuiver Q) ⟨a, a, _root_.Quiver.Path.nil⟩)
          rw [← vertexIdempotent_eq_ofPath (k := k) (Q := GinzburgQuiver Q)]
          exact (vertexIdempotent_mul_jacobianTripledLoopSum k Q a₀).trans
            (jacobianTripledLoopSum_mul_vertexIdempotent k Q a₀).symm
      | cons q e ih =>
          rw [← ofArrow_mul_ofPath, map_mul]
          have he : Commute (jacobianTripledLoopSum k Q)
              (mkJacobianAlgHom k (tripledPotential k Q) (ofArrow e)) :=
            (commute_jacobianTripledLoopSum_ofArrow k Q e).symm
          have hq : Commute (jacobianTripledLoopSum k Q)
              (mkJacobianAlgHom k (tripledPotential k Q) (ofPath ⟨_, _, q⟩)) := ih.symm
          exact (he.mul_right hq).symm

/-- Canonical `k`-algebra homomorphism from `preprojectiveAlgebra k Q` to
`JacobianAlgebra k (tripledPotential k Q)` induced by `ginzburgMap k`. -/
@[expose] noncomputable def preprojectiveToTripledJacobian :
    preprojectiveAlgebra k Q →ₐ[k] JacobianAlgebra k (tripledPotential k Q) :=
  preprojectiveLiftOfForallLocalPreprojectiveRelator
    ((mkJacobianAlgHom k (tripledPotential k Q)).comp (ginzburgMap k)) fun v ↦ by
      rw [AlgHom.comp_apply, ← cyclicDerivative_loop_tripledPotential k v]
      exact mkJacobianAlgHom_cyclicDerivative k (tripledPotential k Q)
        (i := (v : GinzburgQuiver Q)) (j := (v : GinzburgQuiver Q)) (GinzburgHom.loop (Q := Q) v)

/-- Evaluation of `preprojectiveToTripledJacobian` on a class `preprojectiveMk k Q x`. -/
@[simp, grind =]
theorem preprojectiveToTripledJacobian_preprojectiveMk (x : pathAlgebra k (Symmetrify Q)) :
    preprojectiveToTripledJacobian k Q (preprojectiveMk k Q x) =
      mkJacobianAlgHom k (tripledPotential k Q) (ginzburgMap k x) :=
  preprojectiveLiftOfForallLocalPreprojectiveRelator_preprojectiveMk _ _ x

/-- Canonical `k`-algebra retraction from `JacobianAlgebra k (tripledPotential k Q)` onto
`preprojectiveAlgebra k Q` sending every adjoined loop `GinzburgHom.loop i` to `0` and every
doubled arrow `GinzburgHom.double e` to its preprojective generator. -/
@[expose] noncomputable def tripledJacobianZeroLoopRetraction :
    JacobianAlgebra k (tripledPotential k Q) →ₐ[k] preprojectiveAlgebra k Q :=
  liftJacobianAlgHom k ((preprojectiveMk k Q).comp (ginzburgRetraction k)) fun i j e ↦ by
    rw [AlgHom.comp_apply]
    induction e using GinzburgQuiver.hom_induction with
    | double a =>
        rcases a with a | a
        · simp only [cyclicDerivative_double_inl_tripledPotential, map_sub, map_mul]
          rw [ginzburgRetraction_ofArrow_loop, ginzburgRetraction_ofArrow_loop, map_zero,
            mul_zero, zero_mul, sub_self]
        · simp only [cyclicDerivative_double_inr_tripledPotential, map_sub, map_mul]
          rw [ginzburgRetraction_ofArrow_loop, ginzburgRetraction_ofArrow_loop, map_zero,
            zero_mul, mul_zero, sub_self]
    | loop v =>
        rw [cyclicDerivative_loop_tripledPotential, ginzburgRetraction_ginzburgMap,
          preprojectiveMk_localPreprojectiveRelator]

/-- Evaluation of `tripledJacobianZeroLoopRetraction` on a class `mkJacobianAlgHom ... x`. -/
@[simp, grind =]
theorem tripledJacobianZeroLoopRetraction_mkJacobianAlgHom
    (x : pathAlgebra k (GinzburgQuiver Q)) :
    tripledJacobianZeroLoopRetraction k Q (mkJacobianAlgHom k (tripledPotential k Q) x) =
      preprojectiveMk k Q (ginzburgRetraction k x) :=
  liftJacobianAlgHom_mkJacobianAlgHom k _ _ x

/-- **Retraction identity**: composing `tripledJacobianZeroLoopRetraction k Q` after
`preprojectiveToTripledJacobian k Q` equals the identity on `preprojectiveAlgebra k Q`. -/
@[simp, grind =]
theorem tripledJacobianZeroLoopRetraction_comp_preprojectiveToTripledJacobian :
    (tripledJacobianZeroLoopRetraction k Q).comp (preprojectiveToTripledJacobian k Q) =
      AlgHom.id k (preprojectiveAlgebra k Q) := by
  refine AlgHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := preprojectiveMk_surjective k Q y; simp

/-- Pointwise left-inverse law for `tripledJacobianZeroLoopRetraction` and
`preprojectiveToTripledJacobian`. -/
@[simp, grind =]
theorem tripledJacobianZeroLoopRetraction_preprojectiveToTripledJacobian
    (y : preprojectiveAlgebra k Q) :
    tripledJacobianZeroLoopRetraction k Q (preprojectiveToTripledJacobian k Q y) = y := by
  rw [← AlgHom.comp_apply, tripledJacobianZeroLoopRetraction_comp_preprojectiveToTripledJacobian,
    AlgHom.id_apply]

/-- The canonical algebra map `preprojectiveToTripledJacobian k Q` is injective. -/
theorem preprojectiveToTripledJacobian_injective :
    Function.Injective (preprojectiveToTripledJacobian k Q) :=
  Function.LeftInverse.injective
    (tripledJacobianZeroLoopRetraction_preprojectiveToTripledJacobian k Q)

/-- The zero-loop retraction `tripledJacobianZeroLoopRetraction k Q` is surjective. -/
theorem tripledJacobianZeroLoopRetraction_surjective :
    Function.Surjective (tripledJacobianZeroLoopRetraction k Q) :=
  Function.RightInverse.surjective
    (tripledJacobianZeroLoopRetraction_preprojectiveToTripledJacobian k Q)

/-- The zero-loop retraction annihilates the central loop sum `jacobianTripledLoopSum k Q`. -/
@[simp, grind =]
theorem tripledJacobianZeroLoopRetraction_jacobianTripledLoopSum :
    tripledJacobianZeroLoopRetraction k Q (jacobianTripledLoopSum k Q) = 0 := by
  rw [jacobianTripledLoopSum_def, tripledJacobianZeroLoopRetraction_mkJacobianAlgHom,
    tripledLoopSum_def, map_sum]; simp

end CentralLoopSum

/-! ### 2. Schur-lemma centrality and nilpotency vanishing on simple/semisimple modules -/

section SchurNilpotentVanishing

private theorem center_smul_k_smul {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (θ : A) (hθ : θ ∈ Subring.center A) (a : A) (m : M) :
    θ • (a • m) = a • (θ • m) := by
  rw [← mul_smul, (Subring.mem_center_iff.mp hθ a).symm, mul_smul]

private theorem existsUnique_smul_of_mem_center_of_isSimpleModule
    {k A M : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Module.Finite k M] [IsSimpleModule A M]
    (θ : A) (hθ : θ ∈ Subring.center A) :
    ∃! c : k, ∀ m : M, θ • m = c • m := by
  let f : Module.End k M :=
    { toFun := fun m ↦ θ • m
      map_add' := fun m₁ m₂ ↦ smul_add θ m₁ m₂
      map_smul' := fun c m ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (R := k) A c m, center_smul_k_smul θ hθ (algebraMap k A c) m,
          algebraMap_smul (R := k) A c (θ • m)] }
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv_mem : f v = c • v := hv.apply_eq_smul
  have hv_ne : v ≠ 0 := hv.2
  have hcent_c : algebraMap k A c ∈ Subring.center A :=
    Subring.mem_center_iff.mpr fun x ↦ (Algebra.commutes c x).symm
  let g : M →ₗ[A] M :=
    { toFun := fun m ↦ θ • m - c • m
      map_add' := fun m₁ m₂ ↦ by simp only [smul_add]; abel
      map_smul' := fun a m ↦ by
        simp only [RingHom.id_apply, smul_sub]
        rw [center_smul_k_smul θ hθ a m, ← algebraMap_smul (R := k) A c (a • m),
          ← algebraMap_smul (R := k) A c m, center_smul_k_smul (algebraMap k A c) hcent_c a m] }
  have hg_zero : g = 0 := by
    rcases LinearMap.injective_or_eq_zero g with hinj | hzero
    · exfalso; apply hv_ne; apply hinj
      change θ • v - c • v = θ • 0 - c • 0
      simp only [smul_zero, sub_self]
      exact sub_eq_zero.mpr hv_mem
    · exact hzero
  refine ⟨c, fun m ↦ sub_eq_zero.mp (LinearMap.congr_fun hg_zero m), fun c' hc' ↦ ?_⟩
  have hsub : (c' - c) • v = 0 := by
    rw [sub_smul, ← hc' v, ← sub_eq_zero.mp (LinearMap.congr_fun hg_zero v), sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)

private theorem pow_smul_eq_pow_smul {k A M : Type*} [CommRing k] [Ring A]
    [AddCommGroup M] [Module k M] [Module A M]
    (θ : A) (c : k) (hc : ∀ m : M, θ • m = c • m) (n : ℕ) (m : M) :
    (θ ^ n) • m = (c ^ n) • m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, hc, smul_smul, mul_comm, ← pow_succ]

variable {k : Type u} {Q : Type v} [Field k] [IsAlgClosed k] [Quiver.{w} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- **Schur-lemma scalar action of `jacobianTripledLoopSum`**: over an algebraically closed field
`k`, on every finite-dimensional simple `JacobianAlgebra k (tripledPotential k Q)`-module `M`,
`jacobianTripledLoopSum k Q` acts as multiplication by a unique scalar `c : k`. -/
theorem existsUnique_smul_jacobianTripledLoopSum_of_isSimpleModule
    {M : Type t} [AddCommGroup M] [Module k M]
    [Module (JacobianAlgebra k (tripledPotential k Q)) M]
    [IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) M]
    [Module.Finite k M] [IsSimpleModule (JacobianAlgebra k (tripledPotential k Q)) M] :
    ∃! c : k, ∀ m : M, jacobianTripledLoopSum k Q • m = c • m :=
  existsUnique_smul_of_mem_center_of_isSimpleModule (jacobianTripledLoopSum k Q)
    (jacobianTripledLoopSum_mem_center k Q)

/-- **Nilpotent vanishing on simple modules**: if `jacobianTripledLoopSum k Q` acts nilpotently on
a finite-dimensional simple `JacobianAlgebra k (tripledPotential k Q)`-module `M` over an
algebraically closed field `k`, then `jacobianTripledLoopSum k Q` acts as `0` on `M`. -/
theorem jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSimpleModule
    {M : Type t} [AddCommGroup M] [Module k M]
    [Module (JacobianAlgebra k (tripledPotential k Q)) M]
    [IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) M]
    [Module.Finite k M] [IsSimpleModule (JacobianAlgebra k (tripledPotential k Q)) M]
    (hnil : ∃ n : ℕ, ∀ m : M, (jacobianTripledLoopSum k Q ^ n) • m = 0) :
    ∀ m : M, jacobianTripledLoopSum k Q • m = 0 := by
  obtain ⟨c, hc, _⟩ := existsUnique_smul_jacobianTripledLoopSum_of_isSimpleModule (k := k) (Q := Q)
    (M := M)
  obtain ⟨n, hn⟩ := hnil
  have : Nontrivial M := IsSimpleModule.nontrivial (JacobianAlgebra k (tripledPotential k Q)) M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hcv : (c ^ n) • v = 0 := by
    rw [← pow_smul_eq_pow_smul (jacobianTripledLoopSum k Q) c hc n v, hn v]
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcv).resolve_right hv)
  intro m; rw [hc m, hc0, zero_smul]

/-- Every adjoined loop `GinzburgHom.loop i` acts as `0` on a finite-dimensional simple
`JacobianAlgebra k (tripledPotential k Q)`-module over an algebraically closed field `k` whenever
`jacobianTripledLoopSum k Q` acts nilpotently. -/
theorem loop_smul_eq_zero_of_isNilpotent_of_isSimpleModule
    {M : Type t} [AddCommGroup M] [Module k M]
    [Module (JacobianAlgebra k (tripledPotential k Q)) M]
    [IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) M]
    [Module.Finite k M] [IsSimpleModule (JacobianAlgebra k (tripledPotential k Q)) M]
    (hnil : ∃ n : ℕ, ∀ m : M, (jacobianTripledLoopSum k Q ^ n) • m = 0)
    (i : Q) (m : M) :
    mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) • m = 0 := by
  rw [← vertexIdempotent_mul_jacobianTripledLoopSum, mul_smul,
    jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSimpleModule hnil m, smul_zero]

/-- **Nilpotent vanishing on semisimple modules
(`\label{thm:quiv-tripled-jacobian-nilpotent-schur}`)**: if `jacobianTripledLoopSum k Q` acts
nilpotently on a finite-dimensional semisimple `JacobianAlgebra k (tripledPotential k Q)`-module
`M` over an algebraically closed field `k`, then `jacobianTripledLoopSum k Q` acts as `0` on `M`. -/
theorem jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSemisimpleModule
    {M : Type t} [AddCommGroup M] [Module k M]
    [Module (JacobianAlgebra k (tripledPotential k Q)) M]
    [IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) M]
    [Module.Finite k M] [IsSemisimpleModule (JacobianAlgebra k (tripledPotential k Q)) M]
    (hnil : ∃ n : ℕ, ∀ m : M, (jacobianTripledLoopSum k Q ^ n) • m = 0) :
    ∀ m : M, jacobianTripledLoopSum k Q • m = 0 := by
  obtain ⟨n, hn⟩ := hnil
  let θMap : M →ₗ[JacobianAlgebra k (tripledPotential k Q)] M :=
    { toFun := fun m ↦ jacobianTripledLoopSum k Q • m
      map_add' := fun m₁ m₂ ↦ smul_add _ m₁ m₂
      map_smul' := fun a m ↦
        center_smul_k_smul (jacobianTripledLoopSum k Q)
          (jacobianTripledLoopSum_mem_center k Q) a m }
  have hS : ∀ (S : Submodule (JacobianAlgebra k (tripledPotential k Q)) M),
      IsSimpleModule (JacobianAlgebra k (tripledPotential k Q)) S → S ≤ LinearMap.ker θMap := by
    intro S _ x hx
    let _ : Module k S :=
      { smul := fun c y ↦ ⟨c • y.1, by
          rw [← algebraMap_smul (R := k) (JacobianAlgebra k (tripledPotential k Q)) c y.1]
          exact S.smul_mem _ y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul k y.1)
        mul_smul := fun c₁ c₂ y ↦ Subtype.ext (mul_smul c₁ c₂ y.1)
        smul_zero := fun c ↦ Subtype.ext (smul_zero c)
        smul_add := fun c y₁ y₂ ↦ Subtype.ext (smul_add c y₁.1 y₂.1)
        add_smul := fun c₁ c₂ y ↦ Subtype.ext (add_smul c₁ c₂ y.1)
        zero_smul := fun y ↦ Subtype.ext (zero_smul k y.1) }
    have : IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) S :=
      IsScalarTower.of_algebraMap_smul fun c y ↦
        Subtype.ext (algebraMap_smul (R := k) _ c y.1)
    have : Module.Finite k S := Module.Finite.of_injective
      ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        S →ₗ[k] M) Subtype.val_injective
    exact congrArg Subtype.val <|
      jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSimpleModule
        (k := k) (Q := Q) (M := S) ⟨n, fun y ↦ Subtype.ext (hn y.1)⟩ ⟨x, hx⟩
  have htop : (⊤ : Submodule (JacobianAlgebra k (tripledPotential k Q)) M) ≤ LinearMap.ker θMap :=
    (IsSemisimpleModule.sSup_simples_eq_top (JacobianAlgebra k (tripledPotential k Q)) M).symm ▸
      sSup_le hS
  exact fun m ↦ htop trivial

/-- Every adjoined loop `GinzburgHom.loop i` acts as `0` on a finite-dimensional semisimple
`JacobianAlgebra k (tripledPotential k Q)`-module over an algebraically closed field `k` whenever
`jacobianTripledLoopSum k Q` acts nilpotently. -/
theorem loop_smul_eq_zero_of_isNilpotent_of_isSemisimpleModule
    {M : Type t} [AddCommGroup M] [Module k M]
    [Module (JacobianAlgebra k (tripledPotential k Q)) M]
    [IsScalarTower k (JacobianAlgebra k (tripledPotential k Q)) M]
    [Module.Finite k M] [IsSemisimpleModule (JacobianAlgebra k (tripledPotential k Q)) M]
    (hnil : ∃ n : ℕ, ∀ m : M, (jacobianTripledLoopSum k Q ^ n) • m = 0)
    (i : Q) (m : M) :
    mkJacobianAlgHom k (tripledPotential k Q) (ofArrow (GinzburgHom.loop i)) • m = 0 := by
  rw [← vertexIdempotent_mul_jacobianTripledLoopSum, mul_smul,
    jacobianTripledLoopSum_smul_eq_zero_of_isNilpotent_of_isSemisimpleModule hnil m, smul_zero]

end SchurNilpotentVanishing

end TauCeti

/-! ### 3. Preprojective & doubled-stack dimension and codimension formulas -/

namespace TauCeti

open _root_.Quiver
open scoped BigOperators

universe v' w'

section Dimensions

variable (Q : Type v') [Quiver.{w'} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Expected dimension
$\dim \mathscr{Y}(d) = \dim \mathrm{Rep}(\overline{Q}, d) - \dim \mathrm{GL}(d)$
of the doubled quiver representation stack at dimension vector `d : Q → ℕ`. -/
@[expose] def doubledStackDim (d : Q → ℕ) : ℤ :=
  _root_.Quiver.doubledRepDim Q (fun i ↦ (d i : ℤ)) 0 -
    _root_.Quiver.gaugeDim Q (fun i ↦ (d i : ℤ))

/-- Definitional formula for `TauCeti.doubledStackDim`. -/
theorem doubledStackDim_def (d : Q → ℕ) :
    doubledStackDim Q d =
      _root_.Quiver.doubledRepDim Q (fun i ↦ (d i : ℤ)) 0 -
        _root_.Quiver.gaugeDim Q (fun i ↦ (d i : ℤ)) := rfl

/-- Dimension $\dim P(d) = \dim \mathrm{Rep}(\overline{Q}, d) - 2 \dim \mathrm{GL}(d) + 2$ of
the good moduli space of the tripled/preprojective stack at dimension vector `d : Q → ℕ`. -/
@[expose] def preprojectiveModuliDim (d : Q → ℕ) : ℤ :=
  _root_.Quiver.doubledRepDim Q (fun i ↦ (d i : ℤ)) 0 -
    2 * _root_.Quiver.gaugeDim Q (fun i ↦ (d i : ℤ)) + 2

/-- Definitional formula for `TauCeti.preprojectiveModuliDim`. -/
theorem preprojectiveModuliDim_def (d : Q → ℕ) :
    preprojectiveModuliDim Q d =
      _root_.Quiver.doubledRepDim Q (fun i ↦ (d i : ℤ)) 0 -
        2 * _root_.Quiver.gaugeDim Q (fun i ↦ (d i : ℤ)) + 2 := rfl

variable [DecidableEq Q]

/-- Two-block off-diagonal codimension
$\sum_{a, b \in Q_0} d_1(a) d_2(b) \alpha_{a,b} + \sum_{a \in Q_0} d_1(a) d_2(a)$
for `d₁, d₂ : Q → ℕ`, where $\alpha_{a,b} = |a \to b| + |b \to a| - 2\delta_{a,b}$. -/
@[expose] def twoBlockCodim (d₁ d₂ : Q → ℕ) : ℤ :=
  ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) *
      ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) +
    ∑ a : Q, (d₁ a : ℤ) * (d₂ a : ℤ)

/-- Definitional formula for `TauCeti.twoBlockCodim`. -/
theorem twoBlockCodim_def (d₁ d₂ : Q → ℕ) :
    twoBlockCodim Q d₁ d₂ =
      ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) *
          ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) +
        ∑ a : Q, (d₁ a : ℤ) * (d₂ a : ℤ) := rfl

/-- **Moduli dimension expansion**:
$\dim P(d) = 2 + \sum_{a, b \in Q_0} d_a d_b (|a \to b| + |b \to a| - 2\delta_{a,b})$. -/
theorem preprojectiveModuliDim_eq_two_add_sum (d : Q → ℕ) :
    preprojectiveModuliDim Q d =
      2 + ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) := by
  rw [preprojectiveModuliDim_def, _root_.Quiver.doubledRepDim_apply,
    _root_.Quiver.repSpaceDim_apply, _root_.Quiver.framingPairing_apply,
    _root_.Quiver.gaugeDim_apply]
  have hfram : (∑ i : Q, (d i : ℤ) * (0 : Q → ℤ) i) = 0 := by simp
  have hdouble :
      2 * ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * ((d a : ℤ) * (d b : ℤ)) =
        ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) *
          ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ)) := by
    have h1 : (∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * ((d a : ℤ) * (d b : ℤ))) =
        ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) * (Fintype.card (a ⟶ b) : ℤ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * ((d a : ℤ) * (d b : ℤ))) =
        ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) * (Fintype.card (b ⟶ a) : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [two_mul]; nth_rw 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_add_distrib).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hgauge : 2 * ∑ i : Q, (d i : ℤ) * (d i : ℤ) =
      ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) * (if a = b then (2 : ℤ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsub : (∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ))) -
      (∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) * (if a = b then (2 : ℤ) else 0)) =
      ∑ a : Q, ∑ b : Q, (d a : ℤ) * (d b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfram, add_zero, hdouble, hgauge, hsub]; ring

variable {Q}

/-- **Sharp two-block codimension lower bound**: if
$\alpha \le |a \to b| + |b \to a| - 2\delta_{a,b}$ for all vertices `a, b`, then
$\mathrm{twoBlockCodim}\ Q\ d_1\ d_2 \ge (\sum_a d_1(a)) (\sum_b d_2(b)) \alpha$. -/
theorem le_twoBlockCodim {α : ℤ}
    (hα : ∀ a b : Q,
      α ≤ (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)
    (d₁ d₂ : Q → ℕ) :
    (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α ≤ twoBlockCodim Q d₁ d₂ := by
  rw [twoBlockCodim_def]
  have hdiag : (0 : ℤ) ≤ ∑ a : Q, (d₁ a : ℤ) * (d₂ a : ℤ) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heq : (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α =
      ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) * α := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hmain : ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) * α ≤
      ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (hα a b) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith

/-- Corollary of `le_twoBlockCodim`: when `2 ≤ α` and both `d₁, d₂` are nonzero,
`2 ≤ twoBlockCodim Q d₁ d₂`. -/
theorem two_le_twoBlockCodim {α : ℤ} (hα2 : 2 ≤ α)
    (hα : ∀ a b : Q,
      α ≤ (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)
    {d₁ d₂ : Q → ℕ} (hd₁ : 0 < ∑ a : Q, d₁ a) (hd₂ : 0 < ∑ a : Q, d₂ a) :
    2 ≤ twoBlockCodim Q d₁ d₂ := by
  have hs₁ : (1 : ℤ) ≤ ∑ a : Q, (d₁ a : ℤ) := by exact_mod_cast hd₁
  have hs₂ : (1 : ℤ) ≤ ∑ a : Q, (d₂ a : ℤ) := by exact_mod_cast hd₂
  have hs12 : (1 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) * ∑ b : Q, (d₂ b : ℤ) := by nlinarith
  have h1 : (2 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α := by nlinarith
  exact h1.trans (le_twoBlockCodim hα d₁ d₂)

/-- **Moduli dimension gap identity**:
$\dim P(d_1 + d_2) - \dim P(d_1) - \dim P(d_2) =
-2 + \sum_{a, b} (d_1(a) d_2(b) + d_1(b) d_2(a)) \alpha_{a,b}$. -/
theorem preprojectiveModuliDim_add_sub_sub (d₁ d₂ : Q → ℕ) :
    preprojectiveModuliDim Q (d₁ + d₂) - preprojectiveModuliDim Q d₁ -
        preprojectiveModuliDim Q d₂ =
      -2 + ∑ a : Q, ∑ b : Q, ((d₁ a : ℤ) * (d₂ b : ℤ) + (d₁ b : ℤ) * (d₂ a : ℤ)) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) -
          if a = b then 2 else 0) := by
  rw [preprojectiveModuliDim_eq_two_add_sum, preprojectiveModuliDim_eq_two_add_sum,
    preprojectiveModuliDim_eq_two_add_sum]
  have hsum : (∑ a : Q, ∑ b : Q, ((d₁ + d₂) a : ℤ) * ((d₁ + d₂) b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)) -
      (∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₁ b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)) -
      (∑ a : Q, ∑ b : Q, (d₂ a : ℤ) * (d₂ b : ℤ) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)) =
      ∑ a : Q, ∑ b : Q, ((d₁ a : ℤ) * (d₂ b : ℤ) + (d₁ b : ℤ) * (d₂ a : ℤ)) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.add_apply, Nat.cast_add]; ring
  linarith

/-- **Moduli dimension gap lower bound**: if
$\alpha \le |a \to b| + |b \to a| - 2\delta_{a,b}$ for all vertices `a, b`, then
$\dim P(d_1 + d_2) - \dim P(d_1) - \dim P(d_2) \ge 2 (\sum_a d_1(a)) (\sum_b d_2(b)) \alpha - 2$.
-/
theorem le_preprojectiveModuliDim_add_sub_sub {α : ℤ}
    (hα : ∀ a b : Q,
      α ≤ (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)
    (d₁ d₂ : Q → ℕ) :
    2 * (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α - 2 ≤
      preprojectiveModuliDim Q (d₁ + d₂) - preprojectiveModuliDim Q d₁ -
        preprojectiveModuliDim Q d₂ := by
  rw [preprojectiveModuliDim_add_sub_sub]
  have h1 : (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) =
      ∑ a : Q, ∑ b : Q, (d₁ a : ℤ) * (d₂ b : ℤ) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  have h2 : (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) =
      ∑ a : Q, ∑ b : Q, (d₁ b : ℤ) * (d₂ a : ℤ) := h1.trans Finset.sum_comm
  have heq : 2 * (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α =
      ∑ a : Q, ∑ b : Q, ((d₁ a : ℤ) * (d₂ b : ℤ) + (d₁ b : ℤ) * (d₂ a : ℤ)) * α := by
    rw [two_mul, add_mul, add_mul]; nth_rw 1 [h1]
    rw [h2, ← add_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_add_distrib, Finset.sum_mul]
  have hmain : ∑ a : Q, ∑ b : Q, ((d₁ a : ℤ) * (d₂ b : ℤ) + (d₁ b : ℤ) * (d₂ a : ℤ)) * α ≤
      ∑ a : Q, ∑ b : Q, ((d₁ a : ℤ) * (d₂ b : ℤ) + (d₁ b : ℤ) * (d₂ a : ℤ)) *
        ((Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0) :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (hα a b)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  linarith

/-- When `2 ≤ α` and both `d₁, d₂` are nonzero, the moduli dimension gap is at least `2`. -/
theorem two_le_preprojectiveModuliDim_add_sub_sub {α : ℤ} (hα2 : 2 ≤ α)
    (hα : ∀ a b : Q,
      α ≤ (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)
    {d₁ d₂ : Q → ℕ} (hd₁ : 0 < ∑ a : Q, d₁ a) (hd₂ : 0 < ∑ a : Q, d₂ a) :
    2 ≤ preprojectiveModuliDim Q (d₁ + d₂) - preprojectiveModuliDim Q d₁ -
      preprojectiveModuliDim Q d₂ := by
  have hs₁ : (1 : ℤ) ≤ ∑ a : Q, (d₁ a : ℤ) := by exact_mod_cast hd₁
  have hs₂ : (1 : ℤ) ≤ ∑ a : Q, (d₂ a : ℤ) := by exact_mod_cast hd₂
  have hs12 : (1 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) * ∑ b : Q, (d₂ b : ℤ) := by nlinarith
  exact (show (2 : ℤ) ≤ 2 * (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α - 2 by
    nlinarith).trans (le_preprojectiveModuliDim_add_sub_sub hα d₁ d₂)

/-- When both `d₁, d₂` are nonzero and either `3 ≤ α` or (`2 ≤ α` and `3 ≤ ∑ d₁ + ∑ d₂`), the
moduli dimension gap is at least `4`. -/
theorem four_le_preprojectiveModuliDim_add_sub_sub {α : ℤ}
    (hα : ∀ a b : Q,
      α ≤ (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) - if a = b then 2 else 0)
    {d₁ d₂ : Q → ℕ} (hd₁ : 0 < ∑ a : Q, d₁ a) (hd₂ : 0 < ∑ a : Q, d₂ a)
    (hcond : 3 ≤ α ∨ (2 ≤ α ∧ 3 ≤ ∑ a : Q, d₁ a + ∑ a : Q, d₂ a)) :
    4 ≤ preprojectiveModuliDim Q (d₁ + d₂) - preprojectiveModuliDim Q d₁ -
      preprojectiveModuliDim Q d₂ := by
  have hs₁ : (1 : ℤ) ≤ ∑ a : Q, (d₁ a : ℤ) := by exact_mod_cast hd₁
  have hs₂ : (1 : ℤ) ≤ ∑ a : Q, (d₂ a : ℤ) := by exact_mod_cast hd₂
  have h1 : (4 : ℤ) ≤ 2 * (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * α - 2 := by
    rcases hcond with h3 | ⟨h2, hsum3⟩
    · nlinarith [show (1 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) * ∑ b : Q, (d₂ b : ℤ) by nlinarith]
    · have hs : (3 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) + ∑ a : Q, (d₂ a : ℤ) := by exact_mod_cast hsum3
      nlinarith [show (2 : ℤ) ≤ (∑ a : Q, (d₁ a : ℤ)) * ∑ b : Q, (d₂ b : ℤ) by nlinarith]
  exact h1.trans (le_preprojectiveModuliDim_add_sub_sub hα d₁ d₂)

end Dimensions

section SharpnessCounterexample

/-- Two-vertex quiver with two loops at each vertex and one arrow in each direction between the
two vertices, realizing $\alpha_{a,b} = 2$ for every vertex pair $(a, b)$. -/
inductive TwoVertexBalancedQuiver : Type
  | /-- First vertex. -/ zero
  | /-- Second vertex. -/ one
  deriving DecidableEq

instance instFintypeTwoVertexBalancedQuiver : Fintype TwoVertexBalancedQuiver :=
  ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

instance instQuiverTwoVertexBalancedQuiver : _root_.Quiver TwoVertexBalancedQuiver where
  Hom a b := if a = b then Fin 2 else PUnit

instance instFintypeHomTwoVertexBalancedQuiver (a b : TwoVertexBalancedQuiver) :
    Fintype (a ⟶ b) := by
  change Fintype (if a = b then Fin 2 else PUnit)
  split_ifs <;> infer_instance

private theorem twoVertexBalancedQuiver_alpha (a b : TwoVertexBalancedQuiver) :
    (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) -
      (if a = b then (2 : ℤ) else 0) = 2 := by
  cases a <;> cases b <;> decide

/-- **Sharpness counterexample**: there exist a finite quiver `Q` with `α_{a,b} = 2`
for all `a, b` and nonzero dimension vectors `d₁, d₂` such that
`twoBlockCodim Q d₁ d₂ = 2 < 4 = 2 * (∑ d₁) * (∑ d₂) * 2`, refuting the naive factor-of-2
lower bound `2 * (∑ d₁) * (∑ d₂) * α ≤ twoBlockCodim Q d₁ d₂`. -/
theorem exists_twoBlockCodim_lt_two_mul_alpha :
    ∃ (Q : Type) (_ : _root_.Quiver.{0} Q) (_ : Fintype Q) (_ : DecidableEq Q)
      (_ : ∀ a b : Q, Fintype (a ⟶ b)) (d₁ d₂ : Q → ℕ),
      (∀ a b : Q, (Fintype.card (a ⟶ b) : ℤ) + (Fintype.card (b ⟶ a) : ℤ) -
        (if a = b then (2 : ℤ) else 0) = 2) ∧
      (∑ a : Q, d₁ a) = 1 ∧ (∑ a : Q, d₂ a) = 1 ∧
      twoBlockCodim Q d₁ d₂ = 2 ∧
      twoBlockCodim Q d₁ d₂ < 2 * (∑ a : Q, (d₁ a : ℤ)) * (∑ b : Q, (d₂ b : ℤ)) * 2 := by
  let d₁ : TwoVertexBalancedQuiver → ℕ := fun | .zero => 1 | .one => 0
  let d₂ : TwoVertexBalancedQuiver → ℕ := fun | .zero => 0 | .one => 1
  have hcod : twoBlockCodim TwoVertexBalancedQuiver d₁ d₂ = 2 := by
    rw [twoBlockCodim_def]; simp only [twoVertexBalancedQuiver_alpha]; decide
  have hs₁ : (∑ a : TwoVertexBalancedQuiver, (d₁ a : ℤ)) = 1 := by decide
  have hs₂ : (∑ b : TwoVertexBalancedQuiver, (d₂ b : ℤ)) = 1 := by decide
  refine ⟨TwoVertexBalancedQuiver, inferInstance, inferInstance, inferInstance, inferInstance,
    d₁, d₂, twoVertexBalancedQuiver_alpha, by decide, by decide, hcod, ?_⟩
  rw [hcod, hs₁, hs₂]; norm_num

end SharpnessCounterexample

/-! ### 4. Domain-authentic `[Nontrivial]` witness over `ℚ` -/

section Witnesses

open PathAlgebra

private def oneLoopGinzburgArrowVal (c : ℚ) :
    ∀ {i j : GinzburgQuiver Quiver.OneLoop}, (i ⟶ j) → ℚ
  | _, _, .double _ => 1
  | _, _, .loop _ => c

private noncomputable def oneLoopGinzburgToRat (c : ℚ) :
    pathAlgebra ℚ (GinzburgQuiver Quiver.OneLoop) →ₐ[ℚ] ℚ :=
  liftAlgHomOfArrows ℚ (fun _ ↦ 1)
    ⟨⟨fun _ ↦ one_mul 1, fun u v h ↦ absurd (Subsingleton.elim u v) h⟩, by simp⟩
    (oneLoopGinzburgArrowVal c) (fun _ ↦ one_mul _) (fun _ ↦ mul_one _)

/-- Specialization homomorphism `JacobianAlgebra ℚ (tripledPotential ℚ OneLoop) →ₐ[ℚ] ℚ` sending
doubled arrows to `1` and the adjoined vertex loop to `c : ℚ`. -/
noncomputable def oneLoopTripledJacobianToRat (c : ℚ) :
    JacobianAlgebra ℚ (tripledPotential ℚ Quiver.OneLoop) →ₐ[ℚ] ℚ :=
  liftJacobianAlgHom ℚ (oneLoopGinzburgToRat c) fun _ _ e ↦ by
    induction e using GinzburgQuiver.hom_induction with
    | double a =>
        rcases a with a | a
        · rw [cyclicDerivative_double_inl_tripledPotential, map_sub, map_mul, map_mul, mul_comm,
            sub_self]
        · rw [cyclicDerivative_double_inr_tripledPotential, map_sub, map_mul, map_mul, mul_comm,
            sub_self]
    | loop v =>
        rw [cyclicDerivative_loop_tripledPotential, localPreprojectiveRelator_def, map_sub,
          map_sum, map_sum, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
          Fintype.sum_unique, ← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem,
          ← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, map_mul,
          ginzburgMap_ofArrow, ginzburgMap_ofArrow, map_sub, map_mul, map_mul, mul_comm, sub_self]

/-- Evaluation of `oneLoopTripledJacobianToRat c` on `jacobianTripledLoopSum`. -/
@[simp, grind =]
theorem oneLoopTripledJacobianToRat_loopSum (c : ℚ) :
    oneLoopTripledJacobianToRat c (jacobianTripledLoopSum ℚ Quiver.OneLoop) = c := by
  rw [jacobianTripledLoopSum_def, oneLoopTripledJacobianToRat,
    liftJacobianAlgHom_mkJacobianAlgHom, tripledLoopSum_def, map_sum, Fintype.sum_unique]
  let v0 : GinzburgQuiver Quiver.OneLoop := default
  let e0 : v0 ⟶ v0 := GinzburgHom.loop (Q := Quiver.OneLoop) v0
  change oneLoopGinzburgToRat c (ofArrow e0) = c
  rw [ofArrow_eq_ofPath, oneLoopGinzburgToRat, liftAlgHomOfArrows_ofPath_toPath]
  · rfl
  all_goals (intro _ _ _; simp [one_mul, mul_one])

/-- Evaluation of `oneLoopTripledJacobianToRat c` on powers of `jacobianTripledLoopSum`. -/
theorem oneLoopTripledJacobianToRat_pow (c : ℚ) (k : ℕ) :
    oneLoopTripledJacobianToRat c (jacobianTripledLoopSum ℚ Quiver.OneLoop ^ k) = c ^ k := by
  rw [map_pow, oneLoopTripledJacobianToRat_loopSum]

/-- **Positive `[Nontrivial]` witness on `OneLoop` over `ℚ`**: `jacobianTripledLoopSum ℚ OneLoop`
is nonzero, lies in the center of `JacobianAlgebra ℚ (tripledPotential ℚ OneLoop)`, and is killed
by `tripledJacobianZeroLoopRetraction ℚ OneLoop`. -/
theorem jacobianTripledLoopSum_oneLoop_ne_zero :
    jacobianTripledLoopSum ℚ Quiver.OneLoop ≠ 0 ∧
      jacobianTripledLoopSum ℚ Quiver.OneLoop ∈
        Subring.center (JacobianAlgebra ℚ (tripledPotential ℚ Quiver.OneLoop)) ∧
      tripledJacobianZeroLoopRetraction ℚ Quiver.OneLoop
        (jacobianTripledLoopSum ℚ Quiver.OneLoop) = 0 := by
  refine ⟨fun h0 ↦ ?_, jacobianTripledLoopSum_mem_center ℚ Quiver.OneLoop,
    tripledJacobianZeroLoopRetraction_jacobianTripledLoopSum ℚ Quiver.OneLoop⟩
  have hval := congrArg (oneLoopTripledJacobianToRat 1) h0
  rw [map_zero, oneLoopTripledJacobianToRat_loopSum] at hval
  exact one_ne_zero hval

end Witnesses

end TauCeti
