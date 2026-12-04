module

public import PaperLib.Analysis.Normed.L1Predual.BallIntersection
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Tactic

@[expose] public section

/-!
# Dual `L¹`-Space Isometry Characterization of Lindenstrauss Spaces

This module formalizes the dual `L¹`-predual, Nachbin–Goodner–Kelley injectivity, and
Lindenstrauss compact-extension characterizations of real normed spaces, building on the
ball-intersection properties in `PaperLib.Analysis.Normed.L1Predual.BallIntersection`.

## Main definitions

* `IsFiniteDimL1Predual X`: `X*` is linearly isometrically isomorphic to `ℓ₁ᵐ` for some `m`.
* `IsDiscreteL1Predual X`: `X*` is linearly isometrically isomorphic to `ℓ¹(ι)` for some `ι`.
* `HasNormOneRetractionProperty X`: every linear isometry `ι : X →ₗᵢ[ℝ] Z` admits a
  norm-one linear retraction `P : Z →L[ℝ] X`.
* `HasDualExtensionProperty X`: every linear isometry `ι : X →ₗᵢ[ℝ] Z` admits a norm-one
  dual extension operator `S : X* →L[ℝ] Z*` with `S f (ι x) = f x`.
* `HasMetricCompactExtensionFrom X` and `HasCompactExtensionFrom X`: compact-operator
  extension properties from `X` into any normed space `W`.
* `HasFiniteDimLInftyApprox X`: every finite-dimensional subspace embeds `(1 + ε)`-isometrically
  into `ℓ_∞ᵐ`.

## Main results

* `isFiniteDimL1Predual_iff_linearIsometryEquiv_piLp_top`: a finite-dimensional real normed
  space has dual isometric to `ℓ₁ᵐ` if and only if it is isometric to `ℓ_∞ᵐ`.
* `hasBinaryIP_iff_hasNormOneRetractionProperty`: the binary intersection property is
  equivalent to the norm-one retraction (`P₁`-injectivity) property.
* `hasMetricCompactExtensionFrom_of_hasDualExtensionProperty`: the dual extension property
  implies the metric compact-operator extension property via a Gantmacher limit construction.
* `finiteDim_lindenstrauss_equivalences`: for a finite-dimensional real normed space `X`,
  `HasBinaryIP X`, `HasFiniteBinaryIP X`, `∀ n, HasN2IP X n`, `∀ n, HasAlmostN2IP X n`,
  `HasDualExtensionProperty X`, and `HasMetricCompactExtensionFrom X` are all equivalent.
* `not_isFiniteDimL1Predual_euclidean_fin2`: the Euclidean plane `ℓ₂²` fails all of these
  properties.
-/

namespace PaperLib.Analysis.Normed.L1Predual.DualL1Characterization

open Metric Set Topology Filter
open PaperLib.Analysis.Normed.L1Predual.BallIntersection

universe u v

/-! ### Dual isometries and finite-dimensional `L¹`-preduals -/

/-- Precomposition with a linear isometry equivalence induces a linear isometry equivalence
between strong duals. -/
noncomputable def dualLinearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X :=
  { toFun := fun f => f.comp e.toLinearIsometry.toContinuousLinearMap
    invFun := fun g => g.comp e.symm.toLinearIsometry.toContinuousLinearMap
    map_add' := fun f₁ f₂ => by ext x; simp
    map_smul' := fun c f => by ext x; simp
    left_inv := fun f => by ext y; simp
    right_inv := fun g => by ext x; simp
    norm_map' := fun f => by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
        simpa [e.norm_map] using f.le_opNorm (e x)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
        simpa [e.symm.norm_map] using
          (f.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y) }

/-- Canonical linear isometry equivalence `(ℓ_∞ᵐ)* ≃ₗᵢ ℓ₁ᵐ`. -/
noncomputable def piLpTopDualEquivPiLpOne (m : ℕ) :
    StrongDual ℝ (PiLp ⊤ (fun _ : Fin m => ℝ)) ≃ₗᵢ[ℝ]
      PiLp 1 (fun _ : Fin m => ℝ) :=
  { toFun := fun f => WithLp.toLp 1 (fun i => f (WithLp.toLp ⊤ (Pi.single i (1 : ℝ))))
    invFun := fun y =>
      LinearMap.mkContinuous
        { toFun := fun x => ∑ i : Fin m, y i * x i
          map_add' := fun x₁ x₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
        ‖y‖
        (fun x => by
          calc ‖∑ i : Fin m, y i * x i‖
              ≤ ∑ i : Fin m, ‖y i * x i‖ := norm_sum_le _ _
            _ = ∑ i : Fin m, ‖y i‖ * ‖x i‖ := by simp [norm_mul]
            _ ≤ ∑ i : Fin m, ‖y i‖ * ‖x‖ := by
              gcongr with i
              exact PiLp.norm_apply_le x i
            _ = (∑ i : Fin m, ‖y i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
            _ = ‖y‖ * ‖x‖ := by
              rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
              simp)
    map_add' := fun f₁ f₂ => by ext i; simp
    map_smul' := fun c f => by ext i; simp
    left_inv := fun f => by
      ext x
      have hx : x = ∑ i : Fin m, x i • WithLp.toLp ⊤ (Pi.single i (1 : ℝ)) := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [hx]
      simp [map_sum, map_smul, mul_comm]
    right_inv := fun y => by
      ext j
      simp
    norm_map' := fun f => by
      let e : Fin m → PiLp ⊤ (fun _ : Fin m => ℝ) :=
        fun i => WithLp.toLp ⊤ (Pi.single i (1 : ℝ))
      have hnorm : ‖WithLp.toLp 1 (fun i => f (e i))‖ = ∑ i : Fin m, ‖f (e i)‖ := by
        rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
        simp
      refine le_antisymm ?_ ?_
      · let s : PiLp ⊤ (fun _ : Fin m => ℝ) :=
          WithLp.toLp ⊤ (fun i => if 0 ≤ f (e i) then (1 : ℝ) else -1)
        have hs_norm : ‖s‖ ≤ 1 := by
          rw [PiLp.norm_eq_ciSup]
          refine Real.iSup_le (fun i => ?_) (by norm_num)
          dsimp [s]
          split_ifs <;> norm_num
        have hs_eq : s = ∑ i : Fin m, s i • e i := by
          ext j
          simp [e, Pi.single_apply]
        have hfs : f s = ∑ i : Fin m, ‖f (e i)‖ := by
          conv_lhs => rw [hs_eq]
          simp only [map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [s]
          split_ifs with h
          · simp [abs_of_nonneg h]
          · push Not at h
            simp [abs_of_neg h]
        calc ‖WithLp.toLp 1 (fun i => f (e i))‖
            = f s := by rw [hnorm, hfs]
          _ ≤ ‖f s‖ := le_abs_self _
          _ ≤ ‖f‖ * ‖s‖ := f.le_opNorm s
          _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        have hx : x = ∑ i : Fin m, x i • e i := by
          ext j
          simp [e, Pi.single_apply]
        have hfx : f x = ∑ i : Fin m, x i * f (e i) := by
          conv_lhs => rw [hx]
          simp [map_sum, map_smul]
        calc ‖f x‖
            = ‖∑ i : Fin m, x i * f (e i)‖ := by rw [hfx]
          _ ≤ ∑ i : Fin m, ‖x i * f (e i)‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, ‖x i‖ * ‖f (e i)‖ := by simp [norm_mul]
          _ ≤ ∑ i : Fin m, ‖x‖ * ‖f (e i)‖ := by
            gcongr with i
            exact PiLp.norm_apply_le x i
          _ = ‖x‖ * ∑ i : Fin m, ‖f (e i)‖ := (Finset.mul_sum _ _ _).symm
          _ = ‖WithLp.toLp 1 (fun i => f (e i))‖ * ‖x‖ := by rw [mul_comm, hnorm] }

/-- Canonical linear isometry equivalence `(ℓ₁ᵐ)* ≃ₗᵢ ℓ_∞ᵐ`. -/
noncomputable def piLpOneDualEquivPiLpTop (m : ℕ) :
    StrongDual ℝ (PiLp 1 (fun _ : Fin m => ℝ)) ≃ₗᵢ[ℝ]
      PiLp ⊤ (fun _ : Fin m => ℝ) :=
  { toFun := fun g => WithLp.toLp ⊤ (fun i : Fin m => g (WithLp.toLp 1 (Pi.single i 1)))
    invFun := fun x =>
      LinearMap.mkContinuous
        { toFun := fun y => ∑ i : Fin m, x i * y i
          map_add' := fun y₁ y₂ => by
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp [Finset.mul_sum, mul_left_comm] }
        ‖x‖
        (fun y => by
          have hy : ‖y‖ = ∑ i : Fin m, ‖y i‖ := by
            rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
            simp
          calc
            ‖∑ i : Fin m, x i * y i‖ ≤ ∑ i : Fin m, ‖x i * y i‖ := norm_sum_le _ _
            _ = ∑ i : Fin m, ‖x i‖ * ‖y i‖ := by simp [norm_mul]
            _ ≤ ∑ i : Fin m, ‖x‖ * ‖y i‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
            _ = ‖x‖ * ∑ i : Fin m, ‖y i‖ := by rw [Finset.mul_sum]
            _ = ‖x‖ * ‖y‖ := by rw [hy])
    map_add' := fun g₁ g₂ => by
      ext i
      simp
    map_smul' := fun c g => by
      ext i
      simp
    left_inv := fun g => by
      ext y
      have hy : y = ∑ i : Fin m, y i • WithLp.toLp 1 (Pi.single i (1 : ℝ)) := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [hy]
      simp [map_sum, map_smul, mul_comm]
    right_inv := fun x => by
      ext i
      simp
    norm_map' := fun g => by
      set x : PiLp ⊤ (fun _ : Fin m => ℝ) :=
        WithLp.toLp ⊤ (fun i : Fin m => g (WithLp.toLp 1 (Pi.single i 1)))
      refine le_antisymm ?_ ?_
      · rw [PiLp.norm_eq_ciSup]
        refine Real.iSup_le (fun i => ?_) (norm_nonneg g)
        have hsingle : ‖(WithLp.toLp 1 (Pi.single i (1 : ℝ)) : PiLp 1 (fun _ : Fin m => ℝ))‖
            = 1 := by
          rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
          simp only [Pi.single_apply, Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, ne_eq,
              one_ne_zero, not_false_eq_true, div_self]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        simpa [x, hsingle] using g.le_opNorm (WithLp.toLp 1 (Pi.single i (1 : ℝ)))
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => ?_
        have hy : y = ∑ i : Fin m, y i • WithLp.toLp 1 (Pi.single i (1 : ℝ)) := by
          ext j
          simp [Pi.single_apply]
        have hgy : g y = ∑ i : Fin m, x i * y i := by
          conv_lhs => rw [hy]
          simp [x, map_sum, map_smul, mul_comm]
        have hynorm : ‖y‖ = ∑ i : Fin m, ‖y i‖ := by
          rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
          simp
        rw [hgy]
        calc
          ‖∑ i : Fin m, x i * y i‖ ≤ ∑ i : Fin m, ‖x i * y i‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, ‖x i‖ * ‖y i‖ := by simp [norm_mul]
          _ ≤ ∑ i : Fin m, ‖x‖ * ‖y i‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
          _ = ‖x‖ * ∑ i : Fin m, ‖y i‖ := by rw [Finset.mul_sum]
          _ = ‖x‖ * ‖y‖ := by rw [hynorm] }

/-- A finite-dimensional real normed space is linearly isometrically isomorphic to its
strong bidual via canonical evaluation. -/
noncomputable def doubleDualEquivOfFiniteDimensional
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := by
  let e1 : StrongDual ℝ X ≃ₗ[ℝ] Module.Dual ℝ X :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := fun f => ⟨f, f.continuous_of_finiteDimensional⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional ℝ (StrongDual ℝ X) := Module.Finite.equiv e1.symm
  have hfin1 : Module.finrank ℝ (StrongDual ℝ X) = Module.finrank ℝ X := by
    rw [e1.finrank_eq, Subspace.dual_finrank_eq]
  let e2 : StrongDual ℝ (StrongDual ℝ X) ≃ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ X) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := fun f => ⟨f, f.continuous_of_finiteDimensional⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ X)) := Module.Finite.equiv e2.symm
  have hfin2 : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ X)) = Module.finrank ℝ X := by
    rw [e2.finrank_eq, Subspace.dual_finrank_eq, hfin1]
  let eval (x : X) : StrongDual ℝ (StrongDual ℝ X) :=
    LinearMap.mkContinuous
      { toFun := fun g => g x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ‖x‖
      (fun g => by simpa [mul_comm] using g.le_opNorm x)
  let f : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    { toFun := eval
      map_add' := fun x y => by ext g; exact map_add g x y
      map_smul' := fun c x => by ext g; exact map_smul g c x
      norm_map' := fun x => by
        refine le_antisymm
          (LinearMap.mkContinuous_norm_le _ (norm_nonneg x)
            (fun g => by simpa [mul_comm] using g.le_opNorm x)) ?_
        by_cases hx : x = 0
        · subst hx; simp
        · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
          have hle := (eval x).le_opNorm g
          simpa [eval, hg_val, hg_norm] using hle }
  have hsurj : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin2.symm).mp f.injective
  exact
    { toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap ⟨f.injective, hsurj⟩
      norm_map' := f.norm_map }

/-- A real normed space is a finite-dimensional `L¹`-predual if its strong dual is linearly
isometrically isomorphic to `ℓ₁ᵐ` for some `m : ℕ`. -/
def IsFiniteDimL1Predual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ m : ℕ, Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin m => ℝ))

/-- A real normed space is a discrete `L¹`-predual if its strong dual is linearly
isometrically isomorphic to `ℓ¹(ι)` for some index type `ι`. -/
def IsDiscreteL1Predual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ ι : Type u, Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 1)

/-- `ℓ_∞ᵐ` is a finite-dimensional `L¹`-predual. -/
theorem isFiniteDimL1Predual_piLp_top (m : ℕ) :
    IsFiniteDimL1Predual (PiLp ⊤ (fun _ : Fin m => ℝ)) :=
  ⟨m, ⟨piLpTopDualEquivPiLpOne m⟩⟩

/-- Every finite-dimensional `L¹`-predual is a discrete `L¹`-predual. -/
theorem isDiscreteL1Predual_of_isFiniteDimL1Predual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsFiniteDimL1Predual X) :
    IsDiscreteL1Predual X := by
  rcases hX with ⟨m, ⟨e⟩⟩
  refine ⟨ULift.{u} (Fin m), ⟨e.trans ?_⟩⟩
  refine
    { toFun := fun x => ⟨fun i => x i.down,
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).2 Summable.of_finite⟩
      invFun := fun y => WithLp.toLp 1 (fun i => y ⟨i⟩)
      map_add' := fun x₁ x₂ => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl
      left_inv := fun x => by ext i; rfl
      right_inv := fun y => by ext i; rfl
      norm_map' := fun x => by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal),
          PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, div_one, tsum_fintype]
        exact Equiv.ulift.sum_comp (fun i => ‖x i‖) }

/-- `IsFiniteDimL1Predual` is preserved by linear isometry equivalences. -/
theorem IsFiniteDimL1Predual.of_linearIsometryEquiv
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : IsFiniteDimL1Predual Y) (e : X ≃ₗᵢ[ℝ] Y) :
    IsFiniteDimL1Predual X := by
  rcases hY with ⟨m, ⟨φ⟩⟩
  exact ⟨m, ⟨(dualLinearIsometryEquiv e.symm).trans φ⟩⟩

/-- A finite-dimensional real normed space has dual isometric to `ℓ₁ᵐ` if and only if it is
linearly isometrically isomorphic to `ℓ_∞ᵐ`. -/
theorem isFiniteDimL1Predual_iff_linearIsometryEquiv_piLp_top
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsFiniteDimL1Predual X ↔
      ∃ m : ℕ, Nonempty (X ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin m => ℝ)) := by
  constructor
  · rintro ⟨m, ⟨φ⟩⟩
    exact ⟨m, ⟨((doubleDualEquivOfFiniteDimensional X).trans
      (dualLinearIsometryEquiv φ.symm)).trans (piLpOneDualEquivPiLpTop m)⟩⟩
  · rintro ⟨m, ⟨e⟩⟩
    exact ⟨m, ⟨(dualLinearIsometryEquiv e.symm).trans (piLpTopDualEquivPiLpOne m)⟩⟩

/-! ### Canonical embedding, norm-one retractions, and Nachbin–Goodner–Kelley -/

/-- Canonical Hahn–Banach linear isometry `X →ₗᵢ ℓ_∞(B_{X*})` given by evaluation on the
closed unit ball of `X*`. -/
noncomputable def evalToLpTop
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗᵢ[ℝ] lp (fun _ : Metric.closedBall (0 : StrongDual ℝ X) 1 => ℝ) ⊤ :=
  { toFun := fun x =>
      ⟨fun φ => φ.1 x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨φ, rfl⟩
        have hφ : ‖φ.1‖ ≤ 1 := mem_closedBall_zero_iff.mp φ.2
        exact (φ.1.le_opNorm x).trans
          (by simpa using mul_le_mul_of_nonneg_right hφ (norm_nonneg x))⟩⟩,
    map_add' := fun x y => by
      ext φ
      simp
      rfl,
    map_smul' := fun c x => by
      ext φ
      simp,
    norm_map' := fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_antisymm ?_ ?_
      · refine lp.norm_le_of_forall_le (norm_nonneg x) fun φ => ?_
        have hφ : ‖φ.1‖ ≤ 1 := mem_closedBall_zero_iff.mp φ.2
        calc ‖φ.1 x‖ ≤ ‖φ.1‖ * ‖x‖ := φ.1.le_opNorm x
          _ ≤ 1 * ‖x‖ := by gcongr
          _ = ‖x‖ := one_mul _
      · by_cases hx : x = 0
        · simp [hx]
        · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
          let φ : Metric.closedBall (0 : StrongDual ℝ X) 1 :=
            ⟨g, mem_closedBall_zero_iff.mpr hg_norm.le⟩
          refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ φ)
          simp [φ, hg_val] }

/-- A real normed space `X` has the norm-one retraction (`P₁`-injectivity) property if every
linear isometry `ι : X →ₗᵢ[ℝ] Z` admits a norm-one continuous linear left inverse. -/
def HasNormOneRetractionProperty (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : X →ₗᵢ[ℝ] Z),
    ∃ P : Z →L[ℝ] X, ‖P‖ ≤ 1 ∧ ∀ x : X, P (ι x) = x

/-- A real normed space `X` has the dual extension property if every linear isometry
`ι : X →ₗᵢ[ℝ] Z` admits a norm-one dual extension operator `S : X* →L[ℝ] Z*`. -/
def HasDualExtensionProperty (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : X →ₗᵢ[ℝ] Z),
    ∃ S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z,
      ‖S‖ ≤ 1 ∧ ∀ (f : StrongDual ℝ X) (x : X), S f (ι x) = f x

/-- One-step norm-preserving extension of a contractive linear map into a space with the
binary intersection property. -/
lemma exists_one_step_extension_of_hasBinaryIP
    {X Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hX : HasBinaryIP X) (M : Submodule ℝ Z) (f : M →ₗ[ℝ] X)
    (hf : ∀ y : M, ‖f y‖ ≤ ‖(y : Z)‖) (z₀ : Z) :
    ∃ f' : (M ⊔ Submodule.span ℝ {z₀} : Submodule ℝ Z) →ₗ[ℝ] X,
      (∀ y : M, f' ⟨y.1, Submodule.mem_sup_left y.2⟩ = f y) ∧
      ∀ w : (M ⊔ Submodule.span ℝ {z₀} : Submodule ℝ Z), ‖f' w‖ ≤ ‖(w : Z)‖ := by
  let T : M →L[ℝ] X := f.mkContinuous 1 fun y => by simpa using hf y
  have hT : ‖T‖ ≤ 1 := f.mkContinuous_norm_le zero_le_one fun y => by simpa using hf y
  obtain ⟨T', hT'ext, hT'norm⟩ :=
    PaperLib.Analysis.Normed.L1Predual.BallIntersection.exists_one_step_extension_of_hasBinaryIP
      hX M z₀ T
  refine ⟨T'.toLinearMap, fun y => hT'ext y, fun w => ?_⟩
  calc
    ‖T' w‖ ≤ ‖T'‖ * ‖w‖ := T'.le_opNorm w
    _ ≤ 1 * ‖w‖ := by gcongr; linarith
    _ = ‖(w : Z)‖ := by simp

/-- Nachbin–Goodner–Kelley theorem (forward direction): the binary intersection property
implies the norm-one retraction property via Zorn's lemma. -/
theorem hasNormOneRetractionProperty_of_hasBinaryIP
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasBinaryIP X) :
    HasNormOneRetractionProperty X := by
  intro Z _ _ ι
  let Ext := { p : Σ M : Submodule ℝ Z, M →ₗ[ℝ] X //
    (∀ y : p.1, ‖p.2 y‖ ≤ ‖(y : Z)‖) ∧
    (∀ x : X, ∃ hx : ι x ∈ p.1, p.2 ⟨ι x, hx⟩ = x) }
  let : PartialOrder Ext :=
    { le := fun p q => ∃ h : p.1.1 ≤ q.1.1, ∀ y : p.1.1, q.1.2 ⟨y.1, h y.2⟩ = p.1.2 y
      le_refl := fun _ => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun _ _ _ ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩ =>
        ⟨h₁.trans h₂, fun y => (hf₂ ⟨y.1, h₁ y.2⟩).trans (hf₁ y)⟩
      le_antisymm := fun p q ⟨h₁, hf₁⟩ ⟨h₂, _⟩ => by
        rcases p with ⟨⟨M₁, f₁⟩, hp⟩
        rcases q with ⟨⟨M₂, f₂⟩, hq⟩
        have hM : M₁ = M₂ := le_antisymm h₁ h₂
        subst hM
        have hf : f₁ = f₂ := LinearMap.ext fun y => (hf₁ y).symm
        subst hf
        rfl }
  let e : X ≃ₗ[ℝ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap ι.injective
  have : Nonempty Ext := ⟨⟨⟨LinearMap.range ι.toLinearMap, e.symm.toLinearMap⟩,
    fun y => by
      have hy : ι (e.symm y) = (y : Z) := congrArg Subtype.val (e.apply_symm_apply y)
      change ‖e.symm y‖ ≤ ‖(y : Z)‖
      rw [← ι.norm_map (e.symm y), hy],
    fun x => ⟨⟨x, rfl⟩, by
      change e.symm (e x) = x
      exact e.symm_apply_apply x⟩⟩⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := Ext) fun c hc hne => by
    let M : Submodule ℝ Z :=
      { carrier := ⋃ p ∈ c, (p.1.1 : Set Z)
        zero_mem' := by
          obtain ⟨p₀, hp₀⟩ := hne
          exact Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.1.1.zero_mem⟩
        add_mem' := fun {x y} hx hy => by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
          rcases hc.total hp hq with ⟨h, _⟩ | ⟨h, _⟩
          · exact Set.mem_iUnion₂.mpr ⟨q, hq, q.1.1.add_mem (h hxp) hyq⟩
          · exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.add_mem hxp (h hyq)⟩
        smul_mem' := fun r {x} hx => by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.smul_mem r hxp⟩ }
    let fFun : M → X := fun y =>
      let h := Set.mem_iUnion₂.mp y.2
      h.choose.1.2 ⟨y.1, h.choose_spec.2⟩
    have hfFun_eq : ∀ (p : Ext) (_ : p ∈ c) (y : M) (hy : y.1 ∈ p.1.1),
        fFun y = p.1.2 ⟨y.1, hy⟩ := by
      intro p hp y hy
      dsimp only [fFun]
      set h := Set.mem_iUnion₂.mp y.2
      rcases hc.total h.choose_spec.1 hp with ⟨_, hf⟩ | ⟨_, hf⟩
      · exact (hf ⟨y.1, h.choose_spec.2⟩).symm
      · exact hf ⟨y.1, hy⟩
    let f : M →ₗ[ℝ] X :=
      { toFun := fFun
        map_add' := fun y₁ y₂ => by
          obtain ⟨p, hp, hy₁⟩ := Set.mem_iUnion₂.mp y₁.2
          obtain ⟨q, hq, hy₂⟩ := Set.mem_iUnion₂.mp y₂.2
          rcases hc.total hp hq with ⟨h, _⟩ | ⟨h, _⟩
          · rw [hfFun_eq q hq (y₁ + y₂) (q.1.1.add_mem (h hy₁) hy₂),
                hfFun_eq q hq y₁ (h hy₁), hfFun_eq q hq y₂ hy₂]
            exact q.1.2.map_add ⟨y₁.1, h hy₁⟩ ⟨y₂.1, hy₂⟩
          · rw [hfFun_eq p hp (y₁ + y₂) (p.1.1.add_mem hy₁ (h hy₂)),
                hfFun_eq p hp y₁ hy₁, hfFun_eq p hp y₂ (h hy₂)]
            exact p.1.2.map_add ⟨y₁.1, hy₁⟩ ⟨y₂.1, h hy₂⟩
        map_smul' := fun r y => by
          obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp y.2
          rw [RingHom.id_apply, hfFun_eq p hp (r • y) (p.1.1.smul_mem r hy),
              hfFun_eq p hp y hy]
          exact p.1.2.map_smul r ⟨y.1, hy⟩ }
    let ub : Ext := ⟨⟨M, f⟩,
      fun y => by
        obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp y.2
        change ‖fFun y‖ ≤ ‖(y : Z)‖
        rw [hfFun_eq p hp y hy]
        exact p.2.1 ⟨y.1, hy⟩,
      fun x => by
        obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨hx, hfx⟩ := p₀.2.2 x
        refine ⟨Set.mem_iUnion₂.mpr ⟨p₀, hp₀, hx⟩, ?_⟩
        change fFun ⟨ι x, _⟩ = x
        rw [hfFun_eq p₀ hp₀ ⟨ι x, _⟩ hx]
        exact hfx⟩
    refine ⟨ub, fun p hp => ⟨fun z hz => Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩, fun y => ?_⟩⟩
    exact hfFun_eq p hp ⟨y.1, Set.mem_iUnion₂.mpr ⟨p, hp, y.2⟩⟩ y.2
  have htop : ∀ z : Z, z ∈ m.1.1 := by
    intro z₀
    obtain ⟨f', hf'_ext, hf'_norm⟩ :=
      exists_one_step_extension_of_hasBinaryIP hX m.1.1 m.1.2 m.2.1 z₀
    let m' : Ext := ⟨⟨m.1.1 ⊔ Submodule.span ℝ {z₀}, f'⟩, hf'_norm, fun x => by
      obtain ⟨hx, hfx⟩ := m.2.2 x
      exact ⟨Submodule.mem_sup_left hx, (hf'_ext ⟨ι x, hx⟩).trans hfx⟩⟩
    have hle : m ≤ m' := ⟨le_sup_left, hf'_ext⟩
    obtain ⟨hge, _⟩ := hm hle
    exact hge (Submodule.mem_sup_right (Submodule.subset_span rfl))
  let P_lin : Z →ₗ[ℝ] X :=
    { toFun := fun z => m.1.2 ⟨z, htop z⟩
      map_add' := fun z₁ z₂ => m.1.2.map_add ⟨z₁, htop z₁⟩ ⟨z₂, htop z₂⟩
      map_smul' := fun r z => m.1.2.map_smul r ⟨z, htop z⟩ }
  refine ⟨P_lin.mkContinuous 1 fun z => by
    simpa [P_lin] using m.2.1 ⟨z, htop z⟩,
    LinearMap.mkContinuous_norm_le _ zero_le_one _, fun x => ?_⟩
  obtain ⟨hx, hfx⟩ := m.2.2 x
  exact hfx

/-- Nachbin–Goodner–Kelley theorem (converse direction): the norm-one retraction property
implies the binary intersection property by retracting `ℓ_∞(B_{X*})`. -/
theorem hasBinaryIP_of_hasNormOneRetractionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasNormOneRetractionProperty X) :
    HasBinaryIP X := by
  obtain ⟨P, hP, hPi⟩ := hX _ (evalToLpTop X)
  exact (hasBinaryIP_lp_top_real _).of_norm_one_retraction (evalToLpTop X) P hPi hP

/-- A real normed space has the binary intersection property if and only if it has the
norm-one retraction (`P₁`-injectivity) property. -/
theorem hasBinaryIP_iff_hasNormOneRetractionProperty
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasBinaryIP X ↔ HasNormOneRetractionProperty X :=
  ⟨hasNormOneRetractionProperty_of_hasBinaryIP, hasBinaryIP_of_hasNormOneRetractionProperty⟩

/-- The norm-one retraction property implies the dual extension property. -/
theorem hasDualExtensionProperty_of_hasNormOneRetractionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasNormOneRetractionProperty X) :
    HasDualExtensionProperty X := by
  intro Z _ _ ι
  rcases hX Z ι with ⟨P, hP, hPι⟩
  refine ⟨ContinuousLinearMap.compL ℝ Z X ℝ |>.flip P, ?_, fun f x => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simpa [one_mul] using (ContinuousLinearMap.opNorm_comp_le f P).trans
      (mul_le_of_le_one_right (norm_nonneg f) hP)
  · simp [hPι x]

/-- `ℓ_∞(α)` has the dual extension property. -/
theorem hasDualExtensionProperty_lp_top (α : Type u) :
    HasDualExtensionProperty (lp (fun _ : α => ℝ) ⊤) :=
  hasDualExtensionProperty_of_hasNormOneRetractionProperty
    (hasNormOneRetractionProperty_of_hasBinaryIP (hasBinaryIP_lp_top_real α))

/-- `ℓ_∞ᵐ` has the dual extension property. -/
theorem hasDualExtensionProperty_piLp_top (m : ℕ) :
    HasDualExtensionProperty (PiLp ⊤ (fun _ : Fin m => ℝ)) :=
  hasDualExtensionProperty_of_hasNormOneRetractionProperty
    (hasNormOneRetractionProperty_of_hasBinaryIP
      (hasBinaryIP_piLp_top fun _ => hasBinaryIP_real))

/-! ### Compact-operator extension properties and Gantmacher limits -/

/-- A real normed space `X` has the metric compact-operator extension property if every
compact operator `T : X →L[ℝ] W` extends along any linear isometry `ι : X →ₗᵢ[ℝ] Z` to a
compact operator `T_ext : Z →L[ℝ] W` with `‖T_ext‖ ≤ ‖T‖ + ε` for every `ε > 0`. -/
def HasMetricCompactExtensionFrom (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : X →ₗᵢ[ℝ] Z)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W), IsCompactOperator T →
    ∀ ε : ℝ, 0 < ε →
      ∃ T_ext : Z →L[ℝ] W,
        IsCompactOperator T_ext ∧ ‖T_ext‖ ≤ ‖T‖ + ε ∧ ∀ x : X, T_ext (ι x) = T x

/-- A real normed space `X` has the compact-operator extension property if every compact
operator `T : X →L[ℝ] W` extends along any linear isometry `ι : X →ₗᵢ[ℝ] Z` to a compact
operator `T_ext : Z →L[ℝ] W`. -/
def HasCompactExtensionFrom (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : X →ₗᵢ[ℝ] Z)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W), IsCompactOperator T →
      ∃ T_ext : Z →L[ℝ] W, IsCompactOperator T_ext ∧ ∀ x : X, T_ext (ι x) = T x

/-- The metric compact-operator extension property implies the compact-operator extension
property. -/
theorem hasCompactExtensionFrom_of_hasMetricCompactExtensionFrom
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasMetricCompactExtensionFrom X) :
    HasCompactExtensionFrom X := fun Z _ _ ι W _ _ T hT => by
  rcases hX Z ι W T hT 1 zero_lt_one with ⟨T_ext, hcomp, _, hext⟩
  exact ⟨T_ext, hcomp, hext⟩

/-- A real normed space `X` has finite-dimensional `ℓ_∞`-approximation if every
finite-dimensional subspace embeds `(1 + ε)`-isometrically into some `ℓ_∞ᵐ`. -/
def HasFiniteDimLInftyApprox (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (E : Submodule ℝ X) [FiniteDimensional ℝ E] (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (φ : E →L[ℝ] PiLp ⊤ (fun _ : Fin m => ℝ)),
      ∀ x : E, ‖x‖ ≤ ‖φ x‖ ∧ ‖φ x‖ ≤ (1 + ε) * ‖x‖

/-- Finite-dimensional separation step for Gantmacher's theorem: for any compact operator
`T : X →L[ℝ] W`, `Φ ∈ X**` with `‖Φ‖ ≤ 1`, and finite family `F ⊆ W*`, there exists
`w ∈ closure (T '' closedBall 0 1)` matching `Φ ∘ T*` on `F`. -/
lemma exists_mem_closure_image_matching_finset
    {X W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W) (hT : IsCompactOperator T)
    (Φ : StrongDual ℝ (StrongDual ℝ X)) (hΦ : ‖Φ‖ ≤ 1)
    (F : Finset (StrongDual ℝ W)) :
    ∃ w ∈ closure (T '' closedBall (0 : X) 1),
      ∀ g ∈ F, g w = Φ (g.comp T) := by
  classical
  let K : Set W := closure (T '' closedBall (0 : X) 1)
  have hK_compact : IsCompact K :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (f := T.toLinearMap) zero_lt_one).mp hT
  have hK_convex : Convex ℝ K :=
    ((convex_closedBall (0 : X) 1).linear_image T.toLinearMap).closure
  let ψ : W →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi fun g : F => g.1
  let v : F → ℝ := fun g => Φ (g.1.comp T)
  have hψK_compact : IsCompact (ψ '' K) := hK_compact.image ψ.continuous
  have hψK_closed : IsClosed (ψ '' K) := hψK_compact.isClosed
  have hψK_convex : Convex ℝ (ψ '' K) := hK_convex.linear_image ψ.toLinearMap
  suffices hv : v ∈ ψ '' K by
    rcases hv with ⟨w, hwK, hwv⟩
    refine ⟨w, hwK, fun g hg => ?_⟩
    have := congr_fun hwv ⟨g, hg⟩
    simpa [ψ, v] using this
  by_contra hv
  obtain ⟨L, u, hL_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hψK_convex hψK_closed hv
  have hL_eq : ∀ y : F → ℝ, L y = ∑ g : F, y g * L (Pi.single g 1) := by
    intro y
    have hy : y = ∑ g : F, y g • Pi.single g (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp [map_sum, map_smul, smul_eq_mul]
  let h : StrongDual ℝ W := ∑ g : F, L (Pi.single g 1) • g.1
  have hL_ψ : ∀ w : W, L (ψ w) = h w := by
    intro w
    rw [hL_eq]
    simp [ψ, h, mul_comm]
  have hL_v : L v = Φ (h.comp T) := by
    have hcomp : h.comp T = ∑ g : F, L (Pi.single g 1) • (g.1.comp T) := by
      ext x
      simp [h]
    rw [hcomp, map_sum, hL_eq]
    simp [v, map_smul, smul_eq_mul, mul_comm]
  have h0K : (0 : W) ∈ K :=
    subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero T⟩
  have hu_pos : 0 < u := by
    have := hL_lt (ψ 0) ⟨0, h0K, rfl⟩
    simpa [map_zero] using this
  have hnorm : ‖h.comp T‖ ≤ u := by
    refine ContinuousLinearMap.opNorm_le_bound _ hu_pos.le fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : X := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hy_mem : T y ∈ K :=
        subset_closure ⟨y, by simp [Metric.mem_closedBall, hy_norm], rfl⟩
      have hny_mem : T (-y) ∈ K :=
        subset_closure ⟨-y, by simp [Metric.mem_closedBall, hy_norm], rfl⟩
      have h1 : h (T y) < u := by
        simpa [hL_ψ] using hL_lt (ψ (T y)) ⟨T y, hy_mem, rfl⟩
      have h2 : -h (T y) < u := by
        have := hL_lt (ψ (T (-y))) ⟨T (-y), hny_mem, rfl⟩
        simpa [hL_ψ, map_neg] using this
      have habs : ‖h (T y)‖ ≤ u := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, h1.le⟩
      have hscale : ‖(h.comp T) x‖ = ‖x‖ * ‖h (T y)‖ := by
        have hx' : x = ‖x‖ • y := by
          simp [y, smul_smul, mul_inv_cancel₀ hxn.ne']
        conv_lhs => rw [hx']
        simp [map_smul]
      rw [hscale]
      nlinarith
  have hΦ_le : Φ (h.comp T) ≤ u := by
    calc Φ (h.comp T)
        ≤ ‖Φ (h.comp T)‖ := le_abs_self _
      _ ≤ ‖Φ‖ * ‖h.comp T‖ := Φ.le_opNorm (h.comp T)
      _ ≤ 1 * u := mul_le_mul hΦ hnorm (norm_nonneg _) zero_le_one
      _ = u := one_mul u
  linarith [hL_v]

/-- Gantmacher limit theorem: for a compact operator `T : X →L[ℝ] W` and `Φ ∈ X**` with
`‖Φ‖ ≤ 1`, there is a unique `w ∈ closure (T '' closedBall 0 1)` such that
`g w = Φ (g ∘ T)` for every `g ∈ W*`. -/
lemma exists_unique_gantmacher_limit
    {X W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W) (hT : IsCompactOperator T)
    (Φ : StrongDual ℝ (StrongDual ℝ X)) (hΦ : ‖Φ‖ ≤ 1) :
    ∃! w : W, w ∈ closure (T '' closedBall (0 : X) 1) ∧
      ∀ g : StrongDual ℝ W, g w = Φ (g.comp T) := by
  have hK : IsCompact (closure (T '' closedBall (0 : X) 1)) := by
    rcases hT with ⟨K, hK_comp, hK_nhds⟩
    rcases Metric.mem_nhds_iff.mp hK_nhds with ⟨r, hr, hrs⟩
    have hsub : T '' closedBall (0 : X) 1 ⊆ ((2 / r) • ·) '' K := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (r / 2) • x ∈ T ⁻¹' K := by
        apply hrs
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hx
        nlinarith
      refine ⟨T ((r / 2) • x), hx', ?_⟩
      dsimp only
      rw [map_smul, smul_smul]
      have h1 : (2 / r) * (r / 2) = 1 := by field_simp [hr.ne']
      rw [h1, one_smul]
    have hcomp : IsCompact (((2 / r) • ·) '' K) :=
      hK_comp.image (continuous_const_smul (2 / r))
    exact hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hsub hcomp.isClosed)
  let S : Finset (StrongDual ℝ W) → Set W := fun F =>
    closure (T '' closedBall (0 : X) 1) ∩ ⋂ g ∈ F, {w : W | g w = Φ (g.comp T)}
  have hS_closed : ∀ F, IsClosed (S F) := fun F =>
    isClosed_closure.inter (isClosed_biInter fun g _ => isClosed_eq g.continuous continuous_const)
  have hS_compact : ∀ F, IsCompact (S F) := fun F =>
    hK.of_isClosed_subset (hS_closed F) inter_subset_left
  have hS_nonempty : ∀ F, (S F).Nonempty := fun F => by
    rcases exists_mem_closure_image_matching_finset T hT Φ hΦ F with ⟨w, hwK, hwF⟩
    exact ⟨w, hwK, by simpa using hwF⟩
  have hS_dir : Directed (· ⊇ ·) S := by
    intro F₁ F₂
    classical
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro w ⟨hwK, hw⟩
      refine ⟨hwK, mem_iInter₂.mpr fun g hg => ?_⟩
      exact mem_iInter₂.mp hw g (Finset.mem_union_left F₂ hg)
    · intro w ⟨hwK, hw⟩
      refine ⟨hwK, mem_iInter₂.mpr fun g hg => ?_⟩
      exact mem_iInter₂.mp hw g (Finset.mem_union_right F₁ hg)
  rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      S hS_dir hS_nonempty hS_compact hS_closed with ⟨w, hw⟩
  have hwK : w ∈ closure (T '' closedBall (0 : X) 1) := (mem_iInter.mp hw ∅).1
  have hw_eq : ∀ g : StrongDual ℝ W, g w = Φ (g.comp T) := fun g => by
    have hg := (mem_iInter.mp hw {g}).2
    simpa using hg
  refine ⟨w, ⟨hwK, hw_eq⟩, fun w' hw' => ?_⟩
  by_contra hne
  rcases exists_dual_vector ℝ (w' - w) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) with ⟨g, _, hg⟩
  have h0 : g (w' - w) = 0 := by
    rw [map_sub, hw'.2 g, hw_eq g, sub_self]
  rw [h0] at hg
  exact sub_ne_zero.mpr hne (norm_eq_zero.mp hg.symm)

/-- Given a norm-one dual extension operator `S : X* →L[ℝ] Z*` along `ι : X →ₗᵢ[ℝ] Z`,
every compact operator `T : X →L[ℝ] W` admits a norm-preserving compact linear extension
`T_ext : Z →L[ℝ] W` with `‖T_ext‖ ≤ ‖T‖`. -/
lemma exists_compact_extension_of_dual_extension_operator
    {X Z W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : X →ₗᵢ[ℝ] Z) (T : X →L[ℝ] W) (hT : IsCompactOperator T)
    (S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z) (hS : ‖S‖ ≤ 1)
    (hSι : ∀ (f : StrongDual ℝ X) (x : X), S f (ι x) = f x) :
    ∃ T_ext : Z →L[ℝ] W,
      IsCompactOperator T_ext ∧ ‖T_ext‖ ≤ ‖T‖ ∧ ∀ x : X, T_ext (ι x) = T x := by
  let Φ : Z → StrongDual ℝ (StrongDual ℝ X) := fun z =>
    LinearMap.mkContinuous
      { toFun := fun f => S f z
        map_add' := fun f₁ f₂ => by simp
        map_smul' := fun c f => by simp }
      ‖z‖
      (fun f => by
        calc ‖S f z‖ ≤ ‖S f‖ * ‖z‖ := (S f).le_opNorm z
          _ ≤ (‖S‖ * ‖f‖) * ‖z‖ := by gcongr; exact S.le_opNorm f
          _ ≤ (1 * ‖f‖) * ‖z‖ := by gcongr
          _ = ‖z‖ * ‖f‖ := by ring)
  have hΦ_norm : ∀ z : Z, ‖Φ z‖ ≤ ‖z‖ := fun z =>
    LinearMap.mkContinuous_norm_le _ (norm_nonneg z) _
  have hex : ∀ z : Z, ∃ w : W,
      (∀ g : StrongDual ℝ W, g w = S (g.comp T) z) ∧
      (‖z‖ ≤ 1 → w ∈ closure (T '' closedBall (0 : X) 1)) := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · have hΦz : ‖Φ z‖ ≤ 1 := (hΦ_norm z).trans hz
      obtain ⟨w, ⟨hw_mem, hw_eq⟩, -⟩ := exists_unique_gantmacher_limit T hT (Φ z) hΦz
      exact ⟨w, hw_eq, fun _ => hw_mem⟩
    · have hz_pos : 0 < ‖z‖ := by linarith
      have hΦz : ‖Φ (‖z‖⁻¹ • z)‖ ≤ 1 := by
        calc ‖Φ (‖z‖⁻¹ • z)‖ ≤ ‖‖z‖⁻¹ • z‖ := hΦ_norm _
          _ = ‖z‖⁻¹ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
          _ = 1 := inv_mul_cancel₀ hz_pos.ne'
      obtain ⟨w₀, ⟨-, hw₀_eq⟩, -⟩ := exists_unique_gantmacher_limit T hT (Φ (‖z‖⁻¹ • z)) hΦz
      refine ⟨‖z‖ • w₀, fun g => ?_, fun h => absurd h hz⟩
      rw [map_smul, smul_eq_mul, hw₀_eq g]
      change ‖z‖ * S (g.comp T) (‖z‖⁻¹ • z) = S (g.comp T) z
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
  choose f hf_eq hf_mem using hex
  have hsep : ∀ {w₁ w₂ : W}, (∀ g : StrongDual ℝ W, g w₁ = g w₂) → w₁ = w₂ := by
    intro w₁ w₂ h
    by_contra hne
    have hsub : ‖w₁ - w₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (w₁ - w₂) hsub
    have h0 : g (w₁ - w₂) = 0 := by rw [map_sub, h g, sub_self]
    rw [h0] at hg
    exact hsub (by simpa using hg.symm)
  have hf_add : ∀ z₁ z₂ : Z, f (z₁ + z₂) = f z₁ + f z₂ := fun z₁ z₂ =>
    hsep fun g => by rw [map_add, hf_eq, hf_eq, hf_eq, map_add]
  have hf_smul : ∀ (c : ℝ) (z : Z), f (c • z) = c • f z := fun c z =>
    hsep fun g => by rw [map_smul, hf_eq, hf_eq, map_smul]
  have hf_bound : ∀ z : Z, ‖f z‖ ≤ ‖T‖ * ‖z‖ := by
    intro z
    by_cases hfz : f z = 0
    · rw [hfz, norm_zero]
      exact mul_nonneg (norm_nonneg T) (norm_nonneg z)
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (f z) (norm_ne_zero_iff.mpr hfz)
      have hg_val' : g (f z) = ‖f z‖ := by simpa using hg_val
      calc ‖f z‖ = ‖g (f z)‖ := by rw [hg_val', Real.norm_of_nonneg (norm_nonneg _)]
        _ = ‖S (g.comp T) z‖ := by rw [hf_eq]
        _ ≤ ‖S (g.comp T)‖ * ‖z‖ := (S (g.comp T)).le_opNorm z
        _ ≤ (‖S‖ * ‖g.comp T‖) * ‖z‖ := by gcongr; exact S.le_opNorm _
        _ ≤ (1 * (‖g‖ * ‖T‖)) * ‖z‖ := by gcongr; exact g.opNorm_comp_le T
        _ = ‖T‖ * ‖z‖ := by rw [hg_norm]; ring
  let T_ext : Z →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := f
        map_add' := hf_add
        map_smul' := hf_smul }
      ‖T‖ hf_bound
  refine ⟨T_ext, ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _, fun x => ?_⟩
  · have hK : IsCompact (closure (T '' closedBall (0 : X) 1)) :=
      (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hT
    refine (isCompactOperator_iff_image_closedBall_subset_compact T_ext.toLinearMap zero_lt_one).mpr
      ⟨closure (T '' closedBall (0 : X) 1), hK, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hf_mem z (by simpa [mem_closedBall_zero_iff] using hz)
  · exact hsep fun g => by
      change g (f (ι x)) = g (T x)
      rw [hf_eq, hSι]
      rfl

/-- The dual extension property implies the metric compact-operator extension property. -/
theorem hasMetricCompactExtensionFrom_of_hasDualExtensionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasDualExtensionProperty X) :
    HasMetricCompactExtensionFrom X := by
  intro Z _ _ ι W _ _ T hT ε hε
  rcases hX Z ι with ⟨S, hS, hSι⟩
  rcases exists_compact_extension_of_dual_extension_operator ι T hT S hS hSι with
    ⟨T_ext, hcomp, hnorm, hext⟩
  exact ⟨T_ext, hcomp, by linarith, hext⟩

/-! ### Finite-dimensional Lindenstrauss characterization equivalences -/

/-- In a proper metric space, the exact `n.2`-ball intersection property for all `n`
implies the full binary intersection property via Cantor's intersection theorem. -/
lemma hasBinaryIP_of_forall_hasN2IP_proper
    {X : Type u} [MetricSpace X] [ProperSpace X]
    (hX : ∀ n, HasN2IP X n) :
    HasBinaryIP X := by
  apply hasBinaryIP_of_hasFiniteBinaryIP
  exact hX

/-- For a finite-dimensional real normed space `X`, the metric compact-operator extension
property implies the almost `n.2`-ball intersection property for every `n : ℕ`. -/
lemma hasAlmostN2IP_of_hasMetricCompactExtensionFrom_finiteDim
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : HasMetricCompactExtensionFrom X) (n : ℕ) :
    HasAlmostN2IP X n := by
  intro x r hr ε hε
  let ι := evalToLpTop X
  let R : ℝ := ∑ i : Fin n, max (r i) 0 + 1
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ i : Fin n, max (r i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    linarith
  have hδ_pos : 0 < ε / R := div_pos hε hR_pos
  have hid_comp : IsCompactOperator (ContinuousLinearMap.id ℝ X) :=
    ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one⟩
  rcases hX _ ι X (ContinuousLinearMap.id ℝ X) hid_comp (ε / R) hδ_pos with
    ⟨P, _, hPnorm, hPι⟩
  have hP_le : ‖P‖ ≤ 1 + ε / R := by
    have hid : ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hpair : PairwiseIntersectingBalls
      (fun i : ULift.{u} (Fin n) => ι (x i.down)) (fun i => r i.down) := by
    intro i j
    rcases hr i.down j.down with ⟨y, hyi, hyj⟩
    refine ⟨ι y, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, ι.isometry.dist_eq] using hyi
    · simpa [Metric.mem_closedBall, ι.isometry.dist_eq] using hyj
  rcases hasBinaryIP_lp_top_real (Metric.closedBall (0 : StrongDual ℝ X) 1) _ _ _ hpair with
    ⟨z, hz⟩
  refine ⟨P z, Set.mem_iInter.2 fun i => ?_⟩
  have hzi : dist z (ι (x i)) ≤ r i := by
    simpa [Metric.mem_closedBall] using Set.mem_iInter.1 hz (ULift.up i)
  have hri_nonneg : 0 ≤ r i := dist_nonneg.trans hzi
  have hri_le_R : r i ≤ R := by
    have hle : max (r i) 0 ≤ ∑ j : Fin n, max (r j) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right (r j) 0) (Finset.mem_univ i)
    linarith [le_max_left (r i) 0]
  have hPxi : P (ι (x i)) = x i := hPι (x i)
  rw [Metric.mem_closedBall, ← hPxi, dist_eq_norm, ← map_sub]
  calc
    ‖P (z - ι (x i))‖ ≤ ‖P‖ * ‖z - ι (x i)‖ := P.le_opNorm _
    _ = ‖P‖ * dist z (ι (x i)) := by rw [dist_eq_norm]
    _ ≤ (1 + ε / R) * r i := by gcongr
    _ = r i + (ε / R) * r i := by ring
    _ ≤ r i + (ε / R) * R := by gcongr
    _ = r i + ε := by field_simp [hR_pos.ne']

/-- Every space linearly isometrically isomorphic to `ℓ_∞ᵐ` satisfies the finite-dimensional
`ℓ_∞`-approximation property. -/
lemma hasFiniteDimLInftyApprox_of_linearIsometryEquiv_piLp_top
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (e : X ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin m => ℝ)) :
    HasFiniteDimLInftyApprox X := by
  intro E _ ε hε
  refine ⟨m, e.toLinearIsometry.toContinuousLinearMap.comp E.subtypeL, fun x => ?_⟩
  have hnorm : ‖(e.toLinearIsometry.toContinuousLinearMap.comp E.subtypeL) x‖ = ‖x‖ := by
    simp [e.norm_map]
  exact ⟨hnorm.ge, by rw [hnorm]; nlinarith [norm_nonneg x]⟩

/-- Full finite-dimensional Lindenstrauss equivalence theorem: for a finite-dimensional
real normed space `X`, the binary intersection property, the finite binary intersection
property, `∀ n, HasN2IP X n`, `∀ n, HasAlmostN2IP X n`, the dual extension property, and
the metric compact-operator extension property are all pairwise equivalent. -/
theorem finiteDim_lindenstrauss_equivalences
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    (HasBinaryIP X ↔ HasFiniteBinaryIP X) ∧
    (HasFiniteBinaryIP X ↔ ∀ n, HasN2IP X n) ∧
    ((∀ n, HasN2IP X n) ↔ ∀ n, HasAlmostN2IP X n) ∧
    ((∀ n, HasAlmostN2IP X n) ↔ HasDualExtensionProperty X) ∧
    (HasDualExtensionProperty X ↔ HasMetricCompactExtensionFrom X) := by
  have h12 : HasBinaryIP X → HasFiniteBinaryIP X := fun h => h.toHasFiniteBinaryIP
  have h23 : HasFiniteBinaryIP X → ∀ n, HasN2IP X n := fun h => h
  have h31 : (∀ n, HasN2IP X n) → HasBinaryIP X := hasBinaryIP_of_forall_hasN2IP_proper
  have h34 : (∀ n, HasN2IP X n) → ∀ n, HasAlmostN2IP X n := fun h n => (h n).toHasAlmostN2IP
  have h43 : (∀ n, HasAlmostN2IP X n) → ∀ n, HasN2IP X n :=
    fun h n => hasN2IP_of_hasAlmostN2IP (h n)
  have h15 : HasBinaryIP X → HasDualExtensionProperty X := fun h =>
    hasDualExtensionProperty_of_hasNormOneRetractionProperty
      (hasNormOneRetractionProperty_of_hasBinaryIP h)
  have h56 : HasDualExtensionProperty X → HasMetricCompactExtensionFrom X :=
    hasMetricCompactExtensionFrom_of_hasDualExtensionProperty
  have h64 : HasMetricCompactExtensionFrom X → ∀ n, HasAlmostN2IP X n :=
    hasAlmostN2IP_of_hasMetricCompactExtensionFrom_finiteDim
  refine ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩, ⟨h34, h43⟩,
    ⟨fun h => h15 (h31 (h43 h)), fun h => h64 (h56 h)⟩,
    ⟨h56, fun h => h15 (h31 (h43 (h64 h)))⟩⟩

/-- Every finite-dimensional `L¹`-predual satisfies all the Lindenstrauss characterization
properties: `HasBinaryIP`, `HasDualExtensionProperty`, `HasFiniteDimLInftyApprox`,
`HasMetricCompactExtensionFrom`, `HasCompactExtensionFrom`, and `HasN2IP X 4`. -/
theorem isFiniteDimL1Predual_implies_lindenstrauss_properties
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : IsFiniteDimL1Predual X) :
    HasBinaryIP X ∧
    HasDualExtensionProperty X ∧
    HasFiniteDimLInftyApprox X ∧
    HasMetricCompactExtensionFrom X ∧
    HasCompactExtensionFrom X ∧
    HasN2IP X 4 := by
  rcases (isFiniteDimL1Predual_iff_linearIsometryEquiv_piLp_top X).mp hX with ⟨m, ⟨e⟩⟩
  have hbin_pi : HasBinaryIP (PiLp ⊤ (fun _ : Fin m => ℝ)) :=
    hasBinaryIP_piLp_top fun _ => hasBinaryIP_real
  have hpi := finiteDim_lindenstrauss_equivalences (PiLp ⊤ (fun _ : Fin m => ℝ))
  have hn_pi : ∀ n, HasN2IP (PiLp ⊤ (fun _ : Fin m => ℝ)) n :=
    hpi.2.1.mp (hpi.1.mp hbin_pi)
  have hn : ∀ n, HasN2IP X n := fun n => (hn_pi n).of_linearIsometryEquiv e
  have heq := finiteDim_lindenstrauss_equivalences X
  have hfin : HasFiniteBinaryIP X := heq.2.1.mpr hn
  have hbin : HasBinaryIP X := heq.1.mpr hfin
  have halm : ∀ n, HasAlmostN2IP X n := heq.2.2.1.mp hn
  have hdual : HasDualExtensionProperty X := heq.2.2.2.1.mp halm
  have hmcomp : HasMetricCompactExtensionFrom X := heq.2.2.2.2.mp hdual
  exact ⟨hbin, hdual, hasFiniteDimLInftyApprox_of_linearIsometryEquiv_piLp_top e,
    hmcomp, hasCompactExtensionFrom_of_hasMetricCompactExtensionFrom hmcomp, hn 4⟩

/-! ### Sharp Euclidean counterexample (`ℓ₂²`) -/

/-- The 2-dimensional Euclidean plane `ℓ₂²` fails the `4.2`-ball intersection property. -/
theorem not_hasN2IP_four_euclidean_fin2 :
    ¬ HasN2IP (PiLp 2 (fun _ : Fin 2 => ℝ)) 4 := fun h4 =>
  not_hasN2IP_three_euclidean_fin2 (h4.mono (by decide))

/-- The 2-dimensional Euclidean plane `ℓ₂²` fails the metric compact-operator extension
property. -/
theorem not_hasMetricCompactExtensionFrom_euclidean_fin2 :
    ¬ HasMetricCompactExtensionFrom (PiLp 2 (fun _ : Fin 2 => ℝ)) := by
  intro h
  have eqv := finiteDim_lindenstrauss_equivalences (PiLp 2 (fun _ : Fin 2 => ℝ))
  have h4 : HasN2IP (PiLp 2 (fun _ : Fin 2 => ℝ)) 4 :=
    (eqv.2.2.1.mpr (eqv.2.2.2.1.mpr (eqv.2.2.2.2.mpr h))) 4
  exact not_hasN2IP_four_euclidean_fin2 h4

/-- The 2-dimensional Euclidean plane `ℓ₂²` fails the dual extension property. -/
theorem not_hasDualExtensionProperty_euclidean_fin2 :
    ¬ HasDualExtensionProperty (PiLp 2 (fun _ : Fin 2 => ℝ)) := fun h =>
  not_hasMetricCompactExtensionFrom_euclidean_fin2
    (hasMetricCompactExtensionFrom_of_hasDualExtensionProperty h)

/-- The 2-dimensional Euclidean plane `ℓ₂²` is not a finite-dimensional `L¹`-predual. -/
theorem not_isFiniteDimL1Predual_euclidean_fin2 :
    ¬ IsFiniteDimL1Predual (PiLp 2 (fun _ : Fin 2 => ℝ)) := fun h =>
  not_hasN2IP_four_euclidean_fin2
    (isFiniteDimL1Predual_implies_lindenstrauss_properties h).2.2.2.2.2

end PaperLib.Analysis.Normed.L1Predual.DualL1Characterization
