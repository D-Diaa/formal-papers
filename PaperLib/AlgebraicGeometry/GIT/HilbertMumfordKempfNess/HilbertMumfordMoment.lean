/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.GIT.HilbertMumford
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Toric Hilbert–Mumford Criterion and the Kempf–Ness Moment Map Theorem

Analytic, algebraic, and symplectic theory of diagonal $(\mathbb{C}^\times)^r$ actions on
$\mathbb{C}^n$, bridging the combinatorial Hilbert–Mumford numerical criterion with closedness
of orbits and the Kempf–Ness moment map criterion under standard Lean axioms.

## Main declarations

* `torusAction`, `torusOrbit`, `torusStabilizer`, `weightSupport`, `weightPolytope`,
  `torusWeightSpace`, `iSup_torusWeightSpace_eq_top`, `torusWeightSpace_iSupIndep`,
  `torusWeightSpace_isInternal`
* `hilbertMumfordTorusWeight`, `hilbertMumfordTorusWeight_eq_mumfordMinWeight`,
  `hilbertMumfordTorusWeight_eq_neg_hilbertMumfordWeight`
* `torusNormSq`, `kempfNessPotential`, `torusMomentMap`, `convexOn_kempfNessPotential`,
  `hasDerivAt_kempfNessPotential_dir`, `kempfNess_normSqCrit_iff_momentZero`,
  `kempfNess_exists_min_iff_closedOrbit_iff_momentZero`,
  `kempfNess_momentZero_unique_mod_unitary`
* `torusSemistable_tfae`, `torusSemistable_iff_zeroInWeightPolytope`, `torusStable_tfae`,
  `torusStable_iff_zeroInInteriorWeightPolytope`
* `witness_scaling1D_stable`, `witness_scaling1D_unstable`,
  `witness_semistable1D_strict`, `witness_triangle2D_stable`
-/

public section

namespace AlgebraicGeometry.MilnorMumfordCongruence

open scoped BigOperators

variable {r n : ℕ}

/-! ### Private Helpers -/

private theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroupWithZero G] (s : Finset ι)
    {a : G} (ha : a ≠ 0) (f : ι → ℤ) : (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

private theorem real_exp_zpow (x : ℝ) (k : ℤ) : (Real.exp x) ^ k = Real.exp ((k : ℝ) * x) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]

private theorem cont_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contAt_prod {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℂ}
    {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i ∈ s, f i y) x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cont_sup' {ι X : Type*} [TopologicalSpace X] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq :
        (fun x => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
        (f a) ⊔ (fun x => s.sup' hs (fun i => f i x)) := by
      ext x; exact Finset.sup'_cons hs (fun i => f i x)
    rw [heq]; exact (hf a (Finset.mem_cons_self a s)).sup'
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem swap_sum_weight {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (w : ι → (Fin r → ℤ)) (x : Fin r → ℝ) :
    (∑ i ∈ s, a i * ∑ j : Fin r, (w i j : ℝ) * x j) =
      ∑ j : Fin r, (∑ i ∈ s, a i * (w i j : ℝ)) * x j := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem sup_weight_hom (w : Fin n → (Fin r → ℤ)) {s : Finset (Fin n)} (hs : s.Nonempty)
    {a : ℝ} (ha : 0 < a) (x : Fin r → ℝ) :
    (s.sup' hs fun i => ∑ j : Fin r, (w i j : ℝ) * (a * x j)) =
      a * (s.sup' hs fun i => ∑ j : Fin r, (w i j : ℝ) * x j) := by
  have hlin : ∀ i : Fin n, ∑ j : Fin r, (w i j : ℝ) * (a * x j) =
      a * ∑ j : Fin r, (w i j : ℝ) * x j := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i hi; rw [hlin i]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun i => ∑ j : Fin r, (w i j : ℝ) * x j) hi) ha.le
  · rcases Finset.exists_mem_eq_sup' hs (fun i => ∑ j : Fin r, (w i j : ℝ) * x j) with
      ⟨i, hi, h⟩
    rw [h, ← hlin i]
    exact Finset.le_sup' (f := fun i => ∑ j : Fin r, (w i j : ℝ) * (a * x j)) hi

private theorem linearMap_pi_eq_dot {K : Type*} [Field K] (φ : (Fin r → K) →ₗ[K] K)
    (z : Fin r → K) : φ z = ∑ j : Fin r, z j * φ (Pi.single j 1) := by
  classical
  have hz : z = ∑ j : Fin r, z j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul]

private theorem clear_rat_denom {ι : Type*} (s : Finset ι) (a : ι → ℚ) :
    ∃ (D : ℕ) (c : ι → ℤ), 0 < D ∧ ∀ i ∈ s, (c i : ℚ) = (D : ℚ) * a i := by
  let D : ℕ := ∏ i ∈ s, (a i).den
  refine ⟨D, fun i => (a i).num * ((D / (a i).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => (a i).pos, fun i hi => ?_⟩
  have hmul : ((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hi)
  have hden : ((a i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a i).pos.ne'
  have hq : a i = ((a i).num : ℚ) / ((a i).den : ℚ) := (Rat.num_div_den (a i)).symm
  push_cast
  calc ((a i).num : ℚ) * ((D / (a i).den : ℕ) : ℚ)
      = ((a i).num : ℚ) * (((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ)) /
          ((a i).den : ℚ) := by field_simp [hden]
    _ = (D : ℚ) * (((a i).num : ℚ) / ((a i).den : ℚ)) := by rw [hmul]; ring
    _ = (D : ℚ) * a i := by rw [← hq]

private theorem coercive_on_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (φ : E → ℝ) (hφ_cont : Continuous φ)
    (hφ_zero : φ 0 = 0) (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z : E, φ (t • z) = t * φ z)
    (hφ_pos : ∀ z ∈ W, ‖z‖ = 1 → 0 < φ z)
    (hne : ((W : Set E) ∩ Metric.sphere (0 : E) 1).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ W, c * ‖z‖ ≤ φ z := by
  have hK : IsCompact ((W : Set E) ∩ Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
  rcases hK.exists_isMinOn hne hφ_cont.continuousOn with ⟨z₀, hz₀K, hz₀min⟩
  refine ⟨φ z₀, hφ_pos z₀ hz₀K.1 (by simpa [Metric.mem_sphere] using hz₀K.2), fun z hzW => ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp [hφ_zero]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hsph : ‖z‖⁻¹ • z ∈ (W : Set E) ∩ Metric.sphere (0 : E) 1 := by
      refine ⟨W.smul_mem ‖z‖⁻¹ hzW, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le,
        inv_mul_cancel₀ hn.ne']
    have hle : φ z₀ ≤ ‖z‖⁻¹ * φ z := by
      simpa [hφ_hom ‖z‖⁻¹ (inv_pos.mpr hn) z] using hz₀min hsph
    have := mul_le_mul_of_nonneg_left hle hn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_comm] at this

private theorem le_radius_of_exp_bound {m₀ c s B : ℝ} (hm₀ : 0 < m₀) (hc : 0 < c)
    (h : m₀ * Real.exp (2 * c * s) ≤ B) :
    s ≤ max (Real.log (max (B / m₀) 1) / (2 * c)) 0 := by
  have hlog : 2 * c * s ≤ Real.log (max (B / m₀) 1) := by
    rw [← Real.log_exp (2 * c * s)]
    exact Real.log_le_log (Real.exp_pos _)
      (((le_div_iff₀ hm₀).mpr (by linarith)).trans (le_max_left _ _))
  exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mpr (by linarith)).trans (le_max_left _ _)

/-! ### Section 1: Algebraic Torus Action and Weight-Space Decomposition -/

section TorusAction

variable (w : Fin n → (Fin r → ℤ))

/-- Diagonal $(\mathbb{C}^\times)^r$-action on $\mathbb{C}^n$ with integer weights $w$. -/
noncomputable def torusAction (t : Fin r → ℂˣ) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (∏ j : Fin r, (t j : ℂ) ^ (w i j)) * v i

theorem torusAction_def (t : Fin r → ℂˣ) (v : Fin n → ℂ) :
    torusAction w t v = fun i => (∏ j : Fin r, (t j : ℂ) ^ (w i j)) * v i := by rfl

@[simp] theorem torusAction_apply (t : Fin r → ℂˣ) (v : Fin n → ℂ) (i : Fin n) :
    torusAction w t v i = (∏ j : Fin r, (t j : ℂ) ^ (w i j)) * v i := by rfl

@[simp] theorem torusAction_one (v : Fin n → ℂ) : torusAction w 1 v = v := by
  ext i; simp [torusAction_apply]

theorem torusAction_mul (t₁ t₂ : Fin r → ℂˣ) (v : Fin n → ℂ) :
    torusAction w (t₁ * t₂) v = torusAction w t₁ (torusAction w t₂ v) := by
  ext i; simp only [torusAction_apply, Pi.mul_apply, Units.val_mul, ← mul_assoc]; congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => mul_zpow (t₁ j : ℂ) (t₂ j : ℂ) (w i j)

@[simp] theorem torusAction_zero (t : Fin r → ℂˣ) : torusAction w t 0 = 0 := by
  ext i; simp [torusAction_apply]

theorem torusAction_add (t : Fin r → ℂˣ) (u v : Fin n → ℂ) :
    torusAction w t (u + v) = torusAction w t u + torusAction w t v := by
  ext i; simp [torusAction_apply, mul_add]

theorem torusAction_smul (t : Fin r → ℂˣ) (a : ℂ) (v : Fin n → ℂ) :
    torusAction w t (a • v) = a • torusAction w t v := by ext i; simp [torusAction_apply]; ring

theorem torusAction_linear (t : Fin r → ℂˣ) (a b : ℂ) (u v : Fin n → ℂ) :
    torusAction w t (a • u + b • v) = a • torusAction w t u + b • torusAction w t v := by
  rw [torusAction_add, torusAction_smul, torusAction_smul]

private theorem prod_units_zpow_ne_zero (t : Fin r → ℂˣ) (χ : Fin r → ℤ) :
    (∏ j : Fin r, (t j : ℂ) ^ (χ j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Units.ne_zero (t j))

/-- The orbit-invariant coordinate weight support of $v \in \mathbb{C}^n$. -/
noncomputable def weightSupport (v : Fin n → ℂ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => ∀ t : Fin r → ℂˣ, torusAction w t v i ≠ 0

@[simp] theorem mem_weightSupport_iff (v : Fin n → ℂ) (i : Fin n) :
    i ∈ weightSupport w v ↔ v i ≠ 0 := by
  classical
  simp only [weightSupport, Finset.mem_filter, Finset.mem_univ, true_and, torusAction_apply]
  exact ⟨fun h => by simpa using h 1, fun h t => mul_ne_zero (prod_units_zpow_ne_zero t (w i)) h⟩

theorem weightSupport_nonempty_iff (v : Fin n → ℂ) : (weightSupport w v).Nonempty ↔ v ≠ 0 :=
  ⟨fun ⟨i, hi⟩ hv => by rw [mem_weightSupport_iff, hv, Pi.zero_apply] at hi; exact hi rfl,
    fun hv => by
      by_contra hne; apply hv; ext i; by_contra hvi
      exact hne ⟨i, (mem_weightSupport_iff w v i).mpr hvi⟩⟩

@[simp] theorem torusAction_support (t : Fin r → ℂˣ) (v : Fin n → ℂ) :
    weightSupport w (torusAction w t v) = weightSupport w v := by
  ext i; simp only [mem_weightSupport_iff, torusAction_apply]
  exact ⟨fun h hv => h (by simp [hv]), fun h => mul_ne_zero (prod_units_zpow_ne_zero t (w i)) h⟩

/-- The complex algebraic torus orbit $T \cdot v \subseteq \mathbb{C}^n$. -/
noncomputable def torusOrbit (v : Fin n → ℂ) : Set (Fin n → ℂ) :=
  Set.range fun t => torusAction w t v

theorem torusOrbit_def (v : Fin n → ℂ) :
    torusOrbit w v = Set.range fun t => torusAction w t v := by rfl

@[simp] theorem mem_torusOrbit_iff (v y : Fin n → ℂ) :
    y ∈ torusOrbit w v ↔ ∃ t : Fin r → ℂˣ, torusAction w t v = y := by rfl

theorem self_mem_torusOrbit (v : Fin n → ℂ) : v ∈ torusOrbit w v := ⟨1, torusAction_one w v⟩

theorem torusOrbit_eq_of_mem {v u : Fin n → ℂ} (hu : u ∈ torusOrbit w v) :
    torusOrbit w u = torusOrbit w v := by
  rcases hu with ⟨t₀, rfl⟩
  ext y; refine ⟨fun ⟨t, ht⟩ => ⟨t * t₀, by dsimp only at ht ⊢; rwa [torusAction_mul]⟩,
    fun ⟨t, ht⟩ => ⟨t * t₀⁻¹, by dsimp only at ht ⊢; rw [← torusAction_mul, mul_assoc,
      inv_mul_cancel, mul_one, ht]⟩⟩

/-- The stabilizer subgroup $\mathrm{Stab}_T(v) \le (\mathbb{C}^\times)^r$. -/
def torusStabilizer (v : Fin n → ℂ) : Subgroup (Fin r → ℂˣ) where
  carrier := {t | torusAction w t v = v}
  one_mem' := torusAction_one w v
  mul_mem' {t₁ t₂} h₁ h₂ := by change torusAction w (t₁ * t₂) v = v; rw [torusAction_mul, h₂, h₁]
  inv_mem' {t} ht := by
    change torusAction w t⁻¹ v = v
    calc torusAction w t⁻¹ v = torusAction w t⁻¹ (torusAction w t v) := by rw [ht]
      _ = torusAction w (t⁻¹ * t) v := by rw [← torusAction_mul]
      _ = v := by rw [inv_mul_cancel, torusAction_one]

@[simp] theorem mem_torusStabilizer_iff (v : Fin n → ℂ) (t : Fin r → ℂˣ) :
    t ∈ torusStabilizer w v ↔ torusAction w t v = v := by rfl

theorem mem_torusStabilizer_iff_forall_mem_support (v : Fin n → ℂ) (t : Fin r → ℂˣ) :
    t ∈ torusStabilizer w v ↔
      ∀ i ∈ weightSupport w v, (∏ j : Fin r, (t j : ℂ) ^ (w i j)) = 1 := by
  rw [mem_torusStabilizer_iff]
  refine ⟨fun h i hi => mul_right_cancel₀ ((mem_weightSupport_iff w v i).mp hi)
      (by simpa [torusAction_apply] using congr_fun h i), fun h => ?_⟩
  ext i; rw [torusAction_apply]; by_cases hvi : v i = 0
  · simp [hvi]
  · rw [h i ((mem_weightSupport_iff w v i).mpr hvi), one_mul]

/-- The real weight polytope $\mathrm{conv}\{w_i : v_i \neq 0\} \subseteq \mathbb{R}^r$. -/
noncomputable def weightPolytope (v : Fin n → ℂ) : Set (Fin r → ℝ) :=
  convexHull ℝ ((fun i j => (w i j : ℝ)) '' (weightSupport w v : Set (Fin n)))

theorem weightPolytope_def (v : Fin n → ℂ) :
    weightPolytope w v =
      convexHull ℝ ((fun i j => (w i j : ℝ)) '' (weightSupport w v : Set (Fin n))) := by rfl

/-- The weight space $V_\chi \subseteq \mathbb{C}^n$ for $\chi : \mathrm{Fin}\,r \to \mathbb{Z}$. -/
def torusWeightSpace (χ : Fin r → ℤ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ t : Fin r → ℂˣ, torusAction w t v = (∏ j : Fin r, (t j : ℂ) ^ (χ j)) • v}
  zero_mem' _ := by simp
  add_mem' {_ _} hu hv t := by rw [torusAction_add, hu t, hv t, smul_add]
  smul_mem' _ {_} hv t := by rw [torusAction_smul, hv t, smul_comm]

@[simp] theorem mem_torusWeightSpace_iff (χ : Fin r → ℤ) (v : Fin n → ℂ) :
    v ∈ torusWeightSpace w χ ↔
      ∀ t : Fin r → ℂˣ, torusAction w t v = (∏ j : Fin r, (t j : ℂ) ^ (χ j)) • v := by rfl

private theorem eq_of_prod_zpow_eq {χ₁ χ₂ : Fin r → ℤ}
    (h : ∀ t : Fin r → ℂˣ, (∏ j : Fin r, (t j : ℂ) ^ (χ₁ j)) =
      ∏ j : Fin r, (t j : ℂ) ^ (χ₂ j)) : χ₁ = χ₂ := by
  ext k; classical
  let t : Fin r → ℂˣ := fun j => if j = k then Units.mk0 (2 : ℂ) two_ne_zero else 1
  have hsingle : ∀ χ : Fin r → ℤ, (∏ j : Fin r, (t j : ℂ) ^ (χ j)) = (2 : ℂ) ^ (χ k) := fun χ => by
    rw [Finset.prod_eq_single k (fun j _ hjk => by simp [t, hjk])
      (fun hk => absurd (Finset.mem_univ k) hk)]; simp [t]
  have ht := h t; rw [hsingle χ₁, hsingle χ₂] at ht
  have hnorm : ‖(2 : ℂ) ^ (χ₁ k)‖ = ‖(2 : ℂ) ^ (χ₂ k)‖ := congrArg norm ht
  simp only [norm_zpow, Complex.norm_ofNat] at hnorm
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hnorm

theorem mem_torusWeightSpace_iff_support (χ : Fin r → ℤ) (v : Fin n → ℂ) :
    v ∈ torusWeightSpace w χ ↔ ∀ i : Fin n, v i ≠ 0 → w i = χ := by
  rw [mem_torusWeightSpace_iff]
  refine ⟨fun hv i hvi => eq_of_prod_zpow_eq fun t => mul_right_cancel₀ hvi
      (by simpa [torusAction_apply] using congr_fun (hv t) i), fun h t => ?_⟩
  ext i; simp only [torusAction_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hvi : v i = 0
  · simp [hvi]
  · rw [h i hvi]

theorem iSup_torusWeightSpace_eq_top : (⨆ χ : Fin r → ℤ, torusWeightSpace w χ) = ⊤ := by
  classical rw [eq_top_iff]; intro v _
  have hv : v = ∑ i : Fin n, Pi.single i (v i) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]; refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (w i) ?_
  rw [mem_torusWeightSpace_iff_support]; intro j hj
  have hij : j = i := by by_contra hne; exact hj (by simp [hne])
  rw [hij]

theorem torusWeightSpace_iSupIndep : iSupIndep (torusWeightSpace w) := by
  rw [iSupIndep_def]; intro χ; rw [Submodule.disjoint_def]; intro v hv₁ hv₂
  let N : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {u | ∀ i : Fin n, w i = χ → u i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {_ _} ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun _ {_} ha i hi => by simp [ha i hi] }
  have hle : (⨆ (χ' : Fin r → ℤ) (_ : χ' ≠ χ), torusWeightSpace w χ') ≤ N :=
    iSup₂_le fun χ' hne u hu i hi => by
      rw [mem_torusWeightSpace_iff_support] at hu
      by_contra hui; exact hne ((hu i hui).symm.trans hi)
  rw [mem_torusWeightSpace_iff_support] at hv₁
  ext i; by_contra hvi; exact hvi ((hle hv₂) i (hv₁ i hvi))

theorem torusWeightSpace_isInternal : DirectSum.IsInternal (torusWeightSpace w) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (torusWeightSpace_iSupIndep w) (iSup_torusWeightSpace_eq_top w)

/-! ### Section 2: Hilbert–Mumford Numerical Weight -/

/-- The integer pairing $\langle u, \lambda \rangle = \sum_{j=1}^r u_j \lambda_j$ on
$\mathbb{Z}^r$. -/
def torusWeightPairing (r : ℕ) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun u l => ∑ j : Fin r, u j * l j)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

@[simp] theorem torusWeightPairing_apply (r : ℕ) (u l : Fin r → ℤ) :
    torusWeightPairing r u l = ∑ j : Fin r, u j * l j := by rfl

/-- The Hilbert–Mumford numerical weight $\mu(v, \lambda) = \min_{i \in \mathrm{supp}(v)}
\langle w_i, \lambda \rangle$. -/
noncomputable def hilbertMumfordTorusWeight (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) : ℤ := (weightSupport w v).inf' hv fun i => ∑ j : Fin r, w i j * lam j

theorem hilbertMumfordTorusWeight_def (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) : hilbertMumfordTorusWeight w v hv lam =
      (weightSupport w v).inf' hv fun i => ∑ j : Fin r, w i j * lam j := by rfl

theorem hilbertMumfordTorusWeight_le_of_ne_zero (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) {i : Fin n} (hi : v i ≠ 0) :
    hilbertMumfordTorusWeight w v hv lam ≤ ∑ j : Fin r, w i j * lam j := by
  rw [hilbertMumfordTorusWeight_def]; exact Finset.inf'_le _ ((mem_weightSupport_iff w v i).mpr hi)

theorem hilbertMumfordTorusWeight_le_iff (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) (k : ℤ) : hilbertMumfordTorusWeight w v hv lam ≤ k ↔
      ∃ i ∈ weightSupport w v, ∑ j : Fin r, w i j * lam j ≤ k := by
  rw [hilbertMumfordTorusWeight_def, Finset.inf'_le_iff]

theorem hilbertMumfordTorusWeight_lt_iff (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) (k : ℤ) : hilbertMumfordTorusWeight w v hv lam < k ↔
      ∃ i ∈ weightSupport w v, ∑ j : Fin r, w i j * lam j < k := by
  rw [hilbertMumfordTorusWeight_def, Finset.inf'_lt_iff]

theorem le_hilbertMumfordTorusWeight_iff (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) (k : ℤ) : k ≤ hilbertMumfordTorusWeight w v hv lam ↔
      ∀ i ∈ weightSupport w v, k ≤ ∑ j : Fin r, w i j * lam j := by
  rw [hilbertMumfordTorusWeight_def, Finset.le_inf'_iff]

theorem lt_hilbertMumfordTorusWeight_iff (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (lam : Fin r → ℤ) (k : ℤ) : k < hilbertMumfordTorusWeight w v hv lam ↔
      ∀ i ∈ weightSupport w v, k < ∑ j : Fin r, w i j * lam j := by
  rw [hilbertMumfordTorusWeight_def, Finset.lt_inf'_iff]

@[simp] theorem hilbertMumfordTorusWeight_zero (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty) :
    hilbertMumfordTorusWeight w v hv 0 = 0 := by
  have ⟨i, hi⟩ := hv
  exact le_antisymm ((hilbertMumfordTorusWeight_le_iff w v hv 0 0).mpr ⟨i, hi, by simp⟩)
    ((le_hilbertMumfordTorusWeight_iff w v hv 0 0).mpr fun _ _ => by simp)

theorem hilbertMumfordTorusWeight_nsmul (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (c : ℕ) (lam : Fin r → ℤ) : hilbertMumfordTorusWeight w v hv (c • lam) =
      (c : ℤ) * hilbertMumfordTorusWeight w v hv lam := by
  have hlin : ∀ i : Fin n, ∑ j : Fin r, w i j * (c • lam) j =
      (c : ℤ) * ∑ j : Fin r, w i j * lam j := fun i => by
    simp only [Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply le_antisymm
  · rcases Finset.exists_mem_eq_inf' hv (fun i => ∑ j : Fin r, w i j * lam j) with ⟨i, hi, heq⟩
    rw [hilbertMumfordTorusWeight_def, hilbertMumfordTorusWeight_def, heq]
    exact (Finset.inf'_le (f := fun i => ∑ j : Fin r, w i j * (c • lam) j) hi).trans_eq (hlin i)
  · rw [le_hilbertMumfordTorusWeight_iff]; intro i hi; rw [hlin i]
    exact mul_le_mul_of_nonneg_left
      (hilbertMumfordTorusWeight_le_of_ne_zero w v hv lam ((mem_weightSupport_iff w v i).mp hi))
      (Int.natCast_nonneg c)

theorem hilbertMumfordTorusWeight_torusAction (t : Fin r → ℂˣ) (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (lam : Fin r → ℤ) :
    hilbertMumfordTorusWeight w (torusAction w t v) (by rwa [torusAction_support]) lam =
      hilbertMumfordTorusWeight w v hv lam := by
  simp only [hilbertMumfordTorusWeight_def]; congr 1; exact torusAction_support w t v

theorem hilbertMumfordTorusWeight_eq_mumfordMinWeight (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (lam : Fin r → ℤ) :
    hilbertMumfordTorusWeight w v hv lam =
      AlgebraicGeometry.mumfordMinWeight (fun i l => ∑ j : Fin r, w i j * l j)
        (weightSupport w v) hv lam := by
  rw [hilbertMumfordTorusWeight_def, AlgebraicGeometry.mumfordMinWeight_def]

theorem hilbertMumfordTorusWeight_eq_neg_hilbertMumfordWeight (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (lam : Fin r → ℤ) :
    hilbertMumfordTorusWeight w v hv lam =
      -AlgebraicGeometry.hilbertMumfordWeight (torusWeightPairing r)
        ((weightSupport w v).image w) (hv.image w) lam := by
  rw [AlgebraicGeometry.hilbertMumfordWeight_eq_neg_inf', neg_neg, Finset.inf'_image,
    hilbertMumfordTorusWeight_def]; rfl

/-! ### Section 3: Kempf–Ness Potential, Moment Map, and Closed-Orbit Theorem -/
/-- The squared Euclidean norm $\|v\|^2 = \sum_{i=1}^n |v_i|^2$ on $\mathbb{C}^n$. -/
noncomputable def torusNormSq (v : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2

theorem torusNormSq_def (v : Fin n → ℂ) : torusNormSq v = ∑ i : Fin n, ‖v i‖ ^ 2 := by rfl

theorem torusNormSq_nonneg (v : Fin n → ℂ) : 0 ≤ torusNormSq v := by
  rw [torusNormSq_def]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem torusNormSq_zero : torusNormSq (0 : Fin n → ℂ) = 0 := by simp [torusNormSq_def]

/-- The log-orbit Kempf–Ness potential
$\Phi_v(x) = \sum_{i=1}^n |v_i|^2 \exp\bigl(2 \sum_{j=1}^r w_{ij} x_j\bigr)$. -/
noncomputable def kempfNessPotential (v : Fin n → ℂ) (x : Fin r → ℝ) : ℝ :=
  ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j)

theorem kempfNessPotential_def (v : Fin n → ℂ) (x : Fin r → ℝ) :
    kempfNessPotential w v x =
      ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j) := by rfl

@[simp] theorem kempfNessPotential_zero (v : Fin n → ℂ) :
    kempfNessPotential w v 0 = torusNormSq v := by simp [kempfNessPotential_def, torusNormSq_def]

/-- The symplectic moment map $\mu(v)_j = \sum_{i=1}^n |v_i|^2 w_{ij}$ for $(S^1)^r$. -/
noncomputable def torusMomentMap (v : Fin n → ℂ) : Fin r → ℝ :=
  fun j => ∑ i : Fin n, ‖v i‖ ^ 2 * (w i j : ℝ)

theorem torusMomentMap_def (v : Fin n → ℂ) :
    torusMomentMap w v = fun j => ∑ i : Fin n, ‖v i‖ ^ 2 * (w i j : ℝ) := by rfl

@[simp] theorem torusMomentMap_apply (v : Fin n → ℂ) (j : Fin r) :
    torusMomentMap w v j = ∑ i : Fin n, ‖v i‖ ^ 2 * (w i j : ℝ) := by rfl

@[simp] theorem torusMomentMap_zero : torusMomentMap w 0 = 0 := by
  ext j; simp [torusMomentMap_apply]

private noncomputable def expTorus (x : Fin r → ℝ) : Fin r → ℂˣ := fun j =>
  Units.mk0 ((Real.exp (x j) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (x j)))

private theorem log_norm_expTorus (x : Fin r → ℝ) (j : Fin r) :
    Real.log ‖(expTorus x j : ℂ)‖ = x j := by simp [expTorus]

private theorem norm_prod_units_zpow (t : Fin r → ℂˣ) (χ : Fin r → ℤ) :
    ‖∏ j : Fin r, (t j : ℂ) ^ (χ j)‖ =
      Real.exp (∑ j : Fin r, (χ j : ℝ) * Real.log ‖(t j : ℂ)‖) := by
  rw [norm_prod, Real.exp_sum]; refine Finset.prod_congr rfl fun j _ => ?_
  have hpos : 0 < ‖(t j : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (t j))
  rw [norm_zpow, mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]

private theorem polar_prod_zpow (t : Fin r → ℂˣ) (χ : Fin r → ℤ) :
    (∏ j : Fin r, (t j : ℂ) ^ (χ j)) =
      ((Real.exp (∑ j : Fin r, (χ j : ℝ) * Real.log ‖(t j : ℂ)‖) : ℝ) : ℂ) *
        ∏ j : Fin r, ((t j : ℂ) / (‖(t j : ℂ)‖ : ℂ)) ^ (χ j) := by
  have hmag : (∏ j : Fin r, (‖(t j : ℂ)‖ : ℂ) ^ (χ j)) =
      ((Real.exp (∑ j : Fin r, (χ j : ℝ) * Real.log ‖(t j : ℂ)‖) : ℝ) : ℂ) := by
    have hreal : (∏ j : Fin r, ‖(t j : ℂ)‖ ^ (χ j)) =
        Real.exp (∑ j : Fin r, (χ j : ℝ) * Real.log ‖(t j : ℂ)‖) := by
      simpa [norm_prod, norm_zpow] using norm_prod_units_zpow t χ
    exact_mod_cast hreal
  rw [← hmag, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
  have hnz : (‖(t j : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Units.ne_zero (t j)))
  rw [← mul_zpow, mul_div_cancel₀ _ hnz]

theorem torusNormSq_torusAction (t : Fin r → ℂˣ) (v : Fin n → ℂ) :
    torusNormSq (torusAction w t v) =
      kempfNessPotential w v (fun j => Real.log ‖(t j : ℂ)‖) := by
  rw [torusNormSq_def, kempfNessPotential_def]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusAction_apply, norm_mul, mul_pow, norm_prod_units_zpow, ← Real.exp_nat_mul]
  push_cast; ring

theorem torusNormSq_torusAction_unitary (k : Fin r → ℂˣ) (hk : ∀ j : Fin r, ‖(k j : ℂ)‖ = 1)
    (v : Fin n → ℂ) : torusNormSq (torusAction w k v) = torusNormSq v := by
  rw [torusNormSq_torusAction, show (fun j => Real.log ‖(k j : ℂ)‖) = 0 by ext j; simp [hk j],
    kempfNessPotential_zero]

theorem torusMomentMap_torusAction_unitary (k : Fin r → ℂˣ) (hk : ∀ j : Fin r, ‖(k j : ℂ)‖ = 1)
    (v : Fin n → ℂ) : torusMomentMap w (torusAction w k v) = torusMomentMap w v := by
  ext j; simp only [torusMomentMap_apply, torusAction_apply, norm_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod : ‖∏ l : Fin r, (k l : ℂ) ^ (w i l)‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun l _ => by rw [norm_zpow, hk l, one_zpow]
  rw [hprod, one_mul]

theorem convexOn_kempfNessPotential (v : Fin n → ℂ) :
    ConvexOn ℝ Set.univ (kempfNessPotential w v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [kempfNessPotential_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlin : 2 * ∑ j : Fin r, (w i j : ℝ) * (a • x + b • y) j =
      a * (2 * ∑ j : Fin r, (w i j : ℝ) * x j) + b * (2 * ∑ j : Fin r, (w i j : ℝ) * y j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp := convexOn_exp.2 (Set.mem_univ (2 * ∑ j : Fin r, (w i j : ℝ) * x j))
    (Set.mem_univ (2 * ∑ j : Fin r, (w i j : ℝ) * y j)) ha hb hab
  simp only [smul_eq_mul] at hexp
  have hgoal : ‖v i‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * (a • x + b • y) j) ≤
      a * (‖v i‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j)) +
      b * (‖v i‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * y j)) := by
    rw [hlin]; nlinarith [sq_nonneg ‖v i‖]
  simpa only [Finset.mul_sum] using hgoal

theorem hasDerivAt_kempfNessPotential_dir (v : Fin n → ℂ) (h : Fin r → ℝ) :
    HasDerivAt (fun s : ℝ => kempfNessPotential w v (s • h))
      (2 * ∑ j : Fin r, torusMomentMap w v j * h j) 0 := by
  have hfun : (fun s : ℝ => kempfNessPotential w v (s • h)) = fun s : ℝ =>
      ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp ((2 * ∑ j : Fin r, (w i j : ℝ) * h j) * s) := by
    ext s; simp only [kempfNessPotential_def, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_; congr 2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 * (Real.exp ((2 * ∑ j : Fin r, (w i j : ℝ) * h j) * 0) *
      (2 * ∑ j : Fin r, (w i j : ℝ) * h j)) = 2 * ∑ j : Fin r, torusMomentMap w v j * h j := by
    simp only [mul_zero, Real.exp_zero, one_mul, torusMomentMap_apply, ← mul_assoc]
    rw [← swap_sum_weight Finset.univ (fun i => ‖v i‖ ^ 2) w h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hfun, ← hsum]; refine HasDerivAt.fun_sum fun i _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => (2 * ∑ j : Fin r, (w i j : ℝ) * h j) * s)
      (2 * ∑ j : Fin r, (w i j : ℝ) * h j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ∑ j : Fin r, (w i j : ℝ) * h j)
  exact (hlin.exp).const_mul (‖v i‖ ^ 2)

private theorem kempfNessPotential_sub_eq (v : Fin n → ℂ) (x : Fin r → ℝ) :
    kempfNessPotential w v x - torusNormSq v - 2 * ∑ j : Fin r, torusMomentMap w v j * x j =
      ∑ i : Fin n, ‖v i‖ ^ 2 * (Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j) - 1 -
        2 * ∑ j : Fin r, (w i j : ℝ) * x j) := by
  have hlin : 2 * ∑ j : Fin r, torusMomentMap w v j * x j =
      ∑ i : Fin n, ‖v i‖ ^ 2 * (2 * ∑ j : Fin r, (w i j : ℝ) * x j) := by
    simp only [torusMomentMap_apply]
    rw [← swap_sum_weight Finset.univ (fun i => ‖v i‖ ^ 2) w x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [kempfNessPotential_def, torusNormSq_def, hlin, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Kempf–Ness Critical-Point Theorem**: $v \in \mathbb{C}^n$ minimizes $\|t \cdot v\|^2$ over
$(\mathbb{C}^\times)^r \cdot v$ iff $\mu(v) = 0$, and iff every directional derivative of
$\Phi_v$ at $0$ vanishes. -/
theorem kempfNess_normSqCrit_iff_momentZero (v : Fin n → ℂ) :
    ((∀ t : Fin r → ℂˣ, torusNormSq v ≤ torusNormSq (torusAction w t v)) ↔
      torusMomentMap w v = 0) ∧
    (torusMomentMap w v = 0 ↔
      ∀ h : Fin r → ℝ, deriv (fun s : ℝ => kempfNessPotential w v (s • h)) 0 = 0) := by
  have hderiv : ∀ h : Fin r → ℝ, deriv (fun s : ℝ => kempfNessPotential w v (s • h)) 0 =
      2 * ∑ j : Fin r, torusMomentMap w v j * h j :=
    fun h => (hasDerivAt_kempfNessPotential_dir w v h).deriv
  have h2 : torusMomentMap w v = 0 ↔
      ∀ h : Fin r → ℝ, deriv (fun s : ℝ => kempfNessPotential w v (s • h)) 0 = 0 := by
    refine ⟨fun hμ h => by rw [hderiv h, hμ]; simp, fun hd => ?_⟩
    classical ext k; have hk := hd (Pi.single k 1); rw [hderiv] at hk
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at hk ⊢; linarith
  refine ⟨⟨fun hmin => h2.mpr fun h => IsLocalMin.deriv_eq_zero ?_, fun hμ t => ?_⟩, h2⟩
  · refine Filter.Eventually.of_forall fun s => ?_
    change kempfNessPotential w v ((0 : ℝ) • h) ≤ kempfNessPotential w v (s • h)
    rw [zero_smul, kempfNessPotential_zero]
    have ht := hmin (expTorus (s • h)); rw [torusNormSq_torusAction] at ht
    rwa [show (fun j => Real.log ‖(expTorus (s • h) j : ℂ)‖) = s • h from
      funext (log_norm_expTorus (s • h))] at ht
  · rw [torusNormSq_torusAction]
    have hnn : 0 ≤ kempfNessPotential w v (fun j => Real.log ‖(t j : ℂ)‖) - torusNormSq v -
        2 * ∑ j : Fin r, torusMomentMap w v j * Real.log ‖(t j : ℂ)‖ := by
      rw [kempfNessPotential_sub_eq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by
        linarith [Real.add_one_le_exp (2 * ∑ j : Fin r, (w i j : ℝ) * Real.log ‖(t j : ℂ)‖)])
    rw [hμ] at hnn; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero] at hnn
    linarith

/-- **Uniqueness modulo $(S^1)^r$**: any two moment-zero points in the same torus orbit differ
by an element of $(S^1)^r$. -/
theorem kempfNess_momentZero_unique_mod_unitary {v u₁ u₂ : Fin n → ℂ} (hu₁ : u₁ ∈ torusOrbit w v)
    (hu₂ : u₂ ∈ torusOrbit w v) (hμ₁ : torusMomentMap w u₁ = 0) (hμ₂ : torusMomentMap w u₂ = 0) :
    ∃ k : Fin r → ℂˣ, (∀ j : Fin r, ‖(k j : ℂ)‖ = 1) ∧ torusAction w k u₁ = u₂ := by
  rcases (torusOrbit_eq_of_mem w hu₁).symm ▸ hu₂ with ⟨t, rfl⟩
  have hle₁ := ((kempfNess_normSqCrit_iff_momentZero w u₁).1.mpr hμ₁) t
  have hle₂ : torusNormSq (torusAction w t u₁) ≤ torusNormSq u₁ := by
    have hinv := ((kempfNess_normSqCrit_iff_momentZero w (torusAction w t u₁)).1.mpr hμ₂) t⁻¹
    rwa [← torusAction_mul, inv_mul_cancel, torusAction_one] at hinv
  let x : Fin r → ℝ := fun j => Real.log ‖(t j : ℂ)‖
  have hpot : kempfNessPotential w u₁ x = torusNormSq u₁ := by
    rw [← torusNormSq_torusAction]; exact le_antisymm hle₂ hle₁
  have hsum_zero : ∑ i : Fin n, ‖u₁ i‖ ^ 2 * (Real.exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j) -
      1 - 2 * ∑ j : Fin r, (w i j : ℝ) * x j) = 0 := by
    rw [← kempfNessPotential_sub_eq, hpot, hμ₁]; simp
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (by linarith [Real.add_one_le_exp (2 * ∑ j : Fin r, (w i j : ℝ) * x j)])).mp hsum_zero
  have horth : ∀ i : Fin n, u₁ i ≠ 0 → ∑ j : Fin r, (w i j : ℝ) * x j = 0 := fun i hui => by
    have h0 := (mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_left
      (sq_pos_of_pos (norm_pos_iff.mpr hui)).ne'
    by_contra hne; linarith [Real.add_one_lt_exp (mul_ne_zero two_ne_zero hne)]
  let k : Fin r → ℂˣ := fun j => Units.mk0 ((t j : ℂ) / (‖(t j : ℂ)‖ : ℂ))
    (div_ne_zero (Units.ne_zero (t j))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Units.ne_zero (t j)))))
  refine ⟨k, fun j => by
    have hpos : 0 < ‖(t j : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (t j))
    simp [k, Complex.norm_real, hpos.ne'], ?_⟩
  ext i; simp only [torusAction_apply]; by_cases hui : u₁ i = 0
  · simp [hui]
  · congr 1
    rw [polar_prod_zpow t (w i), show (∑ j : Fin r, (w i j : ℝ) * Real.log ‖(t j : ℂ)‖) = 0 from
      horth i hui, Real.exp_zero, Complex.ofReal_one, one_mul]; rfl

private theorem kempfNess_coercive_bound (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    {c s : ℝ} {x : Fin r → ℝ}
    (hc : c * s ≤ (weightSupport w v).sup' hv fun i => ∑ j : Fin r, (w i j : ℝ) * x j) :
    ((weightSupport w v).inf' hv fun i => ‖v i‖ ^ 2) * Real.exp (2 * c * s) ≤
      kempfNessPotential w v x := by
  rcases Finset.exists_mem_eq_sup' hv (fun i => ∑ j : Fin r, (w i j : ℝ) * x j) with ⟨i, hi, heq⟩
  exact (mul_le_mul (Finset.inf'_le (f := fun l => ‖v l‖ ^ 2) hi)
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2 * Real.exp (2 * ∑ j : Fin r, (w l j : ℝ) * x j))
      (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ i))

private theorem polar_subseq_limit_mem_orbit (v yLim : Fin n → ℂ) {y : ℕ → Fin n → ℂ}
    {xW : ℕ → EuclideanSpace ℝ (Fin r)} {k : ℕ → Fin r → ℂ} {R : ℝ}
    (hxW_bdd : ∀ m, xW m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R)
    (hk_norm : ∀ m j, ‖k m j‖ = 1)
    (hy_repr : ∀ m i, y m i =
      (∏ j : Fin r, ((Real.exp ((xW m).ofLp j) : ℝ) : ℂ) ^ (w i j) * (k m j) ^ (w i j)) * v i)
    (hy_tendsto : Filter.Tendsto y Filter.atTop (nhds yLim)) : yLim ∈ torusOrbit w v := by
  let C : Set (EuclideanSpace ℝ (Fin r) × (Fin r → ℂ)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R ×ˢ
      Set.pi Set.univ (fun _ : Fin r => Metric.sphere (0 : ℂ) 1)
  have hC : IsCompact C :=
    (isCompact_closedBall 0 R).prod (isCompact_univ_pi fun _ => isCompact_sphere 0 1)
  have hmem : ∀ m : ℕ, (xW m, k m) ∈ C := fun m =>
    ⟨hxW_bdd m, fun j _ => by simp only [Metric.mem_sphere, dist_zero_right, hk_norm m j]⟩
  rcases hC.tendsto_subseq hmem with ⟨⟨xLim, kLim⟩, ⟨_, hkLim⟩, ψ, hψ_mono, hψ_tendsto⟩
  have hkLim_ne : ∀ j : Fin r, kLim j ≠ 0 := fun j => norm_ne_zero_iff.mp (by
    have h1 : ‖kLim j‖ = 1 := by simpa [Metric.mem_sphere] using hkLim j (Set.mem_univ j)
    rw [h1]; norm_num)
  let tLim : Fin r → ℂˣ := fun j => Units.mk0 (((Real.exp (xLim.ofLp j) : ℝ) : ℂ) * kLim j)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (hkLim_ne j))
  let F : EuclideanSpace ℝ (Fin r) × (Fin r → ℂ) → (Fin n → ℂ) := fun p i =>
    (∏ j : Fin r, ((Real.exp (p.1.ofLp j) : ℝ) : ℂ) ^ (w i j) * (p.2 j) ^ (w i j)) * v i
  have hF_cont : ContinuousAt F (xLim, kLim) := continuousAt_pi.mpr fun i => by
    refine (contAt_prod Finset.univ fun j _ => ?_).mul continuousAt_const
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin r) × (Fin r → ℂ) =>
        ((Real.exp (p.1.ofLp j) : ℝ) : ℂ)) (xLim, kLim) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst))).continuousAt
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin r) × (Fin r → ℂ) => p.2 j)
        (xLim, kLim) := ((continuous_apply j).comp continuous_snd).continuousAt
    exact (h1.zpow₀ (w i j) (Or.inl (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))).mul
      (h2.zpow₀ (w i j) (Or.inl (hkLim_ne j)))
  have hF_tendsto :
      Filter.Tendsto (fun m => y (ψ m)) Filter.atTop (nhds (torusAction w tLim v)) := by
    have hEq : (fun m => y (ψ m)) = fun m => F (xW (ψ m), k (ψ m)) := by
      ext m i; exact hy_repr (ψ m) i
    have hLim : F (xLim, kLim) = torusAction w tLim v := by
      ext i; simp only [F, torusAction_apply]; congr 1
      exact Finset.prod_congr rfl fun j _ => by simp [tLim, mul_zpow]
    rw [hEq, ← hLim]; exact hF_cont.tendsto.comp hψ_tendsto
  exact ⟨tLim, (tendsto_nhds_unique (hy_tendsto.comp hψ_mono.tendsto_atTop) hF_tendsto).symm⟩

private theorem momentZero_coercive_on_weightSpan (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (hμ : torusMomentMap w v = 0) :
    let e := (EuclideanSpace.equiv (Fin r) ℝ).symm
    let W := Submodule.span ℝ
      ((fun i => e (fun j => (w i j : ℝ))) '' (weightSupport w v : Set (Fin n)))
    ((W : Set _) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1).Nonempty →
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ W,
      c * ‖z‖ ≤ (weightSupport w v).sup' hv fun i => ∑ j : Fin r, (w i j : ℝ) * z.ofLp j := by
  intro e W hKW
  let φ : EuclideanSpace ℝ (Fin r) → ℝ :=
    fun z => (weightSupport w v).sup' hv fun i => ∑ j : Fin r, (w i j : ℝ) * z.ofLp j
  have hφ_cont : Continuous φ := cont_sup' hv fun _ _ =>
    cont_sum Finset.univ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
  have hφ_pos : ∀ z ∈ W, ‖z‖ = 1 → 0 < φ z := fun z hzW hnorm => by
    by_contra hle; push Not at hle
    have hall_le : ∀ i ∈ weightSupport w v, ∑ j : Fin r, (w i j : ℝ) * z.ofLp j ≤ 0 :=
      fun i hi => (Finset.le_sup' (f := fun i => ∑ j : Fin r, (w i j : ℝ) * z.ofLp j) hi).trans hle
    have hfull : ∑ i ∈ weightSupport w v, ‖v i‖ ^ 2 * ∑ j : Fin r, (w i j : ℝ) * z.ofLp j = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            simp [not_not.mp ((mem_weightSupport_iff w v i).not.mp hi)], swap_sum_weight]
      have : ∀ j : Fin r, ∑ i : Fin n, ‖v i‖ ^ 2 * (w i j : ℝ) = 0 := fun j => congr_fun hμ j
      simp [this]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (hall_le i hi))).mp
      (by simpa [mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg hfull)
    have hz_orth : z ∈ Wᗮ := Submodule.mem_orthogonal W z |>.mpr fun u hu =>
      Submodule.span_induction (fun _ ⟨i, hi, heq⟩ => by
        rw [← heq, PiLp.inner_apply]
        have hi0 : ∑ j : Fin r, (w i j : ℝ) * z.ofLp j = 0 := by
          linarith [(mul_eq_zero.mp (hterm0 i hi)).resolve_left
            (sq_pos_of_pos (norm_pos_iff.mpr ((mem_weightSupport_iff w v i).mp hi))).ne']
        simpa [e, mul_comm] using hi0)
        (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun _ _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hu
    have hz0 : z = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal W z).mp hz_orth z hzW)
    rw [hz0, norm_zero] at hnorm; norm_num at hnorm
  exact coercive_on_submodule W φ hφ_cont (by simp [φ])
    (fun a ha z => sup_weight_hom w hv ha z.ofLp) hφ_pos hKW

private theorem isClosed_torusOrbit_of_momentZero (v : Fin n → ℂ) (hμ : torusMomentMap w v = 0) :
    IsClosed (torusOrbit w v) := by
  by_cases hv0 : v = 0
  · subst hv0; rw [show torusOrbit w (0 : Fin n → ℂ) = {0} by ext y; simp [torusOrbit_def]]
    exact isClosed_singleton
  have hv : (weightSupport w v).Nonempty := (weightSupport_nonempty_iff w v).mpr hv0
  let e := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ ((fun i => e (fun j => (w i j : ℝ))) '' (weightSupport w v : Set (Fin n)))
  by_cases hKW : ((W : Set _) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1).Nonempty
  · rcases momentZero_coercive_on_weightSpan w v hv hμ hKW with ⟨c, hc, hcoerc⟩
    refine IsSeqClosed.isClosed fun y yLim hy_mem hy_tendsto => ?_; choose t ht using hy_mem
    let xW : ℕ → EuclideanSpace ℝ (Fin r) := fun m =>
      (W.starProjection (e (fun j => Real.log ‖(t m j : ℂ)‖)) : EuclideanSpace ℝ (Fin r))
    let k : ℕ → (Fin r → ℂ) := fun m j => (t m j : ℂ) / (‖(t m j : ℂ)‖ : ℂ)
    have hk_norm : ∀ m j, ‖k m j‖ = 1 := fun m j => by
      have hpos : 0 < ‖(t m j : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (t m j))
      simp [k, Complex.norm_real, hpos.ne']
    have hxW_eq : ∀ m, ∀ i ∈ weightSupport w v, ∑ j : Fin r, (w i j : ℝ) * (xW m).ofLp j =
        ∑ j : Fin r, (w i j : ℝ) * Real.log ‖(t m j : ℂ)‖ := fun m i hi => by
      let z := e (fun j => Real.log ‖(t m j : ℂ)‖)
      have h0 := (Submodule.mem_orthogonal W (z - xW m)).mp
        (Submodule.sub_starProjection_mem_orthogonal z) _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [PiLp.inner_apply] at h0
      have hsub : (∑ j : Fin r, (w i j : ℝ) * Real.log ‖(t m j : ℂ)‖) -
          (∑ j : Fin r, (w i j : ℝ) * (xW m).ofLp j) = 0 := by
        rw [← Finset.sum_sub_distrib]; simpa [PiLp.sub_apply, mul_sub, mul_comm, z, e] using h0
      linarith
    have hy_repr : ∀ m i, y m i = (∏ j : Fin r, ((Real.exp ((xW m).ofLp j) : ℝ) : ℂ) ^ (w i j) *
        (k m j) ^ (w i j)) * v i := fun m i => by
      rw [← ht m]; dsimp only; rw [torusAction_apply]; by_cases hvi : v i = 0
      · simp [hvi]
      · congr 1; rw [Finset.prod_mul_distrib, polar_prod_zpow (t m) (w i)]; congr 1
        rw [← hxW_eq m i ((mem_weightSupport_iff w v i).mpr hvi)]
        have hreal : Real.exp (∑ j : Fin r, (w i j : ℝ) * (xW m).ofLp j) =
            ∏ j : Fin r, (Real.exp ((xW m).ofLp j)) ^ (w i j) := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun _ _ => (real_exp_zpow _ _).symm
        exact_mod_cast hreal
    have hcont : Continuous (torusNormSq (n := n)) :=
      cont_sum Finset.univ fun i _ => ((continuous_apply i).norm).pow 2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hcont.tendsto yLim).comp hy_tendsto) 1 zero_lt_one
    let B : ℝ := max ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun m => torusNormSq (y m))) (torusNormSq yLim + 1)
    have hB : ∀ m : ℕ, torusNormSq (y m) ≤ B := fun m => by
      by_cases hm : m ≤ N
      · exact (Finset.le_sup' (f := fun m => torusNormSq (y m))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
      · have hdist := hN m (Nat.le_of_not_ge hm); rw [Function.comp_apply, Real.dist_eq] at hdist
        exact (by linarith [(abs_lt.mp hdist).2] : torusNormSq (y m) ≤ torusNormSq yLim + 1).trans
          (le_max_right _ _)
    let m₀ : ℝ := (weightSupport w v).inf' hv fun i => ‖v i‖ ^ 2
    have hm₀ : 0 < m₀ := by
      rw [Finset.lt_inf'_iff]; intro i hi
      exact sq_pos_of_pos (norm_pos_iff.mpr ((mem_weightSupport_iff w v i).mp hi))
    have hxW_bdd : ∀ m, xW m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r))
        (max (Real.log (max (B / m₀) 1) / (2 * c)) 0) := fun m => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpot_eq : kempfNessPotential w v (xW m).ofLp = torusNormSq (y m) := by
        rw [← ht m]; dsimp only; rw [torusNormSq_torusAction, kempfNessPotential_def,
          kempfNessPotential_def]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hvi : v i = 0
        · simp [hvi]
        · rw [hxW_eq m i ((mem_weightSupport_iff w v i).mpr hvi)]
      exact le_radius_of_exp_bound hm₀ hc ((kempfNess_coercive_bound w v hv
        (hcoerc (xW m) (Submodule.coe_mem _))).trans (hpot_eq.le.trans (hB m)))
    exact polar_subseq_limit_mem_orbit w v yLim hxW_bdd hk_norm hy_repr hy_tendsto
  · have hW_bot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hzW; by_contra hz0
      exact hKW ⟨‖z‖⁻¹ • z, W.smul_mem _ hzW,
        by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hz0).ne']⟩
    have hw0 : ∀ i ∈ weightSupport w v, ∀ j : Fin r, w i j = 0 := fun i hi j => by
      have hmem : e (fun l => (w i l : ℝ)) ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
      rw [hW_bot, Submodule.mem_bot] at hmem
      exact Int.cast_eq_zero.mp (congrArg (fun z : EuclideanSpace ℝ (Fin r) => z.ofLp j) hmem)
    have horb : torusOrbit w v = {v} := by
      ext y; refine ⟨fun ⟨t, ht⟩ => ?_, fun hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact self_mem_torusOrbit w v⟩
      rw [← ht, Set.mem_singleton_iff]; ext i; dsimp only; rw [torusAction_apply]
      by_cases hvi : v i = 0
      · simp [hvi]
      · simp [hw0 i ((mem_weightSupport_iff w v i).mpr hvi)]
    rw [horb]; exact isClosed_singleton

/-- **Kempf–Ness Existence and Closed-Orbit Equivalence**: an orbit $T \cdot v$ attains a
minimum of $\|y\|^2$ iff $T \cdot v$ is closed, and iff $T \cdot v$ contains a zero of $\mu$. -/
theorem kempfNess_exists_min_iff_closedOrbit_iff_momentZero (v : Fin n → ℂ) :
    ((∃ u ∈ torusOrbit w v, ∀ y ∈ torusOrbit w v, torusNormSq u ≤ torusNormSq y) ↔
      IsClosed (torusOrbit w v)) ∧
    (IsClosed (torusOrbit w v) ↔ ∃ u ∈ torusOrbit w v, torusMomentMap w u = 0) := by
  have hmin_iff_mom : (∃ u ∈ torusOrbit w v, ∀ y ∈ torusOrbit w v, torusNormSq u ≤ torusNormSq y) ↔
      ∃ u ∈ torusOrbit w v, torusMomentMap w u = 0 :=
    exists_congr fun u => and_congr_right fun hu => by
      rw [← (kempfNess_normSqCrit_iff_momentZero w u).1]
      refine ⟨fun hmin t => hmin _ (by rw [← torusOrbit_eq_of_mem w hu]; exact ⟨t, rfl⟩),
        fun hmin y hy => by
          rw [← torusOrbit_eq_of_mem w hu] at hy; rcases hy with ⟨t, rfl⟩; exact hmin t⟩
  have hclosed_to_min : IsClosed (torusOrbit w v) →
      ∃ u ∈ torusOrbit w v, ∀ y ∈ torusOrbit w v, torusNormSq u ≤ torusNormSq y := fun hc => by
    let K : Set (Fin n → ℂ) := torusOrbit w v ∩ {y | torusNormSq y ≤ torusNormSq v}
    have hcont : Continuous (torusNormSq (n := n)) :=
      cont_sum Finset.univ fun i _ => ((continuous_apply i).norm).pow 2
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Fin n → ℂ) (Real.sqrt (torusNormSq v))).of_isClosed_subset
        (hc.inter (isClosed_le hcont continuous_const)) fun y ⟨_, hy⟩ => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun l => ‖y l‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hy)
    rcases hK_compact.exists_isMinOn ⟨v, self_mem_torusOrbit w v,
      show torusNormSq v ≤ torusNormSq v from le_rfl⟩ hcont.continuousOn with ⟨u, huK, humin⟩
    exact ⟨u, huK.1, fun y hy => if hle : torusNormSq y ≤ torusNormSq v then humin ⟨hy, hle⟩
      else huK.2.trans (le_of_not_ge hle)⟩
  have hmom_to_closed : (∃ u ∈ torusOrbit w v, torusMomentMap w u = 0) →
      IsClosed (torusOrbit w v) := fun ⟨u, hu, hμ⟩ => by
    rw [← torusOrbit_eq_of_mem w hu]; exact isClosed_torusOrbit_of_momentZero w u hμ
  exact ⟨⟨fun h => hmom_to_closed (hmin_iff_mom.mp h), hclosed_to_min⟩,
    ⟨fun h => hmin_iff_mom.mp (hclosed_to_min h), hmom_to_closed⟩⟩

/-! ### Section 4: Complete Toric Hilbert–Mumford Criterion -/

private theorem not_mem_closure_of_zero_mem_weightPolytope (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (h0 : (0 : Fin r → ℝ) ∈ weightPolytope w v) :
    (0 : Fin n → ℂ) ∉ closure (torusOrbit w v) := by
  rw [weightPolytope_def, mem_convexHull_iff_exists_fintype] at h0
  rcases h0 with ⟨ι, _, c, z, hc_nonneg, hc_sum, hz_mem, hcm⟩
  choose idx hidx_mem hidx_eq using hz_mem
  let δ : ℝ := Real.exp (∑ k : ι, c k * Real.log ‖v (idx k)‖)
  have hbound : ∀ u ∈ torusOrbit w v, δ ≤ ‖u‖ := by
    rintro _ ⟨t, rfl⟩
    let u := torusAction w t v; let x : Fin r → ℝ := fun j => Real.log ‖(t j : ℂ)‖
    rcases hv with ⟨i₀, hi₀⟩
    have hu_pos : 0 < ‖u‖ :=
      (norm_pos_iff.mpr ((mem_weightSupport_iff w u i₀).mp (by rwa [torusAction_support]))).trans_le
        (norm_le_pi_norm u i₀)
    have hcoord : ∀ k : ι, Real.log ‖u (idx k)‖ =
        (∑ j : Fin r, (w (idx k) j : ℝ) * x j) + Real.log ‖v (idx k)‖ := fun k => by
      have hvk : 0 < ‖v (idx k)‖ :=
        norm_pos_iff.mpr ((mem_weightSupport_iff w v (idx k)).mp (hidx_mem k))
      have hnorm : ‖u (idx k)‖ =
          Real.exp (∑ j : Fin r, (w (idx k) j : ℝ) * x j) * ‖v (idx k)‖ := by
        simp only [u, torusAction_apply, norm_mul, norm_prod_units_zpow, x]
      rw [hnorm, Real.log_mul (Real.exp_ne_zero _) hvk.ne', Real.log_exp]
    have hzero : ∀ j : Fin r, ∑ k : ι, c k * (w (idx k) j : ℝ) = 0 := fun j => by
      have hj := congr_fun hcm j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hj; exact (Finset.sum_congr rfl fun k _ => by rw [← hidx_eq k]).trans hj
    have hlog_le : ∑ k : ι, c k * Real.log ‖v (idx k)‖ ≤ Real.log ‖u‖ := by
      have hsum_eq : ∑ k : ι, c k * Real.log ‖u (idx k)‖ = ∑ k : ι, c k * Real.log ‖v (idx k)‖ := by
        simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
        rw [swap_sum_weight Finset.univ c (fun k => w (idx k)) x]; simp [hzero]
      rw [← hsum_eq]
      have hle : ∑ k : ι, c k * Real.log ‖u (idx k)‖ ≤ ∑ k : ι, c k * Real.log ‖u‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Real.log_le_log (norm_pos_iff.mpr ((mem_weightSupport_iff w u (idx k)).mp
            (by rw [torusAction_support]; exact hidx_mem k))) (norm_le_pi_norm u (idx k)))
          (hc_nonneg k)
      rwa [← Finset.sum_mul, hc_sum, one_mul] at hle
    calc δ = Real.exp (∑ k : ι, c k * Real.log ‖v (idx k)‖) := rfl
      _ ≤ Real.exp (Real.log ‖u‖) := Real.exp_le_exp.mpr hlog_le
      _ = ‖u‖ := Real.exp_log hu_pos
  intro hmem
  rcases Metric.mem_closure_iff.mp hmem δ (Real.exp_pos _) with ⟨u, hu_orb, hu_dist⟩
  rw [dist_zero_left] at hu_dist; linarith [hbound u hu_orb]

private noncomputable def onePS (lam : Fin r → ℤ) (m : ℕ) : Fin r → ℂˣ :=
  fun j => ((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ ^ m) ^ (lam j)

private theorem prod_onePS_zpow (lam χ : Fin r → ℤ) (m : ℕ) :
    (∏ j : Fin r, (onePS lam m j : ℂ) ^ (χ j)) =
      (2 : ℂ) ^ (-(m : ℤ) * ∑ j : Fin r, χ j * lam j) := by
  have hterm : ∀ j : Fin r, (onePS lam m j : ℂ) ^ (χ j) = (2 : ℂ) ^ (-(m : ℤ) * (χ j * lam j)) :=
    fun j => by
      simp only [onePS, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← zpow_natCast (2 : ℂ)⁻¹, inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul]; congr 1; ring
  simp_rw [hterm]; rw [prod_zpow_eq_zpow_sum _ (two_ne_zero : (2 : ℂ) ≠ 0), Finset.mul_sum]

private theorem onePS_coord_tendsto_zero (v : Fin n → ℂ) (lam : Fin r → ℤ) {i : Fin n}
    (hpos : 1 ≤ ∑ j : Fin r, w i j * lam j) :
    Filter.Tendsto (fun m : ℕ => torusAction w (onePS lam m) v i) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Filter.Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m * ‖v i‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const ‖v i‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) htop
  rw [torusAction_apply, norm_mul, prod_onePS_zpow, norm_zpow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hexp : -(m : ℤ) * ∑ j : Fin r, w i j * lam j ≤ -(m : ℤ) := by
    nlinarith [Int.natCast_nonneg m]
  exact ((zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone hexp).trans_eq
    (by rw [zpow_neg, zpow_natCast, inv_pow])

private theorem hilbertMumfordTorusWeight_le_zero_of_not_mem_closure (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (h0 : (0 : Fin n → ℂ) ∉ closure (torusOrbit w v))
    (lam : Fin r → ℤ) : hilbertMumfordTorusWeight w v hv lam ≤ 0 := by
  by_contra hlt; push Not at hlt
  have hall : ∀ i ∈ weightSupport w v, 1 ≤ ∑ j : Fin r, w i j * lam j := fun i hi => by
    have := (lt_hilbertMumfordTorusWeight_iff w v hv lam 0).mp hlt i hi; omega
  have htend : Filter.Tendsto (fun m : ℕ => torusAction w (onePS lam m) v) Filter.atTop (nhds 0) :=
    tendsto_pi_nhds.mpr fun i => by
      simp only [Pi.zero_apply]; by_cases hvi : v i = 0
      · simp [torusAction_apply, hvi]
      · exact onePS_coord_tendsto_zero w v lam (hall i ((mem_weightSupport_iff w v i).mpr hvi))
  exact h0 (mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun m => ⟨onePS lam m, rfl⟩))

private theorem zero_mem_weightPolytope_of_forall_weight_le_zero (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty)
    (h : ∀ lam : Fin r → ℤ, hilbertMumfordTorusWeight w v hv lam ≤ 0) :
    (0 : Fin r → ℝ) ∈ weightPolytope w v := by
  have hrat : (fun j : Fin r => (((0 : Fin r → ℤ) j : ℚ))) ∈
      convexHull ℚ ((fun i j => (w i j : ℚ)) '' (weightSupport w v : Set (Fin n))) := by
    rw [AlgebraicGeometry.torusSemiInvariant_mem_convexHull_iff_cocharacter w 0 (weightSupport w v)]
    refine ⟨hv, fun l => ?_⟩
    rcases (hilbertMumfordTorusWeight_le_iff w v hv l 0).mp (h l) with ⟨i, hi, hle⟩
    exact ⟨i, hi, by simpa using hle⟩
  rw [mem_convexHull_iff_exists_fintype] at hrat
  rcases hrat with ⟨ι, _, c, z, hc_nonneg, hc_sum, hz_mem, hcm⟩
  choose idx hidx_mem hidx_eq using hz_mem
  rw [weightPolytope_def, mem_convexHull_iff_exists_fintype]
  refine ⟨ι, inferInstance, fun k => (c k : ℝ), fun k j => (w (idx k) j : ℝ),
    fun k => Rat.cast_nonneg.mpr (hc_nonneg k),
    (by change ∑ k : ι, (c k : ℝ) = 1; exact_mod_cast hc_sum),
    fun k => ⟨idx k, hidx_mem k, rfl⟩, ?_⟩
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hj := congr_fun hcm j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero] at hj
  have hj' : ∑ k : ι, c k * (w (idx k) j : ℚ) = 0 :=
    (Finset.sum_congr rfl fun k _ => by rw [← hidx_eq k]).trans hj
  exact_mod_cast hj'

/-- **Complete Toric Hilbert–Mumford Semistability TFAE**: for nonzero $v \in \mathbb{C}^n$,
$0 \notin \overline{T \cdot v}$, $\forall \lambda \in \mathbb{Z}^r, \mu(v, \lambda) \le 0$, and
$0 \in \mathrm{conv}\{w_i : v_i \neq 0\}$ are mutually equivalent. -/
theorem torusSemistable_tfae (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty) :
    List.TFAE [(0 : Fin n → ℂ) ∉ closure (torusOrbit w v),
      ∀ lam : Fin r → ℤ, hilbertMumfordTorusWeight w v hv lam ≤ 0,
      (0 : Fin r → ℝ) ∈ weightPolytope w v] := by
  tfae_have 1 → 2 := hilbertMumfordTorusWeight_le_zero_of_not_mem_closure w v hv
  tfae_have 2 → 3 := zero_mem_weightPolytope_of_forall_weight_le_zero w v hv
  tfae_have 3 → 1 := not_mem_closure_of_zero_mem_weightPolytope w v hv
  tfae_finish

/-- **Toric Hilbert–Mumford Semistability Criterion**: explicit three-way equivalence. -/
theorem torusSemistable_iff_zeroInWeightPolytope (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) :
    ((0 : Fin n → ℂ) ∉ closure (torusOrbit w v) ↔
      ∀ lam : Fin r → ℤ, hilbertMumfordTorusWeight w v hv lam ≤ 0) ∧
    ((∀ lam : Fin r → ℤ, hilbertMumfordTorusWeight w v hv lam ≤ 0) ↔
      (0 : Fin r → ℝ) ∈ weightPolytope w v) :=
  ⟨(torusSemistable_tfae w v hv).out 1 2, (torusSemistable_tfae w v hv).out 2 3⟩

private theorem addMonoidHom_int_pi_eq_dot (m : (Fin r → ℤ) →+ ℤ) (u : Fin r → ℤ) :
    m u = ∑ j : Fin r, u j * m (Pi.single j 1) := by
  classical
  have hu : u = ∑ j : Fin r, u j • Pi.single j (1 : ℤ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, smul_eq_mul]

private theorem stable_exists_pos_relation (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (hst : ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) :
    ∃ x : {i : Fin n // i ∈ weightSupport w v} → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i • w i.1 = 0 := by
  rcases TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
    (fun i : {i : Fin n // i ∈ weightSupport w v} => w i.1) with ⟨x, m, hsum, hm_nonneg, hpos⟩
  let lam : Fin r → ℤ := fun j => m (Pi.single j 1)
  have hlam0 : lam = 0 := by
    by_contra hne
    rcases (hilbertMumfordTorusWeight_lt_iff w v hv lam 0).mp (hst lam hne) with ⟨i, hi, hlt⟩
    have hm_i : m (w i) = ∑ j : Fin r, w i j * lam j := addMonoidHom_int_pi_eq_dot m (w i)
    linarith [hm_nonneg ⟨i, hi⟩]
  have hm0 : ∀ u : Fin r → ℤ, m u = 0 := fun u => by
    rw [addMonoidHom_int_pi_eq_dot m u]
    simp [show ∀ j : Fin r, m (Pi.single j 1) = 0 from fun j => congr_fun hlam0 j]
  refine ⟨x, fun i => ?_, hsum⟩; have hlt := hpos i; rw [hm0 (w i.1), add_zero] at hlt; omega

private theorem stable_span_rat_eq_top (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (hst : ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) :
    Submodule.span ℚ (Set.range (fun i : {i : Fin n // i ∈ weightSupport w v} =>
      fun j : Fin r => (w i.1 j : ℚ))) = ⊤ := by
  let W : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ
    (Set.range (fun i : {i : Fin n // i ∈ weightSupport w v} => fun j : Fin r => (w i.1 j : ℚ)))
  by_contra hne
  have ⟨u, hu⟩ : ∃ u : Fin r → ℚ, u ∉ W := by
    by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun u _ => hall u)
  rcases Submodule.exists_le_ker_of_notMem hu with ⟨φ, hφu, hWker⟩
  classical let q : Fin r → ℚ := fun j => φ (Pi.single j 1)
  have hq_ne : q ≠ 0 := fun hq0 => hφu (by
    rw [linearMap_pi_eq_dot φ u]
    simp [show ∀ j, φ (Pi.single j 1) = 0 from fun j => congr_fun hq0 j])
  rcases clear_rat_denom Finset.univ q with ⟨D, lam, hD_pos, hlam_cast⟩
  have hlam_ne : lam ≠ 0 := fun h0 => hq_ne <| funext fun j => by
    have h1 := hlam_cast j (Finset.mem_univ j); rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  rcases (hilbertMumfordTorusWeight_lt_iff w v hv lam 0).mp (hst lam hlam_ne) with ⟨i, hi, hlt⟩
  have hker : φ (fun j : Fin r => (w i j : ℚ)) = 0 := hWker (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  rw [linearMap_pi_eq_dot φ] at hker
  have hsum0 : (∑ j : Fin r, (w i j : ℚ) * (lam j : ℚ)) = 0 := by
    have hmul : ∑ j : Fin r, (w i j : ℚ) * (lam j : ℚ) =
        (D : ℚ) * ∑ j : Fin r, (w i j : ℚ) * q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hlam_cast j (Finset.mem_univ j)]; ring
    rw [hmul, hker, mul_zero]
  have hsum0_int : ∑ j : Fin r, w i j * lam j = 0 := by exact_mod_cast hsum0
  linarith

private theorem stable_forall_real_neg (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (hst : ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0)
    {y : Fin r → ℝ} (hy : y ≠ 0) :
    ∃ i ∈ weightSupport w v, ∑ j : Fin r, (w i j : ℝ) * y j < 0 := by
  by_contra hnot; push Not at hnot
  rcases stable_exists_pos_relation w v hv hst with ⟨x, hx_pos, hx_sum⟩
  have hsum0 : ∑ i : {i : Fin n // i ∈ weightSupport w v},
      (x i : ℝ) * (∑ j : Fin r, (w i.1 j : ℝ) * y j) = 0 := by
    rw [swap_sum_weight Finset.univ (fun i => (x i : ℝ)) (fun i => w i.1) y]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congr_fun hx_sum j; simp only [Finset.sum_apply, nsmul_eq_mul, Pi.zero_apply] at hj
    have hjR : ∑ i : {i : Fin n // i ∈ weightSupport w v}, (x i : ℝ) * (w i.1 j : ℝ) = 0 := by
      exact_mod_cast hj
    rw [hjR, zero_mul]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (hnot i.1 i.2)).mp hsum0
  have horth : ∀ i : {i : Fin n // i ∈ weightSupport w v},
      ∑ j : Fin r, (w i.1 j : ℝ) * y j = 0 := fun i => (mul_eq_zero.mp
    (hzero i (Finset.mem_univ i))).resolve_left (Nat.cast_ne_zero.mpr (hx_pos i).ne')
  have hspan := stable_span_rat_eq_top w v hv hst; apply hy; ext k; classical
  have hk_mem : Pi.single k (1 : ℚ) ∈ Submodule.span ℚ (Set.range fun i :
      {i : Fin n // i ∈ weightSupport w v} => fun j : Fin r => (w i.1 j : ℚ)) := by
    rw [hspan]; trivial
  rcases (Submodule.mem_span_range_iff_exists_fun ℚ).mp hk_mem with ⟨a, ha⟩
  have hcomb : ∑ i : {i : Fin n // i ∈ weightSupport w v},
      (a i : ℝ) * (∑ j : Fin r, (w i.1 j : ℝ) * y j) = y k := by
    rw [swap_sum_weight Finset.univ (fun i => (a i : ℝ)) (fun i => w i.1) y]
    have hterm : ∀ j : Fin r, (∑ i : {i : Fin n // i ∈ weightSupport w v},
        (a i : ℝ) * (w i.1 j : ℝ)) = (Pi.single k (1 : ℝ) : Fin r → ℝ) j := fun j => by
      have hj := congr_fun ha j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hjR : ∑ i, (a i : ℝ) * (w i.1 j : ℝ) =
          (((Pi.single k (1 : ℚ) : Fin r → ℚ) j : ℚ) : ℝ) := by exact_mod_cast hj
      rw [hjR]; by_cases hjk : j = k <;> simp [hjk]
    simp_rw [hterm]; simp [Pi.single_apply]
  rw [← hcomb]; simp [horth]

private theorem zero_mem_interior_weightPolytope_iff_forall_real_neg (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) : (0 : Fin r → ℝ) ∈ interior (weightPolytope w v) ↔
      ∀ y : Fin r → ℝ, y ≠ 0 → ∃ i ∈ weightSupport w v, ∑ j : Fin r, (w i j : ℝ) * y j < 0 := by
  classical let S : Finset (Fin r → ℝ) := (weightSupport w v).image (fun i j => (w i j : ℝ))
  have hpoly : weightPolytope w v = convexHull ℝ (S : Set (Fin r → ℝ)) := by
    rw [weightPolytope_def]; congr 1; ext z; simp [S]
  rw [hpoly, ← AlgebraicGeometry.isHilbertMumfordStable_iff_zero_mem_interior_convexHull S,
    AlgebraicGeometry.isHilbertMumfordStable_iff]
  refine ⟨fun ⟨_, hst⟩ y hy => ?_, fun hreal => ⟨hv.image _, fun φ hφ_ne => ?_⟩⟩
  · let φ : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ j : Fin r, z j * y j
        map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    have hφ_ne : φ ≠ 0 := fun h0 => hy <| funext fun k => by
      simpa [φ, Pi.single_apply] using LinearMap.congr_fun h0 (Pi.single k 1)
    rcases hst φ hφ_ne with ⟨m, hmS, hlt⟩
    rcases Finset.mem_image.mp hmS with ⟨i, hi, rfl⟩; exact ⟨i, hi, hlt⟩
  · let y : Fin r → ℝ := fun j => φ (Pi.single j 1)
    have hy_ne : y ≠ 0 := fun hy0 => hφ_ne <| LinearMap.ext fun z => by
      rw [linearMap_pi_eq_dot φ z]
      simp [show ∀ j, φ (Pi.single j 1) = 0 from fun j => congr_fun hy0 j]
    rcases hreal y hy_ne with ⟨i, hi, hlt⟩
    refine ⟨fun j => (w i j : ℝ), Finset.mem_image_of_mem _ hi, ?_⟩
    change φ (fun j => (w i j : ℝ)) < 0; rw [linearMap_pi_eq_dot φ]; exact hlt

private theorem finite_torusStabilizer_of_stable (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty)
    (hst : ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) :
    Finite (torusStabilizer w v) := by
  classical have hspan := stable_span_rat_eq_top w v hv hst
  have hex_deg : ∀ k : Fin r, ∃ D : ℕ, 0 < D ∧
      ∀ t ∈ torusStabilizer w v, (t k : ℂ) ^ D = 1 := fun k => by
    have hk_mem : Pi.single k (1 : ℚ) ∈ Submodule.span ℚ (Set.range fun i :
        {i : Fin n // i ∈ weightSupport w v} => fun j : Fin r => (w i.1 j : ℚ)) := by
      rw [hspan]; trivial
    rcases (Submodule.mem_span_range_iff_exists_fun ℚ).mp hk_mem with ⟨a, ha⟩
    rcases clear_rat_denom Finset.univ a with ⟨D, c, hD_pos, hc_cast⟩
    have hrel : ∀ j : Fin r, ∑ i : {i : Fin n // i ∈ weightSupport w v}, c i * w i.1 j =
        if j = k then (D : ℤ) else 0 := fun j => by
      have hj := congr_fun ha j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hjQ : ∑ i : {i : Fin n // i ∈ weightSupport w v}, (c i : ℚ) * (w i.1 j : ℚ) =
          (D : ℚ) * (Pi.single k (1 : ℚ) : Fin r → ℚ) j := by
        have h1 : ∑ i, (c i : ℚ) * (w i.1 j : ℚ) = (D : ℚ) * ∑ i, a i * (w i.1 j : ℚ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hc_cast i (Finset.mem_univ i)]; ring
        rw [h1, hj]
      by_cases hjk : j = k
      · subst hjk; simp only [Pi.single_eq_same, mul_one, ↓reduceIte] at hjQ ⊢; exact_mod_cast hjQ
      · simp only [Pi.single_eq_of_ne hjk, mul_zero, hjk, ↓reduceIte] at hjQ ⊢; exact_mod_cast hjQ
    refine ⟨D, hD_pos, fun t ht => ?_⟩
    have hstab := (mem_torusStabilizer_iff_forall_mem_support w v t).mp ht
    have hprod1 : (∏ i : {i : Fin n // i ∈ weightSupport w v},
        (∏ j : Fin r, (t j : ℂ) ^ (w i.1 j)) ^ (c i)) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hstab i.1 i.2, one_zpow]
    have hprod2 : (∏ i : {i : Fin n // i ∈ weightSupport w v},
        (∏ j : Fin r, (t j : ℂ) ^ (w i.1 j)) ^ (c i)) = (t k : ℂ) ^ (D : ℤ) := by
      have h1 : ∀ i : {i : Fin n // i ∈ weightSupport w v},
          (∏ j : Fin r, (t j : ℂ) ^ (w i.1 j)) ^ (c i) =
            ∏ j : Fin r, (t j : ℂ) ^ (c i * w i.1 j) := fun i => by
        rw [← Finset.prod_zpow]; exact Finset.prod_congr rfl fun _ _ => by rw [← zpow_mul, mul_comm]
      have h2 : ∀ j : Fin r, (∏ i : {i : Fin n // i ∈ weightSupport w v},
          (t j : ℂ) ^ (c i * w i.1 j)) = (t j : ℂ) ^ (if j = k then (D : ℤ) else 0) :=
        fun j => by rw [prod_zpow_eq_zpow_sum _ (Units.ne_zero (t j)), hrel j]
      simp_rw [h1]; rw [Finset.prod_comm]; simp_rw [h2]
      rw [Finset.prod_eq_single k (fun j _ hjk => by simp [hjk])
        (fun hk => absurd (Finset.mem_univ k) hk)]; simp
    rw [hprod2, zpow_natCast] at hprod1; exact hprod1
  choose D hD_pos hD_root using hex_deg
  have hfin_coord : ∀ k : Fin r, Finite {z : ℂ // z ^ (D k) = 1} := fun k => by
    have hpoly_ne : (Polynomial.X ^ (D k) - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 :=
      fun h0 => by
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        exact (hD_pos k).ne' hdeg
    have hset : ({z : ℂ | z ^ (D k) = 1}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hpoly_ne).subset fun z (hz : z ^ D k = 1) => by
        simp [Polynomial.IsRoot, sub_eq_zero, hz]
    exact Set.Finite.to_subtype hset
  exact Finite.of_injective (fun (t : torusStabilizer w v) (k : Fin r) =>
    (⟨(t.1 k : ℂ), hD_root k t.1 t.2⟩ : {z : ℂ // z ^ (D k) = 1}))
    fun _ _ h => Subtype.ext <| funext fun k => Units.ext <| congrArg Subtype.val (congr_fun h k)

private theorem isClosed_torusOrbit_of_stable (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty)
    (hst : ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) :
    IsClosed (torusOrbit w v) := by
  by_cases hr : r = 0
  · subst hr; have horb : torusOrbit w v = {v} := by
      ext y; refine ⟨fun ⟨t, ht⟩ => ?_, fun hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact self_mem_torusOrbit w v⟩
      rw [← ht, Subsingleton.elim t 1]; dsimp only; rw [torusAction_one]; rfl
    rw [horb]; exact isClosed_singleton
  let φ : (Fin r → ℝ) → ℝ := fun x =>
    (weightSupport w v).sup' hv fun i => ∑ j : Fin r, (w i j : ℝ) * x j
  have hφ_cont : Continuous φ := cont_sup' hv fun _ _ =>
    cont_sum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hφ_pos : ∀ x ∈ (⊤ : Submodule ℝ (Fin r → ℝ)), ‖x‖ = 1 → 0 < φ x := fun x _ hnorm => by
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    rcases stable_forall_real_neg w v hv hst (neg_ne_zero.mpr hx_ne) with ⟨i, hi, hlt⟩
    have hpos : 0 < ∑ j : Fin r, (w i j : ℝ) * x j := by
      have : ∑ j : Fin r, (w i j : ℝ) * (-x) j = -(∑ j : Fin r, (w i j : ℝ) * x j) := by
        simp [Finset.sum_neg_distrib]
      linarith
    exact hpos.trans_le (Finset.le_sup' (f := fun i => ∑ j : Fin r, (w i j : ℝ) * x j) hi)
  have hne : (((⊤ : Submodule ℝ (Fin r → ℝ)) : Set _) ∩
      Metric.sphere (0 : Fin r → ℝ) 1).Nonempty := by
    classical refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hr⟩ 1, trivial, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]; simp [Pi.norm_single]
  rcases coercive_on_submodule (⊤ : Submodule ℝ (Fin r → ℝ)) φ hφ_cont (by simp [φ])
      (fun a ha x => sup_weight_hom w hv ha x) hφ_pos hne with ⟨c, hc, hcoerc⟩
  let m₀ : ℝ := (weightSupport w v).inf' hv fun i => ‖v i‖ ^ 2
  have hm₀ : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]; intro i hi
    exact sq_pos_of_pos (norm_pos_iff.mpr ((mem_weightSupport_iff w v i).mp hi))
  let R : ℝ := max (Real.log (max (torusNormSq v / m₀) 1) / (2 * c)) 0
  have hpot_cont : Continuous (kempfNessPotential w v) := cont_sum Finset.univ fun _ _ =>
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (cont_sum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j))))
  rcases (isCompact_closedBall (0 : Fin r → ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩
      hpot_cont.continuousOn with ⟨xMin, _, hxMin⟩
  have hglobal : ∀ x : Fin r → ℝ, kempfNessPotential w v xMin ≤ kempfNessPotential w v x :=
    fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : Fin r → ℝ) R
      · exact hxMin hx
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have h0_le : kempfNessPotential w v xMin ≤ torusNormSq v := by
          simpa [kempfNessPotential_zero] using
            hxMin (Metric.mem_closedBall_self (le_max_right _ _))
        by_contra hlt; push Not at hlt
        exact hx.not_ge (le_radius_of_exp_bound hm₀ hc
          ((kempfNess_coercive_bound w v hv (hcoerc x trivial)).trans (hlt.le.trans h0_le)))
  rw [← (kempfNess_exists_min_iff_closedOrbit_iff_momentZero w v).1]
  refine ⟨torusAction w (expTorus xMin) v, ⟨expTorus xMin, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩; rw [torusNormSq_torusAction, torusNormSq_torusAction,
    show (fun j => Real.log ‖(expTorus xMin j : ℂ)‖) = xMin from funext (log_norm_expTorus xMin)]
  exact hglobal (fun j => Real.log ‖(t j : ℂ)‖)

private theorem stable_of_closedOrbit_and_finiteStabilizer (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) (hclosed : IsClosed (torusOrbit w v))
    (hfin : Finite (torusStabilizer w v)) :
    ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0 := by
  intro lam hlam_ne; by_contra hge; push Not at hge
  have hall := (le_hilbertMumfordTorusWeight_iff w v hv lam 0).mp hge
  by_cases hall0 : ∀ i ∈ weightSupport w v, ∑ j : Fin r, w i j * lam j = 0
  · let g : ℕ → torusStabilizer w v := fun m =>
      ⟨onePS lam m, (mem_torusStabilizer_iff_forall_mem_support w v _).mpr fun i hi => by
        rw [prod_onePS_zpow, hall0 i hi, mul_zero, zpow_zero]⟩
    have hg_inj : Function.Injective g := fun m₁ m₂ h => by
      have ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin r, lam j₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hlam_ne (funext h0)
      have heq := congrArg (fun x : torusStabilizer w v => ‖(x.1 j₀ : ℂ)‖) h
      simp only [g, onePS, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, Units.val_mk0, norm_zpow, norm_inv, norm_pow,
        Complex.norm_ofNat] at heq
      have hpow : ∀ m : ℕ, ((2 : ℝ)⁻¹ ^ m) ^ (lam j₀) = (2 : ℝ) ^ (-(m : ℤ) * lam j₀) :=
        fun m => by rw [inv_pow, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_mul]; congr 1; ring
      rw [hpow m₁, hpow m₂] at heq
      have hmul := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective heq
      exact Int.ofNat.inj (neg_inj.mp (mul_right_cancel₀ hj₀_ne hmul))
    exact not_finite_iff_infinite.mpr (Infinite.of_injective g hg_inj) hfin
  · push Not at hall0; rcases hall0 with ⟨i₁, hi₁, hi₁_ne⟩
    have hi₁_pos : 0 < ∑ j : Fin r, w i₁ j * lam j := lt_of_le_of_ne (hall i₁ hi₁) hi₁_ne.symm
    classical let yLim : Fin n → ℂ := fun i => if ∑ j : Fin r, w i j * lam j = 0 then v i else 0
    have htend : Filter.Tendsto (fun m : ℕ => torusAction w (onePS lam m) v)
        Filter.atTop (nhds yLim) := tendsto_pi_nhds.mpr fun i => by
      by_cases hvi : v i = 0
      · simp [torusAction_apply, yLim, hvi]
      · have hi : i ∈ weightSupport w v := (mem_weightSupport_iff w v i).mpr hvi
        by_cases hsum0 : ∑ j : Fin r, w i j * lam j = 0
        · have hconst : ∀ m : ℕ, torusAction w (onePS lam m) v i = v i := fun m => by
            rw [torusAction_apply, prod_onePS_zpow, hsum0, mul_zero, zpow_zero, one_mul]
          simp only [yLim, hsum0, ↓reduceIte, hconst]; exact tendsto_const_nhds
        · simp only [yLim, hsum0, ↓reduceIte]
          exact onePS_coord_tendsto_zero w v lam (by have := hall i hi; omega)
    rcases hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun m => ⟨onePS lam m, rfl⟩)
      with ⟨tLim, htLim⟩
    have hsupp : weightSupport w yLim = weightSupport w v := by rw [← htLim, torusAction_support]
    have hi₁_ne0 : yLim i₁ ≠ 0 := (mem_weightSupport_iff w yLim i₁).mp (by rwa [hsupp])
    simp [yLim, hi₁_pos.ne'] at hi₁_ne0

/-- **Complete Toric Hilbert–Mumford Stability TFAE**: for nonzero $v \in \mathbb{C}^n$,
proper stability (closed orbit and finite stabilizer),
$\forall \lambda \neq 0, \mu(v, \lambda) < 0$, and $0 \in \mathrm{int}(\mathrm{conv}\{w_i :
v_i \neq 0\})$ are mutually equivalent. -/
theorem torusStable_tfae (v : Fin n → ℂ) (hv : (weightSupport w v).Nonempty) :
    List.TFAE [IsClosed (torusOrbit w v) ∧ Finite (torusStabilizer w v),
      ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0,
      (0 : Fin r → ℝ) ∈ interior (weightPolytope w v)] := by
  tfae_have 1 → 2 := fun ⟨hc, hf⟩ => stable_of_closedOrbit_and_finiteStabilizer w v hv hc hf
  tfae_have 2 → 3 := fun h =>
    (zero_mem_interior_weightPolytope_iff_forall_real_neg w v hv).mpr
      (fun _ hy => stable_forall_real_neg w v hv h hy)
  tfae_have 3 → 2 := fun h lam hlam => by
    have hreal := (zero_mem_interior_weightPolytope_iff_forall_real_neg w v hv).mp h
    have hy : (fun j : Fin r => (lam j : ℝ)) ≠ 0 := fun h0 =>
      hlam <| funext fun j => Int.cast_eq_zero.mp (congr_fun h0 j)
    rcases hreal _ hy with ⟨i, hi, hlt⟩
    rw [hilbertMumfordTorusWeight_lt_iff]; exact ⟨i, hi, by exact_mod_cast hlt⟩
  tfae_have 2 → 1 := fun h =>
    ⟨isClosed_torusOrbit_of_stable w v hv h, finite_torusStabilizer_of_stable w v hv h⟩
  tfae_finish

/-- **Toric Hilbert–Mumford Stability Criterion**: explicit three-way equivalence. -/
theorem torusStable_iff_zeroInInteriorWeightPolytope (v : Fin n → ℂ)
    (hv : (weightSupport w v).Nonempty) :
    ((IsClosed (torusOrbit w v) ∧ Finite (torusStabilizer w v)) ↔
      ∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) ∧
    ((∀ lam : Fin r → ℤ, lam ≠ 0 → hilbertMumfordTorusWeight w v hv lam < 0) ↔
      (0 : Fin r → ℝ) ∈ interior (weightPolytope w v)) :=
  ⟨(torusStable_tfae w v hv).out 1 2, (torusStable_tfae w v hv).out 2 3⟩

end TorusAction

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/
/-- The 1D hyperbolic scaling weights $(1, -1)$ on $\mathbb{C}^2$. -/
def scalingWeights1D : Fin 2 → (Fin 1 → ℤ) := ![fun _ => 1, fun _ => -1]

theorem scalingWeights1D_def : scalingWeights1D = ![fun _ => 1, fun _ => -1] := by rfl

/-- The 1D non-negative weights $(0, 1)$ on $\mathbb{C}^2$ (strictly semistable orbit). -/
def semistableWeights1D : Fin 2 → (Fin 1 → ℤ) := ![fun _ => 0, fun _ => 1]

theorem semistableWeights1D_def : semistableWeights1D = ![fun _ => 0, fun _ => 1] := by rfl

/-- The 2D triangle simplex weights $(1, 0), (0, 1), (-1, -1)$ on $\mathbb{C}^3$. -/
def triangleWeights2D : Fin 3 → (Fin 2 → ℤ) := ![![1, 0], ![0, 1], ![-1, -1]]

theorem triangleWeights2D_def : triangleWeights2D = ![![1, 0], ![0, 1], ![-1, -1]] := by rfl

/-- Stable witness for 1D scaling $(1, -1)$ at $(1, 1) \in \mathbb{C}^2$. -/
theorem witness_scaling1D_stable :
    let v : Fin 2 → ℂ := ![1, 1]
    torusMomentMap scalingWeights1D v = 0 ∧ IsClosed (torusOrbit scalingWeights1D v) ∧
    Finite (torusStabilizer scalingWeights1D v) ∧
    (0 : Fin 1 → ℝ) ∈ interior (weightPolytope scalingWeights1D v) := by
  intro v; have hv : (weightSupport scalingWeights1D v).Nonempty :=
    ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v])⟩
  have hμ : torusMomentMap scalingWeights1D v = 0 := by
    ext j; fin_cases j; simp [torusMomentMap_apply, scalingWeights1D_def, v, Fin.sum_univ_two]
  have hst : ∀ lam : Fin 1 → ℤ, lam ≠ 0 →
      hilbertMumfordTorusWeight scalingWeights1D v hv lam < 0 := fun lam hlam => by
    have hl : lam 0 ≠ 0 := fun h0 => hlam <| funext fun j => by fin_cases j; exact h0
    rw [hilbertMumfordTorusWeight_lt_iff]; by_cases hpos : 0 < lam 0
    · exact ⟨1, (mem_weightSupport_iff _ _ _).mpr (by simp [v]),
        by simp [scalingWeights1D_def, hpos]⟩
    · refine ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v]), ?_⟩
      simp only [scalingWeights1D_def, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; omega
  have h1 := (torusStable_iff_zeroInInteriorWeightPolytope scalingWeights1D v hv).1.mpr hst
  exact ⟨hμ, h1.1, h1.2, (torusStable_iff_zeroInInteriorWeightPolytope _ _ hv).2.mp hst⟩

/-- Unstable witness for 1D scaling $(1, -1)$ at $(1, 0) \in \mathbb{C}^2$. -/
theorem witness_scaling1D_unstable :
    let v : Fin 2 → ℂ := ![1, 0]
    (0 : Fin 2 → ℂ) ∈ closure (torusOrbit scalingWeights1D v) ∧
    (0 : Fin 1 → ℝ) ∉ weightPolytope scalingWeights1D v := by
  intro v; have hv : (weightSupport scalingWeights1D v).Nonempty :=
    ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v])⟩
  have hnot_ss : ¬ ∀ lam : Fin 1 → ℤ,
      hilbertMumfordTorusWeight scalingWeights1D v hv lam ≤ 0 := fun hall => by
    rcases (hilbertMumfordTorusWeight_le_iff _ _ _ _ _).mp (hall (fun _ => 1)) with ⟨i, hi, hle⟩
    fin_cases i
    · simp [scalingWeights1D_def] at hle
    · rw [mem_weightSupport_iff] at hi; simp [v] at hi
  exact ⟨not_not.mp (by rwa [(torusSemistable_iff_zeroInWeightPolytope _ _ hv).1]),
    by rwa [← (torusSemistable_iff_zeroInWeightPolytope _ _ hv).2]⟩

/-- Strictly semistable witness for 1D weights $(0, 1)$ at $(1, 1) \in \mathbb{C}^2$. -/
theorem witness_semistable1D_strict :
    let v : Fin 2 → ℂ := ![1, 1]
    (0 : Fin 2 → ℂ) ∉ closure (torusOrbit semistableWeights1D v) ∧
    (0 : Fin 1 → ℝ) ∈ weightPolytope semistableWeights1D v ∧
    (0 : Fin 1 → ℝ) ∉ interior (weightPolytope semistableWeights1D v) ∧
    ¬ IsClosed (torusOrbit semistableWeights1D v) := by
  intro v; have hv : (weightSupport semistableWeights1D v).Nonempty :=
    ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v])⟩
  have hss : ∀ lam : Fin 1 → ℤ,
      hilbertMumfordTorusWeight semistableWeights1D v hv lam ≤ 0 := fun lam =>
    (hilbertMumfordTorusWeight_le_iff _ _ _ _ _).mpr
      ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v]), by simp [semistableWeights1D_def]⟩
  have hnot_st : ¬ ∀ lam : Fin 1 → ℤ, lam ≠ 0 →
      hilbertMumfordTorusWeight semistableWeights1D v hv lam < 0 := fun hst => by
    rcases (hilbertMumfordTorusWeight_lt_iff _ _ _ _ _).mp
      (hst (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0))) with ⟨i, _, hlt⟩
    fin_cases i <;> simp [semistableWeights1D_def] at hlt
  have hnot_closed : ¬ IsClosed (torusOrbit semistableWeights1D v) := fun hc => by
    have hsub : ∀ t : torusStabilizer semistableWeights1D v, t.1 = 1 := fun t => by
      have h1 := (mem_torusStabilizer_iff_forall_mem_support _ _ _).mp t.2 1
        ((mem_weightSupport_iff _ _ _).mpr (by simp [v]))
      ext j; fin_cases j; simpa [semistableWeights1D_def] using h1
    exact hnot_st ((torusStable_iff_zeroInInteriorWeightPolytope _ _ hv).1.mp ⟨hc,
      Finite.of_injective (fun _ : torusStabilizer semistableWeights1D v => ())
        (fun a b _ => Subtype.ext ((hsub a).trans (hsub b).symm))⟩)
  exact ⟨(torusSemistable_iff_zeroInWeightPolytope _ _ hv).1.mpr hss,
    (torusSemistable_iff_zeroInWeightPolytope _ _ hv).2.mp hss,
    fun hint => hnot_st ((torusStable_iff_zeroInInteriorWeightPolytope _ _ hv).2.mpr hint),
    hnot_closed⟩

/-- Stable 2D torus witness for the triangle simplex weights $(1, 0), (0, 1), (-1, -1)$ at
$(1, 1, 1) \in \mathbb{C}^3$. -/
theorem witness_triangle2D_stable :
    let v : Fin 3 → ℂ := ![1, 1, 1]
    torusMomentMap triangleWeights2D v = 0 ∧
    (∀ t : Fin 2 → ℂˣ, (3 : ℝ) ≤ torusNormSq (torusAction triangleWeights2D t v)) ∧
    IsClosed (torusOrbit triangleWeights2D v) ∧ Finite (torusStabilizer triangleWeights2D v) ∧
    (0 : Fin 2 → ℝ) ∈ interior (weightPolytope triangleWeights2D v) := by
  intro v; have hv : (weightSupport triangleWeights2D v).Nonempty :=
    ⟨0, (mem_weightSupport_iff _ _ _).mpr (by simp [v])⟩
  have hμ : torusMomentMap triangleWeights2D v = 0 := by
    ext j; fin_cases j <;> simp [torusMomentMap_apply, triangleWeights2D_def, v, Fin.sum_univ_three]
  have hnorm3 : torusNormSq v = 3 := by simp [torusNormSq_def, v, Fin.sum_univ_three]; norm_num
  have hmin : ∀ t : Fin 2 → ℂˣ, (3 : ℝ) ≤ torusNormSq (torusAction triangleWeights2D t v) :=
    fun t => by
      rw [← hnorm3]; exact ((kempfNess_normSqCrit_iff_momentZero triangleWeights2D v).1.mpr hμ) t
  have hst : ∀ lam : Fin 2 → ℤ, lam ≠ 0 →
      hilbertMumfordTorusWeight triangleWeights2D v hv lam < 0 := fun lam hlam => by
    rw [hilbertMumfordTorusWeight_lt_iff]; by_contra hnot; push Not at hnot
    have h0 := hnot 0 ((mem_weightSupport_iff _ _ _).mpr (by simp [v]))
    have h1 := hnot 1 ((mem_weightSupport_iff _ _ _).mpr (by simp [v]))
    have h2 := hnot 2 ((mem_weightSupport_iff _ _ _).mpr (by simp [v]))
    simp only [triangleWeights2D_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero,
      zero_add, neg_mul] at h0 h1 h2
    have h01 : lam 0 = 0 ∧ lam 1 = 0 := by omega
    apply hlam; ext j; fin_cases j <;> simp [h01.1, h01.2]
  have h1 := (torusStable_iff_zeroInInteriorWeightPolytope triangleWeights2D v hv).1.mpr hst
  exact ⟨hμ, hmin, h1.1, h1.2, (torusStable_iff_zeroInInteriorWeightPolytope _ _ hv).2.mp hst⟩

end AlgebraicGeometry.MilnorMumfordCongruence
