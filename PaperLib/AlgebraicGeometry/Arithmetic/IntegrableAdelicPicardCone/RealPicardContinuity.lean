module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Real

/-!
# Continuity of the Arithmetic Volume on Real Arithmetic Picard Cones

Moriwaki's extension of the arithmetic volume function to finite-dimensional real arithmetic
Picard cones: salient cone order-interval bounds, global continuity (including boundary
vanishing), uniform Lipschitz continuity on compact subsets, continuous extension to dense
adelic metric limits, compatibility with `AlgebraicGeometry.Arakelov.arithVol`, and positive
and negative sharpness witnesses. All results use strictly standard Lean axioms.

## Main declarations

In namespace `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone`:

- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.IsSalientCone`: salience of a pointed real
  cone.
- `exists_norm_le_of_mem_salient_orderInterval`: uniform norm bound on order intervals of a closed
  salient cone in finite dimensions.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.IsRealArithmeticPicardCone`: axioms for a
  finite-dimensional real arithmetic Picard cone with a symmetric continuous intersection form.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.fujitaArakelovVol`: Fujita-approximation
  arithmetic volume functional.
- `exists_fujitaArakelovVol_add_smul_ampleClass_le`: Moriwaki's polynomial ample-shift upper bound.
- `exists_lipschitzOnWith_fujitaArakelovVol_closedBall` and
  `exists_lipschitzOnWith_fujitaArakelovVol_of_isCompact`: uniform Lipschitz regularity on closed
  balls and compact sets.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.continuous_fujitaArakelovVol`,
  `fujitaArakelovVol_eq_zero_of_mem_frontier_psefCone`, and
  `fujitaArakelovVol_pos_iff_mem_interior_psefCone`: global continuity, boundary vanishing, and
  positivity characterization of the interior big cone.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.adelicVolLimit`,
  `continuous_adelicVolLimit`, and `exists_lipschitzOnWith_adelicVolLimit_of_isCompact`: continuous
  extension of model arithmetic volume functionals from dense adelic metric spaces.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.arithIntMultilinear` and
  `arithVol_eq_multilinear_diag`: compatibility with `AlgebraicGeometry.Arakelov.arithVol`.
- `PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone.exists_isRealArithmeticPicardCone` and
  `exists_discontinuous_fujitaSup_without_yuan_siu`: non-vacuity and sharpness witnesses.
-/

public section

open Filter Topology
open scoped NNReal Pointwise

namespace PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone

/-! ### Section 1: Salient Closed Cones and Order-Interval Bounds -/

/-- A pointed real cone `C` is salient if `x ∈ C` and `-x ∈ C` imply `x = 0`. -/
def IsSalientCone {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) : Prop :=
  ∀ x : V, x ∈ C → -x ∈ C → x = 0

/-- Definitional unfolding of `IsSalientCone`. -/
theorem isSalientCone_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @IsSalientCone V _ _ = fun C ↦ ∀ x : V, x ∈ C → -x ∈ C → x = 0 := by rfl

/-- Characterization of salience for a pointed real cone. -/
theorem isSalientCone_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) :
    IsSalientCone C ↔ ∀ x : V, x ∈ C → -x ∈ C → x = 0 := Iff.rfl

/-- In a finite-dimensional real normed space, every order interval `[0, ξ]` of a closed salient
cone is uniformly bounded in norm by a constant multiple of `‖ξ‖`. -/
theorem exists_norm_le_of_mem_salient_orderInterval {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : PointedCone ℝ V}
    (hC_closed : IsClosed (C : Set V)) (hC_sal : IsSalientCone C) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ ξ β : V, β ∈ C → ξ - β ∈ C → ‖β‖ ≤ K₀ * ‖ξ‖ := by
  by_contra h; push Not at h
  choose ξ β hβ hξβ hlt using fun k : ℕ ↦ h ((k : ℝ) + 1) (by positivity)
  have hβ_pos : ∀ k : ℕ, 0 < ‖β k‖ := fun k ↦ lt_of_le_of_lt (by positivity) (hlt k)
  let u : ℕ → V := fun k ↦ (‖β k‖)⁻¹ • β k
  obtain ⟨u₀, hu₀_sphere, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq
    (x := u) fun k ↦ by
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hβ_pos k), inv_mul_cancel₀ (ne_of_gt (hβ_pos k))]
  have hscaled_zero : Tendsto (fun j ↦ (‖β (φ j)‖)⁻¹ • ξ (φ j)) atTop (𝓝 (0 : V)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpos := hβ_pos (φ j)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← div_eq_inv_mul,
      div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < (j : ℝ) + 1), one_mul]
    have hφj : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1
    nlinarith [hlt (φ j), norm_nonneg (ξ (φ j))]
  have hw_tendsto : Tendsto (fun j ↦ (‖β (φ j)‖)⁻¹ • (ξ (φ j) - β (φ j))) atTop (𝓝 (-u₀)) := by
    simpa [u, smul_sub] using hscaled_zero.sub hφ_tendsto
  have hu₀_zero : u₀ = 0 := hC_sal u₀
    (hC_closed.mem_of_tendsto hφ_tendsto
      (Eventually.of_forall fun j ↦ C.smul_mem (inv_nonneg.mpr (norm_nonneg _)) (hβ (φ j))))
    (hC_closed.mem_of_tendsto hw_tendsto
      (Eventually.of_forall fun j ↦ C.smul_mem (inv_nonneg.mpr (norm_nonneg _)) (hξβ (φ j))))
  rw [Metric.mem_sphere, dist_zero_right, hu₀_zero, norm_zero] at hu₀_sphere; norm_num at hu₀_sphere

/-- Every interior point `A` of a pointed cone `C` dominates a closed ball around `0`. -/
theorem exists_cone_ball_radius {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : PointedCone ℝ V} {A : V} (hA : A ∈ interior (C : Set V)) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : V, ‖v‖ ≤ r → A - v ∈ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA)
  refine ⟨ε / 2, half_pos hε, fun v hv ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith

/-- Scaling a ball radius around an interior point `A` of `C` yields `(‖v‖ / r) • A - v ∈ C`. -/
theorem cone_domination_of_mem_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : PointedCone ℝ V} {A : V} {r : ℝ} (hr : 0 < r)
    (hball : ∀ v : V, ‖v‖ ≤ r → A - v ∈ C) (v : V) : (‖v‖ / r) • A - v ∈ C := by
  by_cases hv : v = 0
  · subst hv; simp [C.zero_mem]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖(r / ‖v‖) • v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpos),
        div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hsc := C.smul_mem (div_nonneg (norm_nonneg v) (le_of_lt hr)) (hball _ hw)
    rwa [smul_sub, smul_smul, div_mul_div_cancel₀ (ne_of_gt hr),
      div_self (ne_of_gt hpos), one_smul] at hsc

/-! ### Section 2: Real Arithmetic Picard Cones and Continuity of `fujitaArakelovVol` -/

/-- Predicate characterizing a real arithmetic Picard cone of degree `n ≥ 1` on a real normed
space `V`: closed salient pseudo-effective cone `psefCone`, nef cone `nefCone ≤ psefCone`, interior
nef ample class `ampleClass`, and symmetric continuous `n`-linear arithmetic intersection form
`arithInt` satisfying leading-slot positivity and the Yuan--Siu bigness inequality. -/
def IsRealArithmeticPicardCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (psefCone nefCone : PointedCone ℝ V)
    (ampleClass : V) (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ) : Prop :=
  ∃ hn : 1 ≤ n,
    IsClosed (psefCone : Set V) ∧ IsSalientCone psefCone ∧
    nefCone ≤ psefCone ∧ ampleClass ∈ nefCone ∧
    ampleClass ∈ interior (psefCone : Set V) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), arithInt (v ∘ σ) = arithInt v) ∧
    (∀ (v : Fin n → V), v ⟨0, hn⟩ ∈ psefCone →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → v i ∈ nefCone) → 0 ≤ arithInt v) ∧
    (∀ (β γ : V), β ∈ nefCone → γ ∈ nefCone →
      0 < arithInt (fun _ ↦ β) -
          (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) →
      ∃ δ ∈ nefCone, (β - γ) - δ ∈ psefCone ∧
        arithInt (fun _ ↦ β) - (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) ≤
          arithInt (fun _ ↦ δ))

/-- Definitional unfolding of `IsRealArithmeticPicardCone`. -/
theorem isRealArithmeticPicardCone_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) :
    @IsRealArithmeticPicardCone V _ _ n =
      fun (psefCone nefCone : PointedCone ℝ V) (ampleClass : V)
          (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ) ↦
        ∃ hn : 1 ≤ n, IsClosed (psefCone : Set V) ∧ IsSalientCone psefCone ∧
          nefCone ≤ psefCone ∧ ampleClass ∈ nefCone ∧ ampleClass ∈ interior (psefCone : Set V) ∧
          (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), arithInt (v ∘ σ) = arithInt v) ∧
          (∀ (v : Fin n → V), v ⟨0, hn⟩ ∈ psefCone →
            (∀ i : Fin n, i ≠ ⟨0, hn⟩ → v i ∈ nefCone) → 0 ≤ arithInt v) ∧
          (∀ (β γ : V), β ∈ nefCone → γ ∈ nefCone →
            0 < arithInt (fun _ ↦ β) -
                (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) →
            ∃ δ ∈ nefCone, (β - γ) - δ ∈ psefCone ∧
              arithInt (fun _ ↦ β) -
                  (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) ≤
                arithInt (fun _ ↦ δ)) := by rfl

/-- Characterization of `IsRealArithmeticPicardCone`. -/
theorem isRealArithmeticPicardCone_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (psefCone nefCone : PointedCone ℝ V)
    (ampleClass : V) (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ) :
    IsRealArithmeticPicardCone n psefCone nefCone ampleClass arithInt ↔
      ∃ hn : 1 ≤ n, IsClosed (psefCone : Set V) ∧ IsSalientCone psefCone ∧
        nefCone ≤ psefCone ∧ ampleClass ∈ nefCone ∧ ampleClass ∈ interior (psefCone : Set V) ∧
        (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), arithInt (v ∘ σ) = arithInt v) ∧
        (∀ (v : Fin n → V), v ⟨0, hn⟩ ∈ psefCone →
          (∀ i : Fin n, i ≠ ⟨0, hn⟩ → v i ∈ nefCone) → 0 ≤ arithInt v) ∧
        (∀ (β γ : V), β ∈ nefCone → γ ∈ nefCone →
          0 < arithInt (fun _ ↦ β) -
              (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) →
          ∃ δ ∈ nefCone, (β - γ) - δ ∈ psefCone ∧
            arithInt (fun _ ↦ β) - (n : ℝ) * arithInt (Function.update (fun _ ↦ β) ⟨0, hn⟩ γ) ≤
              arithInt (fun _ ↦ δ)) := Iff.rfl

/-- The Fujita-approximation arithmetic volume of a class `ξ` relative to cones `psefCone`,
`nefCone` and a continuous `n`-linear arithmetic intersection form `arithInt`. -/
noncomputable def fujitaArakelovVol {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (psefCone nefCone : PointedCone ℝ V)
    (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ) (ξ : V) : ℝ :=
  sSup {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)}

/-- Definitional formula for `fujitaArakelovVol`. -/
theorem fujitaArakelovVol_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (psefCone nefCone : PointedCone ℝ V)
    (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ) (ξ : V) :
    fujitaArakelovVol psefCone nefCone arithInt ξ =
      sSup {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} := by rfl

private theorem prod_update_const {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    ∏ i : Fin n, Function.update (fun _ : Fin n ↦ b) ⟨0, hn⟩ a i = a * b ^ (n - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩), Function.update_self]
  have hcongr : ∀ i ∈ Finset.univ.erase ⟨0, hn⟩,
      Function.update (fun _ : Fin n ↦ b) ⟨0, hn⟩ a i = b :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

section RealPicardVolume

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {psefCone nefCone : PointedCone ℝ V} {ampleClass : V}
  {arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ}
  (hS : IsRealArithmeticPicardCone n psefCone nefCone ampleClass arithInt)

include hS

omit [FiniteDimensional ℝ V] in
/-- The arithmetic intersection pairing is nonnegative when all arguments are nef. -/
theorem arithInt_nonneg_of_mem_nefCone {v : Fin n → V} (hv : ∀ i : Fin n, v i ∈ nefCone) :
    0 ≤ arithInt v := by
  have ⟨hn, _, _, hle, _, _, _, hnonneg, _⟩ := hS
  exact hnonneg v (hle (hv ⟨0, hn⟩)) (fun i _ ↦ hv i)

omit [FiniteDimensional ℝ V] in
/-- The diagonal arithmetic self-intersection is monotone on the nef cone under `psefCone`. -/
theorem arithInt_diag_mono_of_mem_nefCone {β₁ β₂ : V}
    (hβ₁ : β₁ ∈ nefCone) (hβ₂ : β₂ ∈ nefCone) (hsub : β₂ - β₁ ∈ psefCone) :
    arithInt (fun _ ↦ β₁) ≤ arithInt (fun _ ↦ β₂) := by
  have ⟨hn, _, _, _, _, _, hsymm, hnonneg, _⟩ := hS
  let w : ℕ → Fin n → V := fun k i ↦ if (i : ℕ) < k then β₂ else β₁
  have hmono : ∀ k : ℕ, k ≤ n → arithInt (w 0) ≤ arithInt (w k) := fun k hk ↦ by
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      refine le_trans (ih (Nat.le_of_succ_le hk)) ?_
      let j : Fin n := ⟨m, Nat.lt_of_succ_le hk⟩
      have hw_succ : w (m + 1) = Function.update (w m) j β₂ := funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [w, j]
        · simp only [w, Function.update_of_ne hij, Nat.lt_succ_iff]
          by_cases hlt : (i : ℕ) < m
          · simp [hlt, le_of_lt hlt]
          · simp [hlt, show ¬ (i : ℕ) ≤ m from
              fun h ↦ hlt (lt_of_le_of_ne h (Fin.val_ne_of_ne hij))]
      have hw_curr : w m = Function.update (w m) j β₁ := funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [w, j]
        · simp [Function.update_of_ne hij]
      have hpos : 0 ≤ arithInt (Function.update (w m) j (β₂ - β₁)) := by
        let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ j
        rw [← hsymm σ]
        refine hnonneg _ (by simpa [σ] using hsub) fun i hi ↦ ?_
        have hσi : σ i ≠ j := fun heq ↦ hi (by simpa [σ] using congrArg σ heq)
        simp only [Function.comp_apply, Function.update_of_ne hσi, w]; split_ifs <;> assumption
      linarith [show arithInt (w (m + 1)) - arithInt (w m) =
        arithInt (Function.update (w m) j (β₂ - β₁)) by
          rw [arithInt.map_update_sub, ← hw_succ, ← hw_curr]]
  simpa [show w 0 = fun _ ↦ β₁ from funext fun _ ↦ by simp [w],
    show w n = fun _ ↦ β₂ from funext fun i ↦ by simp [w, i.isLt]] using hmono n le_rfl

/-- The defining supremum set for `fujitaArakelovVol` is bounded above. -/
theorem bddAbove_fujitaArakelovVolSet (ξ : V) :
    BddAbove {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} := by
  have ⟨_, hclosed, hsal, hle, _, _, _, _, _⟩ := hS
  obtain ⟨K₀, _, hK₀⟩ := exists_norm_le_of_mem_salient_orderInterval hclosed hsal
  refine ⟨‖arithInt‖ * (K₀ * ‖ξ‖) ^ n, ?_⟩
  rintro r ⟨β, hβ_nef, hξβ, rfl⟩
  calc arithInt (fun _ ↦ β) ≤ ‖arithInt (fun _ ↦ β)‖ := le_abs_self _
    _ ≤ ‖arithInt‖ * ∏ _i : Fin n, (K₀ * ‖ξ‖) :=
      arithInt.le_opNorm_mul_prod_of_le fun _ ↦ hK₀ ξ β (hle hβ_nef) hξβ
    _ = ‖arithInt‖ * (K₀ * ‖ξ‖) ^ n := by simp

omit [FiniteDimensional ℝ V] in
/-- The arithmetic volume vanishes outside the pseudo-effective cone. -/
theorem fujitaArakelovVol_eq_zero_of_notMem_psefCone {ξ : V} (hξ : ξ ∉ psefCone) :
    fujitaArakelovVol psefCone nefCone arithInt ξ = 0 := by
  have ⟨_, _, _, hle, _, _, _, _, _⟩ := hS
  rw [fujitaArakelovVol_def]
  have hempty :
      {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro β hβ hξβ _
    have hsum := psefCone.add_mem (hle hβ) hξβ; rw [add_sub_cancel] at hsum; exact hξ hsum
  rw [hempty, Real.sSup_empty]

/-- The arithmetic volume is everywhere nonnegative. -/
theorem fujitaArakelovVol_nonneg (ξ : V) : 0 ≤ fujitaArakelovVol psefCone nefCone arithInt ξ := by
  by_cases hξ : ξ ∈ psefCone
  · have ⟨hn, _, _, _, _, _, _, _, _⟩ := hS
    exact le_csSup (bddAbove_fujitaArakelovVolSet hS ξ)
      ⟨0, nefCone.zero_mem, by simpa using hξ, (arithInt.map_coord_zero ⟨0, hn⟩ rfl).symm⟩
  · rw [fujitaArakelovVol_eq_zero_of_notMem_psefCone hS hξ]

/-- The arithmetic volume is monotone with respect to the pseudo-effective cone order. -/
theorem fujitaArakelovVol_mono {ξ η : V} (h : η - ξ ∈ psefCone) :
    fujitaArakelovVol psefCone nefCone arithInt ξ ≤
      fujitaArakelovVol psefCone nefCone arithInt η := by
  by_cases hne :
      {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)}.Nonempty
  · rw [fujitaArakelovVol_def, fujitaArakelovVol_def]
    refine csSup_le_csSup (bddAbove_fujitaArakelovVolSet hS η) hne ?_
    rintro r ⟨β, hβ, hξβ, rfl⟩
    exact ⟨β, hβ, by simpa [sub_add_sub_cancel] using psefCone.add_mem h hξβ, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [fujitaArakelovVol_def, hne, Real.sSup_empty]; exact fujitaArakelovVol_nonneg hS η

omit [FiniteDimensional ℝ V] in
/-- Positive homogeneity of degree `n` for `fujitaArakelovVol`. -/
theorem fujitaArakelovVol_smul (ξ : V) {t : ℝ} (ht : 0 ≤ t) :
    fujitaArakelovVol psefCone nefCone arithInt (t • ξ) =
      t ^ n * fujitaArakelovVol psefCone nefCone arithInt ξ := by
  have ⟨hn, _, hsal, hle, _, _, _, _, _⟩ := hS
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, zero_pow (Nat.ne_of_gt hn), zero_mul, fujitaArakelovVol_def]
    have h0 : arithInt (fun _ ↦ (0 : V)) = 0 := arithInt.map_coord_zero ⟨0, hn⟩ rfl
    have hset :
        {r : ℝ | ∃ β ∈ nefCone, (0 : V) - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_sub]
      refine ⟨fun ⟨β, hβ, hneg, hr⟩ ↦ by rw [hr, hsal β (hle hβ) hneg, h0],
        fun hr ↦ ⟨0, nefCone.zero_mem, by simp, by rw [hr, h0]⟩⟩
    rw [hset, csSup_singleton]
  · rw [fujitaArakelovVol_def, fujitaArakelovVol_def]
    have hsmul : ∀ (c : ℝ) (β : V), arithInt (fun _ ↦ c • β) = c ^ n * arithInt (fun _ ↦ β) :=
      fun c β ↦ by simpa [smul_eq_mul] using
        arithInt.map_smul_univ (fun _ : Fin n ↦ c) (fun _ : Fin n ↦ β)
    have hset :
        {r : ℝ | ∃ β ∈ nefCone, t • ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} =
          (t ^ n) • {r : ℝ | ∃ β ∈ nefCone, ξ - β ∈ psefCone ∧ r = arithInt (fun _ ↦ β)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      refine ⟨fun ⟨β, hβ, hdiff, hr⟩ ↦ ?_, fun ⟨_, ⟨β, hβ, hdiff, hr⟩, hr'⟩ ↦
        ⟨t • β, nefCone.smul_mem ht hβ,
          by rw [← smul_sub]; exact psefCone.smul_mem ht hdiff, by rw [← hr', hr, hsmul]⟩⟩
      refine ⟨arithInt (fun _ ↦ t⁻¹ • β),
        ⟨t⁻¹ • β, nefCone.smul_mem (inv_nonneg.mpr ht) hβ, ?_, rfl⟩, ?_⟩
      · have hsc := psefCone.smul_mem (inv_nonneg.mpr ht) hdiff
        rwa [smul_sub, inv_smul_smul₀ (ne_of_gt ht_pos)] at hsc
      · rw [hr, hsmul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt ht_pos), one_pow, one_mul]
    rw [hset, Real.sSup_smul_of_nonneg (pow_nonneg ht n), smul_eq_mul]

/-- On the nef cone, `fujitaArakelovVol` agrees with the diagonal arithmetic self-intersection. -/
theorem fujitaArakelovVol_eq_arithInt_of_mem_nefCone {β : V} (hβ : β ∈ nefCone) :
    fujitaArakelovVol psefCone nefCone arithInt β = arithInt (fun _ ↦ β) := by
  rw [fujitaArakelovVol_def]
  have hmem : arithInt (fun _ ↦ β) ∈
      {r : ℝ | ∃ β' ∈ nefCone, β - β' ∈ psefCone ∧ r = arithInt (fun _ ↦ β')} :=
    ⟨β, hβ, by simp, rfl⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (bddAbove_fujitaArakelovVolSet hS β) hmem)
  rintro r ⟨β', hβ', hdiff, rfl⟩; exact arithInt_diag_mono_of_mem_nefCone hS hβ' hβ hdiff

/-- Moriwaki's polynomial ample-shift upper bound for `fujitaArakelovVol`. -/
theorem exists_fujitaArakelovVol_add_smul_ampleClass_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ξ : V) (t : ℝ), 0 ≤ t →
      fujitaArakelovVol psefCone nefCone arithInt (ξ + t • ampleClass) ≤
        fujitaArakelovVol psefCone nefCone arithInt ξ +
          M * t * (‖ξ‖ + t * ‖ampleClass‖) ^ (n - 1) := by
  have ⟨hn, hclosed, hsal, hle, hA_nef, _, _, _, hys⟩ := hS
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_norm_le_of_mem_salient_orderInterval hclosed hsal
  let M : ℝ := (n : ℝ) * ‖arithInt‖ * ‖ampleClass‖ * K₀ ^ (n - 1)
  refine ⟨M, by positivity, fun ξ t ht ↦ ?_⟩
  by_cases hne :
      {r : ℝ | ∃ β ∈ nefCone, (ξ + t • ampleClass) - β ∈ psefCone ∧
        r = arithInt (fun _ ↦ β)}.Nonempty
  · rw [fujitaArakelovVol_def]; refine csSup_le hne ?_
    rintro r ⟨β, hβ_nef, hξβ, rfl⟩
    have hβ_norm : ‖β‖ ≤ K₀ * (‖ξ‖ + t * ‖ampleClass‖) := le_trans
      (hK₀ (ξ + t • ampleClass) β (hle hβ_nef) hξβ)
      (mul_le_mul_of_nonneg_left
        (by simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using
          norm_add_le ξ (t • ampleClass)) (le_of_lt hK₀_pos))
    let v : Fin n → V := Function.update (fun _ ↦ β) ⟨0, hn⟩ (t • ampleClass)
    have hprod : ∏ i : Fin n, ‖v i‖ = t * ‖ampleClass‖ * ‖β‖ ^ (n - 1) := by
      rw [show (fun i : Fin n ↦ ‖v i‖) =
        Function.update (fun _ : Fin n ↦ ‖β‖) ⟨0, hn⟩ (t * ‖ampleClass‖) from funext fun i ↦ by
          by_cases hi : i = ⟨0, hn⟩
          · subst hi; simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
          · simp [v, Function.update_of_ne hi], prod_update_const hn]
    have hv_bound : (n : ℝ) * arithInt v ≤ M * t * (‖ξ‖ + t * ‖ampleClass‖) ^ (n - 1) := calc
      (n : ℝ) * arithInt v ≤ (n : ℝ) * (‖arithInt‖ * ∏ i : Fin n, ‖v i‖) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (arithInt.le_opNorm v))
          (Nat.cast_nonneg n)
      _ = (n : ℝ) * ‖arithInt‖ * (t * ‖ampleClass‖ * ‖β‖ ^ (n - 1)) := by rw [hprod]; ring
      _ ≤ (n : ℝ) * ‖arithInt‖ *
          (t * ‖ampleClass‖ * (K₀ * (‖ξ‖ + t * ‖ampleClass‖)) ^ (n - 1)) := by gcongr
      _ = M * t * (‖ξ‖ + t * ‖ampleClass‖) ^ (n - 1) := by simp only [M, mul_pow]; ring
    by_cases hpos : 0 < arithInt (fun _ ↦ β) - (n : ℝ) * arithInt v
    · obtain ⟨δ, hδ_nef, hβγδ, hδ_le⟩ :=
        hys β (t • ampleClass) hβ_nef (nefCone.smul_mem ht hA_nef) hpos
      have hξδ : ξ - δ ∈ psefCone := by
        have hsum := psefCone.add_mem hξβ hβγδ
        rwa [show (ξ + t • ampleClass - β) + (β - t • ampleClass - δ) = ξ - δ by abel] at hsum
      have hδ_vol : arithInt (fun _ ↦ δ) ≤ fujitaArakelovVol psefCone nefCone arithInt ξ :=
        le_csSup (bddAbove_fujitaArakelovVolSet hS ξ) ⟨δ, hδ_nef, hξδ, rfl⟩
      linarith
    · linarith [fujitaArakelovVol_nonneg hS ξ]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [fujitaArakelovVol_def, hne, Real.sSup_empty]
    have hterm : 0 ≤ M * t * (‖ξ‖ + t * ‖ampleClass‖) ^ (n - 1) := by positivity
    linarith [fujitaArakelovVol_nonneg hS ξ]

/-- Uniform Lipschitz continuity of `fujitaArakelovVol` on every closed ball
`Metric.closedBall 0 R`. -/
theorem exists_lipschitzOnWith_fujitaArakelovVol_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (fujitaArakelovVol psefCone nefCone arithInt) (Metric.closedBall 0 R) := by
  have ⟨_, _, _, _, _, hA_int, _, _, _⟩ := hS
  obtain ⟨r, hr_pos, hball⟩ := exists_cone_ball_radius hA_int
  obtain ⟨M, hM_nonneg, hshift⟩ := exists_fujitaArakelovVol_add_smul_ampleClass_le hS
  let C : ℝ := M / r * (R + (2 * R / r) * ‖ampleClass‖) ^ (n - 1)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨Real.toNNReal C, lipschitzOnWith_iff_dist_le_mul.mpr fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  rw [Real.coe_toNNReal C hC_nonneg, Real.dist_eq, abs_sub_le_iff]
  have hbound : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ y ∈ Metric.closedBall (0 : V) R,
      fujitaArakelovVol psefCone nefCone arithInt x -
        fujitaArakelovVol psefCone nefCone arithInt y ≤ C * dist x y := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    let t : ℝ := ‖x - y‖ / r
    have hdom : (y + t • ampleClass) - x ∈ psefCone := by
      have h1 := cone_domination_of_mem_interior hr_pos hball (x - y)
      rwa [show (‖x - y‖ / r) • ampleClass - (x - y) = (y + t • ampleClass) - x by
        simp [t]; abel] at h1
    have ht_le : t ≤ 2 * R / r :=
      div_le_div_of_nonneg_right (by linarith [norm_sub_le x y]) (le_of_lt hr_pos)
    have h3 : M * t * (‖y‖ + t * ‖ampleClass‖) ^ (n - 1) ≤ C * dist x y := by
      rw [dist_eq_norm]
      calc M * t * (‖y‖ + t * ‖ampleClass‖) ^ (n - 1)
          ≤ M * t * (R + (2 * R / r) * ‖ampleClass‖) ^ (n - 1) := by gcongr
        _ = C * ‖x - y‖ := by simp only [C, t]; ring
    linarith [fujitaArakelovVol_mono hS hdom,
      hshift y t (div_nonneg (norm_nonneg _) (le_of_lt hr_pos))]
  exact ⟨hbound ξ₁ hξ₁ ξ₂ hξ₂, by rw [dist_comm]; exact hbound ξ₂ hξ₂ ξ₁ hξ₁⟩

/-- Uniform Lipschitz continuity of `fujitaArakelovVol` on every compact subset. -/
theorem exists_lipschitzOnWith_fujitaArakelovVol_of_isCompact {K : Set V} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fujitaArakelovVol psefCone nefCone arithInt) K := by
  obtain ⟨R, hsub⟩ := hK.isBounded.subset_closedBall (0 : V)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_fujitaArakelovVol_closedBall hS (le_max_right R 0)
  exact ⟨L, hL.mono (hsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))⟩

/-- Uniform continuity of `fujitaArakelovVol` on every compact subset. -/
theorem uniformContinuousOn_fujitaArakelovVol_of_isCompact {K : Set V} (hK : IsCompact K) :
    UniformContinuousOn (fujitaArakelovVol psefCone nefCone arithInt) K :=
  (exists_lipschitzOnWith_fujitaArakelovVol_of_isCompact hS hK).elim fun _ hL ↦
    hL.uniformContinuousOn

/-- Global continuity of `fujitaArakelovVol` everywhere on `V`, including the boundary. -/
theorem continuous_fujitaArakelovVol :
    Continuous (fujitaArakelovVol psefCone nefCone arithInt) := by
  rw [continuous_iff_continuousAt]; intro ξ
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_fujitaArakelovVol_closedBall hS
    (by positivity : 0 ≤ ‖ξ‖ + 1)
  refine hL.continuousOn.continuousAt
    (Filter.mem_of_superset (Metric.ball_mem_nhds ξ zero_lt_one) fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hy
  have htri := norm_add_le (y - ξ) ξ; rw [sub_add_cancel] at htri; linarith

private theorem fujitaArakelovVol_eq_zero_of_notMem_interior {ξ : V}
    (hξ : ξ ∉ interior (psefCone : Set V)) : fujitaArakelovVol psefCone nefCone arithInt ξ = 0 :=
  (isClosed_eq (continuous_fujitaArakelovVol hS) continuous_const).closure_subset_iff.mpr
    (fun _ hx ↦ fujitaArakelovVol_eq_zero_of_notMem_psefCone hS hx) (by rwa [closure_compl])

/-- Vanishing of `fujitaArakelovVol` on the frontier (boundary) of `psefCone`. -/
theorem fujitaArakelovVol_eq_zero_of_mem_frontier_psefCone {ξ : V}
    (hξ : ξ ∈ frontier (psefCone : Set V)) : fujitaArakelovVol psefCone nefCone arithInt ξ = 0 :=
  fujitaArakelovVol_eq_zero_of_notMem_interior hS hξ.2

/-- Characterization of the big cone (interior of `psefCone`) by positivity of
`fujitaArakelovVol`. -/
theorem fujitaArakelovVol_pos_iff_mem_interior_psefCone
    (hA : 0 < arithInt (fun _ ↦ ampleClass)) (ξ : V) :
    0 < fujitaArakelovVol psefCone nefCone arithInt ξ ↔ ξ ∈ interior (psefCone : Set V) := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ by
    linarith [fujitaArakelovVol_eq_zero_of_notMem_interior hS hnot], fun hξ ↦ ?_⟩
  have ⟨_, _, _, _, hA_nef, _, _, _, _⟩ := hS
  obtain ⟨r, hr_pos, hball⟩ := exists_cone_ball_radius hξ
  let t : ℝ := r / (‖ampleClass‖ + 1)
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  have hnorm : ‖t • ampleClass‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hfrac : ‖ampleClass‖ / (‖ampleClass‖ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [show t * ‖ampleClass‖ = r * (‖ampleClass‖ / (‖ampleClass‖ + 1)) by
      simp only [t]; ring]
  have hmono := fujitaArakelovVol_mono hS (hball _ hnorm)
  rw [fujitaArakelovVol_smul hS ampleClass (le_of_lt ht_pos),
    fujitaArakelovVol_eq_arithInt_of_mem_nefCone hS hA_nef] at hmono
  exact lt_of_lt_of_le (mul_pos (pow_pos ht_pos n) hA) hmono

end RealPicardVolume

/-! ### Section 3: Adelic Metric Limits, `ArithmeticChowRing` Bridge, and Sharpness -/

/-- Extension of a model arithmetic volume functional from a dense set `D` of adelic metrics to
the full space `M` via the limit along `𝓝[D] g`. -/
noncomputable def adelicVolLimit {V M : Type*} [TopologicalSpace M] (D : Set M)
    (volModel : V → M → ℝ) (ξ : V) (g : M) : ℝ :=
  limUnder (𝓝[D] g) (volModel ξ)

/-- Definitional formula for `adelicVolLimit`. -/
theorem adelicVolLimit_def {V M : Type*} [TopologicalSpace M] (D : Set M)
    (volModel : V → M → ℝ) (ξ : V) (g : M) :
    adelicVolLimit D volModel ξ g = limUnder (𝓝[D] g) (volModel ξ) := by rfl

section AdelicMetricLimits

variable {V M : Type*} [PseudoMetricSpace M]

private theorem exists_dense_seq_tendsto {D : Set M} (hD : Dense D) (g : M) :
    ∃ gs : ℕ → M, (∀ k : ℕ, gs k ∈ D) ∧ Tendsto gs atTop (𝓝 g) := by
  have hc : ∀ k : ℕ, ∃ x ∈ D, dist x g < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨x, hd, hxD⟩ := Metric.dense_iff.mp hD g (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, hxD, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  choose gs hgsD hgsDist using hc
  exact ⟨gs, hgsD, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ le_of_lt (hgsDist k)) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

section MetricPerturbation

variable {D : Set M} (hD : Dense D) {volModel : V → M → ℝ} {geomVol : V → ℝ} {n : ℕ}
  (hgeom_nonneg : ∀ ξ : V, 0 ≤ geomVol ξ)
  (hMetric : ∀ ξ : V, ∀ g₁ ∈ D, ∀ g₂ ∈ D,
    |volModel ξ g₁ - volModel ξ g₂| ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂)

include hD hgeom_nonneg hMetric

private theorem tendsto_nhdsWithin_adelicVolLimit (ξ : V) (g : M) :
    Tendsto (volModel ξ) (𝓝[D] g) (𝓝 (adelicVolLimit D volModel ξ g)) := by
  have : NeBot (𝓝[D] g) := mem_closure_iff_nhdsWithin_neBot.mp (hD g)
  have hK : 0 ≤ (n : ℝ) * geomVol ξ := mul_nonneg (Nat.cast_nonneg n) (hgeom_nonneg ξ)
  have hcauchy : Cauchy (Filter.map (volModel ξ) (𝓝[D] g)) := by
    rw [Metric.cauchy_iff]; refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / (2 * ((n : ℝ) * geomVol ξ + 1))
    refine ⟨volModel ξ '' (D ∩ Metric.ball g δ),
      Filter.image_mem_map (inter_mem_nhdsWithin D (Metric.ball_mem_nhds g (by positivity))), ?_⟩
    rintro _ ⟨g₁, ⟨hg₁_D, hg₁_ball⟩, rfl⟩ _ ⟨g₂, ⟨hg₂_D, hg₂_ball⟩, rfl⟩
    rw [Real.dist_eq]
    have hdist : dist g₁ g₂ < 2 * δ := by
      have h1 := Metric.mem_ball.mp hg₁_ball; have h2 := Metric.mem_ball.mp hg₂_ball
      rw [dist_comm] at h2; linarith [dist_triangle g₁ g g₂]
    have hne : (n : ℝ) * geomVol ξ + 1 ≠ 0 := by positivity
    calc |volModel ξ g₁ - volModel ξ g₂|
        ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂ := hMetric ξ g₁ hg₁_D g₂ hg₂_D
      _ ≤ ((n : ℝ) * geomVol ξ + 1) * dist g₁ g₂ := by gcongr; linarith
      _ < ((n : ℝ) * geomVol ξ + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by simp only [δ]; field_simp [hne]
  exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy)

/-- Sequential approximation of `adelicVolLimit` along any sequence in `D` converging to `g`. -/
theorem tendsto_adelicVolLimit (ξ : V) {g : M} {gs : ℕ → M} (hgsD : ∀ k : ℕ, gs k ∈ D)
    (hgs : Tendsto gs atTop (𝓝 g)) :
    Tendsto (fun k ↦ volModel ξ (gs k)) atTop (𝓝 (adelicVolLimit D volModel ξ g)) :=
  (tendsto_nhdsWithin_adelicVolLimit hD hgeom_nonneg hMetric ξ g).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within gs hgs (Eventually.of_forall hgsD))

/-- On the dense set `D`, `adelicVolLimit` agrees with the model volume functional. -/
theorem adelicVolLimit_eq_of_mem (ξ : V) {g : M} (hg : g ∈ D) :
    adelicVolLimit D volModel ξ g = volModel ξ g :=
  tendsto_nhds_unique
    (tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ (fun _ : ℕ ↦ hg) tendsto_const_nhds)
    tendsto_const_nhds

/-- Metric perturbation bound for `adelicVolLimit` on the entire space `M`. -/
theorem abs_adelicVolLimit_metric_sub_le (ξ : V) (g₁ g₂ : M) :
    |adelicVolLimit D volModel ξ g₁ - adelicVolLimit D volModel ξ g₂| ≤
      (n : ℝ) * geomVol ξ * dist g₁ g₂ := by
  obtain ⟨gs₁, hgs₁D, hgs₁⟩ := exists_dense_seq_tendsto hD g₁
  obtain ⟨gs₂, hgs₂D, hgs₂⟩ := exists_dense_seq_tendsto hD g₂
  exact le_of_tendsto_of_tendsto
    ((tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ hgs₁D hgs₁).sub
      (tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ hgs₂D hgs₂)).abs
    (tendsto_const_nhds.mul (hgs₁.dist hgs₂))
    (Eventually.of_forall fun k ↦ hMetric ξ (gs₁ k) (hgs₁D k) (gs₂ k) (hgs₂D k))

section JointContinuity

variable [NormedAddCommGroup V]

private theorem abs_adelicVolLimit_sub_le {R L B : ℝ} (hL : 0 ≤ L)
    (hAlg_ball : ∀ g ∈ D, ∀ ξ₁ ∈ Metric.closedBall (0 : V) R, ∀ ξ₂ ∈ Metric.closedBall (0 : V) R,
      |volModel ξ₁ g - volModel ξ₂ g| ≤ L * dist ξ₁ ξ₂)
    {ξ₁ ξ₂ : V} (hξ₁ : ξ₁ ∈ Metric.closedBall (0 : V) R) (hξ₂ : ξ₂ ∈ Metric.closedBall (0 : V) R)
    (hgeom : geomVol ξ₁ ≤ B) (g₁ g₂ : M) :
    |adelicVolLimit D volModel ξ₁ g₁ - adelicVolLimit D volModel ξ₂ g₂| ≤
      (L + (n : ℝ) * B) * dist (ξ₁, g₁) (ξ₂, g₂) := by
  obtain ⟨gs, hgsD, hgs⟩ := exists_dense_seq_tendsto hD g₂
  have halg : |adelicVolLimit D volModel ξ₁ g₂ - adelicVolLimit D volModel ξ₂ g₂| ≤
      L * dist ξ₁ ξ₂ :=
    le_of_tendsto ((tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ₁ hgsD hgs).sub
      (tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ₂ hgsD hgs)).abs
      (Eventually.of_forall fun k ↦ hAlg_ball (gs k) (hgsD k) ξ₁ hξ₁ ξ₂ hξ₂)
  have hmet := abs_adelicVolLimit_metric_sub_le hD hgeom_nonneg hMetric ξ₁ g₁ g₂
  have hf : dist ξ₁ ξ₂ ≤ dist (ξ₁, g₁) (ξ₂, g₂) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs : dist g₁ g₂ ≤ dist (ξ₁, g₁) (ξ₂, g₂) := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hB : 0 ≤ B := le_trans (hgeom_nonneg ξ₁) hgeom
  have htri := abs_sub_le (adelicVolLimit D volModel ξ₁ g₁) (adelicVolLimit D volModel ξ₁ g₂)
    (adelicVolLimit D volModel ξ₂ g₂)
  calc |adelicVolLimit D volModel ξ₁ g₁ - adelicVolLimit D volModel ξ₂ g₂|
      ≤ L * dist ξ₁ ξ₂ + (n : ℝ) * geomVol ξ₁ * dist g₁ g₂ := by linarith
    _ ≤ L * dist (ξ₁, g₁) (ξ₂, g₂) + (n : ℝ) * B * dist (ξ₁, g₁) (ξ₂, g₂) := by gcongr
    _ = (L + (n : ℝ) * B) * dist (ξ₁, g₁) (ξ₂, g₂) := by ring

/-- Joint continuity of `adelicVolLimit` on `V × M`. -/
theorem continuous_adelicVolLimit (hgeom_cont : Continuous geomVol)
    (hAlg : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ g ∈ D,
      ∀ ξ₁ ∈ Metric.closedBall (0 : V) R, ∀ ξ₂ ∈ Metric.closedBall (0 : V) R,
        |volModel ξ₁ g - volModel ξ₂ g| ≤ L * dist ξ₁ ξ₂) :
    Continuous (fun p : V × M ↦ adelicVolLimit D volModel p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨ξ₀, g₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨L_alg, hL_alg, hAlg_ball⟩ := hAlg (‖ξ₀‖ + 1) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hgeom_cont.continuousAt 1 zero_lt_one
  have hgn : 0 ≤ (n : ℝ) * (geomVol ξ₀ + 1) := by have := hgeom_nonneg ξ₀; positivity
  let C : ℝ := L_alg + (n : ℝ) * (geomVol ξ₀ + 1) + 1
  have hC_pos : 0 < C := by linarith
  refine ⟨min (min δ₀ 1) (ε / C), lt_min (lt_min hδ₀_pos zero_lt_one) (div_pos hε hC_pos), ?_⟩
  rintro ⟨ξ, g⟩ hp
  have hf : dist ξ ξ₀ ≤ dist (ξ, g) (ξ₀, g₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hξ_ball : ξ ∈ Metric.closedBall (0 : V) (‖ξ₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖ξ - ξ₀‖ < 1 := by
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt hf (lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_right _ _)))
    have htri := norm_add_le (ξ - ξ₀) ξ₀; rw [sub_add_cancel] at htri; linarith
  have hgeom_le : geomVol ξ ≤ geomVol ξ₀ + 1 := by
    have hlt := hδ₀ (lt_of_le_of_lt hf
      (lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_left _ _))))
    rw [Real.dist_eq] at hlt; linarith [(abs_sub_lt_iff.mp hlt).1]
  have hbound := abs_adelicVolLimit_sub_le hD hgeom_nonneg hMetric hL_alg hAlg_ball hξ_ball
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith) hgeom_le g g₀
  rw [Real.dist_eq]
  calc |adelicVolLimit D volModel ξ g - adelicVolLimit D volModel ξ₀ g₀|
      ≤ C * dist (ξ, g) (ξ₀, g₀) := by
        have hd : 0 ≤ dist (ξ, g) (ξ₀, g₀) := dist_nonneg; simp only [C]; nlinarith
    _ < C * min (min δ₀ 1) (ε / C) := mul_lt_mul_of_pos_left hp hC_pos
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hC_pos)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)

/-- Uniform Lipschitz continuity of `adelicVolLimit` on every compact subset of `V × M`. -/
theorem exists_lipschitzOnWith_adelicVolLimit_of_isCompact (hgeom_cont : Continuous geomVol)
    (hAlg : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ g ∈ D,
      ∀ ξ₁ ∈ Metric.closedBall (0 : V) R, ∀ ξ₂ ∈ Metric.closedBall (0 : V) R,
        |volModel ξ₁ g - volModel ξ₂ g| ≤ L * dist ξ₁ ξ₂)
    {K : Set (V × M)} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : V × M ↦ adelicVolLimit D volModel p.1 p.2) K := by
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨R₀, hR₀_sub⟩ := hK1.isBounded.subset_closedBall (0 : V)
  have hK1_ball : Prod.fst '' K ⊆ Metric.closedBall (0 : V) (max R₀ 0) :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨L_alg, hL_alg, hAlg_ball⟩ := hAlg (max R₀ 0) (le_max_right R₀ 0)
  obtain ⟨B₀, hB₀⟩ := hK1.exists_bound_of_continuousOn hgeom_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hL_real : 0 ≤ L_alg + (n : ℝ) * B := by have : 0 ≤ B := le_max_right B₀ 0; positivity
  refine ⟨Real.toNNReal (L_alg + (n : ℝ) * B), lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  rintro ⟨ξ₁, g₁⟩ hp₁ ⟨ξ₂, g₂⟩ hp₂
  rw [Real.coe_toNNReal _ hL_real, Real.dist_eq]
  have hgeom₁ : geomVol ξ₁ ≤ B := by
    have h1 := hB₀ ξ₁ ⟨(ξ₁, g₁), hp₁, rfl⟩; rw [Real.norm_eq_abs] at h1
    exact le_trans (le_abs_self _) (le_trans h1 (le_max_left B₀ 0))
  exact abs_adelicVolLimit_sub_le hD hgeom_nonneg hMetric hL_alg hAlg_ball
    (hK1_ball ⟨(ξ₁, g₁), hp₁, rfl⟩) (hK1_ball ⟨(ξ₂, g₂), hp₂, rfl⟩) hgeom₁ g₁ g₂

end JointContinuity
end MetricPerturbation
end AdelicMetricLimits

/-! ### Compatibility with `AlgebraicGeometry.Arakelov.arithVol` -/

section ArithmeticChowBridge

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The symmetric `n`-linear arithmetic intersection map for a commutative `ℝ`-algebra `R` and
an arithmetic degree linear functional `arithDeg : R →ₗ[ℝ] ℝ`. -/
def arithIntMultilinear (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) :
    (Fin n → R) →ₘₗ[ℝ] ℝ :=
  arithDeg.compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ (Fin n) R)

/-- Pointwise evaluation of `arithIntMultilinear`. -/
@[simp]
theorem arithIntMultilinear_apply (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (v : Fin n → R) :
    arithIntMultilinear arithDeg n v = arithDeg (∏ i : Fin n, v i) := by rfl

/-- Permutation symmetry of `arithIntMultilinear`. -/
theorem arithIntMultilinear_symm (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Fin n → R) :
    arithIntMultilinear arithDeg n (v ∘ σ) = arithIntMultilinear arithDeg n v :=
  congrArg arithDeg (Equiv.prod_comp σ v)

/-- On the diagonal `fun _ ↦ L`, `arithIntMultilinear` equals `Arakelov.arithVol`. -/
theorem arithVol_eq_multilinear_diag (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (L : R) :
    arithIntMultilinear arithDeg n (fun _ ↦ L) =
      AlgebraicGeometry.Arakelov.arithVol arithDeg n L := by
  rw [arithIntMultilinear_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    AlgebraicGeometry.Arakelov.arithVol_def]

end ArithmeticChowBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

private theorem bernoulli_sub_pow_ge {β γ : ℝ} (hγ : 0 ≤ γ) (hγβ : γ ≤ β) :
    ∀ n : ℕ, 1 ≤ n → β ^ n - (n : ℝ) * γ * β ^ (n - 1) ≤ (β - γ) ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have hβ : 0 ≤ β := le_trans hγ hγβ
    have hmul := mul_le_mul_of_nonneg_left (bernoulli_sub_pow_ge hγ hγβ (k + 1) (by omega))
      (sub_nonneg.mpr hγβ)
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * γ ^ 2 * β ^ k := by positivity
    rw [show k + 2 - 1 = k + 1 from rfl]; simp only [Nat.add_sub_cancel] at hmul
    linarith [show (β - γ) ^ (k + 2) = (β - γ) * (β - γ) ^ (k + 1) by ring,
      show (β - γ) * (β ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * γ * β ^ k) =
        (β ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * γ * β ^ (k + 1)) +
          ((k + 1 : ℕ) : ℝ) * γ ^ 2 * β ^ k by push_cast; ring]

/-- Non-vacuity of `IsRealArithmeticPicardCone` on `ℝ` for every degree `n ≥ 1`, with positive
ample self-intersection and unit Fujita arithmetic volume at the ample class. -/
theorem exists_isRealArithmeticPicardCone (n : ℕ) (hn : 1 ≤ n) :
    ∃ (psefCone nefCone : PointedCone ℝ ℝ) (ampleClass : ℝ)
      (arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ),
      IsRealArithmeticPicardCone n psefCone nefCone ampleClass arithInt ∧
      0 < arithInt (fun _ ↦ ampleClass) ∧
      fujitaArakelovVol psefCone nefCone arithInt ampleClass = 1 := by
  let C : PointedCone ℝ ℝ :=
    { carrier := Set.Ici (0 : ℝ), add_mem' := fun hx hy ↦ add_nonneg hx hy,
      zero_mem' := le_rfl, smul_mem' := fun c _ hx ↦ mul_nonneg c.2 hx }
  let I : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ :=
    (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).mkContinuous 1 fun v ↦ by
      simp only [MultilinearMap.mkPiAlgebra_apply, one_mul, Real.norm_eq_abs, Finset.abs_prod,
        le_rfl]
  have hS : IsRealArithmeticPicardCone n C C 1 I := by
    refine ⟨hn, isClosed_Ici, ?_, le_rfl, zero_le_one,
      interior_maximal (Set.Ioi_subset_Ici le_rfl) isOpen_Ioi (by norm_num : (0 : ℝ) < 1),
      fun σ v ↦ Equiv.prod_comp σ v, fun v hv0 hv ↦ by
        simp only [I, MultilinearMap.coe_mkContinuous, MultilinearMap.mkPiAlgebra_apply]
        exact Finset.prod_nonneg fun i _ ↦ if hi : i = ⟨0, hn⟩ then hi ▸ hv0 else hv i hi, ?_⟩
    · intro x hx hneg
      change 0 ≤ x at hx; change 0 ≤ -x at hneg; linarith
    · intro β γ hβ hγ hpos
      simp only [I, MultilinearMap.coe_mkContinuous, MultilinearMap.mkPiAlgebra_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_update_const hn] at hpos ⊢
      change 0 ≤ β at hβ; change 0 ≤ γ at hγ
      have hβ_pow : β ^ n = β ^ (n - 1) * β := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      have hγ_le_β : γ ≤ β := by
        by_contra hlt; push Not at hlt; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ (n - 1))
          (show β - (n : ℝ) * γ ≤ 0 by nlinarith)
        linarith [show β ^ (n - 1) * (β - (n : ℝ) * γ) = β ^ n - (n : ℝ) * (γ * β ^ (n - 1)) by
          rw [hβ_pow]; ring]
      exact ⟨β - γ, sub_nonneg.mpr hγ_le_β, by simp [C],
        by linarith [bernoulli_sub_pow_ge hγ hγ_le_β n hn]⟩
  refine ⟨C, C, 1, I, hS, by simp [I], ?_⟩
  rw [fujitaArakelovVol_eq_arithInt_of_mem_nefCone hS zero_le_one]; simp [I]

/-- Sharpness witness: on `ℝ²` with `C = N = ℝ≥0²` and `I(v₀, v₁) = v₀(0) · v₁(0)` (satisfying
all axioms of `IsRealArithmeticPicardCone` except the Yuan--Siu bigness inequality), the Fujita
supremum is discontinuous at `(1, 0)`. -/
theorem exists_discontinuous_fujitaSup_without_yuan_siu :
    ∃ (C : PointedCone ℝ (Fin 2 → ℝ))
      (I : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) ℝ),
      IsClosed (C : Set (Fin 2 → ℝ)) ∧ IsSalientCone C ∧
      (![1, 1] : Fin 2 → ℝ) ∈ interior (C : Set (Fin 2 → ℝ)) ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → Fin 2 → ℝ), I (v ∘ σ) = I v) ∧
      (∀ v : Fin 2 → Fin 2 → ℝ, v 0 ∈ C → v 1 ∈ C → 0 ≤ I v) ∧
      ¬ ContinuousAt
        (fun ξ : Fin 2 → ℝ ↦ fujitaArakelovVol C C I ξ)
        (![1, 0] : Fin 2 → ℝ) := by
  let C : PointedCone ℝ (Fin 2 → ℝ) :=
    { carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 1},
      add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩,
      zero_mem' := ⟨le_rfl, le_rfl⟩,
      smul_mem' := fun c _ hx ↦ ⟨mul_nonneg c.2 hx.1, mul_nonneg c.2 hx.2⟩ }
  let I : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) ℝ :=
    MultilinearMap.mkContinuous
      { toFun := fun v ↦ v 0 0 * v 1 0,
        map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [add_mul, mul_add],
        map_update_smul' := fun v i c x ↦ by fin_cases i <;> simp [mul_assoc, mul_left_comm] }
      1 fun v ↦ by
        simp only [MultilinearMap.coe_mk, one_mul, Fin.prod_univ_two, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v 0) 0)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v 1) 0)
          (abs_nonneg _) (norm_nonneg _)
  refine ⟨C, I, (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const (continuous_apply 1)), ?_, ?_, ?_,
    fun _ hv0 hv1 ↦ mul_nonneg hv0.1 hv1.1, ?_⟩
  · intro x hx hneg; change 0 ≤ x 0 ∧ 0 ≤ x 1 at hx; change 0 ≤ -x 0 ∧ 0 ≤ -x 1 at hneg
    ext i; fin_cases i <;> simp <;> linarith
  · exact interior_maximal (show {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} ⊆ (C : Set (Fin 2 → ℝ)) from
      fun _ hx ↦ ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))) ⟨by norm_num, by norm_num⟩
  · intro σ v; change v (σ 0) 0 * v (σ 1) 0 = v 0 0 * v 1 0
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases (by omega : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1) with h0 | h0 <;>
      rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1) with h1 | h1
    · exact absurd (Fin.ext (h0.trans h1.symm)) h01
    · rw [show σ 0 = 0 from Fin.ext h0, show σ 1 = 1 from Fin.ext h1]
    · rw [show σ 0 = 1 from Fin.ext h0, show σ 1 = 0 from Fin.ext h1, mul_comm]
    · exact absurd (Fin.ext (h0.trans h1.symm)) h01
  · intro hcont
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    have hf10 : fujitaArakelovVol C C I ![1, 0] = 1 := by
      rw [fujitaArakelovVol_def]
      have hm : (1 : ℝ) ∈ {r : ℝ | ∃ β ∈ C, ![1, 0] - β ∈ C ∧ r = I (fun _ ↦ β)} :=
        ⟨![1, 0], ⟨by norm_num, by norm_num⟩, by simp [C], by change (1 : ℝ) = 1 * 1; norm_num⟩
      have hle : ∀ r ∈ {r : ℝ | ∃ β ∈ C, ![1, 0] - β ∈ C ∧ r = I (fun _ ↦ β)}, r ≤ 1 := by
        rintro r ⟨β, hβ, hd, rfl⟩; change β 0 * β 0 ≤ 1
        have h1 : β 0 ≤ 1 := by have := hd.1; simp at this; linarith
        nlinarith [hβ.1]
      exact le_antisymm (csSup_le ⟨1, hm⟩ hle) (le_csSup ⟨1, hle⟩ hm)
    have hf_neg : fujitaArakelovVol C C I ![1, -(δ / 2)] = 0 := by
      rw [fujitaArakelovVol_def]
      have hempty : {r : ℝ | ∃ β ∈ C, ![1, -(δ / 2)] - β ∈ C ∧ r = I (fun _ ↦ β)} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro β hβ hd _; have hd1 : 0 ≤ -(δ / 2) - β 1 := by simpa using hd.2
        linarith [hβ.2]
      rw [hempty, Real.sSup_empty]
    have hlt : dist (fujitaArakelovVol C C I ![1, -(δ / 2)])
        (fujitaArakelovVol C C I ![1, 0]) < 1 / 2 := hclose <| by
      rw [dist_pi_lt_iff hδ]; intro i; fin_cases i
      · simpa using hδ
      · simp [abs_of_pos hδ]; linarith
    rw [hf_neg, hf10, Real.dist_eq] at hlt; norm_num at hlt

end PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone
