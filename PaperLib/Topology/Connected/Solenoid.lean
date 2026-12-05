module

public import PaperLib.Dynamics.Ergodic.DyadicSolenoid
public import PaperLib.Topology.Circle.Bruschlinsky
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Rat
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Sequence Solenoids, Fiber Kernels, Real Lifts, and Profinite Identifications

Develops `TopologicalSpace.SequenceSolenoid d` (`d : ℕ → ℕ`), the `UnitAddCircle`–`Circle` bridge,
a compatible metric making `circleProj d` `1`-Lipschitz, the universal cover lift `realLift`, the
totally disconnected fiber kernel `solenoidFiber`, the quotient presentation
`(ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range ≃ₜ+ SequenceSolenoid d`, path components,
and profinite identifications with `TauCeti.zHat` and `ℤ_[p]`.
-/

public section
open Real Set Topology
namespace TopologicalSpace

/-! ### 1. Circle–`UnitAddCircle` Bridge -/
/-- Canonical continuous group isomorphism `Multiplicative UnitAddCircle ≃ₜ* Circle`. -/
noncomputable def unitAddCircleEquivCircle : Multiplicative UnitAddCircle ≃ₜ* Circle where
  toFun t := AddCircle.homeomorphCircle one_ne_zero t.toAdd
  invFun z := Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  left_inv t := Multiplicative.toAdd.injective
    ((AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply t.toAdd)
  right_inv z := (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
  map_mul' _ _ := by simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_toAdd
  continuous_invFun :=
    continuous_ofAdd.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous

theorem unitAddCircleEquivCircle_def : ⇑unitAddCircleEquivCircle =
    fun t : Multiplicative UnitAddCircle ↦ AddCircle.toCircle t.toAdd :=
  funext fun t ↦ AddCircle.homeomorphCircle_apply one_ne_zero t.toAdd

@[simp, grind =] theorem unitAddCircleEquivCircle_apply (t : Multiplicative UnitAddCircle) :
    unitAddCircleEquivCircle t = AddCircle.toCircle t.toAdd :=
  AddCircle.homeomorphCircle_apply one_ne_zero t.toAdd

@[grind =] theorem unitAddCircleEquivCircle_ofAdd_coe (t : ℝ) :
    unitAddCircleEquivCircle (Multiplicative.ofAdd (t : UnitAddCircle)) =
      Circle.exp (2 * π * t) := by
  rw [unitAddCircleEquivCircle_apply, toAdd_ofAdd, AddCircle.toCircle_apply_mk, div_one]

@[simp, grind =] theorem unitAddCircleEquivCircle_symm_apply (z : Circle) :
    unitAddCircleEquivCircle.symm z =
      Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z) := by rfl

private lemma circle_dist_eq (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  (Subtype.dist_eq z w).trans (Complex.dist_eq _ _)

/-- Chordal Lipschitz estimate relating `AddCircle.toCircle` and `UnitAddCircle`. -/
theorem dist_toCircle_le (x y : UnitAddCircle) :
    dist (AddCircle.toCircle x) (AddCircle.toCircle y) ≤ 2 * π * dist x y := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  induction y using QuotientAddGroup.induction_on with | H s =>
  set r : ℝ := (t - s) - round (t - s)
  have hnorm : dist (t : UnitAddCircle) (s : UnitAddCircle) = |r| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  have hexp : (Circle.exp (2 * π * t) : ℂ) - (Circle.exp (2 * π * s) : ℂ) =
      (Circle.exp (2 * π * s) : ℂ) * ((Circle.exp (2 * π * r) : ℂ) - 1) := by
    rw [show 2 * π * t = 2 * π * s + 2 * π * r + (round (t - s) : ℤ) * (2 * π) by
      simp only [r]; ring, Circle.exp_add, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
      Circle.coe_mul]; ring
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one, circle_dist_eq, hexp,
    norm_mul, Circle.norm_coe, one_mul, Circle.coe_exp,
    show ((2 * π * r : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * π * r : ℝ) : ℂ) by ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * π * r / 2 = π * r by ring, hnorm]
  linarith [(Real.abs_sin_le_abs (x := π * r)).trans_eq (by rw [abs_mul, abs_of_pos pi_pos])]

/-- Chordal Lipschitz estimate for `t ↦ Circle.exp (2 * π * t)` relative to `UnitAddCircle`. -/
theorem dist_exp_two_pi_le (t s : ℝ) : dist (Circle.exp (2 * π * t)) (Circle.exp (2 * π * s)) ≤
    2 * π * dist (t : UnitAddCircle) (s : UnitAddCircle) := by
  simpa [AddCircle.toCircle_apply_mk] using dist_toCircle_le (t : UnitAddCircle) s

/-! ### 2. Sequence Solenoid `SequenceSolenoid d`, Projections, and Metric -/
/-- Sequence solenoid for `d : ℕ → ℕ`: `{x : ℕ → UnitAddCircle // ∀ n, x n = d n • x (n + 1)}`. -/
@[ext] structure SequenceSolenoid (d : ℕ → ℕ) : Type where
  /-- Coordinate sequence in `UnitAddCircle`. -/
  toFun : ℕ → UnitAddCircle
  /-- Compatibility condition `x n = d n • x (n + 1)`. -/
  map_succ' : ∀ n : ℕ, toFun n = d n • toFun (n + 1)

theorem SequenceSolenoid.map_succ {d : ℕ → ℕ} (x : SequenceSolenoid d) (n : ℕ) :
    x.1 n = d n • x.1 (n + 1) := x.map_succ' n

instance (d : ℕ → ℕ) : Zero (SequenceSolenoid d) := ⟨⟨0, fun _ ↦ by simp⟩⟩

instance (d : ℕ → ℕ) : Add (SequenceSolenoid d) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun n ↦ by simp [x.map_succ n, y.map_succ n, smul_add]⟩⟩

instance (d : ℕ → ℕ) : Neg (SequenceSolenoid d) :=
  ⟨fun x ↦ ⟨-x.1, fun n ↦ by simp [x.map_succ n, smul_neg]⟩⟩

instance (d : ℕ → ℕ) : Sub (SequenceSolenoid d) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, fun n ↦ by simp [x.map_succ n, y.map_succ n, smul_sub]⟩⟩

instance (d : ℕ → ℕ) : SMul ℕ (SequenceSolenoid d) :=
  ⟨fun k x ↦ ⟨k • x.1, fun n ↦ by simp [x.map_succ n, smul_comm k (d n)]⟩⟩

instance (d : ℕ → ℕ) : SMul ℤ (SequenceSolenoid d) :=
  ⟨fun k x ↦ ⟨k • x.1, fun n ↦ by simp [x.map_succ n, smul_comm k (d n)]⟩⟩
namespace SequenceSolenoid
@[simp] theorem toFun_zero (d : ℕ → ℕ) (n : ℕ) : (0 : SequenceSolenoid d).1 n = 0 := by rfl

@[simp] theorem toFun_add {d : ℕ → ℕ} (x y : SequenceSolenoid d) (n : ℕ) :
    (x + y).1 n = x.1 n + y.1 n := by rfl

@[simp] theorem toFun_neg {d : ℕ → ℕ} (x : SequenceSolenoid d) (n : ℕ) :
    (-x).1 n = -x.1 n := by rfl

@[simp] theorem toFun_sub {d : ℕ → ℕ} (x y : SequenceSolenoid d) (n : ℕ) :
    (x - y).1 n = x.1 n - y.1 n := by rfl

@[simp] theorem toFun_nsmul {d : ℕ → ℕ} (k : ℕ) (x : SequenceSolenoid d) (n : ℕ) :
    (k • x).1 n = k • x.1 n := by rfl

@[simp] theorem toFun_zsmul {d : ℕ → ℕ} (k : ℤ) (x : SequenceSolenoid d) (n : ℕ) :
    (k • x).1 n = k • x.1 n := by rfl
end SequenceSolenoid
instance (d : ℕ → ℕ) : AddCommGroup (SequenceSolenoid d) :=
  Function.Injective.addCommGroup SequenceSolenoid.toFun (fun _ _ h ↦ SequenceSolenoid.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Circle projection `x ↦ AddCircle.toCircle (x.1 0)` from `SequenceSolenoid d` to `Circle`. -/
noncomputable def circleProj (d : ℕ → ℕ) (x : SequenceSolenoid d) : Circle :=
  AddCircle.toCircle (x.1 0)

theorem circleProj_def (d : ℕ → ℕ) :
    circleProj d = fun x : SequenceSolenoid d ↦ AddCircle.toCircle (x.1 0) := by rfl

@[simp, grind =] theorem circleProj_apply (d : ℕ → ℕ) (x : SequenceSolenoid d) :
    circleProj d x = AddCircle.toCircle (x.1 0) := by rfl

/-- The `n`-th coordinate projection `SequenceSolenoid d →+ UnitAddCircle`. -/
def coordProj (d : ℕ → ℕ) (n : ℕ) : SequenceSolenoid d →+ UnitAddCircle where
  toFun x := x.1 n; map_zero' := rfl; map_add' _ _ := rfl

theorem coordProj_def (d : ℕ → ℕ) (n : ℕ) :
    ⇑(coordProj d n) = fun x : SequenceSolenoid d ↦ x.1 n := by rfl

@[simp, grind =] theorem coordProj_apply (d : ℕ → ℕ) (n : ℕ) (x : SequenceSolenoid d) :
    coordProj d n x = x.1 n := by rfl

theorem nsmul_coordProj_succ (d : ℕ → ℕ) (n : ℕ) (x : SequenceSolenoid d) :
    d n • coordProj d (n + 1) x = coordProj d n x := (x.map_succ n).symm

private lemma dist_unitAddCircle_le_half (u v : UnitAddCircle) : dist u v ≤ 1 / 2 := by
  rw [dist_eq_norm]; simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u - v)

private lemma summable_half_pow : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2)).congr fun n ↦ by rw [← pow_succ']

private lemma tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  simpa [pow_succ', div_eq_mul_inv, mul_comm] using tsum_geometric_two' (1 : ℝ)

private lemma summable_solenoidTail {d : ℕ → ℕ} (x y : SequenceSolenoid d) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) :=
  summable_half_pow.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
    mul_le_of_le_one_right (by positivity) ((dist_unitAddCircle_le_half _ _).trans (by norm_num))

noncomputable instance (d : ℕ → ℕ) : MetricSpace (SequenceSolenoid d) := by
  have hsum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2)).congr fun n ↦ by rw [← pow_succ']
  have htsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    simpa [pow_succ', div_eq_mul_inv, mul_comm] using tsum_geometric_two' (1 : ℝ)
  have hle : ∀ u v : UnitAddCircle, dist u v ≤ 1 / 2 := fun u v ↦ by
    rw [dist_eq_norm]; simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u - v)
  have hts : ∀ x y : SequenceSolenoid d,
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) := fun x y ↦
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
      mul_le_of_le_one_right (by positivity) ((hle _ _).trans (by norm_num))
  let m : MetricSpace (SequenceSolenoid d) :=
    { dist := fun x y ↦ dist (circleProj d x) (circleProj d y) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1))
      dist_self := fun _ ↦ by simp, dist_comm := fun _ _ ↦ by simp only [dist_comm]
      dist_triangle := fun x y z ↦ by
        have h0 := dist_triangle (circleProj d x) (circleProj d y) (circleProj d z)
        have ht := (hts x z).tsum_le_tsum (fun n ↦ (by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)))
          ((hts x y).add (hts y z))
        rw [(hts x y).tsum_add (hts y z)] at ht; linarith
      eq_of_dist_eq_zero := fun {x y} hxy ↦ by
        have h0le : 0 ≤ dist (circleProj d x) (circleProj d y) := dist_nonneg
        have htle : 0 ≤ ∑' n, (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) :=
          tsum_nonneg fun _ ↦ by positivity
        have h0 : dist (circleProj d x) (circleProj d y) = 0 := by linarith
        have ht : ∑' n, (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) = 0 := by linarith
        ext k; cases k with
        | zero => exact AddCircle.injective_toCircle one_ne_zero (dist_eq_zero.mp h0)
        | succ n => exact dist_eq_zero.mp ((mul_eq_zero.mp (le_antisymm
            (((hts x y).le_tsum n fun _ _ ↦ by positivity).trans_eq ht)
            (by positivity))).resolve_left (by positivity)) }
  let U : TopologicalSpace (SequenceSolenoid d) :=
    TopologicalSpace.induced SequenceSolenoid.toFun inferInstance
  let V : TopologicalSpace (SequenceSolenoid d) :=
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have H : U = V := by
    let _ : TopologicalSpace (SequenceSolenoid d) := U
    have hcl : IsClosedEmbedding
        (SequenceSolenoid.toFun : SequenceSolenoid d → ℕ → UnitAddCircle) := by
      refine ⟨⟨⟨rfl⟩, fun _ _ h ↦ SequenceSolenoid.ext h⟩, ?_⟩
      rw [show Set.range (SequenceSolenoid.toFun : SequenceSolenoid d → ℕ → UnitAddCircle) =
          ⋂ n : ℕ, {x : ℕ → UnitAddCircle | x n = d n • x (n + 1)} from Set.ext fun x ↦
        ⟨fun ⟨y, hy⟩ ↦ mem_iInter.mpr fun n ↦ hy ▸ y.map_succ n,
          fun hx ↦ ⟨⟨x, fun n ↦ mem_iInter.mp hx n⟩, rfl⟩⟩]
      exact isClosed_iInter fun n ↦ isClosed_eq (continuous_apply n)
        ((continuous_const_smul (d n)).comp (continuous_apply (n + 1)))
    have hcont : @Continuous (SequenceSolenoid d) (SequenceSolenoid d) U V id := by
      refine @Continuous.mk _ _ U V id fun s hs ↦ isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦ ?_
      obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff _ m.toPseudoMetricSpace s).mp hs x₀ hx₀
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 4)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hS0 : IsOpen ((circleProj d) ⁻¹' Metric.ball (circleProj d x₀) (ε / 2)) := by
        rw [circleProj_def]; exact Metric.isOpen_ball.preimage
          (AddCircle.continuous_toCircle.comp ((continuous_apply (0 : ℕ)).comp hcl.continuous))
      have hSN : IsOpen (⋂ n ∈ Finset.range (N + 1), (fun x : SequenceSolenoid d ↦
          x.1 (n + 1)) ⁻¹' Metric.ball (x₀.1 (n + 1)) (ε / 4)) := isOpen_biInter_finset
        fun n _ ↦ Metric.isOpen_ball.preimage ((continuous_apply (n + 1)).comp hcl.continuous)
      refine Filter.mem_of_superset ((hS0.inter hSN).mem_nhds ⟨Metric.mem_ball_self
        (by positivity), mem_iInter₂.mpr fun _ _ ↦ Metric.mem_ball_self (by positivity)⟩)
        fun x hx ↦ hball ?_
      have hhead : ∑ n ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (x₀.1 (n + 1)) ≤ ε / 4 :=
        (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
          (mem_iInter₂.mp hx.2 n hn).le (by positivity)).trans <| by
          rw [← Finset.sum_mul]; nlinarith [Summable.sum_le_tsum (Finset.range (N + 1))
            (fun _ _ ↦ by positivity) hsum]
      have htail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (N + 1) + 1) *
          dist (x.1 (n + (N + 1) + 1)) (x₀.1 (n + (N + 1) + 1)) ≤ (1 / 2 : ℝ) ^ N :=
        (((hts x x₀).comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun n ↦
          (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)).trans_eq <| by
            simp only [pow_add]; ring) (hsum.mul_left ((1 / 2 : ℝ) ^ (N + 1 + 1)))).trans <| by
          rw [tsum_mul_left, htsum, mul_one,
            show (1 / 2 : ℝ) ^ (N + 1 + 1) = (1 / 2) ^ N * (1 / 4) by ring]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      have hsp := ((hts x x₀).sum_add_tsum_nat_add (N + 1)).symm
      have h0 : dist (circleProj d x) (circleProj d x₀) < ε / 2 := hx.1
      change dist (circleProj d x) (circleProj d x₀) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (x₀.1 (n + 1)) < ε
      linarith
    have ht2 : @T2Space (SequenceSolenoid d) V :=
      let _ : MetricSpace (SequenceSolenoid d) := m; inferInstance
    refine TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ ?_, fun hs ↦ @Continuous.isOpen_preimage _ _ U V _ hcont s hs⟩
    exact (@isClosed_compl_iff _ V s).mp (@IsCompact.isClosed _ V ht2 _ ((Set.image_id sᶜ) ▸
      @IsCompact.image _ _ U V sᶜ id (@IsClosed.isCompact _ U _ hcl.compactSpace
        ((@isClosed_compl_iff _ U s).mpr hs)) hcont))
  exact @MetricSpace.replaceTopology (SequenceSolenoid d) U m H

theorem SequenceSolenoid.isClosedEmbedding_toFun (d : ℕ → ℕ) :
    IsClosedEmbedding (SequenceSolenoid.toFun : SequenceSolenoid d → ℕ → UnitAddCircle) := by
  refine ⟨⟨⟨rfl⟩, fun _ _ h ↦ SequenceSolenoid.ext h⟩, ?_⟩
  rw [show Set.range (SequenceSolenoid.toFun : SequenceSolenoid d → ℕ → UnitAddCircle) =
      ⋂ n : ℕ, {x : ℕ → UnitAddCircle | x n = d n • x (n + 1)} from Set.ext fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ mem_iInter.mpr fun n ↦ hy ▸ y.map_succ n,
      fun hx ↦ ⟨⟨x, fun n ↦ mem_iInter.mp hx n⟩, rfl⟩⟩]
  exact isClosed_iInter fun n ↦ isClosed_eq (continuous_apply n)
    ((continuous_const_smul (d n)).comp (continuous_apply (n + 1)))

theorem SequenceSolenoid.isEmbedding_toFun (d : ℕ → ℕ) :
    IsEmbedding (SequenceSolenoid.toFun : SequenceSolenoid d → ℕ → UnitAddCircle) :=
  (SequenceSolenoid.isClosedEmbedding_toFun d).isEmbedding

instance (d : ℕ → ℕ) : CompactSpace (SequenceSolenoid d) :=
  (SequenceSolenoid.isClosedEmbedding_toFun d).compactSpace

instance (d : ℕ → ℕ) : SecondCountableTopology (SequenceSolenoid d) :=
  (SequenceSolenoid.isEmbedding_toFun d).isInducing.secondCountableTopology

instance (d : ℕ → ℕ) : IsTopologicalAddGroup (SequenceSolenoid d) where
  continuous_add := (SequenceSolenoid.isEmbedding_toFun d).isInducing.continuous_iff.mpr
    (((SequenceSolenoid.isEmbedding_toFun d).continuous.comp continuous_fst).add
      ((SequenceSolenoid.isEmbedding_toFun d).continuous.comp continuous_snd))
  continuous_neg := (SequenceSolenoid.isEmbedding_toFun d).isInducing.continuous_iff.mpr
    (SequenceSolenoid.isEmbedding_toFun d).continuous.neg

theorem sequenceSolenoid_dist_eq {d : ℕ → ℕ} (x y : SequenceSolenoid d) :
    dist x y = dist (circleProj d x) (circleProj d y) +
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) := by rfl

/-- `circleProj d` is `1`-Lipschitz for the compatible metric on `SequenceSolenoid d`. -/
theorem lipschitzWith_circleProj (d : ℕ → ℕ) : LipschitzWith 1 (circleProj d) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, sequenceSolenoid_dist_eq]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity)

private lemma continuous_circleProj (d : ℕ → ℕ) : Continuous (circleProj d) :=
  (lipschitzWith_circleProj d).continuous

/-- `circleProj d` bundled as a continuous map `C(SequenceSolenoid d, Circle)`. -/
noncomputable def circleProjC (d : ℕ → ℕ) : C(SequenceSolenoid d, Circle) :=
  ⟨circleProj d, continuous_circleProj d⟩

@[simp, grind =] theorem circleProjC_apply (d : ℕ → ℕ) (x : SequenceSolenoid d) :
    circleProjC d x = circleProj d x := by rfl

/-- `circleProj d` bundled as `Multiplicative (SequenceSolenoid d) →ₜ* Circle`. -/
noncomputable def circleProjHom (d : ℕ → ℕ) : Multiplicative (SequenceSolenoid d) →ₜ* Circle where
  toFun x := circleProj d x.toAdd; map_one' := by simp
  map_mul' _ _ := by simp [AddCircle.toCircle_add]
  continuous_toFun := (continuous_circleProj d).comp continuous_toAdd

@[simp, grind =] theorem circleProjHom_apply (d : ℕ → ℕ)
    (x : Multiplicative (SequenceSolenoid d)) : circleProjHom d x = circleProj d x.toAdd := by rfl

theorem continuous_coordProj (d : ℕ → ℕ) (n : ℕ) : Continuous (coordProj d n) :=
  (continuous_apply n).comp (SequenceSolenoid.isEmbedding_toFun d).continuous

/-- The `p`-adic solenoid `SequenceSolenoid (fun _ ↦ p)`. -/
abbrev PadicSolenoid (p : ℕ) : Type := SequenceSolenoid (fun _ ↦ p)

/-- The adelic (universal) solenoid `SequenceSolenoid (fun n ↦ n + 2)`. -/
abbrev AdelicSolenoid : Type := SequenceSolenoid (fun n ↦ n + 2)

private lemma dyadicSolenoid_ofNat_eq (y : Dynamics.dyadicSolenoid) (n : ℕ) :
    y.1 (n : ℤ) = (2 ^ n) • y.1 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_succ, (Dynamics.mem_dyadicSolenoid_iff.mp y.2) (n : ℤ), ih, pow_succ', mul_smul]

/-- Canonical topological group isomorphism `PadicSolenoid 2 ≃ₜ+ Dynamics.dyadicSolenoid`. -/
def padicSolenoidTwoEquivDyadic : PadicSolenoid 2 ≃ₜ+ Dynamics.dyadicSolenoid where
  toFun x := ⟨fun k ↦ match k with
    | Int.ofNat n => (2 ^ n) • x.1 0 | Int.negSucc m => x.1 (m + 1),
    Dynamics.mem_dyadicSolenoid_iff.mpr fun k ↦ by cases k with
      | ofNat n => change (2 ^ (n + 1)) • x.1 0 = 2 • ((2 ^ n) • x.1 0); rw [pow_succ', mul_smul]
      | negSucc m => cases m with
        | zero => simp [x.map_succ 0]
        | succ m => change x.1 (m + 1) = 2 • x.1 (m + 2); exact x.map_succ (m + 1)⟩
  invFun y := ⟨fun n ↦ y.1 (-(n : ℤ)), fun n ↦ by
    have h := (Dynamics.mem_dyadicSolenoid_iff.mp y.2) (-((n + 1 : ℕ) : ℤ))
    rwa [show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by omega] at h⟩
  left_inv x := by ext n; cases n with | zero => simp | succ _ => rfl
  right_inv y := by
    ext k; cases k with | ofNat n => exact (dyadicSolenoid_ofNat_eq y n).symm | negSucc _ => rfl
  map_add' x y := by ext k; cases k <;> simp [smul_add]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k ↦ match k with
    | Int.ofNat _ => (continuous_const_smul _).comp (continuous_coordProj _ 0)
    | Int.negSucc m => continuous_coordProj _ (m + 1)) _
  continuous_invFun := (SequenceSolenoid.isEmbedding_toFun _).isInducing.continuous_iff.mpr
    (continuous_pi fun n ↦ (continuous_apply (-(n : ℤ))).comp continuous_subtype_val)

@[simp, grind =] theorem padicSolenoidTwoEquivDyadic_apply_nat (x : PadicSolenoid 2) (n : ℕ) :
    (padicSolenoidTwoEquivDyadic x).1 (n : ℤ) = (2 ^ n) • x.1 0 := by rfl

@[simp, grind =] theorem padicSolenoidTwoEquivDyadic_apply_neg_nat (x : PadicSolenoid 2)
    (n : ℕ) : (padicSolenoidTwoEquivDyadic x).1 (-(n : ℤ)) = x.1 n := by
  cases n with | zero => simp [padicSolenoidTwoEquivDyadic] | succ _ => rfl

@[simp, grind =] theorem padicSolenoidTwoEquivDyadic_symm_apply (y : Dynamics.dyadicSolenoid)
    (n : ℕ) : (padicSolenoidTwoEquivDyadic.symm y).1 n = y.1 (-(n : ℤ)) := by rfl

/-! ### 3. Fiber Kernel, Universal Cover Lift `realLift`, and Path Components -/
/-- The fiber kernel `p₀⁻¹(1) = {x | x.1 0 = 0}` inside `SequenceSolenoid d`. -/
def solenoidFiber (d : ℕ → ℕ) : AddSubgroup (SequenceSolenoid d) := (coordProj d 0).ker

theorem solenoidFiber_def (d : ℕ → ℕ) : solenoidFiber d = (coordProj d 0).ker := by rfl

@[simp, grind =] theorem mem_solenoidFiber_iff {d : ℕ → ℕ} {x : SequenceSolenoid d} :
    x ∈ solenoidFiber d ↔ x.1 0 = 0 := Iff.rfl

theorem isClosed_solenoidFiber (d : ℕ → ℕ) :
    IsClosed (solenoidFiber d : Set (SequenceSolenoid d)) :=
  isClosed_singleton.preimage (continuous_coordProj d 0)

instance (d : ℕ → ℕ) : CompactSpace (solenoidFiber d) :=
  isCompact_iff_compactSpace.mp (isClosed_solenoidFiber d).isCompact

private def prefixProd (d : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, d i

private lemma prefixProd_pos {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) (n : ℕ) : 0 < prefixProd d n :=
  Finset.prod_pos fun i _ ↦ hd i

private lemma prefixProd_smul_coord {d : ℕ → ℕ} (x : SequenceSolenoid d) (n : ℕ) :
    prefixProd d n • x.1 n = x.1 0 := by
  induction n with | zero => simp [prefixProd] | succ n ih =>
    simp only [prefixProd] at ih ⊢; rw [Finset.prod_range_succ, mul_smul, ← x.map_succ n, ih]

private lemma range_zmod_toAddCircle_eq {N : ℕ} [NeZero N] :
    Set.range (ZMod.toAddCircle : ZMod N → UnitAddCircle) = {u : UnitAddCircle | N • u = 0} := by
  ext u; refine ⟨fun ⟨a, ha⟩ ↦ by
    rw [← ha]; change N • ZMod.toAddCircle a = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero], fun hu ↦ ?_⟩
  induction u using QuotientAddGroup.induction_on with | H r =>
  have hr0 : (((N : ℝ) * r : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]; exact hu
  rw [AddCircle.coe_eq_zero_iff] at hr0; obtain ⟨k, hk⟩ := hr0; rw [zsmul_eq_mul, mul_one] at hk
  refine ⟨(k : ZMod N), ?_⟩; rw [ZMod.toAddCircle_intCast]; congr 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); field_simp [hN]; linarith

/-- When `∀ n, 1 ≤ d n`, the fiber kernel `solenoidFiber d` is totally disconnected. -/
theorem totallyDisconnectedSpace_solenoidFiber {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    TotallyDisconnectedSpace (solenoidFiber d) := by
  refine ⟨fun S _ hS x hx y hy ↦ ?_⟩; ext n
  have hN : NeZero (prefixProd d n) := ⟨(prefixProd_pos hd n).ne'⟩
  refine hS.constant_of_mapsTo
    (Set.finite_range (ZMod.toAddCircle : ZMod (prefixProd d n) → UnitAddCircle)).isDiscrete
    ((continuous_coordProj d n).comp continuous_subtype_val).continuousOn (fun z _ ↦ ?_) hx hy
  rw [Function.comp_apply, coordProj_apply, range_zmod_toAddCircle_eq, Set.mem_ofPred_eq,
    prefixProd_smul_coord, mem_solenoidFiber_iff.mp z.2]

instance (p : ℕ) [NeZero p] : TotallyDisconnectedSpace (solenoidFiber (fun _ ↦ p)) :=
  totallyDisconnectedSpace_solenoidFiber fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)

instance : TotallyDisconnectedSpace (solenoidFiber (fun n ↦ n + 2)) :=
  totallyDisconnectedSpace_solenoidFiber fun n ↦ by omega

/-- Universal cover lift `ℝ →+ SequenceSolenoid d` (`n`-th coordinate `t / ∏_{i < n} d i`). -/
noncomputable def realLift (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : ℝ →+ SequenceSolenoid d where
  toFun t := ⟨fun n ↦ ((t / (∏ i ∈ Finset.range n, (d i : ℝ)) : ℝ) : UnitAddCircle), fun n ↦ by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; rw [Finset.prod_range_succ]
    have hd0 : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd n; omega); field_simp [hd0]⟩
  map_zero' := by ext n; simp [zero_div]
  map_add' t s := by ext n; simp [add_div]

theorem realLift_def (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (t : ℝ) :
    (realLift d hd t).1 = fun n ↦
      ((t / (∏ i ∈ Finset.range n, (d i : ℝ)) : ℝ) : UnitAddCircle) := by rfl

@[simp, grind =] theorem realLift_apply_toFun (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (t : ℝ) (n : ℕ) :
    (realLift d hd t).1 n =
      ((t / (∏ i ∈ Finset.range n, (d i : ℝ)) : ℝ) : UnitAddCircle) := by rfl

@[grind =] theorem circleProj_realLift (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (t : ℝ) :
    circleProj d (realLift d hd t) = Circle.exp (2 * π * t) := by
  simp [circleProj, realLift_apply_toFun, AddCircle.toCircle_apply_mk]

private lemma dist_unitAddCircle_mk_le (t s : ℝ) :
    dist (t : UnitAddCircle) (s : UnitAddCircle) ≤ |t - s| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  simpa using round_le (t - s) 0

/-- `realLift d hd` is `(2 * π + 1)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_realLift (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    LipschitzWith ⟨2 * π + 1, by positivity⟩ (realLift d hd) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  change dist (realLift d hd t) (realLift d hd s) ≤ (2 * π + 1) * dist t s
  rw [sequenceSolenoid_dist_eq, circleProj_realLift, circleProj_realLift]
  have h0 : dist (Circle.exp (2 * π * t)) (Circle.exp (2 * π * s)) ≤ 2 * π * dist t s := by
    simpa [Real.dist_eq] using (dist_exp_two_pi_le t s).trans
      (mul_le_mul_of_nonneg_left (dist_unitAddCircle_mk_le t s) (by positivity))
  have htail : ∑' n, (1 / 2 : ℝ) ^ (n + 1) *
      dist ((realLift d hd t).1 (n + 1)) ((realLift d hd s).1 (n + 1)) ≤ dist t s := by
    refine ((summable_solenoidTail _ _).tsum_le_tsum (fun n ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)) (summable_half_pow.mul_right _)).trans_eq
      (by rw [tsum_mul_right, tsum_half_pow, one_mul])
    have hP1 : (1 : ℝ) ≤ ∏ i ∈ Finset.range (n + 1), (d i : ℝ) := by
      exact_mod_cast prefixProd_pos hd (n + 1)
    have hPpos : (0 : ℝ) < ∏ i ∈ Finset.range (n + 1), (d i : ℝ) := lt_of_lt_of_le zero_lt_one hP1
    have hsub := dist_unitAddCircle_mk_le
      (t / ∏ i ∈ Finset.range (n + 1), (d i : ℝ)) (s / ∏ i ∈ Finset.range (n + 1), (d i : ℝ))
    simp only [realLift_apply_toFun]; rw [← sub_div, abs_div, abs_of_pos hPpos] at hsub
    exact hsub.trans ((div_le_self (abs_nonneg _) hP1).trans_eq (Real.dist_eq t s).symm)
  linarith

theorem continuous_realLift (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : Continuous (realLift d hd) :=
  (lipschitzWith_realLift d hd).continuous

@[grind =] theorem realLift_mem_solenoidFiber_iff {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) {t : ℝ} :
    realLift d hd t ∈ solenoidFiber d ↔ ∃ k : ℤ, t = k := by
  rw [mem_solenoidFiber_iff, realLift_apply_toFun, Finset.prod_range_zero, div_one,
    AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k ↦ by rw [zsmul_eq_mul, mul_one, eq_comm]

private lemma dist_lt_of_eq_up_to {d : ℕ → ℕ} {x y : SequenceSolenoid d} {N : ℕ} {ε : ℝ}
    (hN : (1 / 2 : ℝ) ^ N < ε) (heq : ∀ n ≤ N + 1, x.1 n = y.1 n) : dist x y < ε := by
  have hhead : ∑ n ∈ Finset.range (N + 1),
      (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [heq (n + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hn)), dist_self, mul_zero]
  have htail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (N + 1) + 1) *
      dist (x.1 (n + (N + 1) + 1)) (y.1 (n + (N + 1) + 1)) ≤ (1 / 2 : ℝ) ^ N :=
    (((summable_solenoidTail x y).comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun n ↦
      (mul_le_mul_of_nonneg_left (dist_unitAddCircle_le_half _ _) (by positivity)).trans_eq <| by
        simp only [pow_add]; ring) (summable_half_pow.mul_left ((1 / 2 : ℝ) ^ (N + 1 + 1)))).trans
      <| by
        rw [tsum_mul_left, tsum_half_pow, mul_one,
          show (1 / 2 : ℝ) ^ (N + 1 + 1) = (1 / 2) ^ N * (1 / 4) by ring]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  rw [sequenceSolenoid_dist_eq, show circleProj d x = circleProj d y by
      simp [circleProj_apply, heq 0 (Nat.zero_le _)], dist_self, zero_add,
    ← (summable_solenoidTail x y).sum_add_tsum_nat_add (N + 1), hhead, zero_add]
  linarith

private lemma eq_up_to_of_eq_top {d : ℕ → ℕ} {x y : SequenceSolenoid d} (N : ℕ)
    (hN : x.1 N = y.1 N) : ∀ n ≤ N, x.1 n = y.1 n := by
  suffices ∀ m n, n + m = N → x.1 n = y.1 n from fun n hn ↦ this (N - n) n (Nat.add_sub_of_le hn)
  intro m; induction m with
  | zero => rintro n rfl; exact hN
  | succ m ih => intro n hnm; rw [x.map_succ n, y.map_succ n, ih (n + 1) (by omega)]

/-- `realLift d hd` has dense range in `SequenceSolenoid d`. -/
theorem denseRange_realLift (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : DenseRange (realLift d hd) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x.1 (N + 1))
  have hP : (∏ i ∈ Finset.range (N + 1), (d i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by have := hd i; omega)
  refine ⟨(∏ i ∈ Finset.range (N + 1), (d i : ℝ)) * r,
    dist_lt_of_eq_up_to hN (eq_up_to_of_eq_top (N + 1) ?_)⟩
  rw [realLift_apply_toFun, mul_div_cancel_left₀ _ hP, hr]

/-- `realLift d hd` is injective whenever `∏_{i < n} d i` is unbounded. -/
theorem injective_realLift {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (hub : ∀ M : ℕ, ∃ n, M < ∏ i ∈ Finset.range n, d i) : Function.Injective (realLift d hd) := by
  rw [injective_iff_map_eq_zero]; intro t ht; by_contra ht0
  obtain ⟨M, hM⟩ := exists_nat_gt |t|; obtain ⟨n, hn⟩ := hub M
  have htn : ((t / (prefixProd d n : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    simpa [prefixProd] using congrArg (fun x : SequenceSolenoid d ↦ x.1 n) ht
  rw [AddCircle.coe_eq_zero_iff] at htn; obtain ⟨k, hk⟩ := htn; rw [zsmul_eq_mul, mul_one] at hk
  have hPpos : (0 : ℝ) < prefixProd d n := Nat.cast_pos.mpr (prefixProd_pos hd n)
  have ht_eq : t = (k : ℝ) * (prefixProd d n : ℝ) := by field_simp [hPpos.ne'] at hk ⊢; linarith
  have hk0 : k ≠ 0 := by rintro rfl; simp [ht_eq] at ht0
  have hle : (prefixProd d n : ℝ) ≤ |t| := by
    rw [ht_eq, abs_mul, abs_of_pos hPpos]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hk0)
  linarith [show (M : ℝ) < prefixProd d n by exact_mod_cast hn]

theorem connectedSpace_sequenceSolenoid {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    ConnectedSpace (SequenceSolenoid d) :=
  connectedSpace_iff_univ.mpr ((denseRange_realLift d hd).closure_range ▸
    (isConnected_range (continuous_realLift d hd)).closure)

theorem nontrivial_sequenceSolenoid {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    Nontrivial (SequenceSolenoid d) := by
  refine ⟨⟨realLift d hd (1 / 2), 0, fun h ↦ ?_⟩⟩
  have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa using congrArg (fun x : SequenceSolenoid d ↦ x.1 0) h
  rw [AddCircle.coe_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0; rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
  omega

instance (p : ℕ) [NeZero p] : ConnectedSpace (PadicSolenoid p) :=
  connectedSpace_sequenceSolenoid fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)

instance (p : ℕ) [NeZero p] : Nontrivial (PadicSolenoid p) :=
  nontrivial_sequenceSolenoid fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)

instance : ConnectedSpace AdelicSolenoid := connectedSpace_sequenceSolenoid fun n ↦ by omega

instance : Nontrivial AdelicSolenoid := nontrivial_sequenceSolenoid fun n ↦ by omega

/-- Distinguished topological generator `realLift d hd 1` in `solenoidFiber d`. -/
noncomputable def solenoidFiberGen (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : solenoidFiber d :=
  ⟨realLift d hd 1, (realLift_mem_solenoidFiber_iff hd).mpr ⟨1, by simp⟩⟩

@[simp, grind =] theorem coe_solenoidFiberGen (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    (solenoidFiberGen d hd : SequenceSolenoid d) = realLift d hd 1 := by rfl

/-- Canonical homomorphism `ℤ →+ solenoidFiber d` sending `k ↦ k • solenoidFiberGen d hd`. -/
noncomputable def solenoidFiberIntHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : ℤ →+ solenoidFiber d :=
  zmultiplesHom (solenoidFiber d) (solenoidFiberGen d hd)

theorem solenoidFiberIntHom_def (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    solenoidFiberIntHom d hd = zmultiplesHom (solenoidFiber d) (solenoidFiberGen d hd) := by rfl

@[simp, grind =] theorem solenoidFiberIntHom_apply (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (k : ℤ) :
    (solenoidFiberIntHom d hd k : SequenceSolenoid d) = realLift d hd k := by
  have h : solenoidFiberIntHom d hd k = k • solenoidFiberGen d hd := rfl
  rw [h, AddSubgroup.coe_zsmul, coe_solenoidFiberGen, ← map_zsmul, zsmul_eq_mul, mul_one]

/-- The image of `ℤ` is dense in `solenoidFiber d` whenever `∀ n, 1 ≤ d n`. -/
theorem denseRange_solenoidFiberIntHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    DenseRange (solenoidFiberIntHom d hd) := by
  rw [Metric.denseRange_iff]; intro a ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (a.1.1 (N + 1))
  have hr0 : (((prefixProd d (N + 1) : ℝ) * r : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, hr, prefixProd_smul_coord,
      mem_solenoidFiber_iff.mp a.2]
  rw [AddCircle.coe_eq_zero_iff] at hr0; obtain ⟨k, hk⟩ := hr0; rw [zsmul_eq_mul, mul_one] at hk
  have hPN : (prefixProd d (N + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prefixProd_pos hd (N + 1)).ne'
  refine ⟨k, ?_⟩; rw [Subtype.dist_eq, solenoidFiberIntHom_apply]
  refine dist_lt_of_eq_up_to hN (eq_up_to_of_eq_top (N + 1) ?_)
  rw [realLift_apply_toFun, ← hr]; congr 1
  rw [show (∏ i ∈ Finset.range (N + 1), (d i : ℝ)) = (prefixProd d (N + 1) : ℝ) by
    simp [prefixProd]]; field_simp [hPN]; linarith

/-- Diagonal embedding `k ↦ (k, -(k • solenoidFiberGen d hd))` in `ℝ × solenoidFiber d`. -/
noncomputable def solenoidDiagHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : ℤ →+ ℝ × solenoidFiber d :=
  AddMonoidHom.prod (Int.castAddHom ℝ) (-(solenoidFiberIntHom d hd))

theorem solenoidDiagHom_def (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    solenoidDiagHom d hd =
      AddMonoidHom.prod (Int.castAddHom ℝ) (-(solenoidFiberIntHom d hd)) := by rfl

@[simp, grind =] theorem solenoidDiagHom_apply (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (k : ℤ) :
    solenoidDiagHom d hd k = ((k : ℝ), -(solenoidFiberIntHom d hd k)) := by rfl

private noncomputable def sequenceSolenoidQuotHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    ((ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) →+ SequenceSolenoid d :=
  QuotientAddGroup.lift (solenoidDiagHom d hd).range
    ((realLift d hd).comp (AddMonoidHom.fst ℝ (solenoidFiber d)) +
      (solenoidFiber d).subtype.comp (AddMonoidHom.snd ℝ (solenoidFiber d))) <| by
    rintro _ ⟨k, rfl⟩; rw [AddMonoidHom.mem_ker]
    change realLift d hd (k : ℝ) + (-(solenoidFiberIntHom d hd k) : solenoidFiber d).1 = 0; simp

private lemma continuous_sequenceSolenoidQuotHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    Continuous (sequenceSolenoidQuotHom d hd) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (((continuous_realLift d hd).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))

private lemma compactSpace_sequenceSolenoidQuot (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    CompactSpace ((ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) := by
  rw [← isCompact_univ_iff]
  have himg : (QuotientAddGroup.mk : ℝ × solenoidFiber d →
      (ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (solenoidFiber d))) = Set.univ := by
    ext q; simp only [mem_image, mem_prod, mem_Icc, mem_univ, and_true, iff_true]
    obtain ⟨⟨t, a⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨(Int.fract t, a + solenoidFiberIntHom d hd ⌊t⌋),
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [QuotientAddGroup.eq]; refine ⟨⌊t⌋, Prod.ext ?_ (Subtype.ext (by simp))⟩
    change (⌊t⌋ : ℝ) = -Int.fract t + t; simp only [Int.fract]; ring
  rw [← himg]; exact (isCompact_Icc.prod isCompact_univ).image QuotientAddGroup.continuous_mk

private lemma bijective_sequenceSolenoidQuotHom (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    Function.Bijective (sequenceSolenoidQuotHom d hd) := by
  let _ : CompactSpace ((ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) :=
    compactSpace_sequenceSolenoidQuot d hd
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, ?_⟩
  · obtain ⟨⟨t, a⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hta : realLift d hd t + a.1 = 0 := hq
    obtain ⟨k, rfl⟩ := (realLift_mem_solenoidFiber_iff hd).mp
      ((eq_neg_of_add_eq_zero_left hta) ▸ (solenoidFiber d).neg_mem a.2)
    rw [QuotientAddGroup.eq_zero_iff]; refine ⟨k, Prod.ext (by simp) (Subtype.ext ?_)⟩
    change -(solenoidFiberIntHom d hd k : SequenceSolenoid d) = a.1
    rw [solenoidFiberIntHom_apply]; exact (eq_neg_of_add_eq_zero_right hta).symm
  · rw [← Set.range_eq_univ,
      ← (isCompact_range (continuous_sequenceSolenoidQuotHom d hd)).isClosed.closure_eq]
    exact Dense.closure_eq ((denseRange_realLift d hd).mono <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨QuotientAddGroup.mk (t, 0), by change realLift d hd t + 0 = _; simp⟩)

/-- Quotient presentation `(ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range ≃ₜ+
SequenceSolenoid d`. -/
noncomputable def sequenceSolenoidQuotEquiv (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    ((ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) ≃ₜ+ SequenceSolenoid d :=
  let _ : CompactSpace ((ℝ × solenoidFiber d) ⧸ (solenoidDiagHom d hd).range) :=
    compactSpace_sequenceSolenoidQuot d hd
  let eAdd := AddEquiv.ofBijective (sequenceSolenoidQuotHom d hd)
    (bijective_sequenceSolenoidQuotHom d hd)
  { eAdd with
    continuous_toFun := continuous_sequenceSolenoidQuotHom d hd
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := eAdd.toEquiv)
        (continuous_sequenceSolenoidQuotHom d hd)).continuous_invFun }

theorem sequenceSolenoidQuotEquiv_def (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (t : ℝ) (a : solenoidFiber d) :
    sequenceSolenoidQuotEquiv d hd (QuotientAddGroup.mk (t, a)) = realLift d hd t + a.1 := by rfl

@[simp, grind =] theorem sequenceSolenoidQuotEquiv_mk (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (t : ℝ) (a : solenoidFiber d) :
    sequenceSolenoidQuotEquiv d hd (QuotientAddGroup.mk (t, a)) = realLift d hd t + a.1 := by rfl

private lemma eq_realLift_of_preconnectedSpace {V : Type*} [TopologicalSpace V]
    [PreconnectedSpace V] {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    {f : V → SequenceSolenoid d} (hf : Continuous f) {θ : V → ℝ} (hθ : Continuous θ)
    (v₀ : V) (hf0 : f v₀ = 0) (hθ0 : θ v₀ = 0)
    (hexp : ∀ v, Circle.exp (2 * π * θ v) = circleProj d (f v)) (v : V) :
    f v = realLift d hd (θ v) := by
  have hα_mem : ∀ w : V, f w - realLift d hd (θ w) ∈ solenoidFiber d := fun w ↦ by
    rw [mem_solenoidFiber_iff]; apply AddCircle.injective_toCircle one_ne_zero
    have heq : AddCircle.toCircle ((f w - realLift d hd (θ w)).1 0) =
        circleProj d (f w) * (circleProj d (realLift d hd (θ w)))⁻¹ := by
      simp [circleProj_apply, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg]
    rw [heq, circleProj_realLift, hexp w, mul_inv_cancel, AddCircle.toCircle_zero]
  let α : V → solenoidFiber d := fun w ↦ ⟨f w - realLift d hd (θ w), hα_mem w⟩
  have hα_cont : Continuous α := (hf.sub ((continuous_realLift d hd).comp hθ)).subtype_mk hα_mem
  have : TotallyDisconnectedSpace (solenoidFiber d) := totallyDisconnectedSpace_solenoidFiber hd
  have h0 : α v₀ = 0 := Subtype.ext (by simp [α, hf0, hθ0])
  exact sub_eq_zero.mp (congrArg Subtype.val ((TotallyDisconnectedSpace.eq_of_continuous α
    hα_cont v v₀).trans h0))

/-- Two points of `SequenceSolenoid d` lie in the same path component iff they differ by
`realLift d hd t` for some `t : ℝ`. -/
theorem joined_iff_exists_realLift {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (x y : SequenceSolenoid d) : Joined x y ↔ ∃ t : ℝ, y = x + realLift d hd t := by
  refine ⟨fun ⟨γ⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨{
    toFun := fun s ↦ x + realLift d hd ((s : ℝ) * t)
    continuous_toFun := continuous_const.add
      ((continuous_realLift d hd).comp (continuous_subtype_val.mul continuous_const))
    source' := by simp, target' := by simp [ht] }⟩⟩
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let g : C(unitInterval, Circle) :=
    ⟨fun s ↦ circleProj d (γ s - x),
      (continuous_circleProj d).comp (γ.continuous.sub continuous_const)⟩
  have hg_lift := ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mp
    (ContinuousMap.Homotopic.Quotient.eq_one_of_contractibleSpace
      (ContinuousMap.Homotopic.Quotient.mk g))
  let φ : unitInterval → ℝ := fun s ↦ (hg_lift.phaseLift s - hg_lift.phaseLift 0) / (2 * π)
  have hφ_exp : ∀ s : unitInterval, Circle.exp (2 * π * φ s) = g s := fun s ↦ by
    have hθ0 : Circle.exp (hg_lift.phaseLift 0) = 1 := by rw [hg_lift.exp_phaseLift 0]; simp [g]
    dsimp only [φ]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, hg_lift.exp_phaseLift s,
      hθ0, div_one]
  refine ⟨φ 1, ?_⟩
  have heq := eq_realLift_of_preconnectedSpace hd (γ.continuous.sub continuous_const)
    ((hg_lift.phaseLift.continuous.sub continuous_const).div_const _) (0 : unitInterval) (by simp)
    (by change (hg_lift.phaseLift 0 - hg_lift.phaseLift 0) / _ = 0; simp) hφ_exp 1
  rw [← γ.target]; exact (eq_add_of_sub_eq heq).trans (add_comm _ _)

/-- Every continuous map from a path-connected space `W` into `SequenceSolenoid d` maps into a
single coset of `Set.range (realLift d hd)`. -/
theorem sub_mem_range_realLift_of_pathConnectedSpace {W : Type*} [TopologicalSpace W]
    [PathConnectedSpace W] {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (f : C(W, SequenceSolenoid d)) (w₀ w : W) : f w - f w₀ ∈ Set.range (realLift d hd) := by
  obtain ⟨t, ht⟩ := (joined_iff_exists_realLift hd (f w₀) (f w)).mp
    ((PathConnectedSpace.joined w₀ w).map f.continuous)
  exact ⟨t, eq_sub_of_add_eq' ht.symm⟩

/-- Every continuous map from a connected, locally connected space `W` into `SequenceSolenoid d`
maps into a single coset of `Set.range (realLift d hd)`. -/
theorem sub_mem_range_realLift_of_locallyConnectedSpace {W : Type*} [TopologicalSpace W]
    [ConnectedSpace W] [LocallyConnectedSpace W] {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (f : C(W, SequenceSolenoid d)) (w₀ w : W) : f w - f w₀ ∈ Set.range (realLift d hd) := by
  let S : Set W := {v : W | f v - f w₀ ∈ Set.range (realLift d hd)}
  have hlocal : ∀ w₁ : W, ∃ V : Set W, IsOpen V ∧ w₁ ∈ V ∧
      ∀ v ∈ V, f v - f w₁ ∈ Set.range (realLift d hd) := fun w₁ ↦ by
    let U : Set W := (fun v : W ↦ circleProj d (f v - f w₁)) ⁻¹' Circle.centeredArc π
    obtain ⟨V, hVU, hVopen, hw₁V, hVconn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹_› w₁ U
        (((Circle.isOpen_centeredArc π).preimage ((continuous_circleProj d).comp
          (f.continuous.sub continuous_const))).mem_nhds
          (by simpa [U] using (Circle.mem_centeredArc le_rfl).mpr (by simp [pi_pos])))
    let θ : V → ℝ := fun v ↦ Complex.arg (circleProj d (f v - f w₁) : ℂ) / (2 * π)
    have hθ_cont : Continuous θ := (continuous_iff_continuousAt.mpr fun v ↦
      ContinuousAt.comp (g := Complex.arg) (f := fun v : V ↦ (circleProj d (f v - f w₁) : ℂ))
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr ⟨fun hpi ↦ by
          have harg := (Circle.mem_centeredArc le_rfl).mp (hVU v.2)
          rw [hpi, abs_of_pos pi_pos] at harg; exact lt_irrefl π harg, Circle.coe_ne_zero _⟩))
        (continuous_subtype_val.comp ((continuous_circleProj d).comp
          ((f.continuous.comp continuous_subtype_val).sub continuous_const))).continuousAt
      ).div_const _
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVconn.isPreconnected
    exact ⟨V, hVopen, hw₁V, fun v hv ↦ ⟨θ ⟨v, hv⟩, (eq_realLift_of_preconnectedSpace hd
      ((f.continuous.comp continuous_subtype_val).sub continuous_const) hθ_cont ⟨w₁, hw₁V⟩
      (by simp) (by simp [θ]) (fun v' ↦ by simp [θ, mul_div_cancel₀ _ Real.two_pi_pos.ne'])
      ⟨v, hv⟩).symm⟩⟩
  have hSopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun w₁ ⟨t₁, ht₁⟩ ↦
    let ⟨V, hVo, hw₁V, hVsub⟩ := hlocal w₁
    mem_nhds_iff.mpr ⟨V, fun v hv ↦ let ⟨t₂, ht₂⟩ := hVsub v hv
      ⟨t₂ + t₁, by rw [map_add, ht₁, ht₂]; abel⟩, hVo, hw₁V⟩
  have hSclosed : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun w₁ hw₁ ↦
    let ⟨V, hVo, hw₁V, hVsub⟩ := hlocal w₁
    mem_nhds_iff.mpr ⟨V, fun v hv ⟨t₁, ht₁⟩ ↦ hw₁ <| let ⟨t₂, ht₂⟩ := hVsub v hv
      ⟨t₁ - t₂, by rw [map_sub, ht₁, ht₂]; abel⟩, hVo, hw₁V⟩
  exact Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨w₀, ⟨0, by simp⟩⟩) w

/-- Whenever `∏_{i < n} d i` is unbounded, `SequenceSolenoid d` is not path-connected. -/
theorem not_pathConnectedSpace_of_unbounded {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (hub : ∀ M : ℕ, ∃ n, M < ∏ i ∈ Finset.range n, d i) :
    ¬ PathConnectedSpace (SequenceSolenoid d) := by
  intro hpc
  have hinf : Infinite (solenoidFiber d) := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    let : Fintype (solenoidFiber d) := Fintype.ofFinite _
    obtain ⟨n, hn⟩ := hub (Fintype.card (solenoidFiber d))
    have hN : NeZero (prefixProd d n) := ⟨(prefixProd_pos hd n).ne'⟩
    let g : Fin (prefixProd d n) → solenoidFiber d := fun k ↦ solenoidFiberIntHom d hd k.1
    have hginj : Function.Injective g := fun a b hab ↦ Fin.ext <| by
      have hn' := congrArg (fun z : solenoidFiber d ↦ z.1.1 n) hab
      simp only [g, solenoidFiberIntHom_apply, realLift_apply_toFun] at hn'
      have hZ : ZMod.toAddCircle (a.1 : ZMod (prefixProd d n)) =
          ZMod.toAddCircle (b.1 : ZMod (prefixProd d n)) := by
        rw [ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]
        simpa [prefixProd] using hn'
      have hZab := congrArg ZMod.val (ZMod.toAddCircle_injective (prefixProd d n) hZ)
      simpa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using hZab
    have hcard := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_fin, prefixProd] at hcard; exact (lt_of_lt_of_le hn hcard).false
  have hsurj : Function.Surjective (solenoidFiberIntHom d hd) := fun a ↦ by
    obtain ⟨t, ht⟩ := (joined_iff_exists_realLift hd 0 a.1).mp (PathConnectedSpace.joined 0 a.1)
    rw [zero_add] at ht; obtain ⟨k, rfl⟩ := (realLift_mem_solenoidFiber_iff hd).mp (ht ▸ a.2)
    exact ⟨k, Subtype.ext (by simp [ht])⟩
  have hnot_open : ¬ IsOpen ({0} : Set (solenoidFiber d)) := fun ho ↦ hinf.not_finite <|
    @finite_of_compact_of_discrete _ _ _ (discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
      simpa using (Homeomorph.addLeft x).isOpen_image.mpr ho)
  obtain ⟨g, hg⟩ := exists_surjective_nat ℤ
  have hf_nd : ∀ n, IsNowhereDense ({solenoidFiberIntHom d hd (g n)} : Set (solenoidFiber d)) :=
    fun n ↦ isClosed_singleton.isNowhereDense_iff.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hnot_open <| by
        have hxk : x = solenoidFiberIntHom d hd (g n) := interior_subset hx
        rw [hxk] at hx
        simpa using (Homeomorph.addLeft (-solenoidFiberIntHom d hd (g n))).isOpen_image.mpr
          (interior_eq_iff_isOpen.mp
            (Subset.antisymm interior_subset (singleton_subset_iff.mpr hx)))
  have hunion : (⋃ n, ({solenoidFiberIntHom d hd (g n)} : Set (solenoidFiber d))) = Set.univ := by
    ext a; simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]
    obtain ⟨k, rfl⟩ := hsurj a; obtain ⟨n, rfl⟩ := hg k; exact ⟨n, rfl⟩
  have hinter := interior_iUnion_eq_empty_of_isClosed_nat (fun _ ↦ isClosed_singleton) hf_nd
  rw [hunion, interior_univ] at hinter; exact Set.univ_nonempty.ne_empty hinter

theorem not_pathConnectedSpace_padicSolenoid {p : ℕ} (hp : 2 ≤ p) :
    ¬ PathConnectedSpace (PadicSolenoid p) :=
  not_pathConnectedSpace_of_unbounded (fun _ ↦ by omega) fun M ↦ ⟨M + 1, by
    simpa [Finset.prod_const] using lt_trans (Nat.lt_succ_self M) (Nat.lt_pow_self (by omega))⟩

theorem not_pathConnectedSpace_adelicSolenoid : ¬ PathConnectedSpace AdelicSolenoid :=
  not_pathConnectedSpace_of_unbounded (fun n ↦ by omega) fun M ↦ ⟨M, by
    have hge : ∀ n : ℕ, n + 1 ≤ ∏ i ∈ Finset.range n, (i + 2) := fun n ↦ by
      induction n with | zero => simp | succ n ih => rw [Finset.prod_range_succ]; nlinarith
    exact lt_of_lt_of_le (Nat.lt_succ_self M) (hge M)⟩

/-! ### 4. Profinite Identifications of `solenoidFiber` -/
private lemma continuous_toZModPow_local (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := p) n) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun z₀ ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds z₀ (zpow_pos (Nat.cast_pos.mpr
    (Fact.out : Nat.Prime p).pos) _)] with z hz
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (Metric.mem_ball.mp hz).le

private noncomputable def adelicZHatLift :
    TauCeti.zHat.{0} →ₜ* Multiplicative (solenoidFiber (fun n ↦ n + 2)) :=
  TauCeti.zHat.lift (Multiplicative.ofAdd (solenoidFiberGen (fun n ↦ n + 2) fun n ↦ by omega))

private lemma bijective_adelicZHatLift : Function.Bijective adelicZHatLift := by
  let d : ℕ → ℕ := fun n ↦ n + 2; have hd : ∀ n, 1 ≤ d n := fun n ↦ by dsimp [d]; omega
  let P := Multiplicative (solenoidFiber d)
  let a : P := Multiplicative.ofAdd (solenoidFiberGen d hd)
  refine ⟨?_, ?_⟩
  · refine TauCeti.zHat.lift_injective_of_finite_quotients a fun H ↦ ?_
    let _ : TopologicalSpace (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) := ⊥
    let _ : DiscreteTopology (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) := ⟨rfl⟩
    let Q := ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup; let _ : Fintype Q := Fintype.ofFinite Q
    let m : ℕ := Fintype.card Q; have hm_pos : 0 < m := Fintype.card_pos
    let g₁ : Q := QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1))
    have hm_dvd : m ∣ prefixProd d m := by
      rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm2
      · rw [← hm1]; exact one_dvd _
      · have hdvd := Finset.dvd_prod_of_mem d (Finset.mem_range.mpr (show m - 2 < m by omega))
        rwa [show d (m - 2) = m by dsimp [d]; omega] at hdvd
    have hPm : NeZero (prefixProd d m) := ⟨(prefixProd_pos hd m).ne'⟩
    have hex : ∀ x : solenoidFiber d,
        ∃ z : ZMod (prefixProd d m), ZMod.toAddCircle z = x.1.1 m := fun x ↦ by
      change x.1.1 m ∈ Set.range (ZMod.toAddCircle : ZMod (prefixProd d m) → UnitAddCircle)
      rw [range_zmod_toAddCircle_eq, Set.mem_ofPred_eq, prefixProd_smul_coord,
        mem_solenoidFiber_iff.mp x.2]
    let coordToZMod : solenoidFiber d →+ ZMod (prefixProd d m) :=
      { toFun := fun x ↦ Classical.choose (hex x)
        map_zero' := ZMod.toAddCircle_injective (prefixProd d m)
          ((Classical.choose_spec (hex 0)).trans (map_zero _).symm)
        map_add' := fun x y ↦ ZMod.toAddCircle_injective (prefixProd d m) <| by
          rw [map_add, Classical.choose_spec (hex (x + y)), Classical.choose_spec (hex x),
            Classical.choose_spec (hex y)]; rfl }
    have hcoord : ∀ x, ZMod.toAddCircle (coordToZMod x) = x.1.1 m :=
      fun x ↦ Classical.choose_spec (hex x)
    have hcoord_cont : Continuous coordToZMod :=
      ((continuous_of_discreteTopology (α := ZMod (prefixProd d m))).isClosedEmbedding
        (ZMod.toAddCircle_injective _)).isInducing.continuous_iff.mpr <| by
        simpa [Function.comp_def, hcoord] using
          (continuous_coordProj d m).comp continuous_subtype_val
    have : NeZero m := ⟨hm_pos.ne'⟩
    let fZMod : ZMod m →+ Additive Q := ZMod.lift m
      ⟨zmultiplesHom (Additive Q) (Additive.ofMul g₁),
        by change Additive.ofMul (g₁ ^ m) = 0; rw [pow_card_eq_one]; rfl⟩
    let qHom : P →* Q :=
      { toFun := fun x ↦ Additive.toMul
          (fZMod (ZMod.castHom hm_dvd (ZMod m) (coordToZMod x.toAdd)))
        map_one' := by simp
        map_mul' := fun x y ↦ by rw [toAdd_mul, map_add coordToZMod,
          map_add (ZMod.castHom hm_dvd (ZMod m)), map_add fZMod, toMul_add] }
    have hqCont : Continuous qHom :=
      (continuous_of_discreteTopology (α := ZMod (prefixProd d m))
        (f := fun z ↦ Additive.toMul (fZMod (ZMod.castHom hm_dvd (ZMod m) z)))).comp
        (hcoord_cont.comp continuous_toAdd)
    refine ⟨⟨qHom, hqCont⟩, ?_⟩
    have hgen : coordToZMod (solenoidFiberGen d hd) = 1 :=
      ZMod.toAddCircle_injective (prefixProd d m) <| by
        rw [hcoord, ← Nat.cast_one (R := ZMod (prefixProd d m)), ZMod.toAddCircle_natCast]
        simp [solenoidFiberGen, realLift_apply_toFun, prefixProd]
    change Additive.toMul
      (fZMod (ZMod.castHom hm_dvd (ZMod m) (coordToZMod (solenoidFiberGen d hd)))) = g₁
    rw [hgen, map_one, show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp, ZMod.lift_coe]; simp
  · refine TauCeti.zHat.lift_surjective a (SetLike.coe_injective ?_)
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_top]
    have hdense : DenseRange (fun k : ℤ ↦ a ^ k) := by
      rw [show (fun k : ℤ ↦ a ^ k) = Multiplicative.ofAdd ∘ (solenoidFiberIntHom d hd) from
        funext fun k ↦ by change a ^ k = Multiplicative.ofAdd (k • solenoidFiberGen d hd); rfl]
      exact (Homeomorph.ofAdd).surjective.denseRange.comp (denseRange_solenoidFiberIntHom d hd)
        continuous_ofAdd
    exact Dense.closure_eq (hdense.mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩))

/-- Canonical topological group isomorphism `solenoidFiber (fun n ↦ n + 2) ≃ₜ+ Additive
TauCeti.zHat.{0}` sending `solenoidFiberGen` to `Additive.ofMul TauCeti.zHat.gen`. -/
noncomputable def adelicSolenoidFiberEquivZHat :
    solenoidFiber (fun n ↦ n + 2) ≃ₜ+ Additive TauCeti.zHat.{0} :=
  let eMul : TauCeti.zHat.{0} ≃ₜ* Multiplicative (solenoidFiber (fun n ↦ n + 2)) :=
    let eM := MulEquiv.ofBijective adelicZHatLift bijective_adelicZHatLift
    { eM with
      continuous_toFun := adelicZHatLift.continuous
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := eM.toEquiv)
          adelicZHatLift.continuous).continuous_invFun }
  { toFun := fun x ↦ Additive.ofMul (eMul.symm (Multiplicative.ofAdd x))
    invFun := fun z ↦ (adelicZHatLift z.toMul).toAdd
    left_inv := fun x ↦ by
      change (eMul (eMul.symm (Multiplicative.ofAdd x))).toAdd = x
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl
    right_inv := fun z ↦ by
      have hz := eMul.symm_apply_apply z.toMul
      change Additive.ofMul (eMul.symm (Multiplicative.ofAdd (eMul z.toMul).toAdd)) = z
      simp [hz]
    map_add' := fun x y ↦ by simp [ofAdd_add, map_mul]
    continuous_toFun := continuous_ofAdd.comp (eMul.symm.continuous.comp continuous_ofAdd)
    continuous_invFun := continuous_toAdd.comp (adelicZHatLift.continuous.comp continuous_toAdd) }

@[simp, grind =] theorem adelicSolenoidFiberEquivZHat_gen :
    adelicSolenoidFiberEquivZHat (solenoidFiberGen (fun n ↦ n + 2) fun n ↦ by omega) =
      Additive.ofMul TauCeti.zHat.gen := by
  rw [← ContinuousAddEquiv.eq_symm_apply]
  change solenoidFiberGen (fun n ↦ n + 2) _ = (adelicZHatLift TauCeti.zHat.gen).toAdd
  simp [adelicZHatLift]

@[simp, grind =] theorem adelicSolenoidFiberEquivZHat_intHom (k : ℤ) :
    adelicSolenoidFiberEquivZHat
      (solenoidFiberIntHom (fun n ↦ n + 2) (fun n ↦ by omega) k) =
        Additive.ofMul (TauCeti.zHat.ofInt (Multiplicative.ofAdd k)) := by
  have h : solenoidFiberIntHom (fun n ↦ n + 2) (fun n ↦ by omega) k =
      k • solenoidFiberGen (fun n ↦ n + 2) (fun n ↦ by omega) := rfl
  rw [h, map_zsmul, adelicSolenoidFiberEquivZHat_gen, TauCeti.zHat.ofInt_ofAdd]; rfl

/-- Canonical topological group isomorphism `solenoidFiber (fun _ ↦ p) ≃ₜ+ ℤ_[p]`. -/
noncomputable def padicSolenoidFiberEquivPadicInt (p : ℕ) [Fact p.Prime] :
    solenoidFiber (fun _ ↦ p) ≃ₜ+ ℤ_[p] := by
  have hp1 : ∀ _ : ℕ, 1 ≤ p := fun _ ↦ (Fact.out : Nat.Prime p).one_le
  let ψ : ℤ_[p] →+ solenoidFiber (fun _ ↦ p) :=
    { toFun := fun z ↦ ⟨⟨fun n ↦ ZMod.toAddCircle (PadicInt.toZModPow n z), fun n ↦ by
        set m : ℤ := ((PadicInt.toZModPow (n + 1) z).val : ℤ)
        have hm1 : (m : ZMod (p ^ (n + 1))) = PadicInt.toZModPow (n + 1) z := by simp [m]
        have hm0 : (m : ZMod (p ^ n)) = PadicInt.toZModPow n z := by
          rw [← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) z, ← hm1,
            ZMod.cast_intCast (pow_dvd_pow p (Nat.le_succ n))]
        rw [← hm1, ← hm0, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast,
          ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
        congr 1; push_cast; field_simp [hp0]; ring⟩, by
        rw [mem_solenoidFiber_iff]
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        change ZMod.toAddCircle (PadicInt.toZModPow 0 z) = 0
        rw [Subsingleton.elim (PadicInt.toZModPow 0 z) 0, map_zero]⟩
      map_zero' := by ext n; simp, map_add' := fun x y ↦ by ext n; simp [map_add] }
  have hpi : Continuous fun (z : ℤ_[p]) (n : ℕ) ↦ ZMod.toAddCircle (PadicInt.toZModPow n z) :=
    continuous_pi fun n ↦ (continuous_of_discreteTopology (α := ZMod (p ^ n))).comp
      (continuous_toZModPow_local p n)
  have hcont : Continuous ψ :=
    ((SequenceSolenoid.isEmbedding_toFun _).isInducing.continuous_iff.mpr hpi).subtype_mk _
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun z hz ↦
    PadicInt.ext_of_toZModPow.mp fun n ↦ ZMod.toAddCircle_injective (p ^ n) <| by
      simpa [ψ] using congrArg (fun x : solenoidFiber (fun _ ↦ p) ↦ x.1.1 n) hz
  have hsurj : Function.Surjective ψ := by
    rw [← Set.range_eq_univ, ← (isCompact_range hcont).isClosed.closure_eq]
    refine Dense.closure_eq ((denseRange_solenoidFiberIntHom _ hp1).mono <| by
      rintro _ ⟨k, rfl⟩; refine ⟨k, ?_⟩
      ext n; change ZMod.toAddCircle (PadicInt.toZModPow n (k : ℤ_[p])) =
        (solenoidFiberIntHom (fun _ ↦ p) hp1 k).1.1 n
      rw [map_intCast, ZMod.toAddCircle_intCast, solenoidFiberIntHom_apply, realLift_apply_toFun]
      simp [Finset.prod_const])
  let eAdd := AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  exact ({ eAdd, Continuous.homeoOfEquivCompactToT2 (f := eAdd.toEquiv) hcont with } :
    ℤ_[p] ≃ₜ+ solenoidFiber (fun _ ↦ p)).symm

@[simp, grind =] theorem padicSolenoidFiberEquivPadicInt_toZModPow (p : ℕ) [Fact p.Prime]
    (x : solenoidFiber (fun _ ↦ p)) (n : ℕ) :
    ZMod.toAddCircle (PadicInt.toZModPow n (padicSolenoidFiberEquivPadicInt p x)) = x.1.1 n :=
  congrArg (fun y : solenoidFiber (fun _ ↦ p) ↦ y.1.1 n)
    ((padicSolenoidFiberEquivPadicInt p).symm_apply_apply x)

@[simp, grind =] theorem padicSolenoidFiberEquivPadicInt_gen (p : ℕ) [Fact p.Prime] :
    padicSolenoidFiberEquivPadicInt p
      (solenoidFiberGen (fun _ ↦ p) fun _ ↦ (Fact.out : Nat.Prime p).one_le) = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ZMod.toAddCircle_injective (p ^ n) ?_
  rw [padicSolenoidFiberEquivPadicInt_toZModPow, map_one, ← Nat.cast_one (R := ZMod (p ^ n)),
    ZMod.toAddCircle_natCast, coe_solenoidFiberGen, realLift_apply_toFun]
  simp [Finset.prod_const]

@[simp, grind =] theorem padicSolenoidFiberEquivPadicInt_intHom (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicSolenoidFiberEquivPadicInt p
      (solenoidFiberIntHom (fun _ ↦ p) (fun _ ↦ (Fact.out : Nat.Prime p).one_le) k) = k := by
  have h : solenoidFiberIntHom (fun _ ↦ p) (fun _ ↦ (Fact.out : Nat.Prime p).one_le) k =
      k • solenoidFiberGen (fun _ ↦ p) (fun _ ↦ (Fact.out : Nat.Prime p).one_le) := rfl
  rw [h, map_zsmul, padicSolenoidFiberEquivPadicInt_gen, zsmul_eq_mul, mul_one]

/-- Continuous divisor homomorphism `solenoidFiber (fun _ ↦ p) →ₜ+ solenoidFiber (fun _ ↦ q)`
sending `x ↦ (n ↦ ((p / q) ^ n) • x.1.1 n)`. -/
def sequenceSolenoidFiberDivisorHom {p q : ℕ} (hq : q ∣ p) (_hq1 : 1 ≤ q) :
    solenoidFiber (fun _ ↦ p) →ₜ+ solenoidFiber (fun _ ↦ q) where
  toFun x := ⟨⟨fun n ↦ ((p / q) ^ n) • x.1.1 n, fun n ↦ by
    rw [smul_comm q ((p / q) ^ (n + 1)), ← mul_smul, pow_succ, mul_assoc,
      Nat.div_mul_cancel hq, mul_smul, ← x.1.map_succ n]⟩, by
    simpa [mem_solenoidFiber_iff] using mem_solenoidFiber_iff.mp x.2⟩
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [smul_add]
  continuous_toFun := Continuous.subtype_mk
    ((SequenceSolenoid.isEmbedding_toFun _).isInducing.continuous_iff.mpr <| continuous_pi fun n ↦
      (continuous_const_smul _).comp ((continuous_coordProj _ n).comp continuous_subtype_val)) _

theorem sequenceSolenoidFiberDivisorHom_def {p q : ℕ} (hq : q ∣ p) (hq1 : 1 ≤ q)
    (x : solenoidFiber (fun _ ↦ p)) (n : ℕ) :
    (sequenceSolenoidFiberDivisorHom hq hq1 x).1.1 n = ((p / q) ^ n) • x.1.1 n := by rfl

@[simp, grind =] theorem sequenceSolenoidFiberDivisorHom_apply_toFun {p q : ℕ} (hq : q ∣ p)
    (hq1 : 1 ≤ q) (x : solenoidFiber (fun _ ↦ p)) (n : ℕ) :
    (sequenceSolenoidFiberDivisorHom hq hq1 x).1.1 n = ((p / q) ^ n) • x.1.1 n := by rfl

@[simp, grind =] theorem sequenceSolenoidFiberDivisorHom_gen {p q : ℕ} (hq : q ∣ p) (hp1 : 1 ≤ p)
    (hq1 : 1 ≤ q) :
    sequenceSolenoidFiberDivisorHom hq hq1 (solenoidFiberGen (fun _ ↦ p) fun _ ↦ hp1) =
      solenoidFiberGen (fun _ ↦ q) fun _ ↦ hq1 := by
  ext n
  rw [sequenceSolenoidFiberDivisorHom_apply_toFun, coe_solenoidFiberGen, coe_solenoidFiberGen,
    realLift_apply_toFun, realLift_apply_toFun, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  congr 1; simp only [Finset.prod_const, Finset.card_range, Nat.cast_pow]
  have hp0 : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  rw [Nat.cast_div hq (Nat.cast_ne_zero.mpr (by omega)), div_pow]; field_simp [hp0]

theorem surjective_sequenceSolenoidFiberDivisorHom {p q : ℕ} (hq : q ∣ p) (hp1 : 1 ≤ p)
    (hq1 : 1 ≤ q) : Function.Surjective (sequenceSolenoidFiberDivisorHom hq hq1) := by
  have hc : IsClosed (Set.range (sequenceSolenoidFiberDivisorHom hq hq1)) :=
    (isCompact_range (sequenceSolenoidFiberDivisorHom hq hq1).continuous).isClosed
  rw [← Set.range_eq_univ, ← hc.closure_eq]
  refine Dense.closure_eq ((denseRange_solenoidFiberIntHom (fun _ ↦ q) fun _ ↦ hq1).mono ?_)
  rintro _ ⟨k, rfl⟩; refine ⟨solenoidFiberIntHom (fun _ ↦ p) (fun _ ↦ hp1) k, ?_⟩
  change sequenceSolenoidFiberDivisorHom hq hq1 (k • solenoidFiberGen _ _) =
    k • solenoidFiberGen _ _; rw [map_zsmul, sequenceSolenoidFiberDivisorHom_gen]

/-- Continuous surjective projection `solenoidFiber (fun _ ↦ p) →ₜ+ ℤ_[p.minFac]` for `2 ≤ p`. -/
noncomputable def padicSolenoidFiberToMinFac (p : ℕ) (hp : 2 ≤ p) :
    solenoidFiber (fun _ ↦ p) →ₜ+ @PadicInt p.minFac ⟨Nat.minFac_prime (by omega)⟩ :=
  let _ : Fact p.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  ContinuousAddMonoidHom.comp (padicSolenoidFiberEquivPadicInt p.minFac :
      solenoidFiber (fun _ ↦ p.minFac) →ₜ+ ℤ_[p.minFac])
    (sequenceSolenoidFiberDivisorHom (Nat.minFac_dvd p) (Fact.out : Nat.Prime p.minFac).one_le)

theorem padicSolenoidFiberToMinFac_def (p : ℕ) (hp : 2 ≤ p) :
    padicSolenoidFiberToMinFac p hp = let _ : Fact p.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
      ContinuousAddMonoidHom.comp (padicSolenoidFiberEquivPadicInt p.minFac :
        solenoidFiber (fun _ ↦ p.minFac) →ₜ+ ℤ_[p.minFac])
        (sequenceSolenoidFiberDivisorHom (Nat.minFac_dvd p)
          (Fact.out : Nat.Prime p.minFac).one_le) := by rfl

theorem surjective_padicSolenoidFiberToMinFac (p : ℕ) (hp : 2 ≤ p) :
    Function.Surjective (padicSolenoidFiberToMinFac p hp) := by
  let _ : Fact p.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  exact (padicSolenoidFiberEquivPadicInt p.minFac).surjective.comp
    (surjective_sequenceSolenoidFiberDivisorHom (Nat.minFac_dvd p) (by omega)
      (Fact.out : Nat.Prime p.minFac).one_le)

@[simp, grind =] theorem padicSolenoidFiberToMinFac_gen (p : ℕ) (hp : 2 ≤ p) :
    padicSolenoidFiberToMinFac p hp (solenoidFiberGen (fun _ ↦ p) fun _ ↦ by omega) = 1 := by
  let _ : Fact p.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  change padicSolenoidFiberEquivPadicInt p.minFac (sequenceSolenoidFiberDivisorHom
    (Nat.minFac_dvd p) (Fact.out : Nat.Prime p.minFac).one_le
    (solenoidFiberGen (fun _ ↦ p) fun _ ↦ by omega)) = 1
  rw [sequenceSolenoidFiberDivisorHom_gen, padicSolenoidFiberEquivPadicInt_gen]

/-- Continuous surjective projection `solenoidFiber (fun n ↦ n + 2) →ₜ+ ℤ_[p]` preserving
`Int.cast`. -/
noncomputable def adelicFiberProjPadic (p : ℕ) [Fact p.Prime] :
    solenoidFiber (fun n ↦ n + 2) →ₜ+ ℤ_[p] :=
  let _ : CompactSpace (Multiplicative ℤ_[p]) :=
    ⟨Multiplicative.ofAdd.surjective.range_eq ▸ isCompact_range (continuous_ofAdd (X := ℤ_[p]))⟩
  let liftHom := TauCeti.zHat.lift (Multiplicative.ofAdd (1 : ℤ_[p]))
  { toFun := fun x ↦ (liftHom (adelicSolenoidFiberEquivZHat x).toMul).toAdd
    map_zero' := by simp, map_add' := fun x y ↦ by simp [map_add, map_mul]
    continuous_toFun := continuous_toAdd.comp
      (liftHom.continuous.comp (continuous_toAdd.comp adelicSolenoidFiberEquivZHat.continuous)) }

@[simp, grind =] theorem adelicFiberProjPadic_gen (p : ℕ) [Fact p.Prime] :
    adelicFiberProjPadic p (solenoidFiberGen (fun n ↦ n + 2) fun n ↦ by omega) = 1 := by
  let _ : CompactSpace (Multiplicative ℤ_[p]) :=
    ⟨Multiplicative.ofAdd.surjective.range_eq ▸ isCompact_range (continuous_ofAdd (X := ℤ_[p]))⟩
  change (TauCeti.zHat.lift (Multiplicative.ofAdd (1 : ℤ_[p]))
    (adelicSolenoidFiberEquivZHat (solenoidFiberGen (fun n ↦ n + 2)
      fun n ↦ by omega)).toMul).toAdd = 1
  rw [adelicSolenoidFiberEquivZHat_gen, toMul_ofMul, TauCeti.zHat.lift_gen]; rfl

@[simp, grind =] theorem adelicFiberProjPadic_intHom (p : ℕ) [Fact p.Prime] (k : ℤ) :
    adelicFiberProjPadic p (solenoidFiberIntHom (fun n ↦ n + 2) (fun n ↦ by omega) k) = k := by
  have h : solenoidFiberIntHom (fun n ↦ n + 2) (fun n ↦ by omega) k =
      k • solenoidFiberGen (fun n ↦ n + 2) (fun n ↦ by omega) := rfl
  rw [h, map_zsmul, adelicFiberProjPadic_gen, zsmul_eq_mul, mul_one]

theorem surjective_adelicFiberProjPadic (p : ℕ) [Fact p.Prime] :
    Function.Surjective (adelicFiberProjPadic p) := by
  let _ : CompactSpace (Multiplicative ℤ_[p]) :=
    ⟨Multiplicative.ofAdd.surjective.range_eq ▸ isCompact_range (continuous_ofAdd (X := ℤ_[p]))⟩
  have hZ : DenseRange (Int.cast : ℤ → ℤ_[p]) := by
    rw [show (Int.cast : ℤ → ℤ_[p]) = (padicSolenoidFiberEquivPadicInt p) ∘
        (solenoidFiberIntHom (fun _ ↦ p) fun _ ↦ (Fact.out : Nat.Prime p).one_le) from
      funext fun k ↦ (padicSolenoidFiberEquivPadicInt_intHom p k).symm]
    exact (padicSolenoidFiberEquivPadicInt p).surjective.denseRange.comp
      (denseRange_solenoidFiberIntHom _ _) (padicSolenoidFiberEquivPadicInt p).continuous
  have hdense : DenseRange (fun k : ℤ ↦ (Multiplicative.ofAdd (1 : ℤ_[p])) ^ k) := by
    rw [show (fun k : ℤ ↦ (Multiplicative.ofAdd (1 : ℤ_[p])) ^ k) =
        Multiplicative.ofAdd ∘ (Int.cast : ℤ → ℤ_[p]) from
      funext fun k ↦ by rw [Function.comp_apply, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]]
    exact Multiplicative.ofAdd.surjective.denseRange.comp hZ (continuous_ofAdd (X := ℤ_[p]))
  have hcl : (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ_[p]))).topologicalClosure = ⊤ := by
    apply SetLike.coe_injective; rw [Subgroup.topologicalClosure_coe, Subgroup.coe_top]
    exact Dense.closure_eq (hdense.mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩))
  intro z; obtain ⟨u, hu⟩ := TauCeti.zHat.lift_surjective (Multiplicative.ofAdd (1 : ℤ_[p])) hcl
    (Multiplicative.ofAdd z)
  refine ⟨adelicSolenoidFiberEquivZHat.symm (Additive.ofMul u), ?_⟩
  change (TauCeti.zHat.lift (Multiplicative.ofAdd (1 : ℤ_[p])) (adelicSolenoidFiberEquivZHat
    (adelicSolenoidFiberEquivZHat.symm (Additive.ofMul u))).toMul).toAdd = z
  simp [hu]

end TopologicalSpace
