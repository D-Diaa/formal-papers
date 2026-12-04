/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.SpinHamiltonians
public import PaperLib.Analysis.QuantumSpin.VanHoveSubadditivity
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Thermodynamic Limit: Symmetries, Ground-State Limits, and Periodic Boundary Conditions

Thermodynamic properties of the infinite-volume free energy per site $f(\beta, h)$ and
ground-state energy per site $e_0(h)$ for quantum spin-$S$ systems on $\mathbb{Z}^d$ with
summable lattice couplings $J = (J_0, J_1, J_2)$, together with convergence of torus-periodized
free energies and ground-state energies as $\ell \to \infty$.

## Main declarations

* `QuantumSpin.tendsto_thermoLimitFreeEnergy_atTop`: zero-temperature convergence
  $f(\beta, h) \to e_0(h)$ as $\beta \to \infty$.
* `QuantumSpin.concaveOn_thermoLimitFreeEnergy`, `QuantumSpin.thermoLimitFreeEnergy_neg_field`,
  `QuantumSpin.concaveOn_thermoLimitGroundStateFreeEnergy`,
  `QuantumSpin.thermoLimitGroundStateFreeEnergy_neg_field`: concavity and evenness in $h$ of the
  thermodynamic free energy and ground-state energy.
* `QuantumSpin.tendstoUniformlyOn_periodicFreeEnergy`,
  `QuantumSpin.tendstoLocallyUniformly_periodicFreeEnergy`,
  `QuantumSpin.tendsto_periodicFreeEnergy`,
  `QuantumSpin.tendsto_periodicGroundStateFreeEnergy`: uniform, locally uniform, pointwise, and
  zero-temperature convergence of periodic-torus free energies on $\mathbb{T}_\ell^d$ to the
  thermodynamic limit as $\ell \to \infty$.
-/

public section

noncomputable section

open Complex Filter NormedSpace Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumSpin

private lemma isHermitian_coe_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  ext i j; simp [star_mul, hH.apply i j, mul_comm]

private lemma isHermitian_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : (r • H).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact isHermitian_coe_smul_real' hH r

private lemma exp_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix β β ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix β β ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hcont : Continuous φ.toRingHom :=
    (φ.toLinearEquiv.restrictScalars ℝ).continuous_of_finiteDimensional
  exact (NormedSpace.map_exp φ.toRingHom hcont A).symm

private lemma trace_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℂ) : (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i ↦ A i i)

/-! ### Zero-Temperature Limit, Concavity, and Spin-Flip Evenness -/

/-- Zero-temperature convergence of the thermodynamic free energy $f(\beta, h) \to e_0(h)$ as
$\beta \to \infty$ for summable lattice couplings. -/
theorem tendsto_thermoLimitFreeEnergy_atTop {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) (h : ℝ) :
    Tendsto (fun β : ℝ ↦ thermoLimitFreeEnergy twoS J β h)
      atTop (nhds (thermoLimitGroundStateFreeEnergy twoS J h)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := Real.log (twoS + 1 : ℝ))).div_atTop tendsto_id))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [Real.norm_eq_abs]
  exact (abs_thermoLimitFreeEnergy_sub_groundState_le twoS J hJ_sum hβ h).2

/-- Concavity of the thermodynamic free energy $h \mapsto f(\beta, h)$ on $\mathbb{R}$ for
$\beta \ge 0$ and summable lattice couplings. -/
theorem concaveOn_thermoLimitFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) {β : ℝ} (hβ : 0 ≤ β) :
    ConcaveOn ℝ Set.univ (thermoLimitFreeEnergy twoS J β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := tendsto_cubeVanHove_freeEnergy twoS J hJ_sum hβ x
  have hy := tendsto_cubeVanHove_freeEnergy twoS J hJ_sum hβ y
  have hxy := tendsto_cubeVanHove_freeEnergy twoS J hJ_sum hβ (a • x + b • y)
  refine le_of_tendsto_of_tendsto' ((hx.const_mul a).add (hy.const_mul b)) hxy fun n ↦ ?_
  simpa [smul_eq_mul] using (concaveOn_finiteFreeEnergy twoS (cubeVanHove d n) J hβ).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Evenness of the thermodynamic free energy in the magnetic field:
$f(\beta, -h) = f(\beta, h)$. -/
theorem thermoLimitFreeEnergy_neg_field {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    thermoLimitFreeEnergy twoS J β (-h) = thermoLimitFreeEnergy twoS J β h :=
  congrArg (Filter.limUnder Filter.atTop)
    (funext fun n ↦ finiteFreeEnergy_neg_field twoS (cubeVanHove d n) J β h)

/-- Concavity of the thermodynamic ground-state energy $h \mapsto e_0(h)$ on $\mathbb{R}$ for
summable lattice couplings. -/
theorem concaveOn_thermoLimitGroundStateFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) :
    ConcaveOn ℝ Set.univ (thermoLimitGroundStateFreeEnergy twoS J) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := tendsto_thermoLimitFreeEnergy_atTop twoS J hJ_sum x
  have hy := tendsto_thermoLimitFreeEnergy_atTop twoS J hJ_sum y
  have hxy := tendsto_thermoLimitFreeEnergy_atTop twoS J hJ_sum (a • x + b • y)
  refine le_of_tendsto_of_tendsto ((hx.const_mul a).add (hy.const_mul b)) hxy ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  simpa [smul_eq_mul] using (concaveOn_thermoLimitFreeEnergy twoS J hJ_sum hβ).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Evenness of the thermodynamic ground-state energy in the magnetic field:
$e_0(-h) = e_0(h)$. -/
theorem thermoLimitGroundStateFreeEnergy_neg_field {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) (h : ℝ) :
    thermoLimitGroundStateFreeEnergy twoS J (-h) = thermoLimitGroundStateFreeEnergy twoS J h :=
  tendsto_nhds_unique
    ((tendsto_thermoLimitFreeEnergy_atTop twoS J hJ_sum (-h)).congr
      fun β ↦ thermoLimitFreeEnergy_neg_field twoS J β h)
    (tendsto_thermoLimitFreeEnergy_atTop twoS J hJ_sum h)

/-! ### Convergence of Torus-Periodized Free Energies and Ground-State Energies -/

private def torusEquivBox (d n : ℕ) : TorusSite d (n + 1) ≃ boxVanHove d (n + 1) where
  toFun x := ⟨fun j ↦ (x j : ℤ), mem_boxVanHove.mpr fun j ↦
    ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (x j).isLt⟩⟩
  invFun y := fun j ↦ ⟨(y.1 j).toNat, by
    have hlo := (mem_boxVanHove.mp y.2 j).1
    have hhi := (mem_boxVanHove.mp y.2 j).2
    omega⟩
  left_inv x := funext fun j ↦ Fin.ext (Int.toNat_natCast (x j : ℕ))
  right_inv y := Subtype.ext (funext fun j ↦ Int.toNat_of_nonneg (mem_boxVanHove.mp y.2 j).1)

private lemma abs_periodicCoupling_sub_le {d n : ℕ} {J : (Fin d → ℤ) → ℝ}
    (hJ_sum : Summable J) (x y : TorusSite d (n + 1)) :
    let e := torusEquivBox d n
    |periodicCoupling d (n + 1) J (x - y) - J ((e x).1 - (e y).1)| ≤
      ∑' z : {z : Fin d → ℤ // z ≠ 0},
        |J (fun j ↦ ((e x).1 j - (e y).1 j) + ((n + 1 : ℕ) : ℤ) * z.1 j)| := by
  intro e
  let ℓ := n + 1
  have hℓ : 0 < ℓ := Nat.succ_pos n
  let q : Fin d → ℤ := fun j ↦ if (y j).val ≤ (x j).val then 0 else 1
  have hxy_mod : ∀ j : Fin d,
      (((x - y : TorusSite d ℓ) j : Fin ℓ) : ℤ) =
        (e x).1 j - (e y).1 j + (ℓ : ℤ) * q j := fun j ↦ by
    simp only [Pi.sub_apply, Fin.val_sub, e, torusEquivBox, Equiv.coe_fn_mk, q]
    have hx_lt : (x j).val < ℓ := (x j).isLt
    have hy_lt : (y j).val < ℓ := (y j).isLt
    by_cases hyx : (y j).val ≤ (x j).val
    · simp only [hyx, ↓reduceIte, mul_zero, add_zero]
      rw [show ℓ - (y j).val + (x j).val = ℓ + ((x j).val - (y j).val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hyx, ↓reduceIte, mul_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hsumm : Summable (fun z : Fin d → ℤ ↦
      J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z j)) := by
    have h0 := summable_periodicCoupling_of_summable hℓ hJ_sum (x - y)
    have hrew : (fun z : Fin d → ℤ ↦
        J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z j)) =
        fun z : Fin d → ℤ ↦
          J (fun j ↦ (((x - y : TorusSite d ℓ) j : Fin ℓ) : ℤ) + (ℓ : ℤ) * (z j - q j)) := by
      ext z; congr 1; ext j; rw [hxy_mod j]; ring
    rw [hrew]
    exact (Equiv.subRight q).summable_iff.mpr h0
  have hper_eq : periodicCoupling d ℓ J (x - y) =
      ∑' z : Fin d → ℤ, J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z j) := by
    rw [periodicCoupling_def, ← (Equiv.subRight q).tsum_eq]
    refine tsum_congr fun z ↦ congrArg J (funext fun j ↦ ?_)
    change (((x - y : TorusSite d ℓ) j : Fin ℓ) : ℤ) + (ℓ : ℤ) * (z j - q j) = _
    rw [hxy_mod j]; ring
  have hsplit0 := hsumm.tsum_eq_add_tsum_ite 0
  simp only [Pi.zero_apply, mul_zero, add_zero] at hsplit0
  rw [hper_eq, hsplit0, show ((e x).1 - (e y).1) = fun j ↦ (e x).1 j - (e y).1 j from rfl,
    add_sub_cancel_left]
  have hsumm_norm_ite : Summable (fun z : Fin d → ℤ ↦
      ‖if z = 0 then (0 : ℝ) else J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun z ↦ by split_ifs <;> simp) hsumm.abs
  refine (norm_tsum_le_tsum_norm hsumm_norm_ite).trans ?_
  have htsum_sub : (∑' z : Fin d → ℤ,
      ‖if z = 0 then (0 : ℝ) else J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z j)‖) =
      ∑' z : {z : Fin d → ℤ // z ≠ 0},
        |J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z.1 j)| := by
    rw [← tsum_subtype_eq_of_support_subset (s := {z : Fin d → ℤ | z ≠ 0}) (fun z hz ↦ by
      by_contra h0; simp only [Set.mem_ofPred_eq, ne_eq, not_not] at h0; simp [h0] at hz)]
    exact tsum_congr fun z ↦ by
      have hz : (z : Fin d → ℤ) ≠ 0 := z.2
      simp [hz]
  exact htsum_sub.le

private lemma wrapMap_inj {d n : ℕ} :
    Function.Injective (fun p : TorusSite d (n + 1) × {z : Fin d → ℤ // z ≠ 0} ↦
      fun j ↦ ((torusEquivBox d n p.1).1 j - ((n + 1 : ℕ) : ℤ) * p.2.1 j)) := by
  rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
  let ℓ := n + 1
  let e := torusEquivBox d n
  have hj_eq : ∀ j, (e y₁).1 j - (ℓ : ℤ) * z₁.1 j = (e y₂).1 j - (ℓ : ℤ) * z₂.1 j :=
    fun j ↦ congrFun h j
  have hy₁ := fun j ↦ mem_boxVanHove.mp (e y₁).2 j
  have hy₂ := fun j ↦ mem_boxVanHove.mp (e y₂).2 j
  have hz_eq : z₁ = z₂ := Subtype.ext (funext fun j ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (ℓ : ℤ) ≤ (ℓ : ℤ) * (z₂.1 j - z₁.1 j) :=
        le_mul_of_one_le_right (Int.natCast_nonneg ℓ) (by omega)
      have h2 := hj_eq j; have := hy₁ j; have := hy₂ j; nlinarith
    · have h1 : (ℓ : ℤ) ≤ (ℓ : ℤ) * (z₁.1 j - z₂.1 j) :=
        le_mul_of_one_le_right (Int.natCast_nonneg ℓ) (by omega)
      have h2 := hj_eq j; have := hy₁ j; have := hy₂ j; nlinarith)
  subst hz_eq
  have hy_eq : y₁ = y₂ := e.injective (Subtype.ext (funext fun j ↦ by have := hj_eq j; omega))
  subst hy_eq; rfl

private lemma wrapMap_notMem {d n : ℕ} (p : TorusSite d (n + 1) × {z : Fin d → ℤ // z ≠ 0}) :
    (fun j ↦ (torusEquivBox d n p.1).1 j - ((n + 1 : ℕ) : ℤ) * p.2.1 j) ∉
      boxVanHove d (n + 1) := by
  intro hmem
  have hz_ne : ∃ j : Fin d, p.2.1 j ≠ 0 := by
    by_contra h0; push Not at h0; exact p.2.2 (funext h0)
  obtain ⟨j₀, hj₀⟩ := hz_ne
  have hy_bd := mem_boxVanHove.mp (torusEquivBox d n p.1).2 j₀
  have hw_bd := mem_boxVanHove.mp hmem j₀
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  rcases lt_or_gt_of_ne hj₀ with hneg | hposz
  · have h1 : ((n + 1 : ℕ) : ℤ) * p.2.1 j₀ ≤ -((n + 1 : ℕ) : ℤ) := by nlinarith
    omega
  · have h1 : ((n + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) * p.2.1 j₀ := by nlinarith
    omega

private lemma row_abs_periodicCoupling_sub_le {d n : ℕ} {J : (Fin d → ℤ) → ℝ}
    (hJ_sum : Summable J) (F : Finset (Fin d → ℤ)) {ε : ℝ}
    (hF_disj : ∀ T : Finset (Fin d → ℤ), Disjoint F T → ∑ z ∈ T, |J z| ≤ ε)
    (x : TorusSite d (n + 1)) :
    let ℓ := n + 1
    let B := boxVanHove d ℓ
    let e := torusEquivBox d n
    ∑ y : TorusSite d ℓ, |periodicCoupling d ℓ J (x - y) - J ((e x).1 - (e y).1)| ≤
      ∑ u ∈ F, (if (e x).1 - u ∉ B then |J u| else 0) + ε := by
  intro ℓ B e
  have hℓ : 0 < ℓ := Nat.succ_pos n
  have hsumm_z : ∀ y : TorusSite d ℓ, Summable (fun z : {z : Fin d → ℤ // z ≠ 0} ↦
      |J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z.1 j)|) := fun y ↦ by
    refine hJ_sum.abs.comp_injective (fun z₁ z₂ h ↦ Subtype.ext (funext fun j ↦ ?_))
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hℓ.ne') (add_left_cancel (congrFun h j))
  let φ_map : TorusSite d ℓ × {z : Fin d → ℤ // z ≠ 0} → {w : Fin d → ℤ // w ∉ B} :=
    fun p ↦ ⟨fun j ↦ (e p.1).1 j - (ℓ : ℤ) * p.2.1 j, wrapMap_notMem p⟩
  have hφ_inj : Function.Injective φ_map := fun p₁ p₂ h ↦ wrapMap_inj (Subtype.mk.inj h)
  have hsumm_w : Summable (fun w : {w : Fin d → ℤ // w ∉ B} ↦ |J ((e x).1 - w.1)|) :=
    (hJ_sum.abs.comp_injective sub_right_injective).subtype _
  have hsumm_p : Summable (fun p : TorusSite d ℓ × {z : Fin d → ℤ // z ≠ 0} ↦
      |J (fun j ↦ ((e x).1 j - (e p.1).1 j) + (ℓ : ℤ) * p.2.1 j)|) :=
    (hsumm_w.comp_injective hφ_inj).congr fun p ↦
      congrArg (fun f ↦ |J f|) (funext fun j ↦ by simp only [φ_map, Pi.sub_apply]; ring)
  have htsum_le_w :
      (∑ y : TorusSite d ℓ, ∑' z : {z : Fin d → ℤ // z ≠ 0},
        |J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z.1 j)|) ≤
      ∑' w : {w : Fin d → ℤ // w ∉ B}, |J ((e x).1 - w.1)| := by
    rw [← (hasSum_fintype (fun y : TorusSite d ℓ ↦ ∑' z : {z : Fin d → ℤ // z ≠ 0},
      |J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z.1 j)|)).tsum_eq, ← hsumm_p.tsum_prod]
    refine hsumm_p.tsum_le_tsum_of_inj φ_map hφ_inj (fun _ _ ↦ abs_nonneg _)
      (fun p ↦ le_of_eq (congrArg (fun f ↦ |J f|)
        (funext fun j ↦ by simp only [φ_map, Pi.sub_apply]; ring))) hsumm_w
  have hsumm_w1 : Summable (fun w : {w : Fin d → ℤ // w ∉ B} ↦
      if (e x).1 - w.1 ∈ F then |J ((e x).1 - w.1)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hsumm_w
  have hsumm_w2 : Summable (fun w : {w : Fin d → ℤ // w ∉ B} ↦
      if (e x).1 - w.1 ∉ F then |J ((e x).1 - w.1)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hsumm_w
  have hsplit_w : (∑' w : {w : Fin d → ℤ // w ∉ B}, |J ((e x).1 - w.1)|) =
      (∑' w : {w : Fin d → ℤ // w ∉ B}, if (e x).1 - w.1 ∈ F then |J ((e x).1 - w.1)| else 0) +
      (∑' w : {w : Fin d → ℤ // w ∉ B},
        if (e x).1 - w.1 ∉ F then |J ((e x).1 - w.1)| else 0) := by
    rw [← hsumm_w1.tsum_add hsumm_w2]
    exact tsum_congr fun w ↦ by by_cases hw : (e x).1 - w.1 ∈ F <;> simp [hw]
  let ψ : {w : Fin d → ℤ // w ∉ B} → (Fin d → ℤ) := fun w ↦ (e x).1 - w.1
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ Subtype.ext (sub_right_injective h)
  have hw1 : (∑' w : {w : Fin d → ℤ // w ∉ B},
      if (e x).1 - w.1 ∈ F then |J ((e x).1 - w.1)| else 0) ≤
      ∑ u ∈ F, (if (e x).1 - u ∉ B then |J u| else 0) := by
    let g₁ : (Fin d → ℤ) → ℝ := fun u ↦ if (e x).1 - u ∉ B ∧ u ∈ F then |J u| else 0
    have hg₁_summ : Summable g₁ := summable_of_ne_finset_zero (s := F) fun u hu ↦ by
      simp [g₁, hu]
    have htsum_eq : ∑' u, g₁ u = ∑ u ∈ F, (if (e x).1 - u ∉ B then |J u| else 0) := by
      rw [tsum_eq_sum (s := F) fun u hu ↦ by simp [g₁, hu]]
      exact Finset.sum_congr rfl fun u hu ↦ by simp [g₁, hu]
    rw [← htsum_eq]
    refine hsumm_w1.tsum_le_tsum_of_inj ψ hψ_inj (fun _ _ ↦ by positivity)
      (fun w ↦ le_of_eq ?_) hg₁_summ
    have hsub : (e x).1 - ψ w = w.1 := sub_sub_cancel _ _
    simp [g₁, ψ, hsub, w.2]
  have hw2 : (∑' w : {w : Fin d → ℤ // w ∉ B},
      if (e x).1 - w.1 ∉ F then |J ((e x).1 - w.1)| else 0) ≤ ε := by
    let g₂ : (Fin d → ℤ) → ℝ := fun u ↦ if u ∉ F then |J u| else 0
    have hg₂_summ : Summable g₂ := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun u ↦ by by_cases hu : u ∈ F <;> simp [g₂, hu]) hJ_sum.abs
    have htsum_le : (∑' w : {w : Fin d → ℤ // w ∉ B},
        if (e x).1 - w.1 ∉ F then |J ((e x).1 - w.1)| else 0) ≤ ∑' u, g₂ u :=
      hsumm_w2.tsum_le_tsum_of_inj ψ hψ_inj (fun _ _ ↦ by positivity)
        (fun _ ↦ le_of_eq rfl) hg₂_summ
    have hg₂_le : ∑' u, g₂ u ≤ ε := by
      refine le_of_tendsto hg₂_summ.hasSum (Eventually.of_forall fun T ↦ ?_)
      have hT_eq : ∑ u ∈ T, g₂ u = ∑ u ∈ T \ F, |J u| := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext u; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl
      rw [hT_eq]
      exact hF_disj (T \ F) disjoint_sdiff_self_right
    exact htsum_le.trans hg₂_le
  calc ∑ y : TorusSite d ℓ, |periodicCoupling d ℓ J (x - y) - J ((e x).1 - (e y).1)|
      ≤ ∑ y : TorusSite d ℓ, ∑' z : {z : Fin d → ℤ // z ≠ 0},
          |J (fun j ↦ ((e x).1 j - (e y).1 j) + (ℓ : ℤ) * z.1 j)| :=
        Finset.sum_le_sum fun y _ ↦ abs_periodicCoupling_sub_le hJ_sum x y
    _ ≤ ∑' w : {w : Fin d → ℤ // w ∉ B}, |J ((e x).1 - w.1)| := htsum_le_w
    _ ≤ ∑ u ∈ F, (if (e x).1 - u ∉ B then |J u| else 0) + ε := by linarith

private lemma sum_abs_periodicCoupling_sub_le {d n : ℕ}
    {J : Fin 3 → (Fin d → ℤ) → ℝ} (hJ_sum : ∀ k, Summable (J k))
    (F : Finset (Fin d → ℤ)) {C ε : ℝ}
    (hF_disj : ∀ (k : Fin 3) (T : Finset (Fin d → ℤ)), Disjoint F T → ∑ z ∈ T, |J k z| ≤ ε / 2)
    (hF_bd : ∀ (B Λ : Finset (Fin d → ℤ)) (k : Fin 3), ∑ x ∈ B, ∑ y ∈ Λ \ B, |J k (x - y)| ≤
      C * ((vanHoveBoundary B).card : ℝ) + (ε / 2) * (B.card : ℝ))
    (k : Fin 3) :
    let ℓ := n + 1
    let B := boxVanHove d ℓ
    let e := torusEquivBox d n
    ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
      |periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1)| ≤
      C * ((vanHoveBoundary B).card : ℝ) + ε * (B.card : ℝ) := by
  intro ℓ B e
  let Λ' : Finset (Fin d → ℤ) := B ∪ F.biUnion (fun u ↦ B.image (fun p ↦ p - u))
  have hsum1 : ∑ x : TorusSite d ℓ, ∑ u ∈ F, (if (e x).1 - u ∉ B then |J k u| else 0) ≤
      C * ((vanHoveBoundary B).card : ℝ) + (ε / 2) * (B.card : ℝ) := by
    rw [e.sum_comp (fun x : B ↦ ∑ u ∈ F, if x.1 - u ∉ B then |J k u| else 0),
      Finset.sum_coe_sort B (fun x ↦ ∑ u ∈ F, if x - u ∉ B then |J k u| else 0)]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (hF_bd B Λ' k)
    have himg : (F.filter (fun u ↦ x - u ∉ B)).image (fun u ↦ x - u) ⊆ Λ' \ B := by
      intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨huF, hxu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, huF, Finset.mem_image_of_mem _ hx⟩), hxu⟩
    have hsub_eq : ∑ u ∈ F.filter (fun u ↦ x - u ∉ B), |J k u| =
        ∑ y ∈ (F.filter (fun u ↦ x - u ∉ B)).image (fun u ↦ x - u), |J k (x - y)| := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_right_injective h)]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [sub_sub_cancel]
    rw [← Finset.sum_filter, hsub_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ abs_nonneg _
  calc ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        |periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1)|
      ≤ ∑ x : TorusSite d ℓ, (∑ u ∈ F, (if (e x).1 - u ∉ B then |J k u| else 0) + ε / 2) :=
        Finset.sum_le_sum fun x _ ↦ row_abs_periodicCoupling_sub_le (hJ_sum k) F (hF_disj k) x
    _ = (∑ x : TorusSite d ℓ, ∑ u ∈ F, (if (e x).1 - u ∉ B then |J k u| else 0)) +
          (ε / 2) * (B.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_congr e,
          Fintype.card_coe, nsmul_eq_mul, mul_comm]
    _ ≤ C * ((vanHoveBoundary B).card : ℝ) + ε * (B.card : ℝ) := by linarith

private def boxPiEquiv (d n twoS : ℕ) :
    (TorusSite d (n + 1) → Fin (twoS + 1)) ≃ (boxVanHove d (n + 1) → Fin (twoS + 1)) :=
  Equiv.piCongrLeft (fun _ ↦ Fin (twoS + 1)) (torusEquivBox d n)

private lemma periodicPartition_eq_reindex {d n : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    periodicPartition twoS (n + 1) J β h =
      gibbsPartition (β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
        (periodicSpinHamiltonian twoS (n + 1) J h)) := by
  rw [periodicPartition_def, gibbsPartition_def, gibbsPartition_def]
  have hβH : -(β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
        (periodicSpinHamiltonian twoS (n + 1) J h)) =
      Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
        (-(β • periodicSpinHamiltonian twoS (n + 1) J h)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change _ = (Matrix.reindexAlgEquiv ℂ ℂ (boxPiEquiv d n twoS))
      (-((β : ℂ) • periodicSpinHamiltonian twoS (n + 1) J h))
    rw [map_neg, map_smul]; rfl
  rw [hβH, exp_reindex, trace_reindex]

private lemma reindex_periodicSpinHamiltonian_sub {d n : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
        (periodicSpinHamiltonian twoS (n + 1) J h) -
      spinHamiltonian twoS (boxVanHove d (n + 1)) J h =
      -(∑ k : Fin 3, ∑ x : TorusSite d (n + 1), ∑ y : TorusSite d (n + 1),
        ((periodicCoupling d (n + 1) (J k) (x - y) -
          J k ((torusEquivBox d n x).1 - (torusEquivBox d n y).1) : ℝ) : ℂ) •
          (siteOp (twoS + 1) (torusEquivBox d n x) (spinOp twoS k) *
            siteOp (twoS + 1) (torusEquivBox d n y) (spinOp twoS k))) := by
  let ℓ := n + 1
  let B := boxVanHove d ℓ
  let e := torusEquivBox d n
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (boxPiEquiv d n twoS)
  have hreidx : ∀ (x : TorusSite d ℓ) (k : Fin 3),
      Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
        (siteOp (twoS + 1) x (spinOp twoS k)) = siteOp (twoS + 1) (e x) (spinOp twoS k) :=
    fun x k ↦ reindex_siteOp (twoS + 1) e x (spinOp twoS k)
  have hper : φ (periodicSpinHamiltonian twoS ℓ J h) =
      -(∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        (periodicCoupling d ℓ (J k) (x - y) : ℂ) •
          (siteOp (twoS + 1) (e x) (spinOp twoS k) *
            siteOp (twoS + 1) (e y) (spinOp twoS k))) -
      (h : ℂ) • ∑ x : TorusSite d ℓ, siteOp (twoS + 1) (e x) (spinOp twoS 2) := by
    dsimp only [φ]
    rw [periodicSpinHamiltonian_def]
    simp only [map_sub, map_neg, map_smul, map_sum, map_mul, Matrix.coe_reindexAlgEquiv, hreidx]
  have hbox : spinHamiltonian twoS B J h =
      -(∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        (J k ((e x).1 - (e y).1) : ℂ) •
          (siteOp (twoS + 1) (e x) (spinOp twoS k) *
            siteOp (twoS + 1) (e y) (spinOp twoS k))) -
      (h : ℂ) • ∑ x : TorusSite d ℓ, siteOp (twoS + 1) (e x) (spinOp twoS 2) := by
    rw [spinHamiltonian_def]
    have hs1 : ∀ k : Fin 3,
        (∑ x : B, ∑ y : B, (J k (x.1 - y.1) : ℂ) •
          (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) =
        ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ, (J k ((e x).1 - (e y).1) : ℂ) •
          (siteOp (twoS + 1) (e x) (spinOp twoS k) *
            siteOp (twoS + 1) (e y) (spinOp twoS k)) := fun k ↦ by
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    have hs2 : (∑ x : B, siteOp (twoS + 1) x (spinOp twoS 2)) =
        ∑ x : TorusSite d ℓ, siteOp (twoS + 1) (e x) (spinOp twoS 2) :=
      (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    simp_rw [hs1, hs2]
  change φ (periodicSpinHamiltonian twoS ℓ J h) - spinHamiltonian twoS B J h = _
  rw [hper, hbox, sub_sub_sub_cancel_right, neg_sub_neg, ← neg_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← sub_smul, Complex.ofReal_sub]

private lemma norm_reindex_periodicSpinHamiltonian_sub_le {d n : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (F : Finset (Fin d → ℤ)) {C ε : ℝ}
    (hF_disj : ∀ (k : Fin 3) (T : Finset (Fin d → ℤ)), Disjoint F T → ∑ z ∈ T, |J k z| ≤ ε / 2)
    (hF_bd : ∀ (B Λ : Finset (Fin d → ℤ)) (k : Fin 3), ∑ x ∈ B, ∑ y ∈ Λ \ B, |J k (x - y)| ≤
      C * ((vanHoveBoundary B).card : ℝ) + (ε / 2) * (B.card : ℝ))
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    ‖β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
          (periodicSpinHamiltonian twoS (n + 1) J h) -
        β • spinHamiltonian twoS (boxVanHove d (n + 1)) J h‖ ≤
      β * ((boxVanHove d (n + 1)).card : ℝ) *
        (spinVal twoS ^ 2 *
          (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
            ((boxVanHove d (n + 1)).card : ℝ)) + 3 * ε)) := by
  let ℓ := n + 1
  let B := boxVanHove d ℓ
  let e := torusEquivBox d n
  rw [← smul_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg hβ.le, reindex_periodicSpinHamiltonian_sub, norm_neg, mul_assoc β (B.card : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  have hsum_norm : ‖∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        ((periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1) : ℝ) : ℂ) •
          (siteOp (twoS + 1) (e x) (spinOp twoS k) *
            siteOp (twoS + 1) (e y) (spinOp twoS k))‖ ≤
      spinVal twoS ^ 2 * ∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        |periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1)| := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_siteOp_spinOp_le twoS (e x) k)
      (norm_siteOp_spinOp_le twoS (e y) k) (norm_nonneg _) (spinVal_nonneg twoS))
  have hk3 : (∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        |periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1)|) ≤
      3 * (C * ((vanHoveBoundary B).card : ℝ) + ε * (B.card : ℝ)) := by
    refine (Finset.sum_le_sum fun k _ ↦
      sum_abs_periodicCoupling_sub_le hJ_sum F hF_disj hF_bd k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by dsimp only [B]; rw [card_boxVanHove]; positivity
  calc ‖∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
          ((periodicCoupling d ℓ (J k) (x - y) - J k ((e x).1 - (e y).1) : ℝ) : ℂ) •
            (siteOp (twoS + 1) (e x) (spinOp twoS k) *
              siteOp (twoS + 1) (e y) (spinOp twoS k))‖
      ≤ spinVal twoS ^ 2 * (3 * (C * ((vanHoveBoundary B).card : ℝ) + ε * (B.card : ℝ))) :=
        hsum_norm.trans (mul_le_mul_of_nonneg_left hk3 (sq_nonneg _))
    _ = (B.card : ℝ) * (spinVal twoS ^ 2 *
          (3 * C * (((vanHoveBoundary B).card : ℝ) / (B.card : ℝ)) + 3 * ε)) := by
        field_simp [hB_pos.ne']

private lemma abs_log_gibbsPartition_reindex_sub_le {d : ℕ} (n twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (F : Finset (Fin d → ℤ)) {C ε : ℝ}
    (hF_disj : ∀ (k : Fin 3) (T : Finset (Fin d → ℤ)), Disjoint F T → ∑ z ∈ T, |J k z| ≤ ε / 2)
    (hF_bd : ∀ (B Λ : Finset (Fin d → ℤ)) (k : Fin 3), ∑ x ∈ B, ∑ y ∈ Λ \ B, |J k (x - y)| ≤
      C * ((vanHoveBoundary B).card : ℝ) + (ε / 2) * (B.card : ℝ))
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    |Real.log (gibbsPartition (β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
          (periodicSpinHamiltonian twoS (n + 1) J h))) -
        Real.log (gibbsPartition (β • spinHamiltonian twoS (boxVanHove d (n + 1)) J h))| ≤
      β * ((boxVanHove d (n + 1)).card : ℝ) *
        (spinVal twoS ^ 2 *
          (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
            ((boxVanHove d (n + 1)).card : ℝ)) + 3 * ε)) := by
  have hB_nonempty : Nonempty (boxVanHove d (n + 1) → Fin (twoS + 1)) := ⟨fun _ ↦ 0⟩
  have hH_per' : (Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
      (periodicSpinHamiltonian twoS (n + 1) J h)).IsHermitian := by
    rw [Matrix.reindex_apply]
    exact (isHermitian_periodicSpinHamiltonian twoS (n + 1) J h).submatrix
      (boxPiEquiv d n twoS).symm
  exact (abs_log_gibbsPartition_sub_le (isHermitian_smul_real' hH_per' β)
    (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS (boxVanHove d (n + 1)) J h) β)).trans
    (norm_reindex_periodicSpinHamiltonian_sub_le twoS J hJ_sum F hF_disj hF_bd hβ h)

private lemma abs_periodicFreeEnergy_sub_box_le {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {β : ℝ}, 0 < β → ∀ h : ℝ,
      |periodicFreeEnergy twoS (n + 1) J β h -
        finiteFreeEnergy twoS (boxVanHove d (n + 1)) J β h| ≤
        spinVal twoS ^ 2 * (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
          ((boxVanHove d (n + 1)).card : ℝ)) + 3 * ε) := by
  obtain ⟨F, C, hC_nn, hF_disj, hF_bd⟩ :=
    exists_coupling_boundary_const hJ_sum (by positivity : 0 < ε / 2)
  refine ⟨C, hC_nn, fun n β hβ h ↦ ?_⟩
  have hB_card : ((boxVanHove d (n + 1)).card : ℝ) = (((n + 1) ^ d : ℕ) : ℝ) := by
    rw [card_boxVanHove]
  have hB_pos : (0 : ℝ) < ((boxVanHove d (n + 1)).card : ℝ) := by rw [card_boxVanHove]; positivity
  have hβB_pos : 0 < β * ((boxVanHove d (n + 1)).card : ℝ) := mul_pos hβ hB_pos
  have hlog := abs_log_gibbsPartition_reindex_sub_le n twoS J hJ_sum F hF_disj hF_bd hβ h
  rw [periodicFreeEnergy_def, finiteFreeEnergy_def, ← hB_card,
    periodicPartition_eq_reindex twoS J β h, spinPartition_def]
  have hrew :
      -(Real.log (gibbsPartition (β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
          (periodicSpinHamiltonian twoS (n + 1) J h)))) /
          (β * ((boxVanHove d (n + 1)).card : ℝ)) -
        -(Real.log (gibbsPartition (β • spinHamiltonian twoS (boxVanHove d (n + 1)) J h))) /
          (β * ((boxVanHove d (n + 1)).card : ℝ)) =
      -(Real.log (gibbsPartition (β • Matrix.reindex (boxPiEquiv d n twoS) (boxPiEquiv d n twoS)
          (periodicSpinHamiltonian twoS (n + 1) J h))) -
        Real.log (gibbsPartition (β • spinHamiltonian twoS (boxVanHove d (n + 1)) J h))) /
        (β * ((boxVanHove d (n + 1)).card : ℝ)) := by
    ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hβB_pos, div_le_iff₀ hβB_pos]
  exact hlog.trans_eq (mul_comm _ _)

/-- Uniform convergence of torus-periodized free energies $f_\ell^{\mathrm{per}}(\beta, h)$ to the
thermodynamic limit $f(\beta, h)$ on $[\beta_0, \infty) \times [-M, M]$ as $\ell \to \infty$, for
$\beta_0 > 0$, $M \ge 0$, and summable lattice couplings. -/
theorem tendstoUniformlyOn_periodicFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    {β₀ M : ℝ} (hβ₀ : 0 < β₀) (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun ℓ (p : ℝ × ℝ) ↦ periodicFreeEnergy twoS ℓ J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2)
      atTop (Set.Ici β₀ ×ˢ Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let S2 : ℝ := spinVal twoS ^ 2 + 1
  have hS2 : 0 < S2 := by positivity
  obtain ⟨C, hC_nn, hper_box⟩ :=
    abs_periodicFreeEnergy_sub_box_le twoS J hJ_sum (by positivity : 0 < ε / (6 * S2))
  have hbox_ne : ∀ n : ℕ, (boxVanHove d (n + 1)).Nonempty := fun n ↦
    ⟨0, mem_boxVanHove.mpr fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr (Nat.succ_pos n)⟩⟩
  have hbox_unif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_finiteFreeEnergy_of_folner twoS J hJ_sum (fun n ↦ boxVanHove d (n + 1))
      hbox_ne (tendsto_boundary_boxVanHove d) hβ₀ hM) (ε / 3) (by positivity)
  have hlim_bd : Tendsto (fun n : ℕ ↦
      spinVal twoS ^ 2 * (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
        ((boxVanHove d (n + 1)).card : ℝ)))) atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_boundary_boxVanHove d).const_mul (3 * C)).const_mul
      (spinVal twoS ^ 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_bd.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbox_unif
  refine eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun ℓ hℓ p hp ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hn1 : N₁ ≤ n := by omega
  have hn2 : N₂ ≤ n := by omega
  obtain ⟨hp1, _⟩ := Set.mem_prod.mp hp
  have hβ_pos : 0 < p.1 := lt_of_lt_of_le hβ₀ hp1
  have h1 := hper_box n hβ_pos p.2
  have h2 := Real.dist_eq _ _ ▸ hN₂ n hn2 p hp
  have hbd_lt : spinVal twoS ^ 2 * (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
      ((boxVanHove d (n + 1)).card : ℝ))) < ε / 6 := by
    have hd := Metric.mem_ball.mp (hN₁ n hn1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hS_le : spinVal twoS ^ 2 / S2 ≤ 1 := by rw [div_le_one hS2]; simp [S2]
  have heps : spinVal twoS ^ 2 * (3 * (ε / (6 * S2))) ≤ ε / 2 := by
    calc spinVal twoS ^ 2 * (3 * (ε / (6 * S2)))
        = (ε / 2) * (spinVal twoS ^ 2 / S2) := by field_simp [hS2.ne']; ring
      _ ≤ (ε / 2) * 1 := by gcongr
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq, abs_sub_comm]
  rw [abs_sub_comm] at h2
  have htri := abs_sub_le (periodicFreeEnergy twoS (n + 1) J p.1 p.2)
    (finiteFreeEnergy twoS (boxVanHove d (n + 1)) J p.1 p.2) (thermoLimitFreeEnergy twoS J p.1 p.2)
  have h1' : |periodicFreeEnergy twoS (n + 1) J p.1 p.2 -
      finiteFreeEnergy twoS (boxVanHove d (n + 1)) J p.1 p.2| < 2 * (ε / 3) := by
    have hsplit_bd : spinVal twoS ^ 2 * (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card :
        ℝ) / ((boxVanHove d (n + 1)).card : ℝ)) + 3 * (ε / (6 * S2))) =
      spinVal twoS ^ 2 * (3 * C * (((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
        ((boxVanHove d (n + 1)).card : ℝ))) + spinVal twoS ^ 2 * (3 * (ε / (6 * S2))) := by
      ring
    linarith
  change |periodicFreeEnergy twoS (n + 1) J p.1 p.2 - thermoLimitFreeEnergy twoS J p.1 p.2| < ε
  linarith

/-- Locally uniform convergence of torus-periodized free energies $f_\ell^{\mathrm{per}}(\beta, h)$
to $f(\beta, h)$ on $(0, \infty) \times \mathbb{R}$ as $\ell \to \infty$. -/
theorem tendstoLocallyUniformly_periodicFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) :
    TendstoLocallyUniformlyOn
      (fun ℓ (p : ℝ × ℝ) ↦ periodicFreeEnergy twoS ℓ J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2)
      atTop (Set.Ioi 0 ×ˢ Set.univ) := by
  let S : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Ioi ((1 : ℝ) / ((k : ℝ) + 1)) ×ˢ Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)
  have hS_loc : ∀ k, TendstoLocallyUniformlyOn
      (fun ℓ (p : ℝ × ℝ) ↦ periodicFreeEnergy twoS ℓ J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2) atTop (S k) := fun k ↦
    ((tendstoUniformlyOn_periodicFreeEnergy twoS J hJ_sum
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).mono
      (Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioo_subset_Icc_self)).tendstoLocallyUniformlyOn
  have hsub : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, S k := by
    rintro ⟨β, h⟩ ⟨hβ, _⟩
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hβ; obtain ⟨k₂, hk₂⟩ := exists_nat_gt |h|
    refine Set.mem_iUnion.mpr ⟨max k₁ k₂, Set.mem_prod.mpr
      ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_left k₁ k₂))) hk₁,
       abs_lt.mp (hk₂.trans_le
        (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _)))⟩⟩
  exact (tendstoLocallyUniformlyOn_iUnion (fun _ ↦ isOpen_Ioi.prod isOpen_Ioo) hS_loc).mono hsub

/-- Pointwise convergence of torus-periodized free energies $f_\ell^{\mathrm{per}}(\beta, h) \to
f(\beta, h)$ as $\ell \to \infty$ for all $\beta \ge 0$, $h \in \mathbb{R}$, and summable
lattice couplings. -/
theorem tendsto_periodicFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ periodicFreeEnergy twoS ℓ J β h)
      atTop (nhds (thermoLimitFreeEnergy twoS J β h)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hlim0 : thermoLimitFreeEnergy twoS J 0 h = 0 := by
      rw [thermoLimitFreeEnergy_def]; simp_rw [finiteFreeEnergy_zero_beta]
      exact tendsto_const_nhds.limUnder_eq
    simp [periodicFreeEnergy_zero_beta, hlim0]
  · have hu := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_periodicFreeEnergy twoS J hJ_sum hβpos (abs_nonneg h))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu ε hε)
    exact ⟨N, fun ℓ hℓ ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using hN ℓ hℓ (β, h) ⟨le_rfl, abs_le.mp le_rfl⟩⟩

/-- Convergence of torus-periodized ground-state energies $e_{0, \ell}^{\mathrm{per}}(h) \to e_0(h)$
as $\ell \to \infty$ for summable lattice couplings. -/
theorem tendsto_periodicGroundStateFreeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) (h : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ periodicGroundStateFreeEnergy twoS ℓ J h)
      atTop (nhds (thermoLimitGroundStateFreeEnergy twoS J h)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let β : ℝ := (3 * Real.log (twoS + 1 : ℝ) + 1) / ε
  have hlog : 0 ≤ Real.log (twoS + 1 : ℝ) := Real.log_nonneg (by linarith)
  have hβ : 0 < β := by positivity
  have hlog_bd : Real.log (twoS + 1 : ℝ) / β ≤ ε / 3 := by
    rw [div_le_iff₀ hβ]
    calc Real.log (twoS + 1 : ℝ) ≤ Real.log (twoS + 1 : ℝ) + 1 / 3 := by linarith
      _ = (ε / 3) * β := by dsimp only [β]; field_simp
  have hlim_bd := (abs_thermoLimitFreeEnergy_sub_groundState_le twoS J hJ_sum hβ h).2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_periodicFreeEnergy twoS J hJ_sum hβ.le h) (ε / 3) (by positivity)
  refine ⟨max N 1, fun ℓ hℓ ↦ ?_⟩
  have h1 := abs_periodicFreeEnergy_sub_groundState_le (by omega : 0 < ℓ) twoS J hβ h
  rw [abs_sub_comm] at h1
  have h2 := Real.dist_eq _ _ ▸ hN ℓ (le_trans (le_max_left _ _) hℓ)
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (periodicGroundStateFreeEnergy twoS ℓ J h)
    (periodicFreeEnergy twoS ℓ J β h) (thermoLimitGroundStateFreeEnergy twoS J h)
  have htri2 := abs_sub_le (periodicFreeEnergy twoS ℓ J β h)
    (thermoLimitFreeEnergy twoS J β h) (thermoLimitGroundStateFreeEnergy twoS J h)
  linarith

end QuantumSpin
