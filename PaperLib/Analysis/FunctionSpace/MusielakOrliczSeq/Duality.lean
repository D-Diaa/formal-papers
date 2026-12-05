/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Duality of Musielak–Orlicz Sequence Spaces and Weak Convergence of the Canonical Basis

Legendre–Fenchel duality for Musielak–Orlicz modular sequence spaces over `RCLike` scalar fields,
the generalized Hölder inequality, the representation `(h_Φ)' ≃ ℓ_{Φ*}`, and the `c₀` /
`liminf > 0` characterization of weak convergence to zero of the canonical basis.

## Main definitions

* `PaperLib.MusielakOrliczSeq.conjugateFamily`: indexwise family of Legendre–Fenchel conjugates of
  nice Orlicz functions.
* `PaperLib.MusielakOrliczSeq.linearDualPairingCLM`, `PaperLib.MusielakOrliczSeq.dualPairingCLM`:
  continuous linear and conjugate-linear duality pairings from `ℓ_{Φ*}` into `(h_Φ)'`.
* `PaperLib.MusielakOrliczSeq.strongDualToLargeConjugateCLM`,
  `PaperLib.MusielakOrliczSeq.largeConjugateToStrongDualCLM`,
  `PaperLib.MusielakOrliczSeq.strongDualEquivLargeConjugate`: topological linear isomorphism
  `StrongDual 𝕜 (SmallModularSeq Φ 𝕜) ≃L[𝕜] LargeModularSeq (conjugateFamily Φ hΦ) 𝕜`.

## Main results

* `PaperLib.MusielakOrliczSeq.summable_norm_mul`, `PaperLib.MusielakOrliczSeq.tsum_norm_mul_le`,
  `PaperLib.MusielakOrliczSeq.summable_mul`, `PaperLib.MusielakOrliczSeq.summable_norm_star_mul`,
  `PaperLib.MusielakOrliczSeq.tsum_norm_star_mul_le`,
  `PaperLib.MusielakOrliczSeq.summable_star_mul`: generalized Young / Hölder summability and norm
  bounds for `ℓ_Φ` and `ℓ_{Φ*}`.
* `PaperLib.MusielakOrliczSeq.memLargeModularSeq_and_luxemburgNorm_le_of_strongDual`,
  `PaperLib.MusielakOrliczSeq.norm_dualPairingCLM_le`,
  `PaperLib.MusielakOrliczSeq.norm_le_norm_dualPairingCLM`,
  `PaperLib.MusielakOrliczSeq.dualPairingCLM_bijective`: dual representation norm bounds and
  bijectivity of the duality pairing.
* `PaperLib.MusielakOrliczSeq.liminf_ofReal_pos_iff_exists_eventually_le`,
  `PaperLib.MusielakOrliczSeq.forall_memLargeModularSeq_tendsto_zero_iff`,
  `PaperLib.MusielakOrliczSeq.forall_memLargeModularSeq_tendsto_zero_iff_liminf_pos`,
  `PaperLib.MusielakOrliczSeq.tendsto_weak_zero_single_iff_largeConjugate_subset_c0`,
  `PaperLib.MusielakOrliczSeq.tendsto_weak_zero_single_iff`,
  `PaperLib.MusielakOrliczSeq.tendsto_weak_zero_single_iff_liminf_pos`: characterizations of
  `ℓ_Ψ ⊆ c₀` and weak convergence to zero of `SmallModularSeq.single`.
* `PaperLib.MusielakOrliczSeq.eventually_norm_single_le_of_liminf_conjugate_pos`,
  `PaperLib.MusielakOrliczSeq.isCompactOperator_tendsto_zero_of_weak_tendsto_zero`: eventual norm
  boundedness of canonical basis vectors and weak-to-strong convergence to zero under compact
  linear operators.
* `PaperLib.MusielakOrliczSeq.tendsto_weak_zero_single_const`,
  `PaperLib.MusielakOrliczSeq.tendsto_weak_zero_single_power_two_int_complex`,
  `PaperLib.MusielakOrliczSeq.not_forall_liminf_conjugate_pos_weighted_power_two_int`: weak null
  convergence for constant nice Orlicz families and positive/negative examples on `ι = ℤ`.

## References

* [J. Musielak, *Orlicz Spaces and Modular Spaces*, Springer, 1983, doi:10.1007/bfb0072210]
* [J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  doi:10.1007/978-3-642-66557-8]
* [J. Y. T. Woo, *On modular sequence spaces*, Studia Mathematica 48 (1973), no. 3, 271–289,
  doi:10.4064/sm-48-3-271-289]
* [A. Kamińska, *Uniform rotundity of Musielak-Orlicz sequence spaces*, Journal of Approximation
  Theory 47 (1986), no. 4, 302–322, doi:10.1016/0021-9045(86)90020-1]
* [E. Katirtzoglou, *Type and Cotype of Musielak–Orlicz Sequence Spaces*, Journal of Mathematical
  Analysis and Applications 226 (1998), no. 2, 431–455, doi:10.1006/jmaa.1998.6089]
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MusielakOrliczSeq

/-! ### Family of Legendre–Fenchel Conjugates -/

section ConjugateFamily

variable {ι : Type*}

/-- The indexwise Legendre–Fenchel conjugate family `m ↦ (Φ m).conjugate (hΦ m)` associated with a
family of nice Orlicz functions `Φ : ι → OrliczFun`. -/
@[expose]
def conjugateFamily (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) : ι → OrliczFun :=
  fun m ↦ (Φ m).conjugate (hΦ m)

/-- Definitional unfolding of `PaperLib.MusielakOrliczSeq.conjugateFamily`. -/
theorem conjugateFamily_def (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    conjugateFamily Φ hΦ = fun m ↦ (Φ m).conjugate (hΦ m) := rfl

@[simp, grind =]
theorem conjugateFamily_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) (m : ι) :
    conjugateFamily Φ hΦ m = (Φ m).conjugate (hΦ m) := rfl

/-- Every member of `conjugateFamily Φ hΦ` is again a nice Orlicz function. -/
theorem isNice_conjugateFamily (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) (m : ι) :
    (conjugateFamily Φ hΦ m).IsNice := (Φ m).isNice_conjugate (hΦ m)

end ConjugateFamily

/-! ### Generalized Hölder Inequality and Duality `(h_Φ)' ≃ ℓ_{Φ*}` -/

section HolderAndDuality

variable {ι 𝕜 : Type*} [RCLike 𝕜]

private lemma norm_inv_real_smul_eq {ρ : ℝ} (hρ : 0 < ρ) (x : 𝕜) :
    ‖(ρ⁻¹ : ℝ) • x‖ = ‖x‖ / ρ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_eq_div]

private lemma summable_and_tsum_le_two_of_ne_zero {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    {p : LargeModularSeq Φ 𝕜} (hp0 : p ≠ 0)
    {q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜} (hq0 : q ≠ 0) :
    Summable (fun m ↦ (‖p m‖ / ‖p‖) * (‖q m‖ / ‖q‖)) ∧
      ∑' m, (‖p m‖ / ‖p‖) * (‖q m‖ / ‖q‖) ≤ 2 := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hp_mod := (seqModular_le_one_iff Φ _).1 (LargeModularSeq.seqModular_div_norm_le_one hp0)
  have hq_mod := (seqModular_le_one_iff (conjugateFamily Φ hΦ) _).1
    (LargeModularSeq.seqModular_div_norm_le_one hq0)
  have hsum_add := hp_mod.1.add hq_mod.1
  have hterm : ∀ m, (‖p m‖ / ‖p‖) * (‖q m‖ / ‖q‖) ≤
      Φ m ‖(‖p‖⁻¹ : ℝ) • p m‖ + conjugateFamily Φ hΦ m ‖(‖q‖⁻¹ : ℝ) • q m‖ := fun m ↦ by
    rw [norm_inv_real_smul_eq hp_pos, norm_inv_real_smul_eq hq_pos, conjugateFamily_apply,
      OrliczFun.conjugate_apply]
    exact (Φ m).mul_le_add_conjugateVal (hΦ m) (div_nonneg (norm_nonneg _) hp_pos.le) _
  have hsum_div := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum_add
  have hle := Summable.tsum_le_tsum hterm hsum_div hsum_add
  rw [Summable.tsum_add hp_mod.1 hq_mod.1] at hle
  exact ⟨hsum_div, by linarith [hp_mod.2, hq_mod.2]⟩

/-- Coordinatewise norms of `m ↦ q m * p m` are summable for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`. -/
theorem summable_norm_mul {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    Summable fun m ↦ ‖q m * p m‖ := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  refine ((summable_and_tsum_le_two_of_ne_zero hΦ hp0 hq0).1.mul_left (‖p‖ * ‖q‖)).congr fun m ↦ ?_
  rw [norm_mul]; field_simp [hp_pos.ne', hq_pos.ne']

/-- **Generalized Hölder inequality** (linear form): for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`,
`∑' m, ‖q m * p m‖ ≤ 2 * ‖p‖ * ‖q‖`. -/
theorem tsum_norm_mul_le {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ∑' m, ‖q m * p m‖ ≤ 2 * ‖p‖ * ‖q‖ := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  obtain ⟨_, htsum_div⟩ := summable_and_tsum_le_two_of_ne_zero hΦ hp0 hq0
  have heq : (∑' m, ‖q m * p m‖) = (‖p‖ * ‖q‖) * ∑' m, (‖p m‖ / ‖p‖) * (‖q m‖ / ‖q‖) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [norm_mul]; field_simp [hp_pos.ne', hq_pos.ne']
  rw [heq]
  nlinarith [mul_nonneg hp_pos.le hq_pos.le]

/-- Summability of `m ↦ q m * p m` in `𝕜` for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`. -/
theorem summable_mul {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    Summable fun m ↦ q m * p m :=
  (summable_norm_mul hΦ p q).of_norm

/-- Coordinatewise norms of `m ↦ star (q m) * p m` are summable for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`. -/
theorem summable_norm_star_mul {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    Summable fun m ↦ ‖star (q m) * p m‖ :=
  (summable_norm_mul hΦ p q).congr fun m ↦ by rw [norm_mul, norm_mul, norm_star]

/-- **Generalized Hölder inequality** (conjugate-linear form): for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`,
`∑' m, ‖star (q m) * p m‖ ≤ 2 * ‖p‖ * ‖q‖`. -/
theorem tsum_norm_star_mul_le {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ∑' m, ‖star (q m) * p m‖ ≤ 2 * ‖p‖ * ‖q‖ := by
  have heq : (∑' m, ‖star (q m) * p m‖) = ∑' m, ‖q m * p m‖ :=
    tsum_congr fun m ↦ by rw [norm_mul, norm_mul, norm_star]
  rw [heq]
  exact tsum_norm_mul_le hΦ p q

/-- Summability of `m ↦ star (q m) * p m` in `𝕜` for `p ∈ ℓ_Φ` and `q ∈ ℓ_{Φ*}`. -/
theorem summable_star_mul {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    Summable fun m ↦ star (q m) * p m :=
  (summable_norm_star_mul hΦ p q).of_norm

/-- The bounded linear functional on `SmallModularSeq Φ 𝕜` defined by `p ↦ ∑' m, q m * p m` for
`q ∈ LargeModularSeq (conjugateFamily Φ hΦ) 𝕜`. -/
def linearDualPairingCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) : StrongDual 𝕜 (SmallModularSeq Φ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ ∑' m, q m * p m
      map_add' := fun p₁ p₂ ↦ by
        simp_rw [SmallModularSeq.coe_add, mul_add]
        exact Summable.tsum_add (summable_mul hΦ p₁.toLarge q) (summable_mul hΦ p₂.toLarge q)
      map_smul' := fun c p ↦ by
        simp only [SmallModularSeq.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by ring }
    (2 * ‖q‖)
    (fun p ↦ by
      refine (norm_tsum_le_tsum_norm (summable_norm_mul hΦ p.toLarge q)).trans ?_
      have h := tsum_norm_mul_le hΦ p.toLarge q
      have hpnorm : ‖p.toLarge‖ = ‖p‖ := rfl
      rw [hpnorm] at h
      linarith)

/-- Evaluation of `linearDualPairingCLM` on an element `p : SmallModularSeq Φ 𝕜`. -/
@[simp]
theorem linearDualPairingCLM_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) (p : SmallModularSeq Φ 𝕜) :
    linearDualPairingCLM Φ hΦ q p = ∑' m, q m * p m := by
  rfl

/-- Evaluation of `linearDualPairingCLM Φ hΦ q` on the `m`-th canonical unit vector. -/
theorem linearDualPairingCLM_single (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) (m : ι) :
    linearDualPairingCLM Φ hΦ q (SmallModularSeq.single Φ 𝕜 m) = q m := by
  rw [linearDualPairingCLM_apply, tsum_eq_single m]
  · simp
  · intro k hk
    simp [SmallModularSeq.single_apply_ne Φ 𝕜 hk]

/-- Operator norm upper bound: `‖linearDualPairingCLM Φ hΦ q‖ ≤ 2 * ‖q‖`. -/
theorem norm_linearDualPairingCLM_le (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ‖linearDualPairingCLM Φ hΦ q‖ ≤ 2 * ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (norm_nonneg q)) _

/-- The bounded linear functional on `SmallModularSeq Φ 𝕜` defined by
`p ↦ ∑' m, star (q m) * p m` for `q ∈ LargeModularSeq (conjugateFamily Φ hΦ) 𝕜`. -/
def dualPairingCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) : StrongDual 𝕜 (SmallModularSeq Φ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ ∑' m, star (q m) * p m
      map_add' := fun p₁ p₂ ↦ by
        simp_rw [SmallModularSeq.coe_add, mul_add]
        exact Summable.tsum_add (summable_star_mul hΦ p₁.toLarge q)
          (summable_star_mul hΦ p₂.toLarge q)
      map_smul' := fun c p ↦ by
        simp only [SmallModularSeq.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by ring }
    (2 * ‖q‖)
    (fun p ↦ by
      refine (norm_tsum_le_tsum_norm (summable_norm_star_mul hΦ p.toLarge q)).trans ?_
      have h := tsum_norm_star_mul_le hΦ p.toLarge q
      have hpnorm : ‖p.toLarge‖ = ‖p‖ := rfl
      rw [hpnorm] at h
      linarith)

/-- Evaluation of `dualPairingCLM` on an element `p : SmallModularSeq Φ 𝕜`. -/
@[simp]
theorem dualPairingCLM_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) (p : SmallModularSeq Φ 𝕜) :
    dualPairingCLM Φ hΦ q p = ∑' m, star (q m) * p m := by
  rfl

/-- Evaluation of `dualPairingCLM Φ hΦ q` on the `m`-th canonical unit vector. -/
theorem dualPairingCLM_single (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) (m : ι) :
    dualPairingCLM Φ hΦ q (SmallModularSeq.single Φ 𝕜 m) = star (q m) := by
  rw [dualPairingCLM_apply, tsum_eq_single m]
  · simp
  · intro k hk
    simp [SmallModularSeq.single_apply_ne Φ 𝕜 hk]

/-- Operator norm upper bound: `‖dualPairingCLM Φ hΦ q‖ ≤ 2 * ‖q‖`. -/
theorem norm_dualPairingCLM_le (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ‖dualPairingCLM Φ hΦ q‖ ≤ 2 * ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (norm_nonneg q)) _

/-- Coordinatewise conjugation `m ↦ star (q m)` preserves `MemLargeModularSeq`. -/
theorem memLargeModularSeq_star {Ψ : ι → OrliczFun} {q : ι → 𝕜}
    (hq : MemLargeModularSeq Ψ q) : MemLargeModularSeq Ψ (fun m ↦ star (q m)) := by
  rw [memLargeModularSeq_iff_summable] at hq ⊢
  simpa only [norm_star] using hq

/-- Coordinatewise conjugation `m ↦ star (q m)` preserves `luxemburgNorm`. -/
theorem luxemburgNorm_star (Ψ : ι → OrliczFun) (q : ι → 𝕜) :
    luxemburgNorm Ψ (fun m ↦ star (q m)) = luxemburgNorm Ψ q := by
  rw [luxemburgNorm_def, luxemburgNorm_def]
  congr 1
  ext ρ
  refine and_congr_right fun hρ ↦ ?_
  have heq : seqModular Ψ (fun m ↦ (ρ⁻¹ : ℝ) • star (q m)) =
      seqModular Ψ (fun m ↦ (ρ⁻¹ : ℝ) • q m) := by
    simp only [seqModular_def, norm_inv_real_smul_eq hρ, norm_star]
  rw [heq]

/-- Core Legendre–Fenchel finite-sum estimate showing that for any continuous linear functional
`φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)`, the sequence `m ↦ φ (single Φ 𝕜 m)` belongs to
`ℓ_{Φ*}` with Luxemburg norm at most `‖φ‖`. -/
theorem memLargeModularSeq_and_luxemburgNorm_le_of_strongDual (Φ : ι → OrliczFun)
    (hΦ : ∀ m, (Φ m).IsNice) (φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)) :
    MemLargeModularSeq (conjugateFamily Φ hΦ) (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)) ∧
      luxemburgNorm (conjugateFamily Φ hΦ) (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)) ≤ ‖φ‖ := by
  set q : ι → 𝕜 := fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)
  rcases eq_or_lt_of_le (norm_nonneg φ) with hφ0 | hφ_pos
  · have hφ_eq : φ = 0 := norm_eq_zero.1 hφ0.symm
    have hq_eq : q = 0 := by ext m; simp [q, hφ_eq]
    rw [hq_eq, ← hφ0]
    exact ⟨MemLargeModularSeq.zero _, by simp⟩
  · have hmod : seqModular (conjugateFamily Φ hΦ) (fun m ↦ (‖φ‖⁻¹ : ℝ) • q m) ≤ 1 := by
      rw [seqModular_def, tsum_eq_iSup_sum]
      refine iSup_le fun A ↦ ?_
      classical
      have hex : ∀ m : ι, ∃ t ≥ 0,
          (Φ m).conjugateVal (‖q m‖ / ‖φ‖) = (‖q m‖ / ‖φ‖) * t - Φ m t :=
        fun m ↦ (Φ m).exists_eq_mul_sub_conjugateVal (hΦ m) (‖q m‖ / ‖φ‖)
      let t : ι → ℝ := fun m ↦ (hex m).choose
      have ht_nonneg : ∀ m, 0 ≤ t m := fun m ↦ (hex m).choose_spec.1
      have ht_eq : ∀ m, (Φ m).conjugateVal (‖q m‖ / ‖φ‖) = (‖q m‖ / ‖φ‖) * t m - Φ m (t m) :=
        fun m ↦ (hex m).choose_spec.2
      let coeff : ι → 𝕜 := fun m ↦
        if q m = 0 then 0 else (RCLike.ofReal (t m / ‖q m‖) : 𝕜) * star (q m)
      have hcoeff_norm : ∀ m, ‖coeff m‖ = if q m = 0 then 0 else t m := fun m ↦ by
        dsimp only [coeff]
        split_ifs with hqm
        · simp
        · have hqpos : 0 < ‖q m‖ := norm_pos_iff.2 hqm
          rw [norm_mul, RCLike.norm_ofReal, norm_star,
            abs_of_nonneg (div_nonneg (ht_nonneg m) hqpos.le), div_mul_cancel₀ _ hqpos.ne']
      have hcoeff_mul : ∀ m, q m * coeff m = RCLike.ofReal (‖q m‖ * t m) := fun m ↦ by
        dsimp only [coeff]
        split_ifs with hqm
        · simp [hqm]
        · have hqpos : 0 < ‖q m‖ := norm_pos_iff.2 hqm
          have hmc : q m * star (q m) = RCLike.ofReal (‖q m‖ ^ 2) := by
            rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
          calc q m * ((RCLike.ofReal (t m / ‖q m‖) : 𝕜) * star (q m))
              = RCLike.ofReal (t m / ‖q m‖) * (q m * star (q m)) := by ring
            _ = RCLike.ofReal (t m / ‖q m‖) * RCLike.ofReal (‖q m‖ ^ 2) := by rw [hmc]
            _ = RCLike.ofReal ((t m / ‖q m‖) * ‖q m‖ ^ 2) := by rw [← RCLike.ofReal_mul]
            _ = RCLike.ofReal (‖q m‖ * t m) := by
                congr 1; field_simp [hqpos.ne']
      let x : SmallModularSeq Φ 𝕜 := ∑ m ∈ A, coeff m • SmallModularSeq.single Φ 𝕜 m
      have hx_apply : ∀ k, x k = if k ∈ A then coeff k else 0 := fun k ↦ by
        simp [x, SmallModularSeq.coe_sum, SmallModularSeq.coe_smul,
          SmallModularSeq.single_apply, Pi.single_apply]
      have hφx : φ x = RCLike.ofReal (∑ m ∈ A, ‖q m‖ * t m) := by
        calc φ x = ∑ m ∈ A, coeff m * q m := by
              simp [x, map_sum, map_smul, q, mul_comm]
          _ = ∑ m ∈ A, RCLike.ofReal (‖q m‖ * t m) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_comm, hcoeff_mul]
          _ = RCLike.ofReal (∑ m ∈ A, ‖q m‖ * t m) := (map_sum (algebraMap ℝ 𝕜) _ A).symm
      have hsum_nonneg : 0 ≤ ∑ m ∈ A, ‖q m‖ * t m :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (ht_nonneg m)
      have hφx_bound : ∑ m ∈ A, (‖q m‖ / ‖φ‖) * t m ≤ ‖x‖ := by
        have h1 : ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        rw [hφx, RCLike.norm_ofReal, abs_of_nonneg hsum_nonneg] at h1
        have hdiv : (∑ m ∈ A, ‖q m‖ * t m) / ‖φ‖ ≤ ‖x‖ := (div_le_iff₀ hφ_pos).2 (by linarith)
        refine (le_of_eq ?_).trans hdiv
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      set S : ℝ := ∑ m ∈ A, Φ m ‖coeff m‖
      have hS_le : S ≤ ∑ m ∈ A, Φ m (t m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [hcoeff_norm]
        split_ifs
        · simp [(Φ m).nonneg (ht_nonneg m)]
        · exact le_rfl
      have hconj_sum_le : ∑ m ∈ A, (Φ m).conjugateVal (‖q m‖ / ‖φ‖) ≤ 1 := by
        have hsplit : ∑ m ∈ A, (Φ m).conjugateVal (‖q m‖ / ‖φ‖) =
            (∑ m ∈ A, (‖q m‖ / ‖φ‖) * t m) - ∑ m ∈ A, Φ m (t m) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ ht_eq m
        rw [hsplit]
        rcases le_or_gt S 1 with hS1 | hS1
        · have hx_norm : ‖x‖ ≤ 1 := by
            rw [SmallModularSeq.norm_le_iff_seqModular_le_one zero_lt_one]
            rw [seqModular_def, ← sum_add_tsum_compl A]
            have hcompl : (∑' k : ↑(A : Set ι)ᶜ, ENNReal.ofReal (Φ k ‖(1⁻¹ : ℝ) • x k‖)) = 0 := by
              refine tsum_eq_zero_iff.2 fun k ↦ ?_
              have hk : (k : ι) ∉ A := Finset.mem_coe.not.1 k.2
              simp [hx_apply, hk]
            rw [hcompl, add_zero]
            have hfin : (∑ m ∈ A, ENNReal.ofReal (Φ m ‖(1⁻¹ : ℝ) • x m‖)) =
                ENNReal.ofReal S := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (Φ m).nonneg (norm_nonneg _))]
              congr 1
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              simp [hx_apply, hm]
            rw [hfin, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hS1
          have hS_nonneg : 0 ≤ ∑ m ∈ A, Φ m (t m) :=
            Finset.sum_nonneg fun m _ ↦ (Φ m).nonneg (ht_nonneg m)
          linarith [hφx_bound.trans hx_norm]
        · have hS_pos : 0 < S := zero_lt_one.trans hS1
          have hx_norm : ‖x‖ ≤ S := by
            rw [SmallModularSeq.norm_le_iff_seqModular_le_one hS_pos]
            rw [seqModular_def, ← sum_add_tsum_compl A]
            have hcompl : (∑' k : ↑(A : Set ι)ᶜ, ENNReal.ofReal (Φ k ‖(S⁻¹ : ℝ) • x k‖)) = 0 := by
              refine tsum_eq_zero_iff.2 fun k ↦ ?_
              have hk : (k : ι) ∉ A := Finset.mem_coe.not.1 k.2
              simp [hx_apply, hk]
            rw [hcompl, add_zero]
            have hfin_le : ∑ m ∈ A, Φ m ‖(S⁻¹ : ℝ) • x m‖ ≤ 1 := by
              calc ∑ m ∈ A, Φ m ‖(S⁻¹ : ℝ) • x m‖
                  = ∑ m ∈ A, Φ m (‖coeff m‖ / S) := by
                    refine Finset.sum_congr rfl fun m hm ↦ ?_
                    rw [norm_inv_real_smul_eq hS_pos, hx_apply, ite_eq_left hm]
                _ ≤ ∑ m ∈ A, Φ m ‖coeff m‖ / S :=
                    Finset.sum_le_sum fun m _ ↦ (Φ m).map_div_le hS1.le (norm_nonneg _)
                _ = S / S := by rw [← Finset.sum_div]
                _ = 1 := div_self hS_pos.ne'
            rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (Φ m).nonneg (norm_nonneg _)),
              ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hfin_le
          linarith [hφx_bound.trans hx_norm, hS_le]
      have hterm_eq : ∀ m ∈ A,
          ENNReal.ofReal (conjugateFamily Φ hΦ m ‖(‖φ‖⁻¹ : ℝ) • q m‖) =
            ENNReal.ofReal ((Φ m).conjugateVal (‖q m‖ / ‖φ‖)) := fun m _ ↦ by
        rw [norm_inv_real_smul_eq hφ_pos, conjugateFamily_apply, OrliczFun.conjugate_apply]
      rw [Finset.sum_congr rfl hterm_eq,
        ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by
          rw [← (Φ m).conjugate_apply (hΦ m)]
          exact ((Φ m).conjugate (hΦ m)).nonneg (div_nonneg (norm_nonneg _) hφ_pos.le)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hconj_sum_le
    exact ⟨(memLargeModularSeq_iff_exists_le_one (conjugateFamily Φ hΦ) q).2 ⟨‖φ‖, hφ_pos, hmod⟩,
      luxemburgNorm_le_of_seqModular_le_one hφ_pos hmod⟩

/-- Continuous linear map sending a continuous linear functional
`φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)` to its sequence of values on the canonical basis
`m ↦ φ (SmallModularSeq.single Φ 𝕜 m)` in `LargeModularSeq (conjugateFamily Φ hΦ) 𝕜`. -/
def strongDualToLargeConjugateCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    StrongDual 𝕜 (SmallModularSeq Φ 𝕜) →L[𝕜] LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ⟨fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m),
          (memLargeModularSeq_and_luxemburgNorm_le_of_strongDual Φ hΦ φ).1⟩
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }
    1
    (fun φ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, LargeModularSeq.norm_def]
      exact (memLargeModularSeq_and_luxemburgNorm_le_of_strongDual Φ hΦ φ).2)

/-- Coordinate evaluation of `strongDualToLargeConjugateCLM`. -/
@[simp]
theorem strongDualToLargeConjugateCLM_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)) (m : ι) :
    strongDualToLargeConjugateCLM Φ hΦ φ m = φ (SmallModularSeq.single Φ 𝕜 m) := by
  rfl

/-- Operator norm bound: `‖strongDualToLargeConjugateCLM Φ hΦ φ‖ ≤ ‖φ‖`. -/
theorem norm_strongDualToLargeConjugateCLM_apply_le (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)) :
    ‖strongDualToLargeConjugateCLM Φ hΦ φ‖ ≤ ‖φ‖ :=
  (memLargeModularSeq_and_luxemburgNorm_le_of_strongDual Φ hΦ φ).2

/-- Two continuous linear functionals on `SmallModularSeq Φ 𝕜` that agree on every canonical basis
vector `SmallModularSeq.single Φ 𝕜 m` are equal. -/
theorem strongDual_ext_single {Φ : ι → OrliczFun}
    {φ₁ φ₂ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)}
    (h : ∀ m, φ₁ (SmallModularSeq.single Φ 𝕜 m) = φ₂ (SmallModularSeq.single Φ 𝕜 m)) :
    φ₁ = φ₂ := by
  ext p
  have hexp : Tendsto (fun A : Finset ι ↦ ∑ m ∈ A, p m • SmallModularSeq.single Φ 𝕜 m)
      atTop (𝓝 p) :=
    (SmallModularSeq.unconditionalBasis Φ 𝕜).expansion p
  have ht1 : Tendsto (fun A : Finset ι ↦ φ₁ (∑ m ∈ A, p m • SmallModularSeq.single Φ 𝕜 m))
      atTop (𝓝 (φ₁ p)) :=
    (φ₁.continuous.tendsto p).comp hexp
  have ht2 : Tendsto (fun A : Finset ι ↦ φ₂ (∑ m ∈ A, p m • SmallModularSeq.single Φ 𝕜 m))
      atTop (𝓝 (φ₂ p)) :=
    (φ₂.continuous.tendsto p).comp hexp
  have heq : (fun A : Finset ι ↦ φ₁ (∑ m ∈ A, p m • SmallModularSeq.single Φ 𝕜 m)) =
      fun A : Finset ι ↦ φ₂ (∑ m ∈ A, p m • SmallModularSeq.single Φ 𝕜 m) := by
    ext A
    simp only [map_sum, map_smul, h]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Norm lower bound for `linearDualPairingCLM`: `‖q‖ ≤ ‖linearDualPairingCLM Φ hΦ q‖`. -/
theorem norm_le_norm_linearDualPairingCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ‖q‖ ≤ ‖linearDualPairingCLM Φ hΦ q‖ := by
  have h := norm_strongDualToLargeConjugateCLM_apply_le Φ hΦ (linearDualPairingCLM Φ hΦ q)
  have heq : strongDualToLargeConjugateCLM Φ hΦ (linearDualPairingCLM Φ hΦ q) = q :=
    DFunLike.ext _ _ fun m ↦ by
      rw [strongDualToLargeConjugateCLM_apply, linearDualPairingCLM_single]
  rwa [heq] at h

/-- Norm lower bound for `dualPairingCLM`: `‖q‖ ≤ ‖dualPairingCLM Φ hΦ q‖`. -/
theorem norm_le_norm_dualPairingCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    ‖q‖ ≤ ‖dualPairingCLM Φ hΦ q‖ := by
  have h := norm_strongDualToLargeConjugateCLM_apply_le Φ hΦ (dualPairingCLM Φ hΦ q)
  have hnorm : ‖strongDualToLargeConjugateCLM Φ hΦ (dualPairingCLM Φ hΦ q)‖ = ‖q‖ := by
    rw [LargeModularSeq.norm_def, LargeModularSeq.norm_def]
    have hfun : ⇑(strongDualToLargeConjugateCLM Φ hΦ (dualPairingCLM Φ hΦ q)) =
        fun m ↦ star (q m) := by
      ext m
      rw [strongDualToLargeConjugateCLM_apply, dualPairingCLM_single]
    rw [hfun]
    exact luxemburgNorm_star (conjugateFamily Φ hΦ) q
  rwa [hnorm] at h

/-- Injectivity of `dualPairingCLM Φ hΦ`. -/
theorem dualPairingCLM_injective (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    Function.Injective (dualPairingCLM Φ hΦ (𝕜 := 𝕜)) := by
  intro q₁ q₂ h
  refine DFunLike.ext _ _ fun m ↦ ?_
  have hm : dualPairingCLM Φ hΦ q₁ (SmallModularSeq.single Φ 𝕜 m) =
      dualPairingCLM Φ hΦ q₂ (SmallModularSeq.single Φ 𝕜 m) := by rw [h]
  rw [dualPairingCLM_single, dualPairingCLM_single] at hm
  exact star_injective hm

/-- Surjectivity of `dualPairingCLM Φ hΦ`: every continuous linear functional on
`SmallModularSeq Φ 𝕜` is represented by a sequence in `LargeModularSeq (conjugateFamily Φ hΦ) 𝕜`. -/
theorem dualPairingCLM_surjective (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    Function.Surjective (dualPairingCLM Φ hΦ (𝕜 := 𝕜)) := by
  intro φ
  let q₀ := strongDualToLargeConjugateCLM Φ hΦ φ
  let q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 :=
    ⟨fun m ↦ star (q₀ m), memLargeModularSeq_star q₀.mem'⟩
  refine ⟨q, strongDual_ext_single fun m ↦ ?_⟩
  rw [dualPairingCLM_single]
  simp [q, q₀]

/-- Bijectivity of `dualPairingCLM Φ hΦ`. -/
theorem dualPairingCLM_bijective (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    Function.Bijective (dualPairingCLM Φ hΦ (𝕜 := 𝕜)) :=
  ⟨dualPairingCLM_injective Φ hΦ, dualPairingCLM_surjective Φ hΦ⟩

/-- Bundled continuous `𝕜`-linear map `LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 →L[𝕜]
StrongDual 𝕜 (SmallModularSeq Φ 𝕜)` sending `q` to `linearDualPairingCLM Φ hΦ q`. -/
def largeConjugateToStrongDualCLM (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 →L[𝕜] StrongDual 𝕜 (SmallModularSeq Φ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := linearDualPairingCLM Φ hΦ
      map_add' := fun q₁ q₂ ↦ strongDual_ext_single fun m ↦ by
        rw [add_apply, linearDualPairingCLM_single,
          linearDualPairingCLM_single, linearDualPairingCLM_single, LargeModularSeq.coe_add]
      map_smul' := fun c q ↦ strongDual_ext_single fun m ↦ by
        rw [RingHom.id_apply, smul_apply, linearDualPairingCLM_single,
          linearDualPairingCLM_single, LargeModularSeq.coe_smul, smul_eq_mul] }
    2
    (fun q ↦ norm_linearDualPairingCLM_le Φ hΦ q)

@[simp]
theorem largeConjugateToStrongDualCLM_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    largeConjugateToStrongDualCLM Φ hΦ q = linearDualPairingCLM Φ hΦ q := by
  rfl

/-- **Strong dual isomorphism `(h_Φ)' ≃L[𝕜] ℓ_{Φ*}`**: for a family of nice Orlicz functions `Φ`,
evaluation on the canonical basis gives a topological linear isomorphism between
`StrongDual 𝕜 (SmallModularSeq Φ 𝕜)` and `LargeModularSeq (conjugateFamily Φ hΦ) 𝕜` with inverse
`linearDualPairingCLM Φ hΦ`. -/
def strongDualEquivLargeConjugate (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    StrongDual 𝕜 (SmallModularSeq Φ 𝕜) ≃L[𝕜] LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 :=
  ContinuousLinearEquiv.equivOfInverse
    (strongDualToLargeConjugateCLM Φ hΦ)
    (largeConjugateToStrongDualCLM Φ hΦ)
    (fun φ ↦ strongDual_ext_single fun m ↦ by
      rw [largeConjugateToStrongDualCLM_apply, linearDualPairingCLM_single,
        strongDualToLargeConjugateCLM_apply])
    (fun q ↦ DFunLike.ext _ _ fun m ↦ by
      rw [strongDualToLargeConjugateCLM_apply, largeConjugateToStrongDualCLM_apply,
        linearDualPairingCLM_single])

@[simp]
theorem strongDualEquivLargeConjugate_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜)) (m : ι) :
    strongDualEquivLargeConjugate Φ hΦ φ m = φ (SmallModularSeq.single Φ 𝕜 m) := by
  rfl

@[simp]
theorem strongDualEquivLargeConjugate_symm_apply (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice)
    (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    (strongDualEquivLargeConjugate Φ hΦ).symm q = linearDualPairingCLM Φ hΦ q := by
  rfl

end HolderAndDuality

/-! ### `c₀` Characterization and Weak Convergence to Zero of the Canonical Basis -/

section WeakConvergence

/-- Exact equivalence between positivity of `Filter.liminf` in `ℝ≥0∞` (via `ENNReal.ofReal`,
avoiding `ℝ`'s conditional-lattice default `sSup univ = 0` on functions tending to `+∞`) and an
eventual strictly positive real lower bound. -/
theorem liminf_ofReal_pos_iff_exists_eventually_le {ι : Type*} {l : Filter ι} {f : ι → ℝ} :
    0 < Filter.liminf (fun m ↦ ENNReal.ofReal (f m)) l ↔
      ∃ c > (0 : ℝ), ∀ᶠ m in l, c ≤ f m := by
  constructor
  · intro hlim
    obtain ⟨b, hb0, hblt⟩ := exists_between hlim
    have hbfin : min b 1 ≠ ∞ :=
      (min_le_right b 1).trans_lt ENNReal.one_lt_top |>.ne
    have hbpos : 0 < min b 1 := lt_min hb0 zero_lt_one
    have hblt' : min b 1 < Filter.liminf (fun m ↦ ENNReal.ofReal (f m)) l :=
      (min_le_left b 1).trans_lt hblt
    have hev : ∀ᶠ m in l, min b 1 < ENNReal.ofReal (f m) :=
      eventually_lt_of_lt_liminf hblt'
    set c : ℝ := (min b 1).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hbpos.ne' hbfin
    refine ⟨c, hc_pos, ?_⟩
    filter_upwards [hev] with m hm
    have hfm_pos : 0 < f m := ENNReal.ofReal_pos.1 (hbpos.trans hm)
    have hle : min b 1 ≤ ENNReal.ofReal (f m) := hm.le
    rwa [← ENNReal.ofReal_toReal hbfin, ENNReal.ofReal_le_ofReal_iff hfm_pos.le] at hle
  · rintro ⟨c, hc, hev⟩
    have hc_enn : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc
    refine hc_enn.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hev] with m hm
    exact ENNReal.ofReal_le_ofReal hm

/-- Recursive construction of a sequence of distinct indices `u : ℕ → ι` along which a family of
infinite sets `P n` is sampled. -/
private def chooseDistinctSeq {ι : Type*} (P : ℕ → Set ι)
    (hP : ∀ n, (P n).Infinite) : ℕ → ι
  | 0 => (hP 0).nonempty.choose
  | n + 1 =>
      let prev : Set ι := (fun k : Fin (n + 1) ↦ chooseDistinctSeq P hP k.1) '' Set.univ
      ((hP (n + 1)).exists_notMem_finite (Set.toFinite prev)).choose

private lemma chooseDistinctSeq_mem_and_injective {ι : Type*} (P : ℕ → Set ι)
    (hP : ∀ n, (P n).Infinite) :
    (∀ n, chooseDistinctSeq P hP n ∈ P n) ∧ Function.Injective (chooseDistinctSeq P hP) := by
  have hmem : ∀ n, chooseDistinctSeq P hP n ∈ P n := fun n ↦ by
    cases n with
    | zero =>
      simpa only [chooseDistinctSeq] using (hP 0).nonempty.choose_spec
    | succ n =>
      let prev : Set ι := (fun k : Fin (n + 1) ↦ chooseDistinctSeq P hP k.1) '' Set.univ
      have hspec := ((hP (n + 1)).exists_notMem_finite (Set.toFinite prev)).choose_spec
      simpa only [chooseDistinctSeq, prev] using hspec.1
  have hne : ∀ i j, i < j → chooseDistinctSeq P hP i ≠ chooseDistinctSeq P hP j := by
    intro i j hij
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ n =>
      let prev : Set ι := (fun k : Fin (n + 1) ↦ chooseDistinctSeq P hP k.1) '' Set.univ
      have hnotmem : chooseDistinctSeq P hP (n + 1) ∉ prev := by
        have hspec := ((hP (n + 1)).exists_notMem_finite (Set.toFinite prev)).choose_spec
        simpa only [chooseDistinctSeq, prev] using hspec.2
      intro hEq
      apply hnotmem
      exact ⟨⟨i, hij⟩, Set.mem_univ _, hEq⟩
  refine ⟨hmem, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hne i j hlt)
  · rfl
  · exact absurd hij.symm (hne j i hgt)

section CofiniteC0

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- **`c₀` inclusion criterion for `ℓ_Ψ`**: every sequence `q ∈ ℓ_Ψ` tends to `0` along
`Filter.cofinite` if and only if for every `t > 0` there exists `c > 0` such that `c ≤ Ψ m t` for
cofinitely many `m : ι`. -/
theorem forall_memLargeModularSeq_tendsto_zero_iff (Ψ : ι → OrliczFun) :
    (∀ q : ι → 𝕜, MemLargeModularSeq Ψ q → Tendsto q Filter.cofinite (𝓝 0)) ↔
      ∀ t > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ m in Filter.cofinite, c ≤ Ψ m t := by
  constructor
  · intro hsub t ht
    by_cases hfin : Finite ι
    · refine ⟨1, zero_lt_one, ?_⟩
      simp [Filter.cofinite_eq_bot]
    · have : Infinite ι := not_finite_iff_infinite.1 hfin
      by_contra hnot
      push Not at hnot
      have hinf : ∀ n : ℕ, {m : ι | Ψ m t ≤ (1 / 2 : ℝ) ^ n}.Infinite := by
        intro n
        have hcpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        have hn := hnot ((1 / 2 : ℝ) ^ n) hcpos
        rw [Filter.frequently_cofinite_iff_infinite] at hn
        exact Set.Infinite.mono (fun m hm ↦ le_of_lt hm) hn
      let P : ℕ → Set ι := fun n ↦ {m : ι | Ψ m t ≤ (1 / 2 : ℝ) ^ n}
      let u : ℕ → ι := chooseDistinctSeq P hinf
      obtain ⟨hu_mem, hu_inj⟩ := chooseDistinctSeq_mem_and_injective P hinf
      classical
      let q : ι → 𝕜 := fun m ↦ if m ∈ Set.range u then RCLike.ofReal t else 0
      have hq_norm : ∀ m, ‖q m‖ = if m ∈ Set.range u then t else 0 := fun m ↦ by
        dsimp only [q]
        split_ifs
        · rw [RCLike.norm_ofReal, abs_of_pos ht]
        · simp
      have hq_sum : Summable fun m ↦ Ψ m ‖q m‖ := by
        let g : ι → ℝ := fun m ↦ Ψ m ‖q m‖
        have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hcomp : Summable
            ((g ∘ (Subtype.val : Set.range u → ι)) ∘ Equiv.ofInjective u hu_inj) := by
          refine Summable.of_nonneg_of_le
            (fun n ↦ (Ψ _).nonneg (norm_nonneg _)) (fun n ↦ ?_) hgeom
          simp only [g, Function.comp_apply, Equiv.ofInjective_apply, hq_norm,
            Set.mem_range_self, ↓reduceIte]
          exact hu_mem n
        have hsub_sum : Summable (g ∘ (Subtype.val : Set.range u → ι)) :=
          (Equiv.ofInjective u hu_inj).summable_iff.1 hcomp
        refine (summable_subtype_iff_indicator.1 hsub_sum).congr fun m ↦ ?_
        by_cases hm : m ∈ Set.range u
        · simp [g, Set.indicator_of_mem hm]
        · simp [g, hq_norm, hm]
      have hq_mem : MemLargeModularSeq Ψ q :=
        (memLargeModularSeq_iff_summable Ψ q).2 ⟨1, zero_lt_one, by simpa using hq_sum⟩
      have hq_tendsto := hsub q hq_mem
      have hev_lt : ∀ᶠ m in Filter.cofinite, ‖q m‖ < t := by
        have hball : Metric.ball (0 : 𝕜) t ∈ 𝓝 (0 : 𝕜) := Metric.ball_mem_nhds 0 ht
        filter_upwards [hq_tendsto hball] with m hm
        simpa using hm
      rw [Filter.eventually_cofinite] at hev_lt
      have hrange_inf : (Set.range u).Infinite := Set.infinite_range_of_injective hu_inj
      have hsub_fin : Set.range u ⊆ {m : ι | ¬ ‖q m‖ < t} := by
        rintro _ ⟨n, rfl⟩
        simp [hq_norm]
      exact hrange_inf (hev_lt.subset hsub_fin)
  · intro hcond q hq
    obtain ⟨ρ, hρ, hsum⟩ := (memLargeModularSeq_iff_summable Ψ q).1 hq
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht_pos : 0 < ε / (2 * ρ) := div_pos hε (mul_pos zero_lt_two hρ)
    obtain ⟨c, hc_pos, hev_c⟩ := hcond (ε / (2 * ρ)) ht_pos
    have hsum_zero : Tendsto (fun m ↦ Ψ m (‖q m‖ / ρ)) Filter.cofinite (𝓝 0) :=
      hsum.tendsto_cofinite_zero
    have hev_lt : ∀ᶠ m in Filter.cofinite, Ψ m (‖q m‖ / ρ) < c :=
      hsum_zero (Iio_mem_nhds hc_pos)
    filter_upwards [hev_c, hev_lt] with m hmc hmlt
    rw [dist_zero_right]
    have hdiv_lt : ‖q m‖ / ρ < ε / (2 * ρ) := by
      by_contra hge
      push Not at hge
      have hmono : Ψ m (ε / (2 * ρ)) ≤ Ψ m (‖q m‖ / ρ) :=
        (Ψ m).monotoneOn ht_pos.le (div_nonneg (norm_nonneg _) hρ.le) hge
      linarith
    have hmul_lt : ‖q m‖ < ε / 2 := by
      have h1 := (div_lt_iff₀ hρ).1 hdiv_lt
      have h2 : ε / (2 * ρ) * ρ = ε / 2 := by field_simp [hρ.ne']
      linarith
    exact hmul_lt.trans (half_lt_self hε)

/-- `liminf` form of `forall_memLargeModularSeq_tendsto_zero_iff` using `ENNReal.ofReal` to avoid
real conditional-lattice junk values. -/
theorem forall_memLargeModularSeq_tendsto_zero_iff_liminf_pos (Ψ : ι → OrliczFun) :
    (∀ q : ι → 𝕜, MemLargeModularSeq Ψ q → Tendsto q Filter.cofinite (𝓝 0)) ↔
      ∀ t > (0 : ℝ), 0 < Filter.liminf (fun m ↦ ENNReal.ofReal (Ψ m t)) Filter.cofinite := by
  rw [forall_memLargeModularSeq_tendsto_zero_iff]
  exact forall₂_congr fun t _ ↦ liminf_ofReal_pos_iff_exists_eventually_le.symm

/-- **Equivalence between weak convergence to zero of the canonical basis in `h_Φ` and the
inclusion `ℓ_{Φ*} ⊆ c₀`**. -/
theorem tendsto_weak_zero_single_iff_largeConjugate_subset_c0
    (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    (∀ φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜),
        Tendsto (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)) Filter.cofinite (𝓝 0)) ↔
      ∀ q : ι → 𝕜, MemLargeModularSeq (conjugateFamily Φ hΦ) q →
        Tendsto q Filter.cofinite (𝓝 0) := by
  constructor
  · intro hweak q hq
    let Q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜 := ⟨q, hq⟩
    have h := hweak (linearDualPairingCLM Φ hΦ Q)
    have hfun : (fun m ↦ linearDualPairingCLM Φ hΦ Q (SmallModularSeq.single Φ 𝕜 m)) = q := by
      ext m
      exact linearDualPairingCLM_single Φ hΦ Q m
    rwa [hfun] at h
  · intro hc0 φ
    exact hc0 (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m))
      (strongDualToLargeConjugateCLM Φ hΦ φ).mem'

/-- **Weak convergence to zero of the canonical basis in `SmallModularSeq Φ 𝕜`**: for a family of
nice Orlicz functions `Φ`, the canonical unit vectors `SmallModularSeq.single Φ 𝕜 m` converge
weakly to `0` along `Filter.cofinite` if and only if for every `t > 0` there exists `c > 0` such
that `c ≤ (Φ m).conjugate (hΦ m) t` for cofinitely many `m`. -/
theorem tendsto_weak_zero_single_iff (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    (∀ φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜),
        Tendsto (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)) Filter.cofinite (𝓝 0)) ↔
      ∀ t > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ᶠ m in Filter.cofinite, c ≤ (Φ m).conjugate (hΦ m) t := by
  rw [tendsto_weak_zero_single_iff_largeConjugate_subset_c0 Φ hΦ,
    forall_memLargeModularSeq_tendsto_zero_iff (conjugateFamily Φ hΦ)]
  simp only [conjugateFamily_apply]

/-- **`liminf` characterization of weak convergence to zero of the canonical basis** in
`SmallModularSeq Φ 𝕜` (`0 < liminf_{m → cofinite} ENNReal.ofReal ((Φ m)*(t))` for every `t > 0`). -/
theorem tendsto_weak_zero_single_iff_liminf_pos (Φ : ι → OrliczFun) (hΦ : ∀ m, (Φ m).IsNice) :
    (∀ φ : StrongDual 𝕜 (SmallModularSeq Φ 𝕜),
        Tendsto (fun m ↦ φ (SmallModularSeq.single Φ 𝕜 m)) Filter.cofinite (𝓝 0)) ↔
      ∀ t > (0 : ℝ),
        0 < Filter.liminf (fun m ↦ ENNReal.ofReal ((Φ m).conjugate (hΦ m) t))
          Filter.cofinite := by
  rw [tendsto_weak_zero_single_iff Φ hΦ]
  exact forall₂_congr fun t _ ↦ liminf_ofReal_pos_iff_exists_eventually_le.symm

end CofiniteC0

/-- Pointwise conjugate upper bound at small arguments: if `0 ≤ s` and `s * (Φ.inv 1) ≤ 1`, then
`Φ.conjugate hΦ s ≤ s * Φ.inv 1`. -/
private lemma conjugate_le_mul_inv_one {Φ : OrliczFun} (hΦ : Φ.IsNice) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s * Φ.inv 1 ≤ 1) :
    Φ.conjugate hΦ s ≤ s * Φ.inv 1 := by
  rw [OrliczFun.conjugate_apply, OrliczFun.conjugateVal_def]
  have hinv_pos : 0 < Φ.inv 1 := Φ.inv_pos_of_pos zero_lt_one
  refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro r ⟨t, ht0, rfl⟩
  rcases le_or_gt t (Φ.inv 1) with htle | htgt
  · have h1 : s * t - Φ t ≤ s * t := sub_le_self _ (Φ.nonneg ht0)
    exact h1.trans (mul_le_mul_of_nonneg_left htle hs0)
  · have hratio : 1 ≤ t / Φ.inv 1 := (one_le_div hinv_pos).2 htgt.le
    have hdiv := Φ.map_div_le hratio ht0
    have hcancel : t / (t / Φ.inv 1) = Φ.inv 1 := by
      have ht_pos : 0 < t := hinv_pos.trans htgt
      field_simp [ht_pos.ne', hinv_pos.ne']
    rw [hcancel, Φ.apply_inv zero_le_one] at hdiv
    have hΦ_ge : t / Φ.inv 1 ≤ Φ t := by
      have ht_pos : 0 < t := hinv_pos.trans htgt
      have hdiv_pos : 0 < t / Φ.inv 1 := div_pos ht_pos hinv_pos
      have h1 := (le_div_iff₀ hdiv_pos).1 hdiv
      linarith
    have hst_le : s * t ≤ t / Φ.inv 1 := by
      rw [le_div_iff₀ hinv_pos]
      have hmul := mul_le_mul_of_nonneg_right hs1 ht0
      linarith [show s * Φ.inv 1 * t = s * t * Φ.inv 1 by ring]
    have hnonpos : s * t - Φ t ≤ 0 := by linarith
    exact hnonpos.trans (mul_nonneg hs0 hinv_pos.le)

/-- If for every `t > 0` the conjugates `(Φ m).conjugate (hΦ m) t` are eventually bounded below by
a positive constant along `Filter.cofinite`, then the canonical basis vectors
`SmallModularSeq.single Φ 𝕜 m` are eventually norm-bounded along `Filter.cofinite`. -/
theorem eventually_norm_single_le_of_liminf_conjugate_pos {ι : Type*} (Φ : ι → OrliczFun)
    (hΦ : ∀ m, (Φ m).IsNice) (𝕜 : Type*) [RCLike 𝕜]
    (hconj : ∀ t > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ᶠ m in Filter.cofinite, c ≤ (Φ m).conjugate (hΦ m) t) :
    ∃ C > (0 : ℝ), ∀ᶠ m in Filter.cofinite, ‖SmallModularSeq.single Φ 𝕜 m‖ ≤ C := by
  obtain ⟨c, hc_pos, hev⟩ := hconj 1 zero_lt_one
  set δ : ℝ := min 1 c
  have hδ_pos : 0 < δ := lt_min zero_lt_one hc_pos
  refine ⟨δ⁻¹, inv_pos.2 hδ_pos, ?_⟩
  filter_upwards [hev] with m hm
  rw [SmallModularSeq.norm_single]
  have hδ_le_inv : δ ≤ (Φ m).inv 1 := by
    by_contra hlt
    push Not at hlt
    have hle1 : (Φ m).inv 1 ≤ 1 := hlt.le.trans (min_le_left 1 c)
    have hlec : (Φ m).inv 1 < c := hlt.trans_le (min_le_right 1 c)
    have hub := conjugate_le_mul_inv_one (hΦ m) zero_le_one (by simpa using hle1)
    linarith
  exact inv_anti₀ hδ_pos hδ_le_inv

end WeakConvergence

/-! ### Weak-to-Strong Convergence to Zero under Compact Operators -/

section CompactOperator

/-- **Compact operators turn weakly null eventually bounded nets into norm-null nets**: if
`T : X →L[𝕜] Y` is a compact linear operator between normed spaces over `[RCLike 𝕜]`, `x : ι → X`
is eventually norm-bounded along a filter `l`, and `φ (x m) → 0` along `l` for every
`φ : StrongDual 𝕜 X`, then `T (x m) → 0` in norm along `l`. -/
theorem isCompactOperator_tendsto_zero_of_weak_tendsto_zero
    {ι 𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →L[𝕜] Y} (hT : IsCompactOperator T) {l : Filter ι} {x : ι → X}
    (hbdd : ∃ C : ℝ, ∀ᶠ m in l, ‖x m‖ ≤ C)
    (hweak : ∀ φ : StrongDual 𝕜 X, Tendsto (fun m ↦ φ (x m)) l (𝓝 0)) :
    Tendsto (fun m ↦ T (x m)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  set R : ℝ := max 1 C
  obtain ⟨K, hK_compact, hK_sub⟩ :=
    hT.image_closedBall_subset_compact (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (σ₁₂ := RingHom.id 𝕜) R
  have hev_mem : ∀ᶠ m in l, T (x m) ∈ K := by
    filter_upwards [hC] with m hm
    apply hK_sub
    refine ⟨x m, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm.trans (le_max_right 1 C)
  refine hK_compact.tendsto_nhds_of_unique_mapClusterPt hev_mem ?_
  intro y _ hcl
  by_contra hy0
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  obtain ⟨ψ, _, hψy⟩ := exists_dual_vector 𝕜 y hy_norm
  have hψT_tendsto : Tendsto (fun m ↦ ψ (T (x m))) l (𝓝 0) :=
    hweak (ψ.comp T)
  have hψ_cl : MapClusterPt (ψ y) l (fun m ↦ ψ (T (x m))) :=
    hcl.continuousAt_comp ψ.continuous.continuousAt
  have hEq : ψ y = 0 :=
    eq_of_nhds_neBot (hψ_cl.neBot.mono (inf_le_inf_left _ hψT_tendsto))
  rw [hψy] at hEq
  have hnorm_zero : ‖y‖ = 0 := by
    have h := congrArg norm hEq
    simpa using h
  exact hy_norm hnorm_zero

end CompactOperator

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- For any constant nice Orlicz function `Φ₀`, the canonical basis vectors
`SmallModularSeq.single (fun _ : ι ↦ Φ₀) 𝕜 m` converge weakly to `0` along `Filter.cofinite`. -/
theorem tendsto_weak_zero_single_const {ι 𝕜 : Type*} [RCLike 𝕜]
    (Φ₀ : OrliczFun) (hΦ₀ : Φ₀.IsNice)
    (φ : StrongDual 𝕜 (SmallModularSeq (fun _ : ι ↦ Φ₀) 𝕜)) :
    Tendsto (fun m : ι ↦ φ (SmallModularSeq.single (fun _ : ι ↦ Φ₀) 𝕜 m))
      Filter.cofinite (𝓝 0) := by
  refine ((tendsto_weak_zero_single_iff (𝕜 := 𝕜) (fun _ : ι ↦ Φ₀) (fun _ ↦ hΦ₀)).2 ?_) φ
  intro t ht
  exact ⟨(Φ₀.conjugate hΦ₀) t, (Φ₀.conjugate hΦ₀).pos_of_pos ht,
    Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Positive witness on `ι = ℤ`, `𝕜 = ℂ`: for the constant nice Orlicz family
`Φ m = OrliczFun.power 2`, every member is nice and the canonical basis vectors
`SmallModularSeq.single Φ ℂ m` converge weakly to `0` along `Filter.cofinite`. -/
theorem tendsto_weak_zero_single_power_two_int_complex :
    (∀ _ : ℤ, (OrliczFun.power 2 (by norm_num)).IsNice) ∧
      ∀ φ : StrongDual ℂ (SmallModularSeq (fun _ : ℤ ↦ OrliczFun.power 2 (by norm_num)) ℂ),
        Tendsto
          (fun m : ℤ ↦ φ (SmallModularSeq.single
            (fun _ : ℤ ↦ OrliczFun.power 2 (by norm_num)) ℂ m))
          Filter.cofinite (𝓝 0) := by
  have hnice : (OrliczFun.power 2 (by norm_num)).IsNice := isNice_power_of_one_lt (by norm_num)
  exact ⟨fun _ ↦ hnice, tendsto_weak_zero_single_const _ hnice⟩

/-- Negative witness on `ι = ℤ`: for the growing weighted quadratic family
`Φ m = (|m| + 1) • OrliczFun.power 2`, every `Φ m` is a nice Orlicz function, yet the conjugate
`liminf > 0` condition fails along `Filter.cofinite` (so `SmallModularSeq.single` does not converge
weakly to `0`). -/
theorem not_forall_liminf_conjugate_pos_weighted_power_two_int :
    let Φ : ℤ → OrliczFun := fun m ↦
      (OrliczFun.power 2 (by norm_num)).smul ((|(m : ℝ)| + 1 : ℝ)) (by positivity)
    ∃ hΦ : ∀ m : ℤ, (Φ m).IsNice,
      ¬ ∀ t > (0 : ℝ),
          0 < Filter.liminf (fun m : ℤ ↦ ENNReal.ofReal ((Φ m).conjugate (hΦ m) t))
            Filter.cofinite := by
  intro Φ
  have hΦ : ∀ m : ℤ, (Φ m).IsNice := fun m ↦ by
    set w : ℝ := |(m : ℝ)| + 1
    have hw : 0 < w := by positivity
    have h2 : (OrliczFun.power 2 (by norm_num)).IsNice := isNice_power_of_one_lt (by norm_num)
    rw [OrliczFun.isNice_iff, (Φ m).rightDeriv_zero_eq_zero_iff,
      (Φ m).tendsto_rightDeriv_atTop_iff]
    have h0 := (OrliczFun.power 2 (by norm_num)).rightDeriv_zero_eq_zero_iff.1 h2.1
    have htop := (OrliczFun.power 2 (by norm_num)).tendsto_rightDeriv_atTop_iff.1 h2.2
    have hfun : (fun t ↦ Φ m t / t) = fun t ↦ w * ((OrliczFun.power 2 (by norm_num)) t / t) := by
      ext t; simp [Φ, w, mul_div_assoc]
    rw [hfun]
    exact ⟨by simpa using h0.const_mul w, htop.const_mul_atTop hw⟩
  refine ⟨hΦ, ?_⟩
  intro hall
  have h1 := liminf_ofReal_pos_iff_exists_eventually_le.1 (hall 1 zero_lt_one)
  obtain ⟨c, hc_pos, hev⟩ := h1
  have hconj_ub : ∀ m : ℤ, (Φ m).conjugate (hΦ m) 1 ≤ 1 / (4 * (|(m : ℝ)| + 1)) := fun m ↦ by
    set w : ℝ := |(m : ℝ)| + 1
    have hw : 0 < w := by positivity
    rw [OrliczFun.conjugate_apply, OrliczFun.conjugateVal_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro r ⟨t, _, rfl⟩
    have hident : 1 / (4 * w) - (1 * t - w * t ^ 2) = (2 * w * t - 1) ^ 2 / (4 * w) := by
      field_simp [hw.ne']
      ring
    have hval : Φ m t = w * t ^ 2 := by
      simp [Φ, w]
    rw [hval]
    have hnonneg : 0 ≤ (2 * w * t - 1) ^ 2 / (4 * w) := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * c))
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
  have hev_nat : ∀ᶠ n : ℕ in atTop, c ≤ (Φ (n : ℤ)).conjugate (hΦ (n : ℤ)) 1 :=
    Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite.eventually hev
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev_nat
  set n : ℕ := max N n₀
  have hle_c : c ≤ (Φ (n : ℤ)).conjugate (hΦ (n : ℤ)) 1 := hn₀ n (le_max_right N n₀)
  have hub_n := hconj_ub (n : ℤ)
  have hn_nonneg : (0 : ℝ) ≤ ((n : ℤ) : ℝ) := by positivity
  have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
    rw [abs_of_nonneg hn_nonneg]
    norm_cast
  rw [habs] at hub_n
  have hn_gt : 1 / (4 * c) < (n : ℝ) + 1 := by
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_left N n₀)
    linarith
  have hlt_c : 1 / (4 * ((n : ℝ) + 1)) < c := by
    have hpos_n : 0 < 4 * ((n : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hpos_n]
    have hmul := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hc_pos)).1 hn_gt
    linarith
  linarith

end Witnesses

end PaperLib.MusielakOrliczSeq
