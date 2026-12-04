/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Generalized Loewy Length of One-Dimensional Cohen–Macaulay Local Rings

For a commutative local ring `(R, 𝔪)`, this module defines the generalized Loewy length
`IsLocalRing.genLoewyLength R` as the least integer `i ≥ 1` such that `𝔪 ^ i ≤ Ideal.span {z}` for
some non-zero-divisor `z ∈ 𝔪` (totalized to `0` when no such `i` and `z` exist), and defines the
witness predicate `IsLocalRing.IsGenLoewyWitness R z`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We prove finiteness and attainment over one-dimensional Cohen–Macaulay Noetherian local rings,
establish the Northcott–Rees reduction-number bound `genLoewyLength R ≤ d * (r + 1)` from a
degree-`d` principal reduction, prove regularity and ideal-power contraction
`𝔪 ^ g ≤ (z) * 𝔪 ^ (g - d)` from a left-regular degree-`d` initial form in `gr_𝔪 R`, derive a
graded-piece finrank stability criterion yielding `𝔪 ^ (N + d) ≤ (z) * 𝔪 ^ N` and a principal
reduction of `𝔪 ^ d`, and record field and DVR (`ℤ_(p)`) witness evaluations.

## Main definitions

* `IsLocalRing.genLoewyLength`: the generalized Loewy length of a local ring `(R, 𝔪)`.
* `IsLocalRing.IsGenLoewyWitness`: predicate asserting that `z ∈ 𝔪` is a non-zero-divisor
  satisfying `𝔪 ^ genLoewyLength R ≤ Ideal.span {z}`.

## Main results

* `IsLocalRing.genLoewyLength_def`, `IsLocalRing.isGenLoewyWitness_def`,
  `IsLocalRing.isGenLoewyWitness_iff`, `IsLocalRing.IsGenLoewyWitness.mem_maximalIdeal`,
  `IsLocalRing.IsGenLoewyWitness.mem_nonZeroDivisors`,
  `IsLocalRing.IsGenLoewyWitness.pow_le_span`, `IsLocalRing.genLoewyLength_le_of_pow_le_span`:
  basic unfolding, projections, and upper-bound criterion.
* `IsLocalRing.exists_isGenLoewyWitness_of_ringKrullDim_eq_one`,
  `IsLocalRing.genLoewyLength_pos_of_ringKrullDim_eq_one`: positivity and witness existence over
  one-dimensional Cohen–Macaulay Noetherian local rings.
* `IsLocalRing.genLoewyLength_le_mul_reductionNumberOn_succ`: upper bound `d * (r + 1)` from a
  principal reduction `(z)` of `𝔪 ^ d` with reduction number `r`.
* `IsLocalRing.nonZeroDivisor_of_isLeftRegular_associatedGraded`,
  `IsLocalRing.pow_le_smul_pow_of_pow_le_span_of_isLeftRegular_associatedGraded`: regularity and
  ideal-power contraction `𝔪 ^ g ≤ (z) * 𝔪 ^ (g - d)` from a left-regular initial form in `gr_𝔪 R`.
* `IsLocalRing.pow_le_smul_pow_of_finrank_gradedPiece_le`,
  `IsLocalRing.pow_add_le_span_of_finrank_gradedPiece_le`,
  `IsLocalRing.isReductionOn_pow_of_finrank_gradedPiece_le`,
  `IsLocalRing.reductionNumberOn_pow_le_of_finrank_gradedPiece_le`,
  `IsLocalRing.genLoewyLength_le_add_of_finrank_gradedPiece_le`: graded-piece dimension stability
  criterion yielding `𝔪 ^ (N + d) ≤ (z) * 𝔪 ^ N`, principal reduction, and
  `genLoewyLength R ≤ N + d`.
* `IsLocalRing.genLoewyLength_eq_zero_of_isField`,
  `IsLocalRing.genLoewyLength_eq_one_of_maximalIdeal_eq_span_singleton`,
  `IsLocalRing.isGenLoewyWitness_of_maximalIdeal_eq_span_singleton`,
  `IsLocalRing.genLoewyLength_prime_localization`,
  `IsLocalRing.isGenLoewyWitness_prime_localization`: field evaluation (`0`) and principal maximal
  ideal / `ℤ_(p)` DVR witnesses (`1`).

## References

* M. E. Rossi and G. Valla, *Some remarks on index and generalized Loewy length of a Gorenstein
  local ring*, J. Algebra **193** (1997), no. 2, 577–590, `doi:10.1006/jabr.1997.6770`.
* D. G. Northcott and D. Rees, *Reductions of ideals in local rings*, Math. Proc. Cambridge Philos.
  Soc. **50** (1954), no. 2, 145–158, `doi:10.1017/s0305004100029194`.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Studies in Advanced
  Mathematics **39**, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`,
  ISBN 0-521-56674-6.

## Tags

generalized Loewy length, Cohen–Macaulay local ring, associated graded ring, reduction number
-/

public section

namespace IsLocalRing

section Definitions

/-- The generalized Loewy length of a commutative local ring `(R, 𝔪)`, defined as the least
integer `i ≥ 1` such that `𝔪 ^ i ≤ Ideal.span {z}` for some non-zero-divisor `z ∈ 𝔪` (and `0`
if no such `i` and `z` exist). -/
@[expose]
noncomputable def genLoewyLength (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ ∃ z ∈ maximalIdeal R, z ∈ nonZeroDivisors R ∧
    maximalIdeal R ^ i ≤ Ideal.span {z}}

/-- Definitional unfolding of `IsLocalRing.genLoewyLength`. -/
theorem genLoewyLength_def (R : Type*) [CommRing R] [IsLocalRing R] :
    genLoewyLength R =
      sInf {i : ℕ | 1 ≤ i ∧ ∃ z ∈ maximalIdeal R, z ∈ nonZeroDivisors R ∧
        maximalIdeal R ^ i ≤ Ideal.span {z}} := (rfl)

/-- An element `z : R` is a generalized Loewy witness for `(R, 𝔪)` if `z ∈ 𝔪`, `z` is a
non-zero-divisor, and `𝔪 ^ genLoewyLength R ≤ Ideal.span {z}`. -/
@[expose]
def IsGenLoewyWitness (R : Type*) [CommRing R] [IsLocalRing R] (z : R) : Prop :=
  z ∈ maximalIdeal R ∧ z ∈ nonZeroDivisors R ∧
    maximalIdeal R ^ genLoewyLength R ≤ Ideal.span {z}

/-- Definitional unfolding of `IsLocalRing.IsGenLoewyWitness`. -/
theorem isGenLoewyWitness_def (R : Type*) [CommRing R] [IsLocalRing R] (z : R) :
    IsGenLoewyWitness R z =
      (z ∈ maximalIdeal R ∧ z ∈ nonZeroDivisors R ∧
        maximalIdeal R ^ genLoewyLength R ≤ Ideal.span {z}) := (rfl)

/-- Unfolding equivalence for `IsLocalRing.IsGenLoewyWitness`. -/
@[simp, grind =]
lemma isGenLoewyWitness_iff (R : Type*) [CommRing R] [IsLocalRing R] (z : R) :
    IsGenLoewyWitness R z ↔
      z ∈ maximalIdeal R ∧ z ∈ nonZeroDivisors R ∧
        maximalIdeal R ^ genLoewyLength R ≤ Ideal.span {z} := Iff.rfl

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Every generalized Loewy witness belongs to the maximal ideal `maximalIdeal R`. -/
theorem IsGenLoewyWitness.mem_maximalIdeal {z : R} (hz : IsGenLoewyWitness R z) :
    z ∈ maximalIdeal R := hz.1

/-- Every generalized Loewy witness is a non-zero-divisor of `R`. -/
theorem IsGenLoewyWitness.mem_nonZeroDivisors {z : R} (hz : IsGenLoewyWitness R z) :
    z ∈ nonZeroDivisors R := hz.2.1

/-- Every generalized Loewy witness `z` satisfies `maximalIdeal R ^ genLoewyLength R ≤ (z)`. -/
theorem IsGenLoewyWitness.pow_le_span {z : R} (hz : IsGenLoewyWitness R z) :
    maximalIdeal R ^ genLoewyLength R ≤ Ideal.span {z} := hz.2.2

/-- Upper bound on `IsLocalRing.genLoewyLength` from an explicit power containment
`maximalIdeal R ^ i ≤ Ideal.span {z}` with `1 ≤ i`, `z ∈ maximalIdeal R`, and
`z ∈ nonZeroDivisors R`. -/
theorem genLoewyLength_le_of_pow_le_span {i : ℕ} (hi : 1 ≤ i) {z : R}
    (hz_mem : z ∈ maximalIdeal R) (hz_nzd : z ∈ nonZeroDivisors R)
    (hpow : maximalIdeal R ^ i ≤ Ideal.span {z}) :
    genLoewyLength R ≤ i :=
  Nat.sInf_le ⟨hi, z, hz_mem, hz_nzd, hpow⟩

end Definitions

section ExistenceAndReductionBound

private lemma genLoewyLength_set_nonempty_of_ringKrullDim_eq_one {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    (hcm : Module.IsCohenMacaulay R R) :
    {i : ℕ | 1 ≤ i ∧ ∃ z ∈ maximalIdeal R, z ∈ nonZeroDivisors R ∧
      maximalIdeal R ^ i ≤ Ideal.span {z}}.Nonempty := by
  have hdepth_eq : (depth (ModuleCat.of R R) : WithBot ℕ∞) = 1 := by
    rw [Module.IsCohenMacaulay.depth_eq hcm, Module.supportDim_self_eq_ringKrullDim, hdim]
  have hdepth_ne : depth (ModuleCat.of R R) ≠ 0 := fun h0 ↦ by simp [h0] at hdepth_eq
  obtain ⟨a, ha_mem, ha_reg⟩ := exists_isSMulRegular_of_depth_ne_zero hdepth_ne
  have ha_nzd : a ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ha_reg (by simpa [smul_eq_mul] using hx)
  have hquot_dim : ringKrullDim (R ⧸ Ideal.span {a}) = 0 := by
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      ha_nzd ha_mem
    rw [hdim] at hsucc
    obtain ⟨a', b', ha', hb', hab⟩ := WithBot.add_eq_coe.mp hsucc
    rw [← WithBot.coe_one, WithBot.coe_inj] at hb'
    subst hb'
    cases a' with
    | top => simp at hab
    | coe m =>
      norm_cast at hab
      simp [← ha', show m = 0 by omega]
  have ha_ne_top : Ideal.span {a} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr ha_mem)
  obtain ⟨k, hk⟩ := (ringKrullDim_quotient_eq_zero_iff_exists_maximalIdeal_pow_le ha_ne_top).mp
    hquot_dim
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ ha_ne_top <| top_le_iff.mp <| by
    simpa [hk0] using hk
  exact ⟨k, hk_pos, a, ha_mem, ha_nzd, hk⟩

/-- Over a one-dimensional Cohen–Macaulay Noetherian local ring `R`, `IsLocalRing.genLoewyLength R`
is attained by some generalized Loewy witness `z : R`. -/
theorem exists_isGenLoewyWitness_of_ringKrullDim_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) (hcm : Module.IsCohenMacaulay R R) :
    ∃ z : R, IsGenLoewyWitness R z := by
  obtain ⟨_, z, hz_mem, hz_nzd, hpow⟩ :=
    Nat.sInf_mem (genLoewyLength_set_nonempty_of_ringKrullDim_eq_one hdim hcm)
  exact ⟨z, hz_mem, hz_nzd, hpow⟩

/-- Over a one-dimensional Cohen–Macaulay Noetherian local ring `R`, `IsLocalRing.genLoewyLength R`
is at least `1`. -/
theorem genLoewyLength_pos_of_ringKrullDim_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) (hcm : Module.IsCohenMacaulay R R) :
    1 ≤ genLoewyLength R :=
  (Nat.sInf_mem (genLoewyLength_set_nonempty_of_ringKrullDim_eq_one hdim hcm)).1

/-- If `z ∈ maximalIdeal R ^ d` (`1 ≤ d`) is a non-zero-divisor generating a principal reduction
of `maximalIdeal R ^ d` on `R`, then `genLoewyLength R ≤ d * (r + 1)`, where `r` is the reduction
number of `maximalIdeal R ^ d` with respect to `Ideal.span {z}`. -/
theorem genLoewyLength_le_mul_reductionNumberOn_succ {R : Type*} [CommRing R] [IsLocalRing R]
    {d : ℕ} (hd : 1 ≤ d) {z : R} (hz_mem : z ∈ maximalIdeal R ^ d)
    (hz_nzd : z ∈ nonZeroDivisors R)
    (hred : (Ideal.span {z}).IsReductionOn (maximalIdeal R ^ d) R) :
    genLoewyLength R ≤ d * ((Ideal.span {z}).reductionNumberOn (maximalIdeal R ^ d) R + 1) := by
  set r := (Ideal.span {z}).reductionNumberOn (maximalIdeal R ^ d) R
  have hspec := hred.reductionNumberOn_spec
  simp only [Ideal.smul_eq_mul, Ideal.mul_top] at hspec
  have hpow : maximalIdeal R ^ (d * (r + 1)) ≤ Ideal.span {z} := by
    rw [pow_mul (maximalIdeal R) d (r + 1), ← hspec]
    exact Ideal.mul_le_left
  have hz_max : z ∈ maximalIdeal R :=
    ((Ideal.pow_le_pow_right hd).trans_eq (pow_one (maximalIdeal R))) hz_mem
  exact genLoewyLength_le_of_pow_le_span (Nat.mul_pos hd (Nat.succ_pos r)) hz_max hz_nzd hpow

end ExistenceAndReductionBound

section AssociatedGradedRegularity

/-- Over a Noetherian local ring `(R, 𝔪)`, if `z ∈ 𝔪 ^ d` has a left-regular initial form in
degree `d` of `gr_𝔪 R`, then `z` is a non-zero-divisor in `R`. -/
theorem nonZeroDivisor_of_isLeftRegular_associatedGraded {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} {z : R} (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩)) :
    z ∈ nonZeroDivisors R := by
  classical
  refine mem_nonZeroDivisors_iff_left.mpr fun a hza ↦ ?_
  by_contra ha0
  have hinf : ⨅ m : ℕ, maximalIdeal R ^ m = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n : ℕ, a ∉ maximalIdeal R ^ n := by
    by_contra hmem
    push Not at hmem
    have ha_bot : a ∈ (⊥ : Ideal R) := hinf ▸ (Submodule.mem_iInf _).mpr hmem
    exact ha0 ha_bot
  have hn_pos : 0 < Nat.find hex := (Nat.find_pos hex).mpr fun h0 ↦ by
    rw [pow_zero, Ideal.one_eq_top] at h0
    exact h0 Submodule.mem_top
  let m := Nat.find hex - 1
  have hm_not : a ∉ maximalIdeal R ^ (m + 1) := by
    simpa [m, Nat.sub_add_cancel hn_pos] using Nat.find_spec hex
  have hm_mem : a ∈ maximalIdeal R ^ m := by
    simpa [not_not] using Nat.find_min hex (Nat.sub_lt hn_pos Nat.one_pos)
  have hmul0 : Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩ *
      Ideal.AssociatedGraded.mk (maximalIdeal R) m ⟨a, hm_mem⟩ = 0 := by
    rw [Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
    change z * a ∈ maximalIdeal R ^ (d + m + 1)
    rw [hza]
    exact zero_mem _
  have hmk0 : Ideal.AssociatedGraded.mk (maximalIdeal R) m ⟨a, hm_mem⟩ = 0 :=
    hreg (by simpa only [mul_zero] using hmul0)
  exact hm_not ((Ideal.AssociatedGraded.mk_eq_zero_iff ⟨a, hm_mem⟩).mp hmk0)

/-- If `z ∈ 𝔪 ^ d` has a left-regular initial form in degree `d` of `gr_𝔪 R` and
`𝔪 ^ g ≤ Ideal.span {z}` for some `g ≥ d`, then `𝔪 ^ g ≤ Ideal.span {z} * 𝔪 ^ (g - d)`. -/
theorem pow_le_smul_pow_of_pow_le_span_of_isLeftRegular_associatedGraded
    {R : Type*} [CommRing R] [IsLocalRing R] {d g : ℕ} (hdg : d ≤ g) {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hpow : maximalIdeal R ^ g ≤ Ideal.span {z}) :
    maximalIdeal R ^ g ≤ Ideal.span {z} * maximalIdeal R ^ (g - d) := by
  intro y hy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hpow hy)
  have hstep : ∀ k : ℕ, k ≤ g - d → a ∈ maximalIdeal R ^ k := fun k ↦ by
    induction k with
    | zero =>
      intro _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro hk
      have hak : a ∈ maximalIdeal R ^ k := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hmul0 : Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩ *
          Ideal.AssociatedGraded.mk (maximalIdeal R) k ⟨a, hak⟩ = 0 := by
        rw [Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
        exact Ideal.pow_le_pow_right (by omega) hy
      have hmk0 : Ideal.AssociatedGraded.mk (maximalIdeal R) k ⟨a, hak⟩ = 0 :=
        hreg (by simpa only [mul_zero] using hmul0)
      exact (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨a, hak⟩).mp hmk0
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) (hstep (g - d) le_rfl)

end AssociatedGradedRegularity

section GradedFinrankStability

private lemma gradedMul_right_injective_of_isLeftRegular {R : Type*} [CommRing R]
    {I : Ideal R} {d : ℕ} {z : R} (hz : z ∈ I ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk I d ⟨z, hz⟩)) (m : ℕ) :
    Function.Injective
      ((Ideal.gradedMul I m d).flip (Submodule.Quotient.mk ⟨z, hz⟩)) := by
  intro w₁ w₂ hw
  rw [← sub_eq_zero] at hw ⊢
  rw [← map_sub] at hw
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (w₁ - w₂)
  rw [← hx] at hw ⊢
  have hmul0 : Ideal.AssociatedGraded.mk I d ⟨z, hz⟩ * Ideal.AssociatedGraded.mk I m x = 0 := by
    rw [Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
    change z * (x : R) ∈ I ^ (d + m + 1)
    rw [mul_comm z (x : R), add_comm d m]
    have hxz : (x : R) * z ∈ I ^ (m + d) := (pow_add I m d).symm ▸ Ideal.mul_mem_mul x.2 hz
    rw [← Ideal.gradedPiece_mk_eq_zero_iff ⟨(x : R) * z, hxz⟩]
    simpa only [LinearMap.flip_apply, Ideal.gradedMul_mk] using hw
  have hmk0 : Ideal.AssociatedGraded.mk I m x = 0 :=
    hreg (by simpa only [mul_zero] using hmul0)
  rw [Ideal.gradedPiece_mk_eq_zero_iff]
  exact (Ideal.AssociatedGraded.mk_eq_zero_iff x).mp hmk0

/-- Over a Noetherian local `k`-algebra `(R, 𝔪)` (for a field `k`), if `z ∈ 𝔪 ^ d` has a
left-regular initial form in degree `d` of `gr_𝔪 R`, every graded piece of degree `m ≥ N` is
finite-dimensional over `k`, and `dim_k (𝔪^{m+d} / 𝔪^{m+d+1}) ≤ dim_k (𝔪^m / 𝔪^{m+1})` for all
`m ≥ N`, then `𝔪 ^ (N + d) ≤ Ideal.span {z} * 𝔪 ^ N`. -/
theorem pow_le_smul_pow_of_finrank_gradedPiece_le {R k : Type*} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {d N : ℕ} {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    maximalIdeal R ^ (N + d) ≤ Ideal.span {z} * maximalIdeal R ^ N := by
  let m := maximalIdeal R
  have : Module.Finite k (m.GradedPiece N) := hfin N le_rfl
  have : Module.Finite k (m.GradedPiece (N + d)) := hfin (N + d) (Nat.le_add_right N d)
  let fR : m.GradedPiece N →ₗ[R] m.GradedPiece (N + d) :=
    (Ideal.gradedMul m N d).flip (Submodule.Quotient.mk ⟨z, hz⟩)
  let f : m.GradedPiece N →ₗ[k] m.GradedPiece (N + d) := fR.restrictScalars k
  have hf_inj : Function.Injective f :=
    gradedMul_right_injective_of_isLeftRegular hz hreg N
  have hfin_eq :
      Module.finrank k (LinearMap.range f) = Module.finrank k (m.GradedPiece (N + d)) :=
    le_antisymm (Submodule.finrank_le (LinearMap.range f))
      ((LinearMap.finrank_range_of_inj hf_inj).symm ▸ hle N le_rfl)
  have hf_surj : Function.Surjective f :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin_eq)
  have hNN : m ^ (N + d) ≤ (Ideal.span {z} * m ^ N) ⊔ m • (m ^ (N + d)) := by
    intro y hy
    obtain ⟨w, hw⟩ := hf_surj (Submodule.Quotient.mk ⟨y, hy⟩)
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have haz : (a : R) * z ∈ m ^ (N + d) := (pow_add m N d).symm ▸ Ideal.mul_mem_mul a.2 hz
    have hw' : (Submodule.Quotient.mk ⟨(a : R) * z, haz⟩ : m.GradedPiece (N + d)) =
        Submodule.Quotient.mk ⟨y, hy⟩ := by
      simpa only [f, fR, LinearMap.coe_restrictScalars, LinearMap.flip_apply,
        Ideal.gradedMul_mk] using hw
    have hdiff : y - (a : R) * z ∈ m ^ (N + d + 1) := by
      refine (Ideal.gradedPiece_mk_eq_zero_iff ⟨y - (a : R) * z, sub_mem hy haz⟩).mp ?_
      change (Submodule.Quotient.mk ⟨y, hy⟩ : m.GradedPiece (N + d)) -
        Submodule.Quotient.mk ⟨(a : R) * z, haz⟩ = 0
      exact sub_eq_zero.mpr hw'.symm
    have hza : (a : R) * z ∈ Ideal.span {z} * m ^ N := by
      rw [mul_comm (a : R) z]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) a.2
    have hrem : y - (a : R) * z ∈ m • (m ^ (N + d)) := by
      rw [Ideal.smul_eq_mul, ← pow_succ']
      exact hdiff
    rw [show y = (a : R) * z + (y - (a : R) * z) by ring]
    exact Submodule.add_mem_sup hza hrem
  exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (ringJacobson_eq_maximalIdeal R).ge hNN

/-- Under the hypotheses of `pow_le_smul_pow_of_finrank_gradedPiece_le`, we have
`maximalIdeal R ^ (N + d) ≤ Ideal.span {z}`. -/
theorem pow_add_le_span_of_finrank_gradedPiece_le {R k : Type*} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {d N : ℕ} {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    maximalIdeal R ^ (N + d) ≤ Ideal.span {z} :=
  (pow_le_smul_pow_of_finrank_gradedPiece_le hz hreg hfin hle).trans Ideal.mul_le_left

private lemma span_singleton_mul_pow_eq_pow_succ_of_finrank_gradedPiece_le
    {R k : Type*} [Field k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    {d N : ℕ} (hd : 1 ≤ d) {z : R} (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    Ideal.span {z} * (maximalIdeal R ^ d) ^ N = (maximalIdeal R ^ d) ^ (N + 1) := by
  have hdN : N ≤ d * N := Nat.le_mul_of_pos_left N hd
  have hle_mul := pow_le_smul_pow_of_finrank_gradedPiece_le hz hreg
    (fun m hm ↦ hfin m (hdN.trans hm)) (fun m hm ↦ hle m (hdN.trans hm))
  refine le_antisymm ?_ ?_
  · rw [pow_succ']
    exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  · rw [← pow_mul (maximalIdeal R) d (N + 1), ← pow_mul (maximalIdeal R) d N, mul_add, mul_one]
    exact hle_mul

/-- Under the hypotheses of `pow_le_smul_pow_of_finrank_gradedPiece_le` with `1 ≤ d`,
`Ideal.span {z}` is a reduction of `maximalIdeal R ^ d` on `R`. -/
theorem isReductionOn_pow_of_finrank_gradedPiece_le {R k : Type*} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {d N : ℕ} (hd : 1 ≤ d) {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    (Ideal.span {z}).IsReductionOn (maximalIdeal R ^ d) R :=
  (Ideal.isReductionOn_ring_iff _ _).mpr
    ⟨(Ideal.span_singleton_le_iff_mem _).mpr hz, N,
      span_singleton_mul_pow_eq_pow_succ_of_finrank_gradedPiece_le hd hz hreg hfin hle⟩

/-- Under the hypotheses of `pow_le_smul_pow_of_finrank_gradedPiece_le` with `1 ≤ d`, the
reduction number of `maximalIdeal R ^ d` with respect to `Ideal.span {z}` on `R` is at most
`N`. -/
theorem reductionNumberOn_pow_le_of_finrank_gradedPiece_le {R k : Type*} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {d N : ℕ} (hd : 1 ≤ d) {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    (Ideal.span {z}).reductionNumberOn (maximalIdeal R ^ d) R ≤ N := by
  have hred := isReductionOn_pow_of_finrank_gradedPiece_le hd hz hreg hfin hle
  rw [hred.reductionNumberOn_le_iff N]
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
    span_singleton_mul_pow_eq_pow_succ_of_finrank_gradedPiece_le hd hz hreg hfin hle

/-- Under the hypotheses of `pow_le_smul_pow_of_finrank_gradedPiece_le` with `1 ≤ d`,
`IsLocalRing.genLoewyLength R ≤ N + d`. -/
theorem genLoewyLength_le_add_of_finrank_gradedPiece_le {R k : Type*} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {d N : ℕ} (hd : 1 ≤ d) {z : R}
    (hz : z ∈ maximalIdeal R ^ d)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) d ⟨z, hz⟩))
    (hfin : ∀ m ≥ N, Module.Finite k ((maximalIdeal R).GradedPiece m))
    (hle : ∀ m ≥ N,
      Module.finrank k ((maximalIdeal R).GradedPiece (m + d)) ≤
        Module.finrank k ((maximalIdeal R).GradedPiece m)) :
    genLoewyLength R ≤ N + d := by
  have hz_max : z ∈ maximalIdeal R :=
    ((Ideal.pow_le_pow_right hd).trans_eq (pow_one (maximalIdeal R))) hz
  have hz_nzd : z ∈ nonZeroDivisors R :=
    nonZeroDivisor_of_isLeftRegular_associatedGraded hz hreg
  have hpow : maximalIdeal R ^ (N + d) ≤ Ideal.span {z} :=
    pow_add_le_span_of_finrank_gradedPiece_le hz hreg hfin hle
  exact genLoewyLength_le_of_pow_le_span (le_trans hd (Nat.le_add_left d N)) hz_max hz_nzd hpow

end GradedFinrankStability

section Witnesses

/-- Over a field `R`, `IsLocalRing.genLoewyLength R = 0` because `maximalIdeal R = ⊥` contains
no non-zero-divisor. -/
theorem genLoewyLength_eq_zero_of_isField {R : Type*} [CommRing R] [IsLocalRing R]
    (hR : IsField R) : genLoewyLength R = 0 := by
  have hmax : maximalIdeal R = ⊥ := (isField_iff_maximalIdeal_eq).mp hR
  have hemp : {i : ℕ | 1 ≤ i ∧ ∃ z ∈ maximalIdeal R, z ∈ nonZeroDivisors R ∧
      maximalIdeal R ^ i ≤ Ideal.span {z}} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨z, hz_mem, hz_nzd, _⟩
    rw [hmax, Submodule.mem_bot] at hz_mem
    subst hz_mem
    exact one_ne_zero (mem_nonZeroDivisors_iff_left.mp hz_nzd 1 (zero_mul 1))
  rw [genLoewyLength_def, hemp, Nat.sInf_empty]

/-- If the maximal ideal of `(R, 𝔪)` is generated by a non-zero-divisor `z`, then
`IsLocalRing.genLoewyLength R = 1`. -/
theorem genLoewyLength_eq_one_of_maximalIdeal_eq_span_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] {z : R} (hz_span : maximalIdeal R = Ideal.span {z})
    (hz_nzd : z ∈ nonZeroDivisors R) : genLoewyLength R = 1 := by
  have hz_mem : z ∈ maximalIdeal R := hz_span ▸ Ideal.mem_span_singleton_self z
  have hpow : maximalIdeal R ^ 1 ≤ Ideal.span {z} :=
    le_of_eq ((pow_one (maximalIdeal R)).trans hz_span)
  have hmem := Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ ∃ w ∈ maximalIdeal R, w ∈ nonZeroDivisors R ∧
    maximalIdeal R ^ i ≤ Ideal.span {w}}) ⟨1, le_rfl, z, hz_mem, hz_nzd, hpow⟩
  exact le_antisymm (genLoewyLength_le_of_pow_le_span le_rfl hz_mem hz_nzd hpow) hmem.1

/-- If `maximalIdeal R = Ideal.span {z}` for a non-zero-divisor `z`, then `z` is a generalized
Loewy witness for `R`. -/
theorem isGenLoewyWitness_of_maximalIdeal_eq_span_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] {z : R} (hz_span : maximalIdeal R = Ideal.span {z})
    (hz_nzd : z ∈ nonZeroDivisors R) : IsGenLoewyWitness R z := by
  refine ⟨hz_span ▸ Ideal.mem_span_singleton_self z, hz_nzd, ?_⟩
  rw [genLoewyLength_eq_one_of_maximalIdeal_eq_span_singleton hz_span hz_nzd, pow_one, hz_span]

private lemma prime_mem_nonZeroDivisors_localization (p : ℕ) [Fact p.Prime] :
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p ∈
      nonZeroDivisors (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)}))
  exact mem_nonZeroDivisors_of_ne_zero
    (by simpa using hinj.ne (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- For every prime `p`, the localization `ℤ_(p)` has generalized Loewy length `1`. -/
theorem genLoewyLength_prime_localization (p : ℕ) [Fact p.Prime] :
    genLoewyLength (Localization.AtPrime (Ideal.span {(p : ℤ)})) = 1 :=
  genLoewyLength_eq_one_of_maximalIdeal_eq_span_singleton
    ((ofList_singleton_prime_localization_eq_maximalIdeal p).symm.trans (Ideal.ofList_singleton _))
    (prime_mem_nonZeroDivisors_localization p)

/-- For every prime `p`, the image of `p` in `ℤ_(p)` is a generalized Loewy witness. -/
theorem isGenLoewyWitness_prime_localization (p : ℕ) [Fact p.Prime] :
    IsGenLoewyWitness (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p) :=
  isGenLoewyWitness_of_maximalIdeal_eq_span_singleton
    ((ofList_singleton_prime_localization_eq_maximalIdeal p).symm.trans (Ideal.ofList_singleton _))
    (prime_mem_nonZeroDivisors_localization p)

end Witnesses

end IsLocalRing
