/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3.SchwartzBruhat
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Basic

/-!
# `S`-Local Adelic Theta Functions `Φ_{F,S}` and Estimates over the `S`-Idele Classes

For a number field `F`, a finite set `S` of finite places of `F`, and an `S`-local
Schwartz–Bruhat function `f ∈ 𝓢(A_{F,S})`, this module defines the **`S`-local adelic theta
function**
$$\Phi_{F,S}(f)(g) := \sum_{\xi \in \mathcal{O}_{F,S} \setminus \{0\}} f(g \xi)
\qquad (g \in \mathrm{GL}_1(A_{F,S}))$$
and establishes its convergence, continuity, `𝒪_{F,S}ˣ`-invariance (so it descends to the
`S`-idele class group `J_{F,S} = GL_1(A_{F,S}) / 𝒪_{F,S}ˣ`), linearity, and rapid-decay estimates
uniformly on bounded subsets of `𝓢(A_{F,S})`.

## Main declarations

- `NumberField.sIntegerNonzero`: the index type `{ξ : 𝒪_{F,S} // ξ ≠ 0}`.
- `NumberField.sLocalTheta`: the `S`-local adelic theta series `Φ_{F,S}(f)(g)`.
- `NumberField.summable_sLocalTheta_norm`, `NumberField.summable_sLocalTheta`: absolute
  convergence for every `f ∈ 𝓢(A_{F,S})` and `g ∈ GL_1(A_{F,S})`.
- `NumberField.tendstoUniformlyOn_sLocalTheta_of_isCompact`: uniform absolute convergence on
  every compact subset of `GL_1(A_{F,S})`.
- `NumberField.continuous_sLocalTheta`: continuity on `GL_1(A_{F,S})`.
- `NumberField.sLocalTheta_mul_sUnitEmbedding`: `𝒪_{F,S}ˣ`-invariance.
- `NumberField.sLocalThetaClass`, `NumberField.continuous_sLocalThetaClass`: descent to a
  continuous function on the `S`-idele class group `J_{F,S}`.
- `NumberField.sLocalThetaClassOp`: the `ℂ`-linear theta operator `𝓢(A_{F,S}) →ₗ[ℂ] C(J_{F,S}, ℂ)`.
- `NumberField.sLocalTheta_decay_single`: rapid decay `‖Φ_{F,S}(f)(g)‖ ≤ C_N |g|_{F,S}^{-N}`
  for every `f ∈ 𝓢(A_{F,S})` and `N : ℕ`.
- `NumberField.sLocalTheta_decay_isVonNBounded_ge_one`: uniform rapid decay on any von Neumann
  bounded subset `B ⊆ 𝓢(A_{F,S})` for all `|g|_{F,S} ≥ 1` and all `N : ℕ`.
- `NumberField.sLocalTheta_decay_isVonNBounded`: uniform rapid decay on `B` for `|g|_{F,S} > T`.

## References

- J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, 1950.
- A. Weil, *Basic Number Theory*, Chapter VII.
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.mixedEmbedding TauCeti Topology
open scoped NNReal NumberField SchwartzMap WithZero

-- Infinite places carry no computable real/complex decidability; matching Mathlib's `mixedSpace`
-- instances supplies `Fintype` on subtypes of `InfinitePlace F`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The nonzero `S`-integers `𝒪_{F,S} \ {0}`. -/
abbrev sIntegerNonzero : Type _ :=
  {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).integer F // (ξ : F) ≠ 0}

/-! ### Archimedean Norm and Finite-Level Lattice Reduction -/

omit [NumberField F] in
/-- For an infinite adele `x`, the `mixedSpace` norm at an infinite place `w` coincides with the
completion norm `‖x w‖`. -/
theorem normAtPlace_archToMixed (w : InfinitePlace F) (x : InfiniteAdeleRing F) :
    normAtPlace w (archToMixed F x) = ‖x w‖ := by
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    change ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (x w)‖ = ‖x w‖
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) (x w)
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hwc]
    change ‖InfinitePlace.Completion.extensionEmbedding w (x w)‖ = ‖x w‖
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (x w)

/-- Scaling an infinite adele `x` by `sLocalIdeleBalancedScale F S t` multiplies every
`normAtPlace` coordinate by `t^(1/[F:ℚ])`. -/
theorem normAtPlace_archToMixed_balancedScale (w : InfinitePlace F) (t : ℝ≥0ˣ)
    (x : InfiniteAdeleRing F) :
    normAtPlace w (archToMixed F ((sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).1 * x)) =
      (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ F : ℝ)⁻¹) * normAtPlace w (archToMixed F x) := by
  rw [map_mul, map_mul, normAtPlace_archToMixed, ← coe_sLocalIdeleInfCoord,
    coe_sLocalIdeleInfCoord_balancedScale, InfinitePlace.Completion.norm_ofReal, NNReal.abs_eq,
    NNReal.coe_rpow]

/-- If `c ≥ 0` lower-bounds `‖y w‖` at every infinite place `w`, then
`c * ‖archToMixed F x‖ ≤ ‖archToMixed F (y * x)‖`. -/
theorem mul_norm_archToMixed_le {c : ℝ} (y x : InfiniteAdeleRing F)
    (hy : ∀ w : InfinitePlace F, c ≤ ‖y w‖) :
    c * ‖archToMixed F x‖ ≤ ‖archToMixed F (y * x)‖ := by
  rw [norm_eq_sup'_normAtPlace, norm_eq_sup'_normAtPlace]
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w : InfinitePlace F ↦ normAtPlace w (archToMixed F x))
  rw [hw₀]
  calc c * normAtPlace w₀ (archToMixed F x)
      ≤ ‖y w₀‖ * normAtPlace w₀ (archToMixed F x) :=
        mul_le_mul_of_nonneg_right (hy w₀) (normAtPlace_nonneg w₀ _)
    _ = normAtPlace w₀ (archToMixed F (y * x)) := by
        rw [map_mul, map_mul, normAtPlace_archToMixed, normAtPlace_archToMixed]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun w' ↦ normAtPlace w' (archToMixed F (y * x))) :=
        Finset.le_sup' (fun w' ↦ normAtPlace w' (archToMixed F (y * x))) (Finset.mem_univ w₀)

/-- `‖archToMixed F (δ(t) * x)‖ = t^(1/[F:ℚ]) * ‖archToMixed F x‖`. -/
theorem norm_archToMixed_balancedScale (t : ℝ≥0ˣ) (x : InfiniteAdeleRing F) :
    ‖archToMixed F ((sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).1 * x)‖ =
      (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ F : ℝ)⁻¹) * ‖archToMixed F x‖ := by
  have ht0 : 0 ≤ (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ F : ℝ)⁻¹) := by positivity
  rw [norm_eq_sup'_normAtPlace, norm_eq_sup'_normAtPlace]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
    rw [normAtPlace_archToMixed_balancedScale]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun w' ↦ normAtPlace w' (archToMixed F x)) (Finset.mem_univ w)) ht0
  · obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun w : InfinitePlace F ↦ normAtPlace w (archToMixed F x))
    rw [hw₀, ← normAtPlace_archToMixed_balancedScale F S w₀ t x]
    exact Finset.le_sup'
      (fun w' ↦ normAtPlace w' (archToMixed F
        ((sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).1 * x))) (Finset.mem_univ w₀)

/-- The `ℤ`-rank of `mixedEmbedding.integerLattice F` equals `[F : ℚ]`. -/
theorem finrank_integerLattice_eq :
    Module.finrank ℤ (mixedEmbedding.integerLattice F) = Module.finrank ℚ F := by
  have heq : mixedEmbedding.integerLattice F = Submodule.span ℤ (Set.range (latticeBasis F)) :=
    (span_latticeBasis F).symm
  rw [heq]
  have hli : LinearIndependent ℤ (latticeBasis F) :=
    (latticeBasis F).linearIndependent.restrict_scalars' ℤ
  rw [finrank_span_eq_card hli]
  have hrank : Module.finrank ℤ (𝓞 F) = Module.finrank ℚ F := RingOfIntegers.rank F
  rw [← hrank, ← Module.finrank_eq_card_chooseBasisIndex]

/-- **Finite-level denominator clearing**: given `m : ℕ` and a positive lower bound `c > 0`, there
exists a nonzero algebraic integer `d : 𝓞 F` such that whenever `y ∈ GL_1(A_{F,S})` has
`c ≤ ‖y_v‖` for all `v ∈ S`, every `ξ ∈ 𝒪_{F,S}` satisfying `(y * ξ)_f ∈ K_m` has
`d * ξ ∈ 𝓞 F` (embedded in `F`). -/
theorem exists_clearing_integer (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ d : 𝓞 F, d ≠ 0 ∧
      ∀ (y : SLocalIdeleGroup F S) (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).integer F),
        (∀ v : S, c ≤ ‖(sLocalIdeleFinCoord v y : v.1.adicCompletion F)‖) →
        ((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ∈ sLocalFiniteBall F S m →
        ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (d : F) * (ξ : F) := by
  classical
  -- Translate the valuation bound `Valued.v z ≤ exp m` into a real norm bound `R v`.
  let T : Finset (FinitePlace F) := S.image FinitePlace.mk
  let R : FinitePlace F → ℝ := fun w ↦
    ((w.maximalIdeal.asIdeal.absNorm : ℝ) ^ (m : ℤ)) / c
  have hR : ∀ w ∈ T, 0 ≤ R w := fun w _ ↦ by
    dsimp only [R]
    exact div_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) hc.le
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_mul_apply_le (K := F) T hR
  refine ⟨d, hd0, fun y ξ hy hball ↦ ?_⟩
  -- Check `v.valuation F (d * ξ) ≤ 1` for every finite place `v`.
  suffices hval : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((d : F) * (ξ : F)) ≤ 1 by
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F
      ((d : F) * (ξ : F)) hval
    exact ⟨a, ha⟩
  intro v
  by_cases hv : v ∈ S
  · -- At `v ∈ S`, use `FinitePlace.mk_apply_le_one_iff` via `‖y_v * ξ‖ ≤ N(v)^m`.
    rw [← FinitePlace.mk_apply_le_one_iff, map_mul]
    have hball_v : Valued.v (((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ⟨v, hv⟩) ≤
        WithZero.exp (m : ℤ) := (mem_sLocalFiniteBall_iff F S m _).mp hball ⟨v, hv⟩
    have hnorm_prod :
        ‖((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ⟨v, hv⟩‖ ≤
          (v.asIdeal.absNorm : ℝ) ^ (m : ℤ) := by
      set z : v.adicCompletion F :=
        ((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ⟨v, hv⟩
      by_cases hz : z = 0
      · rw [hz, norm_zero]
        exact zpow_nonneg (Nat.cast_nonneg _) _
      · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hz]
        have hvz0 : Valued.v z ≠ 0 := (Valued.v).ne_zero_iff.mpr hz
        have hlog : WithZero.log (Valued.v z) ≤ (m : ℤ) := by
          rw [← WithZero.exp_le_exp, WithZero.exp_log hvz0]
          exact hball_v
        have habs_pos : 0 < v.asIdeal.absNorm :=
          Nat.pos_of_ne_zero
            (Ideal.absNorm_ne_zero_of_nonZeroDivisors
              ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
        have habs_ge : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt habs_pos
        exact zpow_le_zpow_right₀ habs_ge hlog
    have hnorm_eq :
        ‖((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ⟨v, hv⟩‖ =
          ‖(sLocalIdeleFinCoord ⟨v, hv⟩ y : v.adicCompletion F)‖ * FinitePlace.mk v (ξ : F) := by
      rw [Prod.snd_mul, Pi.mul_apply, norm_mul, ← coe_sLocalIdeleFinCoord, sIntegerEmbedding_snd,
        FinitePlace.mk_apply]
      rfl
    have hxi_le : FinitePlace.mk v (ξ : F) ≤ R (FinitePlace.mk v) := by
      have hcy : c * FinitePlace.mk v (ξ : F) ≤ (v.asIdeal.absNorm : ℝ) ^ (m : ℤ) := by
        calc c * FinitePlace.mk v (ξ : F)
            ≤ ‖(sLocalIdeleFinCoord ⟨v, hv⟩ y : v.adicCompletion F)‖ * FinitePlace.mk v (ξ : F) :=
              mul_le_mul_of_nonneg_right (hy ⟨v, hv⟩) (apply_nonneg _ _)
          _ = ‖((y : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ).2 ⟨v, hv⟩‖ := hnorm_eq.symm
          _ ≤ (v.asIdeal.absNorm : ℝ) ^ (m : ℤ) := hnorm_prod
      have hmax : (FinitePlace.mk v).maximalIdeal = v :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply v
      dsimp only [R]
      rw [hmax, le_div_iff₀ hc, mul_comm]
      exact hcy
    have hmemT : FinitePlace.mk v ∈ T := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    calc FinitePlace.mk v (d : F) * FinitePlace.mk v (ξ : F)
        ≤ FinitePlace.mk v (d : F) * R (FinitePlace.mk v) :=
          mul_le_mul_of_nonneg_left hxi_le (apply_nonneg _ _)
      _ ≤ 1 := hd (FinitePlace.mk v) hmemT
  · -- Outside `S`, both `d ∈ 𝓞 F` and `ξ ∈ 𝒪_{F,S}` have valuation ≤ 1.
    rw [map_mul]
    have hd_le : v.valuation F (d : F) ≤ 1 := v.valuation_le_one d
    have hxi_le : v.valuation F (ξ : F) ≤ 1 := ξ.2 v hv
    calc v.valuation F (d : F) * v.valuation F (ξ : F)
        ≤ 1 * 1 := mul_le_mul' hd_le hxi_le
      _ = 1 := mul_one 1

/-! ### Core Uniform Summability & Rapid-Decay Master Estimate -/

/-- **Master uniform tail/decay estimate on a norm-one bounded set `W`**.
Suppose every `f` vanishes outside `K_m` and has uniform archimedean seminorm bound `M` for
`SchwartzMap.seminorm ℂ (finrank ℚ F * (N + 2)) 0`.
Then there exists a single summable nonnegative majorant `u : 𝒪_{F,S} \ {0} → ℝ` (independent of
`f`, `h`, and `t`) such that whenever `h ∈ GL_1(A_{F,S})` has all coordinates bounded below by
`c > 0`,
`‖f ((δ(t) * h) * ξ)‖ ≤ ((t : ℝ) ^ (-(N + 2 : ℤ))) * u ξ`
for all `t : ℝ≥0ˣ` and `ξ ∈ 𝒪_{F,S} \ {0}`. -/
theorem exists_majorant_sLocalTheta_balanced (m N : ℕ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ u : sIntegerNonzero F S → ℝ,
      Summable u ∧
      (∀ ξ, 0 ≤ u ξ) ∧
      ∀ (f : SLocalSchwartz F S),
        (∀ y, y ∉ sLocalFiniteBall F S m → f.slice y = 0) →
        (∀ y : SLocalFiniteAdeleRing F S,
          SchwartzMap.seminorm ℂ (Module.finrank ℚ F * (N + 2)) 0 (f.slice y) ≤ M) →
        ∀ (h : SLocalIdeleGroup F S),
          (∀ w : InfinitePlace F, c ≤ ‖(sLocalIdeleInfCoord w h : w.Completion)‖) →
          (∀ v : S, c ≤ ‖(sLocalIdeleFinCoord v h : v.1.adicCompletion F)‖) →
          ∀ (t : ℝ≥0ˣ) (ξ : sIntegerNonzero F S),
            ‖f (((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ ≤
              ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) * u ξ := by
  set d_deg : ℕ := Module.finrank ℚ F
  have hd_pos : 0 < d_deg := Module.finrank_pos (R := ℚ) (M := F)
  set k : ℕ := d_deg * (N + 2)
  -- Clear denominators via `exists_clearing_integer`.
  obtain ⟨d₀, hd₀_ne, hd₀_clear⟩ := exists_clearing_integer F S m hc
  have hd₀_F_ne : (d₀ : F) ≠ 0 := by
    intro h0
    exact hd₀_ne ((map_eq_zero_iff (algebraMap (𝓞 F) F) (RingOfIntegers.coe_injective)).mp h0)
  have hd₀_mixed_ne : mixedEmbedding F (d₀ : F) ≠ 0 := by
    intro h0
    exact hd₀_F_ne ((map_eq_zero_iff (mixedEmbedding F) (mixedEmbedding_injective F)).mp h0)
  -- Upper bound `D₀ = ‖mixedEmbedding F d₀‖ > 0` on multiplication by `d₀` in `mixedSpace F`.
  set D₀ : ℝ := ‖mixedEmbedding F (d₀ : F)‖
  have hD₀_pos : 0 < D₀ := norm_pos_iff.mpr hd₀_mixed_ne
  -- Map `ξ ↦ mixedEmbedding F (d₀ * ξ)` into `mixedEmbedding.integerLattice F` when it lands there.
  let sLat : Set (sIntegerNonzero F S) :=
    {ξ | mixedEmbedding F ((d₀ : F) * (ξ.1 : F)) ∈ mixedEmbedding.integerLattice F}
  let toLat : sIntegerNonzero F S → mixedEmbedding.integerLattice F := fun ξ ↦
    if h : ξ ∈ sLat then ⟨mixedEmbedding F ((d₀ : F) * (ξ.1 : F)), h⟩ else 0
  have htoLat_inj_on : Set.InjOn toLat sLat := by
    intro ξ₁ h₁ ξ₂ h₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [toLat] at hval
    rw [dite_eq_left h₁, dite_eq_left h₂] at hval
    have hF := mixedEmbedding_injective F hval
    have hξ := mul_left_cancel₀ hd₀_F_ne hF
    exact Subtype.ext (Subtype.ext hξ)
  -- Summability of `‖z‖⁻¹ ^ k` over the full lattice `mixedEmbedding.integerLattice F`.
  have hk_gt : Module.finrank ℤ (mixedEmbedding.integerLattice F) < k := by
    rw [finrank_integerLattice_eq F]
    have h1 : d_deg * 1 < d_deg * (N + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hd_pos
    simpa [k] using h1
  have hlat_sum : Summable fun z : mixedEmbedding.integerLattice F ↦ ‖(z : mixedSpace F)‖⁻¹ ^ k :=
    ZLattice.summable_norm_pow_inv (mixedEmbedding.integerLattice F) k hk_gt
  -- Pull back the summable bound along `toLat` on the subset `sLat`.
  let constC : ℝ := M * (D₀ / c) ^ k
  have hconstC_nonneg : 0 ≤ constC := by positivity
  let u : sIntegerNonzero F S → ℝ := fun ξ ↦
    if ξ ∈ sLat then
      constC * ‖((toLat ξ : mixedEmbedding.integerLattice F) : mixedSpace F)‖⁻¹ ^ k
    else 0
  have hu_nonneg (ξ : sIntegerNonzero F S) : 0 ≤ u ξ := by
    dsimp only [u]
    split_ifs <;> positivity
  have hu_summable : Summable u := by
    have hsum_s : Summable fun ξ : sLat ↦ constC * ‖(toLat ξ.1 : mixedSpace F)‖⁻¹ ^ k := by
      have hinj : Function.Injective (fun ξ : sLat ↦ toLat ξ.1) := fun a b hab ↦
        Subtype.ext (htoLat_inj_on a.2 b.2 hab)
      exact (hlat_sum.mul_left constC).comp_injective hinj
    rw [← summable_subtype_and_compl (s := sLat)]
    refine ⟨?_, ?_⟩
    · exact hsum_s.congr fun ξ ↦ by dsimp only [u]; rw [ite_eq_left ξ.2]
    · exact summable_zero.congr fun ξ ↦ by dsimp only [u]; rw [ite_eq_right ξ.2]
  refine ⟨u, hu_summable, hu_nonneg, fun f hsupp hsem h hh_inf hh_fin t ξ ↦ ?_⟩
  -- Let `a = (δ(t) * h) * ξ`. Check whether the finite part `a.2` lies in `K_m`.
  set a : SLocalAdeleRing F S :=
    ((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) : SLocalAdeleRing F S) *
      sIntegerEmbedding F S ξ.1
  have ha2_eq : a.2 = ((h : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1).2 := by
    have h1 : (sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).2 = 1 := by
      funext v
      rw [← coe_sLocalIdeleFinCoord, sLocalIdeleFinCoord_balancedScale]
      rfl
    change ((sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).2 *
      (h : SLocalAdeleRing F S).2) * (sIntegerEmbedding F S ξ.1).2 = _
    rw [h1, one_mul]
    rfl
  have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  by_cases ha2 : a.2 ∈ sLocalFiniteBall F S m
  · -- Finite part is in `K_m`, so `d₀ * ξ ∈ 𝓞 F` and `ξ ∈ sLat`.
    have hball_h : ((h : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1).2 ∈
        sLocalFiniteBall F S m := ha2_eq ▸ ha2
    obtain ⟨a_int, ha_int⟩ := hd₀_clear h ξ.1 hh_fin hball_h
    have hmem_lat : ξ ∈ sLat := by
      refine ⟨a_int, ?_⟩
      change mixedEmbedding F (algebraMap (𝓞 F) F a_int) = mixedEmbedding F ((d₀ : F) * (ξ.1 : F))
      rw [ha_int]
    -- Estimate `‖archToMixed F a.1‖` from below in terms of `t^(1/d) * (c / D₀) * ‖toLat ξ‖`.
    have hnorm_a1 :
        (((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) * ‖(toLat ξ : mixedSpace F)‖ ≤
          ‖archToMixed F a.1‖ := by
      have ha1_eq : a.1 =
          (sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).1 *
            ((h : SLocalAdeleRing F S).1 * (sIntegerEmbedding F S ξ.1).1) := by
        change ((sLocalIdeleBalancedScale F S t : SLocalAdeleRing F S).1 *
            (h : SLocalAdeleRing F S).1) * (sIntegerEmbedding F S ξ.1).1 = _
        rw [mul_assoc]
      rw [ha1_eq, norm_archToMixed_balancedScale]
      have ht_nonneg : 0 ≤ ((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹ := by positivity
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht_nonneg
      have hlat_val : (toLat ξ : mixedSpace F) = mixedEmbedding F ((d₀ : F) * (ξ.1 : F)) := by
        dsimp only [toLat]
        rw [dite_eq_left hmem_lat]
      have hmul_bound :
          ‖(toLat ξ : mixedSpace F)‖ ≤ D₀ * ‖archToMixed F (sIntegerEmbedding F S ξ.1).1‖ := by
        rw [hlat_val, map_mul]
        have hξ_mixed :
            mixedEmbedding F (ξ.1 : F) = archToMixed F (sIntegerEmbedding F S ξ.1).1 := by
          rw [sIntegerEmbedding_fst_eq]
          exact InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F (x := (ξ.1 : F))
        rw [hξ_mixed, norm_eq_sup'_normAtPlace]
        refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
        rw [map_mul]
        have hw1 : normAtPlace w (mixedEmbedding F (d₀ : F)) ≤ D₀ := by
          rw [show D₀ = ‖mixedEmbedding F (d₀ : F)‖ from rfl, norm_eq_sup'_normAtPlace]
          exact Finset.le_sup' (fun w' ↦ normAtPlace w' (mixedEmbedding F (d₀ : F)))
            (Finset.mem_univ w)
        have hw2 : normAtPlace w (archToMixed F (sIntegerEmbedding F S ξ.1).1) ≤
            ‖archToMixed F (sIntegerEmbedding F S ξ.1).1‖ := by
          rw [norm_eq_sup'_normAtPlace]
          exact Finset.le_sup' (fun w' ↦ normAtPlace w' _) (Finset.mem_univ w)
        exact mul_le_mul hw1 hw2 (normAtPlace_nonneg w _) hD₀_pos.le
      have hdiv : (c / D₀) * ‖(toLat ξ : mixedSpace F)‖ ≤
          c * ‖archToMixed F (sIntegerEmbedding F S ξ.1).1‖ := by
        calc (c / D₀) * ‖(toLat ξ : mixedSpace F)‖
            ≤ (c / D₀) * (D₀ * ‖archToMixed F (sIntegerEmbedding F S ξ.1).1‖) :=
              mul_le_mul_of_nonneg_left hmul_bound (div_nonneg hc.le hD₀_pos.le)
          _ = c * ‖archToMixed F (sIntegerEmbedding F S ξ.1).1‖ := by
              field_simp [hD₀_pos.ne']
      have hh_inf' : ∀ w : InfinitePlace F, c ≤ ‖(h : SLocalAdeleRing F S).1 w‖ := fun w ↦ by
        simpa only [← coe_sLocalIdeleInfCoord] using hh_inf w
      exact hdiv.trans (mul_norm_archToMixed_le F (h : SLocalAdeleRing F S).1
        (sIntegerEmbedding F S ξ.1).1 hh_inf')
    -- Positivity of `‖toLat ξ‖` (since `d₀ ≠ 0` and `ξ ≠ 0`).
    have hlat_pos : 0 < ‖(toLat ξ : mixedSpace F)‖ := by
      rw [norm_pos_iff]
      dsimp only [toLat]
      rw [dite_eq_left hmem_lat]
      intro h0
      have hF0 := (map_eq_zero_iff (mixedEmbedding F) (mixedEmbedding_injective F)).mp h0
      exact (mul_ne_zero hd₀_F_ne ξ.2) hF0
    -- Apply `SchwartzMap.norm_pow_mul_le_seminorm ℂ (f.slice a.2) k (archToMixed F a.1)`.
    have hsch := SchwartzMap.norm_pow_mul_le_seminorm ℂ (f.slice a.2) k (archToMixed F a.1)
    have hsch_le : ‖archToMixed F a.1‖ ^ k * ‖f a‖ ≤ M := by
      have : f a = f.slice a.2 (archToMixed F a.1) := rfl
      rw [this]
      exact hsch.trans (hsem a.2)
    have hlow_pos : 0 < (((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) *
        ‖(toLat ξ : mixedSpace F)‖ := by positivity
    have hpow_le : ((((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) *
        ‖(toLat ξ : mixedSpace F)‖) ^ k * ‖f a‖ ≤ M := by
      calc ((((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) * ‖(toLat ξ : mixedSpace F)‖) ^ k * ‖f a‖
          ≤ ‖archToMixed F a.1‖ ^ k * ‖f a‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlow_pos.le hnorm_a1 k) (norm_nonneg _)
        _ ≤ M := hsch_le
    -- Rewrite `((t^(1/d))^k) = t^(N+2)` and invert.
    have ht_pow : (((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) ^ k = ((t : ℝ≥0) : ℝ) ^ (N + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      have hexp : (d_deg : ℝ)⁻¹ * (k : ℝ) = ((N + 2 : ℕ) : ℝ) := by
        simp only [k, Nat.cast_mul]
        field_simp [(Nat.cast_pos.mpr hd_pos).ne']
      rw [hexp, Real.rpow_natCast]
    have hfa_le : ‖f a‖ ≤
        ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) *
          (constC * ‖(toLat ξ : mixedSpace F)‖⁻¹ ^ k) := by
      have hden_pos : 0 < ((((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) *
          ‖(toLat ξ : mixedSpace F)‖) ^ k := pow_pos hlow_pos k
      have h1 : ‖f a‖ ≤ M / ((((t : ℝ≥0) : ℝ) ^ (d_deg : ℝ)⁻¹) * (c / D₀) *
          ‖(toLat ξ : mixedSpace F)‖) ^ k := (le_div_iff₀' hden_pos).mpr hpow_le
      refine h1.trans (le_of_eq ?_)
      have hzpow : ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) = (((t : ℝ≥0) : ℝ) ^ (N + 2))⁻¹ := by
        rw [zpow_neg, show (N + 2 : ℤ) = ((N + 2 : ℕ) : ℤ) by omega, zpow_natCast]
      rw [mul_pow, mul_pow, ht_pow, hzpow]
      dsimp only [constC]
      rw [div_pow, div_pow, inv_pow]
      field_simp [ht_pos.ne', hc.ne', hD₀_pos.ne', hlat_pos.ne']
    dsimp only [u]
    rw [ite_eq_left hmem_lat]
    exact hfa_le
  · -- Finite part is outside `K_m`, so `f a = 0`.
    have hzero : f a = 0 := SLocalSchwartz.apply_eq_zero_of_not_mem f hsupp a.1 ha2
    rw [hzero, norm_zero]
    exact mul_nonneg (zpow_nonneg ht_pos.le _) (hu_nonneg ξ)

/-! ### Definition and Core Properties of `Φ_{F,S}` -/

/-- **The `S`-local adelic theta function `Φ_{F,S}`**:
$$\Phi_{F,S}(f)(g) := \sum_{\xi \in \mathcal{O}_{F,S} \setminus \{0\}} f(g \xi)$$
for `f ∈ 𝓢(A_{F,S})` and `g ∈ GL_1(A_{F,S})`. -/
def sLocalTheta (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) : ℂ :=
  ∑' ξ : sIntegerNonzero F S,
    f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)

theorem sLocalTheta_eq_tsum (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    sLocalTheta F S f g =
      ∑' ξ : sIntegerNonzero F S,
        f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1) :=
  (rfl)

/-- For any compact subset `K ⊆ GL_1(A_{F,S})`, there exists a positive constant `c > 0`
lower-bounding every archimedean and `S`-finite coordinate of every `g ∈ K`. -/
private theorem exists_lower_bounds_on_isCompact {K : Set (SLocalIdeleGroup F S)}
    (hK : IsCompact K) :
    ∃ c > 0, ∀ g ∈ K,
      (∀ w : InfinitePlace F, c ≤ ‖(sLocalIdeleInfCoord w g : w.Completion)‖) ∧
      (∀ v : S, c ≤ ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩
  have hinf : ∀ w : InfinitePlace F, ∃ c > 0,
      ∀ g ∈ K, c ≤ ‖(sLocalIdeleInfCoord w g : w.Completion)‖ := by
    intro w
    have hcont : Continuous fun g : SLocalIdeleGroup F S ↦
        ‖(sLocalIdeleInfCoord w g : w.Completion)‖ := by
      have heq : (fun g : SLocalIdeleGroup F S ↦ ‖(sLocalIdeleInfCoord w g : w.Completion)‖) =
          fun g : SLocalIdeleGroup F S ↦ ‖(g : SLocalAdeleRing F S).1 w‖ := funext fun g ↦ by
        rw [coe_sLocalIdeleInfCoord]
      rw [heq]
      exact continuous_norm.comp
        ((continuous_apply w).comp (continuous_fst.comp Units.continuous_val))
    obtain ⟨g₀, hg₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    exact ⟨‖(sLocalIdeleInfCoord w g₀ : w.Completion)‖,
      norm_pos_iff.mpr (sLocalIdeleInfCoord w g₀).ne_zero, fun g hg ↦ hmin hg⟩
  have hfin : ∀ v : S, ∃ c > 0,
      ∀ g ∈ K, c ≤ ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖ := by
    intro v
    have hcont : Continuous fun g : SLocalIdeleGroup F S ↦
        ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖ := by
      have heq : (fun g : SLocalIdeleGroup F S ↦
            ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖) =
          fun g : SLocalIdeleGroup F S ↦ ‖(g : SLocalAdeleRing F S).2 v‖ := funext fun g ↦ by
        rw [coe_sLocalIdeleFinCoord]
      rw [heq]
      exact continuous_norm.comp
        ((continuous_apply v).comp (continuous_snd.comp Units.continuous_val))
    obtain ⟨g₀, hg₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    exact ⟨‖(sLocalIdeleFinCoord v g₀ : v.1.adicCompletion F)‖,
      norm_pos_iff.mpr (sLocalIdeleFinCoord v g₀).ne_zero, fun g hg ↦ hmin hg⟩
  choose cinf hci_pos hci_le using hinf
  choose cfin hcf_pos hcf_le using hfin
  let c1 : ℝ := Finset.univ.inf' Finset.univ_nonempty cinf
  have hc1_pos : 0 < c1 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hci_pos w
  by_cases hS : (Finset.univ : Finset S).Nonempty
  · let c2 : ℝ := Finset.univ.inf' hS cfin
    have hc2_pos : 0 < c2 := (Finset.lt_inf'_iff hS).mpr fun v _ ↦ hcf_pos v
    refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun g hg ↦ ⟨fun w ↦ ?_, fun v ↦ ?_⟩⟩
    · exact (min_le_left _ _).trans
        ((Finset.inf'_le cinf (Finset.mem_univ w)).trans (hci_le w g hg))
    · exact (min_le_right _ _).trans
        ((Finset.inf'_le cfin (Finset.mem_univ v)).trans (hcf_le v g hg))
  · refine ⟨c1, hc1_pos, fun g hg ↦ ⟨fun w ↦ ?_, fun v ↦ ?_⟩⟩
    · exact (Finset.inf'_le cinf (Finset.mem_univ w)).trans (hci_le w g hg)
    · exact False.elim (hS ⟨v, Finset.mem_univ v⟩)

/-- **Uniform majorant on any compact subset `K ⊆ GL_1(A_{F,S})`** for any single
`f ∈ 𝓢(A_{F,S})`. -/
theorem exists_summable_majorant_on_isCompact (f : SLocalSchwartz F S)
    {K : Set (SLocalIdeleGroup F S)} (hK : IsCompact K) :
    ∃ u : sIntegerNonzero F S → ℝ,
      Summable u ∧
      ∀ ξ : sIntegerNonzero F S, ∀ g ∈ K,
        ‖f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ ≤ u ξ := by
  classical
  obtain ⟨c, hc, hbounds⟩ := exists_lower_bounds_on_isCompact F S hK
  obtain ⟨m, hsupp, _⟩ := f.exists_level
  set M : ℝ := SLocalSchwartzStep.ballSeminorm m (Module.finrank ℚ F * 2) 0 f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hsem : ∀ y : SLocalFiniteAdeleRing F S,
      SchwartzMap.seminorm ℂ (Module.finrank ℚ F * (0 + 2)) 0 (f.slice y) ≤ M := by
    intro y
    by_cases hym : y ∈ sLocalFiniteBall F S m
    · exact SLocalSchwartzStep.le_ballSeminorm m (Module.finrank ℚ F * 2) 0 f hym
    · rw [hsupp y hym, map_zero]
      exact hM
  obtain ⟨u, hu_sum, _, hu_le⟩ := exists_majorant_sLocalTheta_balanced F S m 0 hc hM
  refine ⟨u, hu_sum, fun ξ g hg ↦ ?_⟩
  have hstep := hu_le f hsupp hsem g (hbounds g hg).1 (hbounds g hg).2 1 ξ
  have h1 : (sLocalIdeleBalancedScale F S 1 : SLocalIdeleGroup F S) = 1 := map_one _
  rw [h1, one_mul, Units.val_one, NNReal.coe_one, one_zpow, one_mul] at hstep
  exact hstep

/-- **Absolute convergence** of the `S`-local adelic theta series `Φ_{F,S}(f)(g)`. -/
theorem summable_sLocalTheta_norm (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    Summable fun ξ : sIntegerNonzero F S ↦
      ‖f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ := by
  obtain ⟨u, hu_sum, hu_le⟩ :=
    exists_summable_majorant_on_isCompact F S f (isCompact_singleton (x := g))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hu_le ξ g rfl) hu_sum

/-- **Summability** of the `S`-local adelic theta series `Φ_{F,S}(f)(g)`. -/
theorem summable_sLocalTheta (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    Summable fun ξ : sIntegerNonzero F S ↦
      f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1) :=
  (summable_sLocalTheta_norm F S f g).of_norm

/-- **Uniform convergence on compact subsets of `GL_1(A_{F,S})`**: the partial sums of
`Φ_{F,S}(f)` converge uniformly to `Φ_{F,S}(f)` on every compact subset `K ⊆ GL_1(A_{F,S})`. -/
theorem tendstoUniformlyOn_sLocalTheta_of_isCompact (f : SLocalSchwartz F S)
    {K : Set (SLocalIdeleGroup F S)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (t : Finset (sIntegerNonzero F S)) (g : SLocalIdeleGroup F S) ↦
        ∑ ξ ∈ t, f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1))
      (sLocalTheta F S f) atTop K := by
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_on_isCompact F S f hK
  exact tendstoUniformlyOn_tsum hu_sum hu_le

/-- **Continuity of `Φ_{F,S}(f)` on `GL_1(A_{F,S})`**. -/
theorem continuous_sLocalTheta (f : SLocalSchwartz F S) :
    Continuous (sLocalTheta F S f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_on_isCompact F S f hK_comp
  have hterm : ∀ ξ : sIntegerNonzero F S,
      ContinuousOn (fun g : SLocalIdeleGroup F S ↦
        f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) K := fun ξ ↦
    (f.continuous.comp (Units.continuous_val.mul continuous_const)).continuousOn
  have hcontOn : ContinuousOn (sLocalTheta F S f) K :=
    continuousOn_tsum hterm hu_sum hu_le
  exact hcontOn.continuousAt hK_nhds

/-- **Linearity of `Φ_{F,S}`** in `f ∈ 𝓢(A_{F,S})`. -/
theorem sLocalTheta_add (f₁ f₂ : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    sLocalTheta F S (f₁ + f₂) g = sLocalTheta F S f₁ g + sLocalTheta F S f₂ g := by
  simp only [sLocalTheta, SLocalSchwartz.add_apply]
  exact (summable_sLocalTheta F S f₁ g).tsum_add (summable_sLocalTheta F S f₂ g)

theorem sLocalTheta_smul (c : ℂ) (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    sLocalTheta F S (c • f) g = c * sLocalTheta F S f g := by
  simp only [sLocalTheta, SLocalSchwartz.smul_complex_apply, smul_eq_mul]
  exact tsum_mul_left

theorem sLocalTheta_zero (g : SLocalIdeleGroup F S) :
    sLocalTheta F S 0 g = 0 := by
  simp [sLocalTheta]

/-- **Bijection on `𝒪_{F,S} \ {0}` induced by multiplication by an `S`-unit `u ∈ 𝒪_{F,S}ˣ`**. -/
private def sUnitMulEquiv (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIntegerNonzero F S ≃ sIntegerNonzero F S where
  toFun ξ :=
    ⟨⟨((u : Fˣ) : F) * (ξ.1 : F), fun v hv ↦ by
      rw [map_mul, Set.unit_valuation_eq_one _ _ u hv, one_mul]
      exact ξ.1.2 v hv⟩,
     mul_ne_zero (u : Fˣ).ne_zero ξ.2⟩
  invFun ξ :=
    ⟨⟨(((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) * (ξ.1 : F), fun v hv ↦ by
      rw [map_mul, Set.unit_valuation_eq_one _ _ u⁻¹ hv, one_mul]
      exact ξ.1.2 v hv⟩,
     mul_ne_zero (u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F).1.ne_zero ξ.2⟩
  left_inv ξ := by
    apply Subtype.ext; apply Subtype.ext
    change (((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) *
        (((u : Fˣ) : F) * (ξ.1 : F)) = (ξ.1 : F)
    rw [← mul_assoc]
    have h1 : (((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) *
        ((u : Fˣ) : F) = 1 := Units.inv_mul (u : Fˣ)
    rw [h1, one_mul]
  right_inv ξ := by
    apply Subtype.ext; apply Subtype.ext
    change ((u : Fˣ) : F) *
        ((((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) * (ξ.1 : F)) = (ξ.1 : F)
    rw [← mul_assoc]
    have h1 : ((u : Fˣ) : F) *
        (((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) = 1 :=
      Units.mul_inv (u : Fˣ)
    rw [h1, one_mul]

/-- **`𝒪_{F,S}ˣ`-invariance of `Φ_{F,S}(f)`** on `GL_1(A_{F,S})`. -/
theorem sLocalTheta_mul_sUnitEmbedding (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S)
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sLocalTheta F S f (g * sUnitEmbedding F S u) = sLocalTheta F S f g := by
  unfold sLocalTheta
  have hrew : ∀ ξ : sIntegerNonzero F S,
      ((g * sUnitEmbedding F S u : SLocalIdeleGroup F S) : SLocalAdeleRing F S) *
        sIntegerEmbedding F S ξ.1 =
      (g : SLocalAdeleRing F S) * sIntegerEmbedding F S (sUnitMulEquiv F S u ξ).1 := fun ξ ↦ by
    rw [Units.val_mul, mul_assoc]
    congr 1
    refine Prod.ext (funext fun w : InfinitePlace F ↦ ?_) (funext fun v : S ↦ ?_)
    · rw [Prod.fst_mul, Pi.mul_apply, coe_sUnitEmbedding_fst, sIntegerEmbedding_fst,
        sIntegerEmbedding_fst, ← map_mul]
      rfl
    · rw [Prod.snd_mul, Pi.mul_apply, coe_sUnitEmbedding_snd, sIntegerEmbedding_snd,
        sIntegerEmbedding_snd, ← map_mul]
      rfl
  simp_rw [hrew]
  exact Equiv.tsum_eq (sUnitMulEquiv F S u)
    (fun ξ ↦ f ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1))

/-- **Descent of `Φ_{F,S}(f)` to the `S`-idele class group
`J_{F,S} = GL_1(A_{F,S}) / 𝒪_{F,S}ˣ`**. -/
def sLocalThetaClass (f : SLocalSchwartz F S) : SLocalIdeleClassGroup F S → ℂ :=
  Quotient.lift (sLocalTheta F S f) (by
    intro g₁ g₂ hrel
    have hmem : g₁⁻¹ * g₂ ∈ sUnitSubgroup F S := (QuotientGroup.leftRel_apply).mp hrel
    obtain ⟨u, hu⟩ := (mem_sUnitSubgroup_iff_exists F S).mp hmem
    have hg₂ : g₂ = g₁ * sUnitEmbedding F S u := by
      rw [hu]; group
    rw [hg₂, sLocalTheta_mul_sUnitEmbedding])

@[simp]
theorem sLocalThetaClass_mk (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    sLocalThetaClass F S f (g : SLocalIdeleClassGroup F S) = sLocalTheta F S f g :=
  (rfl)

/-- Continuity of `Φ_{F,S}(f)` on the `S`-idele class group `J_{F,S}`. -/
theorem continuous_sLocalThetaClass (f : SLocalSchwartz F S) :
    Continuous (sLocalThetaClass F S f) :=
  continuous_quot_lift _ (continuous_sLocalTheta F S f)

theorem sLocalThetaClass_add (f₁ f₂ : SLocalSchwartz F S) (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClass F S (f₁ + f₂) x =
      sLocalThetaClass F S f₁ x + sLocalThetaClass F S f₂ x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sLocalThetaClass_mk, sLocalThetaClass_mk, sLocalThetaClass_mk]
  exact sLocalTheta_add F S f₁ f₂ g

theorem sLocalThetaClass_smul (c : ℂ) (f : SLocalSchwartz F S) (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClass F S (c • f) x = c * sLocalThetaClass F S f x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sLocalThetaClass_mk, sLocalThetaClass_mk]
  exact sLocalTheta_smul F S c f g

/-- The `ℂ`-linear operator `Φ_{F,S} : 𝓢(A_{F,S}) →ₗ[ℂ] C(J_{F,S}, ℂ)`. -/
def sLocalThetaClassOp : SLocalSchwartz F S →ₗ[ℂ] C(SLocalIdeleClassGroup F S, ℂ) where
  toFun f := ⟨sLocalThetaClass F S f, continuous_sLocalThetaClass F S f⟩
  map_add' f₁ f₂ := by ext x; exact sLocalThetaClass_add F S f₁ f₂ x
  map_smul' c f := by ext x; exact sLocalThetaClass_smul F S c f x

/-! ### Proposition 2.3.1.2: Uniform Rapid-Decay Estimates for `Φ_{F,S}` -/

/-- **Uniform rapid decay on bounded sets (all `g ∈ GL_1(A_{F,S})`, exponent `-(N + 2)`)**:
for every von Neumann bounded subset `B ⊆ 𝓢(A_{F,S})` and every `N : ℕ`, there exists `C > 0`
such that `‖Φ_{F,S}(f)(g)‖ ≤ C * |g|_{F,S}^{-(N + 2)}` for all `f ∈ B` and all
`g ∈ GL_1(A_{F,S})`. -/
theorem sLocalTheta_decay_isVonNBounded_all {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      ‖sLocalTheta F S f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) := by
  classical
  -- Step 1: By Dieudonné–Schwartz boundedness, `B` has uniform level `m` and seminorm bound `M`.
  obtain ⟨m, hsupp, _, hsem_all⟩ := SLocalSchwartz.isVonNBounded_characterization hB
  obtain ⟨M, hM, hsem⟩ := hsem_all (Module.finrank ℚ F * (N + 2)) 0
  -- Step 2: Obtain the compact fundamental set `W ⊆ GL_1(A_{F,S})^1` modulo `𝒪_{F,S}ˣ`.
  obtain ⟨W, hW_comp, _, hW_cover⟩ := exists_isCompact_sLocalIdeleNormOne_fundamental F S
  obtain ⟨c, hc, hW_bounds⟩ := exists_lower_bounds_on_isCompact F S hW_comp
  -- Step 3: Get the uniform summable majorant `u` from `exists_majorant_sLocalTheta_balanced`.
  obtain ⟨u, hu_sum, hu_nonneg, hu_le⟩ := exists_majorant_sLocalTheta_balanced F S m N hc hM
  refine ⟨(∑' ξ, u ξ) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hu_nonneg) one_pos,
    fun f hfB g ↦ ?_⟩
  -- Decompose `g = δ(t) * g₁` with `t = |g|_{F,S}` and `g₁ ∈ GL_1(A_{F,S})^1`.
  set t : ℝ≥0ˣ := sLocalIdeleNorm F S g
  set g₁ : SLocalIdeleGroup F S := (sLocalIdeleBalancedScale F S t)⁻¹ * g
  have hg₁_norm : sLocalIdeleNorm F S g₁ = 1 := by
    simp [g₁, t]
  -- Pick `u₀ ∈ 𝒪_{F,S}ˣ` such that `h := g₁ * u₀ ∈ W`.
  obtain ⟨u₀, hu₀W⟩ := hW_cover g₁ hg₁_norm
  set h : SLocalIdeleGroup F S := g₁ * sUnitEmbedding F S u₀
  have hgu : g * sUnitEmbedding F S u₀ = sLocalIdeleBalancedScale F S t * h := by
    simp only [h, g₁]
    group
  rw [← sLocalTheta_mul_sUnitEmbedding F S f g u₀, hgu]
  -- Bound the series termwise by `t^{-(N+2)} * u ξ`.
  have hterm : ∀ ξ : sIntegerNonzero F S,
      ‖f (((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) :
          SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ ≤
        ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) * u ξ :=
    hu_le f (hsupp f hfB) (hsem f hfB) h (hW_bounds h hu₀W).1 (hW_bounds h hu₀W).2 t
  have hsum_norm : Summable fun ξ : sIntegerNonzero F S ↦
      ‖f (((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) :
        SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ :=
    summable_sLocalTheta_norm F S f (sLocalIdeleBalancedScale F S t * h)
  have hnorm_le : ‖sLocalTheta F S f (sLocalIdeleBalancedScale F S t * h)‖ ≤
      ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) * ∑' ξ, u ξ := by
    calc ‖∑' ξ : sIntegerNonzero F S,
            f (((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖
        ≤ ∑' ξ : sIntegerNonzero F S,
            ‖f (((sLocalIdeleBalancedScale F S t * h : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' ξ : sIntegerNonzero F S, ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) * u ξ :=
          hsum_norm.tsum_le_tsum hterm (hu_sum.mul_left _)
      _ = ((t : ℝ≥0) : ℝ) ^ (-(N + 2 : ℤ)) * ∑' ξ, u ξ := tsum_mul_left
  have ht_eq : ((t : ℝ≥0) : ℝ) = sLocalIdeleNormReal F S g :=
    (sLocalIdeleNormReal_eq F S g).symm
  rw [ht_eq] at hnorm_le
  have hpow_nonneg : 0 ≤ (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) :=
    zpow_nonneg (sLocalIdeleNormReal_pos F S g).le _
  calc ‖sLocalTheta F S f (sLocalIdeleBalancedScale F S t * h)‖
      ≤ (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) * (∑' ξ, u ξ) := hnorm_le
    _ = (∑' ξ, u ξ) * (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) := mul_comm _ _
    _ ≤ ((∑' ξ, u ξ) + 1) * (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpow_nonneg

/-- **Proposition 2.3.1.2(4)** for `Φ_{F,S}`: for every bounded subset `B ⊆ 𝓢(A_{F,S})` and every
integer `N ≥ 0`, there exists `C > 0` such that `‖Φ_{F,S}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}` for all
`f ∈ B` and all `g ∈ GL_1(A_{F,S})` with `|g|_{F,S} ≥ 1`. -/
theorem sLocalTheta_decay_isVonNBounded_ge_one {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalTheta F S f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := sLocalTheta_decay_isVonNBounded_all F S hB N
  refine ⟨C, hC, fun f hfB g hg ↦ ?_⟩
  calc ‖sLocalTheta F S f g‖
      ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N + 2 : ℤ)) := hbound f hfB g
    _ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact zpow_le_zpow_right₀ hg (by omega)

/-- **Proposition 2.3.1.2(3)** for `Φ_{F,S}`: for every bounded subset `B ⊆ 𝓢(A_{F,S})` and every
integer `N ≥ 1`, there exist `C, T > 0` such that `‖Φ_{F,S}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}` for all
`f ∈ B` and all `g ∈ GL_1(A_{F,S})` with `|g|_{F,S} > T`. -/
theorem sLocalTheta_decay_isVonNBounded {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 0 < T ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      T < sLocalIdeleNormReal F S g →
      ‖sLocalTheta F S f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := sLocalTheta_decay_isVonNBounded_ge_one F S hB N
  exact ⟨C, hC, 1, one_pos, fun f hfB g hg ↦ hbound f hfB g hg.le⟩

/-- **Proposition 2.3.1.2(2)** for `Φ_{F,S}`: for every `f ∈ 𝓢(A_{F,S})` and every `N : ℕ`, there
exists `C > 0` such that `‖Φ_{F,S}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}` for all `g ∈ GL_1(A_{F,S})`
with `|g|_{F,S} ≥ 1`. -/
theorem sLocalTheta_decay_single (f : SLocalSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalTheta F S f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    sLocalTheta_decay_isVonNBounded_ge_one F S (Bornology.isVonNBounded_singleton (𝕜 := ℂ) f) N
  exact ⟨C, hC, fun g hg ↦ hbound f rfl g hg⟩

end NumberField
