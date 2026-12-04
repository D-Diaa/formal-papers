module

public import PaperLib.Analysis.BanachUniversality.DavieCauchy
public import PaperLib.Analysis.SchauderFrame.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Complexification

import PaperLib.Analysis.BanachUniversality.DavieTrace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Approximation Property Counterexamples and Non-Reconstruction for Series Expansions

Proves Davie's counterexample to Grothendieck's approximation property on the separable Banach
spaces `davieZ α` (`α ∈ (3, 4)`), transports the counterexample to `ℂ` via Taylor-norm
complexification and to every scalar field `𝕜 : Type u` satisfying `[RCLike 𝕜]`, constructs
universal `{0, 1}`-coefficient greedy series expansions in arbitrary separable seminormed spaces,
and deduces the Casazza--Christensen non-reconstruction theorem: there exist infinite-dimensional
separable Banach spaces admitting series expansions for every vector from a fixed sequence while
admitting no Schauder frame.

## Main definitions

* `PaperLib.NormedSpace.JohnsonSzankowski.instIsClosedDavieZ`: `davieZ α` is a closed subspace of
  `lp (davieG α) 1` (hence complete).
* `PaperLib.NormedSpace.JohnsonSzankowski.instSeparableSpaceDavieZ`: `davieZ α` is separable.
* `PaperLib.NormedSpace.Complexification.instSeparableSpace`: scoped separability instance for the
  Taylor-seminormed complexification `TauCeti.Complexification E`.
* `PaperLib.NormedSpace.JohnsonSzankowski.instSeparableSpaceComplexificationDavieZ`: separability
  of `TauCeti.Complexification (davieZ α)`.

## Main results

* `PaperLib.NormedSpace.JohnsonSzankowski.davieTrace_def`: defining formula for `davieTrace`.
* `PaperLib.NormedSpace.JohnsonSzankowski.tendsto_davieTrace_of_hasFiniteRange`: for every bounded
  finite-rank operator `T` on `davieZ α`, `davieTrace α n T → 0` as `n → ∞`.
* `PaperLib.NormedSpace.JohnsonSzankowski.not_hasApproximationProperty_davieZ`: `davieZ α` fails
  `TauCeti.HasApproximationProperty ℝ`.
* `PaperLib.NormedSpace.JohnsonSzankowski.not_hasBoundedApproximationProperty_davieZ`,
  `PaperLib.NormedSpace.JohnsonSzankowski.not_finiteDimensional_davieZ`: `davieZ α` fails the
  bounded approximation property and is infinite-dimensional.
* `PaperLib.NormedSpace.Complexification.finiteDimensional_iff`,
  `PaperLib.NormedSpace.Complexification.not_finiteDimensional`: finite- and
  infinite-dimensionality transfer between any real seminormed space `E` and its Taylor
  complexification `TauCeti.Complexification E`.
* `PaperLib.NormedSpace.JohnsonSzankowski.not_hasApproximationProperty_complexification_davieZ`,
  `PaperLib.NormedSpace.JohnsonSzankowski.not_finiteDimensional_complexification_davieZ`:
  `TauCeti.Complexification (davieZ α)` is an infinite-dimensional separable `ℂ`-Banach space
  failing `TauCeti.HasApproximationProperty ℂ`.
* `PaperLib.NormedSpace.exists_separable_banach_not_hasApproximationProperty`: for every
  `𝕜 : Type u` with `[RCLike 𝕜]`, there exists an infinite-dimensional separable Banach space
  `E : Type u` over `𝕜` failing `TauCeti.HasApproximationProperty 𝕜 E`.
* `PaperLib.NormedSpace.hasFiniteRange_schauderFramePartialSum`,
  `PaperLib.NormedSpace.IsSchauderFrame.hasBoundedApproximationPropertyWith`,
  `PaperLib.NormedSpace.IsSchauderFrame.hasBoundedApproximationProperty`,
  `PaperLib.NormedSpace.IsSchauderFrame.hasApproximationProperty`: every Schauder frame partial
  sum operator has finite rank, and every Banach space admitting a Schauder frame has the bounded
  approximation property (and hence the approximation property).
* `PaperLib.NormedSpace.exists_zero_one_series_expansion_of_separableSpace`,
  `PaperLib.NormedSpace.exists_dense_series_expansion_of_separableSpace`: every separable
  seminormed space admits a sequence `f : ℕ → E` such that every vector has a `{0, 1}`-valued
  series expansion `∑ k < n, c k • f k → x`.
* `PaperLib.NormedSpace.exists_separable_banach_series_expansion_not_isSchauderFrame`: for every
  `𝕜 : Type u` with `[RCLike 𝕜]`, there exists an infinite-dimensional separable Banach space over
  `𝕜` admitting universal series expansions from a fixed sequence while admitting no Schauder
  frame.

## References

* A. M. Davie, *The Approximation Problem for Banach Spaces*, Bull. London Math. Soc. 5 (1973),
  261--266, doi:10.1112/blms/5.3.261.
* A. Szankowski, *A Banach lattice without the approximation property*, Israel J. Math. 24 (1976),
  329--337, doi:10.1007/bf02834763.
* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math.
  Soc. 16 (1955), doi:10.1090/memo/0016.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  doi:10.1007/978-3-642-66557-8.
* O. Christensen, *Frames and Bases: An Introductory Course*, Birkhäuser, 2008,
  doi:10.1007/978-0-8176-4678-3.
-/

public section

universe u

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.NormedSpace.JohnsonSzankowski

open _root_.NormedSpace.JohnsonSzankowski _root_.NormedSpace

/-- Davie's subspace `davieZ α` is closed in `lp (davieG α) 1`, hence a Banach space. -/
instance instIsClosedDavieZ (α : DavieParam) :
    IsClosed (davieZ α : Set (lp (davieG α) 1)) := by
  have heq : (davieZ α : Set (lp (davieG α) 1)) =
      ⋂ (m : ℕ) (j : Fin (2 * M m)),
        {z : lp (davieG α) 1 | lpOnePairing (davieG α) z (genW α m j) = 0} := by
    ext z
    simp [mem_davieZ_iff]
  rw [heq]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
  exact (ContinuousLinearMap.apply ℝ ℝ (genW α m j)).continuous.comp
    (lpOnePairing (davieG α)).continuous

/-- Davie's Banach space `davieZ α` is separable as a subspace of the separable `ℓ¹`-direct sum
`lp (davieG α) 1` of finite-dimensional spaces. -/
instance instSeparableSpaceDavieZ (α : DavieParam) :
    TopologicalSpace.SeparableSpace (davieZ α) := by
  have hG : ∀ m : ℕ, TopologicalSpace.SeparableSpace (davieG α m) := fun m ↦ by
    let e := PiLp.continuousLinearEquiv (ENNReal.ofReal α.1) ℝ (fun _ : Fin (d m) ↦ ℝ)
    rw [← TopologicalSpace.isSeparable_univ_iff, ← e.symm.surjective.range_eq]
    exact TopologicalSpace.isSeparable_range e.symm.continuous
  have hlp : TopologicalSpace.SeparableSpace (lp (davieG α) 1) :=
    lp.separableSpace (E := davieG α) (p := 1) ENNReal.one_ne_top
  infer_instance

/-- Defining formula for the level-`k` trace functional `davieTrace α k T`. -/
theorem davieTrace_def (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    davieTrace α k T = (∑ x : Fin (d k), daviePhi α k x (T (davieU α k x))) / (d k : ℝ) := rfl

private lemma davieTrace_zero (α : DavieParam) (k : ℕ) :
    davieTrace α k 0 = 0 := by
  simp [davieTrace_def]

private lemma davieTrace_add (α : DavieParam) (k : ℕ) (S T : davieZ α →L[ℝ] davieZ α) :
    davieTrace α k (S + T) = davieTrace α k S + davieTrace α k T := by
  simp [davieTrace_def, Finset.sum_add_distrib, add_div]

private lemma davieTrace_sub (α : DavieParam) (k : ℕ) (S T : davieZ α →L[ℝ] davieZ α) :
    davieTrace α k (S - T) = davieTrace α k S - davieTrace α k T := by
  simp [davieTrace_def, Finset.sum_sub_distrib, sub_div]

private lemma davieTrace_sum {ι : Type*} (α : DavieParam) (k : ℕ) (s : Finset ι)
    (F : ι → davieZ α →L[ℝ] davieZ α) :
    davieTrace α k (∑ i ∈ s, F i) = ∑ i ∈ s, davieTrace α k (F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact davieTrace_zero α k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, davieTrace_add, ih]

private lemma sqrt_sum_dual_davieU_sq_le (α : DavieParam) (n : ℕ) (ψ : StrongDual ℝ (davieZ α)) :
    Real.sqrt (∑ x : Fin (d n), ψ (davieU α n x) ^ 2) ≤
      30 * ‖ψ‖ * (d n : ℝ) ^ (1 / α.1) := by
  let a : Fin (d n) → ℝ := fun x ↦ ψ (davieU α n x)
  have hl2 : (2 ^ d n : ℝ)⁻¹ * ∑ ε : Fin (d n) → Bool, ‖rademacherSum a ε‖ ^ 2 =
      ∑ x : Fin (d n), a x ^ 2 := by
    have hsq : ∀ ε : Fin (d n) → Bool,
        ‖rademacherSum a ε‖ ^ 2 = (∑ x : Fin (d n), boolSign (ε x) * a x) ^ 2 := fun ε ↦ by
      rw [rademacherSum_def]
      simp [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun ε _ ↦ hsq ε]
    exact rademacher_l2_scalar a
  have hmap : ∀ ε : Fin (d n) → Bool,
      ‖rademacherSum a ε‖ ≤ ‖ψ‖ * ‖rademacherSum (davieU α n) ε‖ := fun ε ↦ by
    have heq : rademacherSum a ε = ψ (rademacherSum (davieU α n) ε) := by
      rw [rademacherSum_def, rademacherSum_def]
      simp [a, map_sum, map_smul]
    rw [heq]
    exact ψ.le_opNorm _
  calc Real.sqrt (∑ x : Fin (d n), a x ^ 2)
      = Real.sqrt ((2 ^ d n : ℝ)⁻¹ * ∑ ε : Fin (d n) → Bool, ‖rademacherSum a ε‖ ^ 2) := by
        rw [hl2]
    _ ≤ 3 * ((2 ^ d n : ℝ)⁻¹ * ∑ ε : Fin (d n) → Bool, ‖rademacherSum a ε‖) := kahane_l2_l1 a
    _ ≤ 3 * ((2 ^ d n : ℝ)⁻¹ *
          ∑ ε : Fin (d n) → Bool, ‖ψ‖ * ‖rademacherSum (davieU α n) ε‖) := by
        gcongr with ε
        exact hmap ε
    _ = 3 * ‖ψ‖ * ((2 ^ d n : ℝ)⁻¹ *
          ∑ ε : Fin (d n) → Bool, ‖rademacherSum (davieU α n) ε‖) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ 3 * ‖ψ‖ * (10 * (d n : ℝ) ^ (1 / α.1)) :=
        mul_le_mul_of_nonneg_left (davieU_rademacher_avg_le α n) (by positivity)
    _ = 30 * ‖ψ‖ * (d n : ℝ) ^ (1 / α.1) := by ring

private lemma sqrt_sum_coord_sq_le (α : DavieParam) (n : ℕ) (w : davieZ α) :
    Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2) ≤
      (d n : ℝ) ^ (1 / 2 - 1 / α.1) * ‖w‖ := by
  have hα_gt3 : (3 : ℝ) < α.1 := α.2.1
  have hα_pos : 0 < α.1 := by linarith
  have hq : 1 ≤ α.1 / 2 := by linarith
  have htoReal : (ENNReal.ofReal α.1).toReal = α.1 := ENNReal.toReal_ofReal hα_pos.le
  have hhold := sum_le_card_rpow (d_pos n) hq (fun x ↦ ((w.1 n) x) ^ 2) (fun _ ↦ sq_nonneg _)
  have hpow : ∑ x : Fin (d n), (((w.1 n) x) ^ 2) ^ (α.1 / 2) =
      ∑ x : Fin (d n), |(w.1 n) x| ^ α.1 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ two_ne_zero]
  have hnorm_block : (∑ x : Fin (d n), |(w.1 n) x| ^ α.1) ^ (1 / (α.1 / 2)) = ‖w.1 n‖ ^ 2 := by
    have hexp : (1 / (α.1 / 2) : ℝ) = (1 / α.1) * (2 : ℝ) := by ring
    rw [hexp, Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      Real.rpow_two]
    congr 1
    rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hα_pos)]
    simp [htoReal, Real.norm_eq_abs, one_div]
  have hw_le : ‖w.1 n‖ ≤ ‖w‖ := lp.norm_apply_le_norm one_ne_zero w.1 n
  have hsum_le : ∑ x : Fin (d n), ((w.1 n) x) ^ 2 ≤
      (d n : ℝ) ^ (1 - 2 / α.1) * ‖w‖ ^ 2 := by
    rw [hpow, hnorm_block, show (1 - 1 / (α.1 / 2) : ℝ) = 1 - 2 / α.1 by ring] at hhold
    exact hhold.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2)
      ≤ Real.sqrt ((d n : ℝ) ^ (1 - 2 / α.1) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt ((d n : ℝ) ^ (1 - 2 / α.1)) * Real.sqrt (‖w‖ ^ 2) :=
        Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    _ = (d n : ℝ) ^ (1 / 2 - 1 / α.1) * ‖w‖ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (norm_nonneg w)]
        congr 2
        ring

private lemma abs_davieTrace_smulRight_le (α : DavieParam) (n : ℕ)
    (ψ : StrongDual ℝ (davieZ α)) (w : davieZ α) :
    |davieTrace α n (ψ.smulRight w)| ≤ 30 * ‖ψ‖ * ‖w‖ * (Real.sqrt 2)⁻¹ ^ n := by
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr (d_pos n)
  rw [davieTrace_def, abs_div, abs_of_pos hd_pos]
  have hterm : ∀ x : Fin (d n),
      daviePhi α n x (ψ.smulRight w (davieU α n x)) = ψ (davieU α n x) * ((w.1 n) x) :=
    fun x ↦ by simp [ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  have hcs : |∑ x : Fin (d n), ψ (davieU α n x) * ((w.1 n) x)| ≤
      Real.sqrt (∑ x : Fin (d n), ψ (davieU α n x) ^ 2) *
        Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2) := by
    calc |∑ x : Fin (d n), ψ (davieU α n x) * ((w.1 n) x)|
        ≤ ∑ x : Fin (d n), |ψ (davieU α n x) * ((w.1 n) x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin (d n), |ψ (davieU α n x)| * |(w.1 n) x| :=
          Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
      _ ≤ Real.sqrt (∑ x : Fin (d n), |ψ (davieU α n x)| ^ 2) *
            Real.sqrt (∑ x : Fin (d n), |(w.1 n) x| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ x : Fin (d n), ψ (davieU α n x) ^ 2) *
            Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2) := by
          simp_rw [sq_abs]
  have ha := sqrt_sum_dual_davieU_sq_le α n ψ
  have hb := sqrt_sum_coord_sq_le α n w
  have hprod : Real.sqrt (∑ x : Fin (d n), ψ (davieU α n x) ^ 2) *
        Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2) ≤
      30 * ‖ψ‖ * ‖w‖ * Real.sqrt (d n : ℝ) := by
    calc Real.sqrt (∑ x : Fin (d n), ψ (davieU α n x) ^ 2) *
            Real.sqrt (∑ x : Fin (d n), ((w.1 n) x) ^ 2)
        ≤ (30 * ‖ψ‖ * (d n : ℝ) ^ (1 / α.1)) * ((d n : ℝ) ^ (1 / 2 - 1 / α.1) * ‖w‖) :=
          mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
      _ = 30 * ‖ψ‖ * ‖w‖ * ((d n : ℝ) ^ (1 / α.1) * (d n : ℝ) ^ (1 / 2 - 1 / α.1)) := by ring
      _ = 30 * ‖ψ‖ * ‖w‖ * Real.sqrt (d n : ℝ) := by
          rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.sqrt_eq_rpow]
  have hd_ratio : Real.sqrt (d n : ℝ) / (d n : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ n := by
    have hsqrt_pos : 0 < Real.sqrt (d n : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hdiv : Real.sqrt (d n : ℝ) / (d n : ℝ) = (Real.sqrt (d n : ℝ))⁻¹ := by
      have hsq : Real.sqrt (d n : ℝ) * Real.sqrt (d n : ℝ) = (d n : ℝ) :=
        Real.mul_self_sqrt hd_pos.le
      field_simp [hsqrt_pos.ne', hd_pos.ne']
      linarith
    have h2le : (Real.sqrt 2) ^ n ≤ Real.sqrt (d n : ℝ) := by
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt hd_pos.le, d_def]
      push_cast
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      linarith
    rw [hdiv, inv_pow]
    exact inv_anti₀ (by positivity) h2le
  calc |∑ x : Fin (d n), ψ (davieU α n x) * ((w.1 n) x)| / (d n : ℝ)
      ≤ (30 * ‖ψ‖ * ‖w‖ * Real.sqrt (d n : ℝ)) / (d n : ℝ) :=
        div_le_div_of_nonneg_right (hcs.trans hprod) hd_pos.le
    _ = 30 * ‖ψ‖ * ‖w‖ * (Real.sqrt (d n : ℝ) / (d n : ℝ)) := mul_div_assoc _ _ _
    _ ≤ 30 * ‖ψ‖ * ‖w‖ * (Real.sqrt 2)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_left hd_ratio (by positivity)

/-- Every bounded finite-rank operator `T` on Davie's space `davieZ α` has asymptotically
vanishing trace `davieTrace α n T → 0` as `n → ∞`. -/
theorem tendsto_davieTrace_of_hasFiniteRange (α : DavieParam)
    (T : davieZ α →L[ℝ] davieZ α) (hT : T.toLinearMap.HasFiniteRange) :
    Tendsto (fun n ↦ davieTrace α n T) atTop (𝓝 0) := by
  let M : Submodule ℝ (davieZ α) := LinearMap.range T.toLinearMap
  have hfd : FiniteDimensional ℝ M := Module.Finite.of_fg hT.fg_range
  have : Module.Free ℝ M := Module.Free.of_divisionRing ℝ M
  let b := Module.finBasis ℝ M
  let TM : davieZ α →L[ℝ] M := T.codRestrict M (LinearMap.mem_range_self T.toLinearMap)
  let ψ : Fin (Module.finrank ℝ M) → StrongDual ℝ (davieZ α) := fun i ↦
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M) (F' := ℝ) (b.coord i)).comp TM
  have hT_eq : T = ∑ i : Fin (Module.finrank ℝ M), (ψ i).smulRight (b i : davieZ α) :=
    ContinuousLinearMap.ext fun z ↦ by
      rw [FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin (Module.finrank ℝ M),
          (ψ i).smulRight (b i : davieZ α) z = b.repr (TM z) i • (b i : davieZ α) := fun _ ↦ rfl
      have hrepr := congrArg M.subtype (b.sum_repr (TM z))
      simp only [map_sum, map_smul, Submodule.coe_subtype] at hrepr
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hrepr]
      rfl
  have hrk1 : ∀ i : Fin (Module.finrank ℝ M),
      Tendsto (fun n ↦ davieTrace α n ((ψ i).smulRight (b i : davieZ α))) atTop (𝓝 0) := fun i ↦ by
    have hsqrt2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hpow : Tendsto (fun n : ℕ ↦ (Real.sqrt 2)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hsqrt2)
    let C : ℝ := 30 * ‖ψ i‖ * ‖(b i : davieZ α)‖
    have hlim : Tendsto (fun n : ℕ ↦ C * (Real.sqrt 2)⁻¹ ^ n) atTop (𝓝 0) := by
      rw [← mul_zero C]
      exact hpow.const_mul C
    refine squeeze_zero_norm ?_ hlim
    intro n
    rw [Real.norm_eq_abs]
    exact abs_davieTrace_smulRight_le α n (ψ i) (b i : davieZ α)
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ M)),
      Tendsto (fun n ↦ ∑ i ∈ s, davieTrace α n ((ψ i).smulRight (b i : davieZ α)))
        atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hrk1 a).add ih
  refine (hsum Finset.univ).congr fun n ↦ ?_
  rw [hT_eq, davieTrace_sum]

private lemma isCompact_scaled_davieV_range (α : DavieParam) :
    IsCompact (insert (0 : davieZ α)
      (Set.range fun p : (Σ k : ℕ, Fin (d k)) ↦
        (Real.sqrt (20 / 19) ^ p.1) • davieV α p.1 p.2)) := by
  let r : ℝ := Real.sqrt (20 / 19)
  let I := Σ k : ℕ, Fin (d k)
  let g : I → davieZ α := fun p ↦ (r ^ p.1) • davieV α p.1 p.2
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hprod : r * (19 / 20 : ℝ) = Real.sqrt (19 / 20) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20 / 19),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 20)]
    norm_num
  have hfst : Tendsto (Sigma.fst : I → ℕ) cofinite atTop := by
    rw [tendsto_atTop]
    intro M
    rw [eventually_cofinite]
    refine ((Finset.range M).sigma fun k ↦ (Finset.univ : Finset (Fin (d k)))).finite_toSet.subset
      fun p hp ↦ ?_
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (not_le.mp hp), Finset.mem_univ p.2⟩
  have hlt1 : Real.sqrt (19 / 20) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpow : Tendsto (fun k : ℕ ↦ 620 * (Real.sqrt (19 / 20)) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hlt1).const_mul 620
  have hg : Tendsto g cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (hpow.comp hfst)
    calc ‖g p‖ = r ^ p.1 * ‖davieV α p.1 p.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr_nn _)]
      _ ≤ r ^ p.1 * (620 * (19 / 20 : ℝ) ^ p.1) :=
          mul_le_mul_of_nonneg_left (norm_davieV_le α p.1 p.2) (pow_nonneg hr_nn _)
      _ = 620 * (r * (19 / 20 : ℝ)) ^ p.1 := by rw [mul_pow]; ring
      _ = 620 * (Real.sqrt (19 / 20)) ^ p.1 := by rw [hprod]
  exact hg.isCompact_insert_range_of_cofinite

private lemma davieTrace_lower_bound_of_compact_approx (α : DavieParam)
    (T : davieZ α →L[ℝ] davieZ α)
    (herr : ∀ z ∈ Set.range (davieU α 0) ∪
      insert (0 : davieZ α) (Set.range fun p : (Σ k : ℕ, Fin (d k)) ↦
        (Real.sqrt (20 / 19) ^ p.1) • davieV α p.1 p.2),
      ‖T z - z‖ < (1 - (Real.sqrt (20 / 19))⁻¹) / 4)
    (n : ℕ) :
    (1 / 2 : ℝ) ≤ davieTrace α n T := by
  let r : ℝ := Real.sqrt (20 / 19)
  let ε : ℝ := (1 - r⁻¹) / 4
  let S : davieZ α →L[ℝ] davieZ α := T - ContinuousLinearMap.id ℝ (davieZ α)
  have hr_gt1 : 1 < r := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hrinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 1 / 4 := by dsimp [ε]; linarith
  have hS_U0 : |davieTrace α 0 S| ≤ ε := by
    have hd0 : (0 : ℝ) < d 0 := Nat.cast_pos.mpr (d_pos 0)
    rw [davieTrace_def, abs_div, abs_of_pos hd0]
    have hpt : ∀ x : Fin (d 0), |daviePhi α 0 x (S (davieU α 0 x))| ≤ ε := fun x ↦ by
      have hx : ‖S (davieU α 0 x)‖ < ε := herr _ (Or.inl ⟨x, rfl⟩)
      calc |daviePhi α 0 x (S (davieU α 0 x))|
          = ‖daviePhi α 0 x (S (davieU α 0 x))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖daviePhi α 0 x‖ * ‖S (davieU α 0 x)‖ := (daviePhi α 0 x).le_opNorm _
        _ ≤ 1 * ε := mul_le_mul (norm_daviePhi_le α 0 x) hx.le (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    calc |∑ x : Fin (d 0), daviePhi α 0 x (S (davieU α 0 x))| / (d 0 : ℝ)
        ≤ (∑ _x : Fin (d 0), ε) / (d 0 : ℝ) :=
          div_le_div_of_nonneg_right
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ hpt x)) hd0.le
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel_left₀ ε hd0.ne'
  have hT0 : (3 / 4 : ℝ) ≤ davieTrace α 0 T := by
    have hid0 : davieTrace α 0 (ContinuousLinearMap.id ℝ (davieZ α)) = 1 := davie_beta_id α 0
    have hsub0 : davieTrace α 0 S = davieTrace α 0 T - 1 := by
      rw [davieTrace_sub, hid0]
    rw [hsub0] at hS_U0
    linarith [abs_le.mp hS_U0]
  have hsig_tau : ∀ m : ℕ, |sigAvg α m S - tauAvg α m S| ≤ (r⁻¹) ^ m * ε := fun m ↦ by
    have hdm : (0 : ℝ) < d m := Nat.cast_pos.mpr (d_pos m)
    rw [sigAvg_sub_tauAvg_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdm.le)]
    have hpt : ∀ x : Fin (d m), |daviePhi α m x (S (davieV α m x))| ≤ (r⁻¹) ^ m * ε := fun x ↦ by
      have hmem := herr ((r ^ m) • davieV α m x) (Or.inr (Set.mem_insert_of_mem _ ⟨⟨m, x⟩, rfl⟩))
      have hsmul : ‖S ((r ^ m) • davieV α m x)‖ = r ^ m * ‖S (davieV α m x)‖ := by
        rw [S.map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hr_pos.le _)]
      have hnorm : ‖S (davieV α m x)‖ ≤ (r⁻¹) ^ m * ε := by
        rw [inv_pow]
        exact (le_inv_mul_iff₀ (pow_pos hr_pos m)).mpr (hsmul ▸ hmem.le)
      calc |daviePhi α m x (S (davieV α m x))|
          = ‖daviePhi α m x (S (davieV α m x))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖daviePhi α m x‖ * ‖S (davieV α m x)‖ := (daviePhi α m x).le_opNorm _
        _ ≤ 1 * ((r⁻¹) ^ m * ε) :=
            mul_le_mul (norm_daviePhi_le α m x) hnorm (norm_nonneg _) zero_le_one
        _ = (r⁻¹) ^ m * ε := one_mul _
    calc (d m : ℝ)⁻¹ * |∑ x : Fin (d m), daviePhi α m x (S (davieV α m x))|
        ≤ (d m : ℝ)⁻¹ * ∑ _x : Fin (d m), ((r⁻¹) ^ m * ε) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ hpt x))
            (inv_nonneg.mpr hdm.le)
      _ = (r⁻¹) ^ m * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hdm.ne']
  have hstep : ∀ k : ℕ, |davieTrace α k T - davieTrace α (k + 1) T| ≤ (r⁻¹) ^ k * ε := fun k ↦ by
    have heqS : davieTrace α k T - davieTrace α (k + 1) T =
        davieTrace α k S - davieTrace α (k + 1) S := by
      have hid1 : davieTrace α k (ContinuousLinearMap.id ℝ (davieZ α)) = 1 := davie_beta_id α k
      have hid2 : davieTrace α (k + 1) (ContinuousLinearMap.id ℝ (davieZ α)) = 1 :=
        davie_beta_id α (k + 1)
      rw [davieTrace_sub, davieTrace_sub, hid1, hid2]
      ring
    rw [heqS, davieTrace_eq, davieTrace_eq]
    have hid : (1 / 3 : ℝ) * sigAvg α k S + (2 / 3 : ℝ) * tauAvg α k S -
        ((1 / 3 : ℝ) * sigAvg α (k + 1) S + (2 / 3 : ℝ) * tauAvg α (k + 1) S) =
        (1 / 3 : ℝ) * (sigAvg α k S - tauAvg α k S) +
          (2 / 3 : ℝ) * (sigAvg α (k + 1) S - tauAvg α (k + 1) S) := by
      have htau := tauAvg_eq_sigAvg_succ α k S
      linarith
    rw [hid]
    have hpow_le : (r⁻¹) ^ (k + 1) ≤ (r⁻¹) ^ k :=
      pow_le_pow_of_le_one hrinv_pos.le hrinv_lt1.le (Nat.le_succ k)
    calc |(1 / 3 : ℝ) * (sigAvg α k S - tauAvg α k S) +
            (2 / 3 : ℝ) * (sigAvg α (k + 1) S - tauAvg α (k + 1) S)|
        ≤ |(1 / 3 : ℝ) * (sigAvg α k S - tauAvg α k S)| +
            |(2 / 3 : ℝ) * (sigAvg α (k + 1) S - tauAvg α (k + 1) S)| := abs_add_le _ _
      _ = (1 / 3 : ℝ) * |sigAvg α k S - tauAvg α k S| +
            (2 / 3 : ℝ) * |sigAvg α (k + 1) S - tauAvg α (k + 1) S| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      _ ≤ (1 / 3 : ℝ) * ((r⁻¹) ^ k * ε) + (2 / 3 : ℝ) * ((r⁻¹) ^ (k + 1) * ε) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsig_tau k) (by norm_num))
            (mul_le_mul_of_nonneg_left (hsig_tau (k + 1)) (by norm_num))
      _ ≤ (1 / 3 : ℝ) * ((r⁻¹) ^ k * ε) + (2 / 3 : ℝ) * ((r⁻¹) ^ k * ε) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hε_pos.le)
              (by norm_num))
      _ = (r⁻¹) ^ k * ε := by ring
  have htel : |davieTrace α 0 T - davieTrace α n T| ≤
      (∑ k ∈ Finset.range n, (r⁻¹) ^ k) * ε := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul]
      exact (abs_sub_le (davieTrace α 0 T) (davieTrace α m T) (davieTrace α (m + 1) T)).trans
        (add_le_add ih (hstep m))
  have hgeom : (∑ k ∈ Finset.range n, (r⁻¹) ^ k) * ε ≤ 1 / 4 := by
    have hmul : (∑ k ∈ Finset.range n, (r⁻¹) ^ k) * (1 - r⁻¹) = 1 - (r⁻¹) ^ n :=
      geom_sum_mul_neg r⁻¹ n
    have hnn : 0 ≤ (r⁻¹) ^ n := pow_nonneg hrinv_pos.le n
    dsimp [ε]
    calc (∑ k ∈ Finset.range n, (r⁻¹) ^ k) * ((1 - r⁻¹) / 4)
        = ((∑ k ∈ Finset.range n, (r⁻¹) ^ k) * (1 - r⁻¹)) / 4 := by ring
      _ = (1 - (r⁻¹) ^ n) / 4 := by rw [hmul]
      _ ≤ 1 / 4 := by linarith
  have hdiff : |davieTrace α 0 T - davieTrace α n T| ≤ 1 / 4 := htel.trans hgeom
  linarith [(abs_le.mp hdiff).2]

/-- **Davie's Counterexample to Grothendieck's Approximation Property** (A. M. Davie, 1973):
for every `α ∈ (3, 4)`, the separable Banach space `davieZ α` fails the approximation property. -/
theorem not_hasApproximationProperty_davieZ (α : DavieParam) :
    ¬ TauCeti.HasApproximationProperty ℝ (davieZ α) := by
  rw [TauCeti.hasApproximationProperty_iff]
  intro hAP
  let K : Set (davieZ α) := Set.range (davieU α 0) ∪
    insert (0 : davieZ α) (Set.range fun p : (Σ k : ℕ, Fin (d k)) ↦
      (Real.sqrt (20 / 19) ^ p.1) • davieV α p.1 p.2)
  have hK : IsCompact K :=
    (Set.finite_range (davieU α 0)).isCompact.union (isCompact_scaled_davieV_range α)
  have hgt1 : 1 < Real.sqrt (20 / 19) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hε : 0 < (1 - (Real.sqrt (20 / 19))⁻¹) / 4 := by
    have hlt : (Real.sqrt (20 / 19))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    linarith
  obtain ⟨T, hT_fin, herr⟩ := hAP K hK _ hε
  have hlim := tendsto_davieTrace_of_hasFiniteRange α T hT_fin
  have hlow : (1 / 2 : ℝ) ≤ (0 : ℝ) :=
    ge_of_tendsto' hlim (davieTrace_lower_bound_of_compact_approx α T herr)
  linarith

/-- Davie's space `davieZ α` fails the bounded approximation property. -/
theorem not_hasBoundedApproximationProperty_davieZ (α : DavieParam) :
    ¬ TauCeti.HasBoundedApproximationProperty ℝ (davieZ α) :=
  fun h ↦ not_hasApproximationProperty_davieZ α h.hasApproximationProperty

/-- Davie's space `davieZ α` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_davieZ (α : DavieParam) :
    ¬ FiniteDimensional ℝ (davieZ α) :=
  fun _ ↦ not_hasBoundedApproximationProperty_davieZ α
    TauCeti.hasMetricApproximationProperty_of_finiteDimensional.hasBoundedApproximationProperty

end PaperLib.NormedSpace.JohnsonSzankowski

namespace PaperLib.NormedSpace.Complexification

open _root_.TauCeti.Complexification

section SeparableAndDimension

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor-seminormed complexification of a separable real seminormed space is separable. -/
scoped instance instSeparableSpace [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (TauCeti.Complexification E) := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← (equivProd E).symm.surjective.range_eq]
  exact TopologicalSpace.isSeparable_range (equivProd E).symm.continuous

/-- The complexification `TauCeti.Complexification E` is finite-dimensional over `ℂ` if and only if
`E` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_iff :
    FiniteDimensional ℂ (TauCeti.Complexification E) ↔ FiniteDimensional ℝ E := by
  constructor
  · intro _
    have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
      Module.Finite.trans ℂ (TauCeti.Complexification E)
    exact Module.Finite.of_surjective (reCLM E).toLinearMap fun x ↦ ⟨ofReal x, by simp⟩
  · intro _
    have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
      Module.Finite.equiv (equivProd E).symm.toLinearEquiv
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ (TauCeti.Complexification E)

/-- If `E` is infinite-dimensional over `ℝ`, then `TauCeti.Complexification E` is
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E) :
    ¬ FiniteDimensional ℂ (TauCeti.Complexification E) :=
  mt finiteDimensional_iff.mp hE

end SeparableAndDimension

end PaperLib.NormedSpace.Complexification

namespace PaperLib.NormedSpace.JohnsonSzankowski

open _root_.NormedSpace.JohnsonSzankowski _root_.NormedSpace

/-- The Taylor-norm complexification `TauCeti.Complexification (davieZ α)` is separable. -/
instance instSeparableSpaceComplexificationDavieZ (α : DavieParam) :
    TopologicalSpace.SeparableSpace (TauCeti.Complexification (davieZ α)) :=
  PaperLib.NormedSpace.Complexification.instSeparableSpace

/-- The Taylor-norm complexification `TauCeti.Complexification (davieZ α)` fails the complex
approximation property. -/
theorem not_hasApproximationProperty_complexification_davieZ (α : DavieParam) :
    ¬ TauCeti.HasApproximationProperty ℂ (TauCeti.Complexification (davieZ α)) := by
  rw [TauCeti.hasApproximationProperty_complexification_iff]
  exact not_hasApproximationProperty_davieZ α

/-- The Taylor-norm complexification `TauCeti.Complexification (davieZ α)` is infinite-dimensional
over `ℂ`. -/
theorem not_finiteDimensional_complexification_davieZ (α : DavieParam) :
    ¬ FiniteDimensional ℂ (TauCeti.Complexification (davieZ α)) :=
  PaperLib.NormedSpace.Complexification.not_finiteDimensional (not_finiteDimensional_davieZ α)

end PaperLib.NormedSpace.JohnsonSzankowski

namespace PaperLib.NormedSpace

open _root_.TauCeti _root_.NormedSpace

private lemma exists_ulift_banach_not_hasApproximationProperty_of_ringEquiv
    {𝕜₀ : Type} [NontriviallyNormedField 𝕜₀]
    (E₀ : Type) [NormedAddCommGroup E₀] [NormedSpace 𝕜₀ E₀]
    [CompleteSpace E₀] [TopologicalSpace.SeparableSpace E₀]
    (hAP₀ : ¬ HasApproximationProperty 𝕜₀ E₀)
    (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (σ : 𝕜 ≃+* 𝕜₀) (hσ : ∀ c : 𝕜, ‖σ c‖ = ‖c‖) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      CompleteSpace E ∧ TopologicalSpace.SeparableSpace E ∧
        ¬ FiniteDimensional 𝕜 E ∧ ¬ HasApproximationProperty 𝕜 E := by
  let instMod : Module 𝕜 (ULift.{u, 0} E₀) :=
    Module.compHom (ULift.{u, 0} E₀) σ.toRingHom
  let instSp : NormedSpace 𝕜 (ULift.{u, 0} E₀) :=
    { instMod with
      norm_smul_le := fun c x ↦ by
        change ‖σ c • x.down‖ ≤ ‖c‖ * ‖x.down‖
        rw [← hσ c]
        exact norm_smul_le (σ c) x.down }
  let e : ULift.{u, 0} E₀ ≃ₗᵢ[𝕜₀] E₀ := LinearIsometryEquiv.ulift 𝕜₀ E₀
  have hcomp : CompleteSpace (ULift.{u, 0} E₀) :=
    (e.isometry.isUniformInducing.completeSpace_congr e.surjective).2 inferInstance
  have hsep : TopologicalSpace.SeparableSpace (ULift.{u, 0} E₀) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← e.symm.surjective.range_eq]
    exact TopologicalSpace.isSeparable_range e.symm.continuous
  let _ : NormedSpace 𝕜 (ULift.{u, 0} E₀) := instSp
  have hnotAP : ¬ HasApproximationProperty 𝕜 (ULift.{u, 0} E₀) := by
    intro hAP
    apply hAP₀
    rw [hasApproximationProperty_iff] at hAP ⊢
    intro K hK ε hε
    obtain ⟨T, hT, herr⟩ := hAP (e.symm '' K) (hK.image e.symm.continuous) ε hε
    let T₀LM : E₀ →ₗ[𝕜₀] E₀ :=
      { toFun := fun v ↦ (T (ULift.up v)).down
        map_add' := fun u v ↦ congrArg ULift.down (T.map_add (ULift.up u) (ULift.up v))
        map_smul' := fun c v ↦ by
          have hup : (ULift.up (c • v) : ULift.{u, 0} E₀) =
              (σ.symm c) • (ULift.up v : ULift.{u, 0} E₀) := by
            change ULift.up (c • v) = ULift.up (σ (σ.symm c) • v)
            rw [σ.apply_symm_apply]
          rw [RingHom.id_apply, hup, T.map_smul]
          change σ (σ.symm c) • (T (ULift.up v)).down = c • (T (ULift.up v)).down
          rw [σ.apply_symm_apply] }
    let T₀ : E₀ →L[𝕜₀] E₀ := T₀LM.mkContinuous ‖T‖ fun v ↦ by
      simpa [T₀LM] using T.le_opNorm (ULift.up v)
    have hT₀_fin : T₀.toLinearMap.HasFiniteRange := by
      rcases hT.fg_range with ⟨S, hS⟩
      let S₀ : Set E₀ := ULift.down '' (S : Set (ULift.{u, 0} E₀))
      have hspan : ∀ y ∈ Submodule.span 𝕜 (S : Set (ULift.{u, 0} E₀)),
          y.down ∈ Submodule.span 𝕜₀ S₀ := fun y hy ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro x hx
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        · exact Submodule.zero_mem _
        · intro x z _ _ hx hz
          exact Submodule.add_mem _ hx hz
        · intro c x _ hx
          exact Submodule.smul_mem _ (σ c) hx
      have hle : LinearMap.range T₀.toLinearMap ≤ Submodule.span 𝕜₀ S₀ := by
        rintro _ ⟨v, rfl⟩
        refine hspan (T (ULift.up v)) ?_
        rw [hS]
        exact LinearMap.mem_range_self T.toLinearMap (ULift.up v)
      have hfd₀ : FiniteDimensional 𝕜₀ (Submodule.span 𝕜₀ S₀) :=
        FiniteDimensional.span_of_finite 𝕜₀ (S.finite_toSet.image ULift.down)
      have : FiniteDimensional 𝕜₀ (LinearMap.range T₀.toLinearMap) :=
        Submodule.finiteDimensional_of_le hle
      exact Submodule.FG.of_finite
    refine ⟨T₀, hT₀_fin, fun v hv ↦ ?_⟩
    change ‖(T (e.symm v) - e.symm v).down‖ < ε
    rw [ULift.norm_down]
    exact herr (e.symm v) (Set.mem_image_of_mem e.symm hv)
  refine ⟨ULift.{u, 0} E₀, inferInstance, instSp, hcomp, hsep, ?_, hnotAP⟩
  intro _
  exact hnotAP <| HasBoundedApproximationProperty.hasApproximationProperty
    hasMetricApproximationProperty_of_finiteDimensional.hasBoundedApproximationProperty

/-- For every scalar field `𝕜 : Type u` satisfying `[RCLike 𝕜]`, there exists an
infinite-dimensional separable Banach space `E : Type u` over `𝕜` failing Grothendieck's
approximation property. -/
theorem exists_separable_banach_not_hasApproximationProperty (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      CompleteSpace E ∧ TopologicalSpace.SeparableSpace E ∧
        ¬ FiniteDimensional 𝕜 E ∧ ¬ HasApproximationProperty 𝕜 E := by
  let α₀ : _root_.NormedSpace.JohnsonSzankowski.DavieParam := ⟨7 / 2, by norm_num⟩
  let Z := _root_.NormedSpace.JohnsonSzankowski.davieZ α₀
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact exists_ulift_banach_not_hasApproximationProperty_of_ringEquiv Z
      (JohnsonSzankowski.not_hasApproximationProperty_davieZ α₀) 𝕜
      (RCLike.realRingEquiv hI) (RCLike.realLinearIsometryEquiv hI).norm_map
  · exact exists_ulift_banach_not_hasApproximationProperty_of_ringEquiv (TauCeti.Complexification Z)
      (JohnsonSzankowski.not_hasApproximationProperty_complexification_davieZ α₀) 𝕜
      (RCLike.complexRingEquiv hI) (RCLike.complexLinearIsometryEquiv hI).norm_map

section SchauderFramePartialSumFiniteRange

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every finite-rank Schauder frame partial sum operator `schauderFramePartialSum 𝕜 a bDual n`
has finitely generated range. -/
theorem hasFiniteRange_schauderFramePartialSum (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (n : ℕ) :
    (schauderFramePartialSum 𝕜 a bDual n).toLinearMap.HasFiniteRange := by
  induction n with
  | zero =>
      rw [schauderFramePartialSum_zero]
      exact LinearMap.HasFiniteRange.zero
  | succ m ih =>
      rw [schauderFramePartialSum_succ]
      refine ih.add ?_
      have hrk1 : ((bDual m).smulRight (a m)).toLinearMap =
          (LinearMap.toSpanSingleton 𝕜 E (a m)).comp (bDual m).toLinearMap := by
        ext x
        simp
      rw [hrk1]
      exact LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _

end SchauderFramePartialSumFiniteRange

section SchauderFrameAP

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Every complete normed space admitting a Schauder frame `(a, bDual)` has the bounded
approximation property with bound `⟨schauderFrameConst 𝕜 a bDual, _⟩`. -/
theorem IsSchauderFrame.hasBoundedApproximationPropertyWith (hf : IsSchauderFrame 𝕜 a bDual) :
    TauCeti.HasBoundedApproximationPropertyWith 𝕜 E
      ⟨schauderFrameConst 𝕜 a bDual, schauderFrameConst_nonneg a bDual⟩ :=
  TauCeti.HasBoundedApproximationPropertyWith.of_tendsto (l := atTop)
    (schauderFramePartialSum 𝕜 a bDual)
    (hasFiniteRange_schauderFramePartialSum a bDual)
    (fun n ↦ hf.opNorm_partialSum_le_const n)
    hf.tendsto_partialSum

/-- Every complete normed space admitting a Schauder frame has the bounded approximation
property. -/
theorem IsSchauderFrame.hasBoundedApproximationProperty (hf : IsSchauderFrame 𝕜 a bDual) :
    TauCeti.HasBoundedApproximationProperty 𝕜 E :=
  (IsSchauderFrame.hasBoundedApproximationPropertyWith hf).hasBoundedApproximationProperty

/-- Every complete normed space admitting a Schauder frame has the approximation property. -/
theorem IsSchauderFrame.hasApproximationProperty (hf : IsSchauderFrame 𝕜 a bDual) :
    TauCeti.HasApproximationProperty 𝕜 E :=
  (IsSchauderFrame.hasBoundedApproximationProperty hf).hasApproximationProperty

end SchauderFrameAP

section GreedySeriesExpansion

variable (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace.SeparableSpace E]

/-- In any separable seminormed space `E` over a normed field `𝕜`, there exists a fixed sequence
`f : ℕ → E` such that every `x : E` admits a `{0, 1}`-valued coefficient sequence `c : ℕ → 𝕜` with
`∑ k < n, c k • f k → x` as `n → ∞`. -/
theorem exists_zero_one_series_expansion_of_separableSpace :
    ∃ f : ℕ → E, ∀ x : E, ∃ c : ℕ → 𝕜,
      (∀ k, c k = 0 ∨ c k = 1) ∧
        Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x) := by
  classical
  have hne : Nonempty E := ⟨0⟩
  let denseVec : ℕ → E := TopologicalSpace.denseSeq E
  have hdense : DenseRange denseVec := TopologicalSpace.denseRange_denseSeq E
  let f : ℕ → E := fun n ↦ denseVec n.unpair.2
  refine ⟨f, fun x ↦ ?_⟩
  have hnear : ∀ (y : E) (r : ℝ), 0 < r → ∃ m : ℕ, ‖y - denseVec m‖ < r := fun y r hr ↦ by
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hdense y r hr
    exact ⟨m, by simpa [dist_eq_norm] using hm⟩
  let m0 : ℕ := Classical.choose (hnear x ((1 / 2 : ℝ) ^ 1) (by positivity))
  have hm0 : ‖x - denseVec m0‖ < (1 / 2 : ℝ) ^ 1 :=
    Classical.choose_spec (hnear x ((1 / 2 : ℝ) ^ 1) (by positivity))
  let step : ℕ → ℕ × E → ℕ × E := fun j p ↦
    let m := Classical.choose (hnear (x - p.2) ((1 / 2 : ℝ) ^ (j + 2)) (by positivity))
    (Nat.pair (p.1 + 1) m, p.2 + f (Nat.pair (p.1 + 1) m))
  let state : ℕ → ℕ × E :=
    Nat.rec (Nat.pair 0 m0, f (Nat.pair 0 m0)) step
  let idx : ℕ → ℕ := fun j ↦ (state j).1
  let partSum : ℕ → E := fun j ↦ (state j).2
  have hidx_succ : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by
    change (state j).1 < Nat.pair ((state j).1 + 1) _
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.left_le_pair _ _)
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ hidx_succ
  have hpart_err : ∀ j : ℕ, ‖x - partSum j‖ < (1 / 2 : ℝ) ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      change ‖x - denseVec (Nat.pair 0 m0).unpair.2‖ < (1 / 2 : ℝ) ^ 1
      rwa [Nat.unpair_pair]
    | succ j _ =>
      let m := Classical.choose (hnear (x - partSum j) ((1 / 2 : ℝ) ^ (j + 2)) (by positivity))
      have hm : ‖(x - partSum j) - denseVec m‖ < (1 / 2 : ℝ) ^ (j + 2) :=
        Classical.choose_spec (hnear (x - partSum j) ((1 / 2 : ℝ) ^ (j + 2)) (by positivity))
      have hfeq : f (Nat.pair (idx j + 1) m) = denseVec m := by
        simp [f]
      change ‖x - (partSum j + f (Nat.pair (idx j + 1) m))‖ < (1 / 2 : ℝ) ^ (j + 2)
      rw [hfeq, ← sub_sub]
      exact hm
  let c : ℕ → 𝕜 := fun k ↦ if k ∈ Set.range idx then 1 else 0
  have hc01 : ∀ k : ℕ, c k = 0 ∨ c k = 1 := fun k ↦ by
    dsimp only [c]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hc_at : ∀ j : ℕ, c (idx j) • f (idx j) = f (idx j) := fun j ↦ by
    have hmem : idx j ∈ Set.range idx := ⟨j, rfl⟩
    have hcj : c (idx j) = 1 := by
      dsimp only [c]
      split_ifs
      rfl
    rw [hcj, one_smul]
  have hc_gap : ∀ (j k : ℕ), idx j < k → k < idx (j + 1) → c k • f k = 0 :=
    fun j k hlo hhi ↦ by
      have hnot : k ∉ Set.range idx := by
        rintro ⟨i, rfl⟩
        rcases le_or_gt i j with hij | hij
        · exact not_le_of_gt hlo (hstrict.monotone hij)
        · exact not_le_of_gt hhi (hstrict.monotone (by omega : j + 1 ≤ i))
      have hck : c k = 0 := by
        dsimp only [c]
        split_ifs
        rfl
      rw [hck, zero_smul]
  have hsum_at : ∀ j : ℕ,
      ∑ k ∈ Finset.range (idx j + 1), c k • f k = partSum j := by
    intro j
    induction j with
    | zero =>
      have hflt : ∀ k ∈ Finset.range (idx 0 + 1),
          c k • f k = if k = idx 0 then f (idx 0) else 0 := fun k hk ↦ by
        have hle : k ≤ idx 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs with hkeq
        · subst hkeq
          exact hc_at 0
        · have hnot : k ∉ Set.range idx := by
            rintro ⟨i, rfl⟩
            rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
            · exact hkeq rfl
            · exact not_le_of_gt (hstrict hi) hle
          have hck : c k = 0 := by
            dsimp only [c]
            split_ifs
            rfl
          rw [hck, zero_smul]
      rw [Finset.sum_congr rfl hflt, Finset.sum_ite_eq']
      have hmem0 : idx 0 ∈ Finset.range (idx 0 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      split_ifs
      rfl
    | succ j ih =>
      have hsub : ∑ k ∈ Finset.range (idx (j + 1)), c k • f k =
          ∑ k ∈ Finset.range (idx j + 1), c k • f k := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (hidx_succ j)))
          fun k hk1 hk2 ↦ ?_).symm
        have hlo : idx j < k := by
          have hk2' : ¬ k < idx j + 1 := mt Finset.mem_range.mpr hk2
          omega
        exact hc_gap j k hlo (Finset.mem_range.mp hk1)
      rw [Finset.sum_range_succ, hsub, ih, hc_at (j + 1)]
  have hsum_plateau : ∀ (j n : ℕ), idx j < n → n ≤ idx (j + 1) →
      ∑ k ∈ Finset.range n, c k • f k = partSum j := fun j n hlo hhi ↦ by
    rw [← hsum_at j]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlo))
      fun k hk1 hk2 ↦ ?_).symm
    have hlo' : idx j < k := by
      have hk2' : ¬ k < idx j + 1 := mt Finset.mem_range.mpr hk2
      omega
    exact hc_gap j k hlo' (lt_of_lt_of_le (Finset.mem_range.mp hk1) hhi)
  refine ⟨c, hc01, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hpow0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
  refine ⟨idx J + 1, fun n hn ↦ ?_⟩
  let A : Finset ℕ := (Finset.range n).filter fun j ↦ idx j < n
  have hJ_mem : J ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩
    exact lt_of_le_of_lt (hstrict.id_le J) (by omega)
  let j : ℕ := A.max' ⟨J, hJ_mem⟩
  have hJj : J ≤ j := Finset.le_max' A J hJ_mem
  have hj_lt : idx j < n := (Finset.mem_filter.mp (Finset.max'_mem A ⟨J, hJ_mem⟩)).2
  have hj_succ : n ≤ idx (j + 1) := by
    by_contra hlt
    push Not at hlt
    have hmem : j + 1 ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlt⟩
      exact lt_of_le_of_lt (hstrict.id_le (j + 1)) hlt
    exact absurd (Finset.le_max' A (j + 1) hmem) (by omega)
  rw [hsum_plateau j n hj_lt hj_succ, dist_comm, dist_eq_norm]
  have hJ' : (1 / 2 : ℝ) ^ (J + 1) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1))]
      using hJ J le_rfl
  exact (hpart_err j).trans <|
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hJj 1)).trans_lt hJ'

/-- In any separable seminormed space `E` over a normed field `𝕜`, there exists a sequence
`f : ℕ → E` such that every vector `x : E` has a convergent series expansion
`∑ k < n, c k • f k → x` along `atTop`. -/
theorem exists_dense_series_expansion_of_separableSpace :
    ∃ f : ℕ → E, ∀ x : E, ∃ c : ℕ → 𝕜,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x) := by
  obtain ⟨f, hf⟩ := exists_zero_one_series_expansion_of_separableSpace 𝕜 (E := E)
  exact ⟨f, fun x ↦ ⟨(hf x).choose, (hf x).choose_spec.2⟩⟩

end GreedySeriesExpansion

/-- **Casazza--Christensen Non-Reconstruction Theorem** (P. G. Casazza and O. Christensen, 2008):
for every scalar field `𝕜 : Type u` satisfying `[RCLike 𝕜]`, there exists an infinite-dimensional
separable Banach space `E : Type u` over `𝕜` such that:
1. `E` admits a fixed sequence `f : ℕ → E` from which every vector `x : E` has a convergent series
   expansion `∑ k < n, c k • f k → x`;
2. `E` admits no Schauder frame `(h, hDual)` with continuous linear coefficient functionals. -/
theorem exists_separable_banach_series_expansion_not_isSchauderFrame
    (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      CompleteSpace E ∧ TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional 𝕜 E ∧
        (∃ f : ℕ → E, ∀ x : E, ∃ c : ℕ → 𝕜,
          Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x)) ∧
        ¬ ∃ (h : ℕ → E) (hDual : ℕ → StrongDual 𝕜 E), IsSchauderFrame 𝕜 h hDual := by
  obtain ⟨E, instGrp, instSp, hcomp, hsep, hnfd, hnAP⟩ :=
    exists_separable_banach_not_hasApproximationProperty 𝕜
  refine ⟨E, instGrp, instSp, hcomp, hsep, hnfd,
    exists_dense_series_expansion_of_separableSpace 𝕜, ?_⟩
  rintro ⟨h, hDual, hframe⟩
  exact hnAP (IsSchauderFrame.hasApproximationProperty hframe)

end PaperLib.NormedSpace

end
