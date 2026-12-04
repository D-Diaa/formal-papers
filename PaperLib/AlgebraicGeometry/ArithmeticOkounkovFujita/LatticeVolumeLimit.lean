module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.MinkowskiSandwich
public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.HarderNarasimhan

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

/-!
# Successive Minima, Harder–Narasimhan Slopes, and the Arithmetic Volume Limit

Building on `MinkowskiSandwich`, this module proves the number-field `[K : ℚ]`-basis slope
comparison, Harder–Narasimhan compatibility, and the Boucksom–Chen–Yuan arithmetic volume
convergence theorem for a `NormFilteredGradedAlgebra K A`:

* **Number-field `[K : ℚ]`-basis sandwich**: Using an integral `ℤ`-basis of `𝓞 K` with house
  constant `numberFieldHouse K ≥ 1`, we relate the minima counting function `L.minimaRank m t` and
  `[K : ℚ] * finrank K (L.slice t m)` up to an `O(1 / m)` threshold shift
  `Real.log (numberFieldHouse K) / m`.
* **Harder–Narasimhan compatibility**: We provide `HarderNarasimhanFiltration.filtrationAt` and
  `HarderNarasimhanFiltration.positiveDegree`, prove its layer-cake integral representation, and
  compare HN jump measures with `L.minimaRank`.
* **Boucksom–Chen–Yuan arithmetic volume convergence**: Via dominated convergence on `(0, C]`,
  `L.h0Hat m / (m ^ (d + 1) / (d + 1)!)` converges as `m → ∞` to
  `[K : ℚ] * (d + 1)! * ∫ x in Δ(L), max (G_{L̄}(x)) 0 = L.arakelovVol d`.

## Main declarations

* `NormFilteredGradedAlgebra.numberFieldHouse`,
  `NormFilteredGradedAlgebra.minimaRank_le_finrank_slice`,
  `NormFilteredGradedAlgebra.finrank_slice_le_minimaRank`: `[K : ℚ]`-basis slope comparison.
* `Submodule.HarderNarasimhanFiltration.filtrationAt`,
  `Submodule.HarderNarasimhanFiltration.positiveDegree`,
  `Submodule.HarderNarasimhanFiltration.positiveDegree_eq_integral_Ioi`:
  Harder–Narasimhan threshold filtration and layer-cake positive degree.
* `NormFilteredGradedAlgebra.hn_minima_compatibility`: HN slope vs. successive-minima bound.
* `NormFilteredGradedAlgebra.tendsto_h0Hat_div_pow_div_factorial`,
  `NormFilteredGradedAlgebra.tendsto_normalizedH0Hat_div_pow_div_factorial`,
  `NormFilteredGradedAlgebra.arakelovVol_eq_factorial_mul_integral`,
  `NormFilteredGradedAlgebra.normalizedArakelovVol_eq_factorial_mul_integral`:
  arithmetic volume convergence and Boucksom–Chen–Yuan integral formula.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module Pointwise Set
open scoped ENNReal NumberField TensorProduct Topology

public section

/-! ### Harder–Narasimhan Threshold Filtration and Layer-Cake Positive Degree -/

namespace Submodule.HarderNarasimhanFiltration

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Submodule `F_t = ⨆_{i : t ≤ μ_i} E_{i+1}` of a Harder–Narasimhan filtration at threshold `t`. -/
@[expose] noncomputable def filtrationAt {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) (t : ℝ) : Submodule K V :=
  ⨆ (i : Fin F.length) (_ : t ≤ F.slope i), F.step i.succ

theorem filtrationAt_def {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) (t : ℝ) :
    filtrationAt F t = ⨆ (i : Fin F.length) (_ : t ≤ F.slope i), F.step i.succ := rfl

theorem filtrationAt_anti {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) : Antitone (filtrationAt F) := by
  intro t₁ t₂ ht
  refine iSup₂_le fun i hi ↦ ?_
  exact le_iSup₂_of_le i (ht.trans hi) le_rfl

theorem filtrationAt_le_top {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) (t : ℝ) : filtrationAt F t ≤ ⊤ :=
  le_top

/-- Positive Arakelov degree `deg_+(V) = ∑ (rk(E_{i+1}) - rk(E_i)) * max(μ_i, 0)`. -/
@[expose] noncomputable def positiveDegree {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) : ℝ :=
  ∑ i : Fin F.length,
    ((Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
      (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)) * max (F.slope i) 0

theorem positiveDegree_def {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) :
    positiveDegree F = ∑ i : Fin F.length,
      ((Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)) *
          max (F.slope i) 0 := rfl

@[simp]
theorem positiveDegree_nonneg [FiniteDimensional K V] {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) : 0 ≤ positiveDegree F := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (le_max_right _ _)
  have hle : Module.finrank K (F.step i.castSucc : Submodule K V) ≤
      Module.finrank K (F.step i.succ : Submodule K V) :=
    Submodule.finrank_mono (F.strictMono Fin.castSucc_lt_succ).le
  linarith [show (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ) ≤
      Module.finrank K (F.step i.succ : Submodule K V) from by exact_mod_cast hle]

private lemma slope_strictAnti {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) : StrictAnti F.slope :=
  fun _ _ h ↦ by simpa only [F.slope_def] using F.strictAnti_slope h

theorem finrank_filtrationAt_eq_sum {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) (t : ℝ) :
    (Module.finrank K (filtrationAt F t) : ℝ) =
      ∑ i : Fin F.length,
        if t ≤ F.slope i then
          (Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)
        else 0 := by
  classical
  by_cases hne : ∃ i : Fin F.length, t ≤ F.slope i
  · let S : Finset (Fin F.length) := Finset.univ.filter fun i ↦ t ≤ F.slope i
    have hS : S.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.max' hS
    have hi₀_mem : t ≤ F.slope i₀ := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hmem_iff : ∀ i : Fin F.length, t ≤ F.slope i ↔ i ≤ i₀ := fun i ↦ by
      constructor
      · intro hi
        exact S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      · intro hi
        exact hi₀_mem.trans ((slope_strictAnti F).antitone hi)
    have hfilt : filtrationAt F t = F.step i₀.succ := by
      apply le_antisymm
      · refine iSup₂_le fun i hi ↦ F.strictMono.monotone ?_
        exact Fin.succ_le_succ_iff.mpr ((hmem_iff i).mp hi)
      · exact le_iSup₂_of_le i₀ hi₀_mem le_rfl
    rw [hfilt]
    have hsum_filter : (∑ i : Fin F.length, if t ≤ F.slope i then
          (Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ) else 0) =
        ∑ i ∈ Finset.Iic i₀,
          ((Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [hmem_iff]
    rw [hsum_filter]
    have htele : ∀ m : ℕ, ∀ hm : m < F.length,
        ∑ i ∈ Finset.Iic (⟨m, hm⟩ : Fin F.length),
          ((Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)) =
          Module.finrank K (F.step ⟨m + 1, Nat.succ_lt_succ hm⟩ : Submodule K V) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hIic : Finset.Iic (⟨0, hm⟩ : Fin F.length) = {⟨0, hm⟩} := by
          ext x
          simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
          omega
        rw [hIic, Finset.sum_singleton]
        have h0 : F.step (⟨0, Nat.lt_succ_of_lt hm⟩ : Fin (F.length + 1)) = ⊥ := F.step_zero
        change (Module.finrank K (F.step ⟨1, _⟩ : Submodule K V) : ℝ) -
          (Module.finrank K (F.step ⟨0, Nat.lt_succ_of_lt hm⟩ : Submodule K V) : ℝ) = _
        rw [h0, finrank_bot, Nat.cast_zero, sub_zero]
      | succ k ih =>
        intro hm
        have hk : k < F.length := Nat.lt_of_succ_lt hm
        have hIic : Finset.Iic (⟨k + 1, hm⟩ : Fin F.length) =
            insert ⟨k + 1, hm⟩ (Finset.Iic ⟨k, hk⟩) := by
          ext x
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hm⟩ : Fin F.length) ∉ Finset.Iic ⟨k, hk⟩ := by
          simp [Fin.le_def]
        rw [hIic, Finset.sum_insert hnot, ih hk]
        change ((Module.finrank K (F.step ⟨k + 2, _⟩ : Submodule K V) : ℝ) -
          (Module.finrank K (F.step ⟨k + 1, _⟩ : Submodule K V) : ℝ)) +
          (Module.finrank K (F.step ⟨k + 1, _⟩ : Submodule K V) : ℝ) =
          (Module.finrank K (F.step ⟨k + 2, _⟩ : Submodule K V) : ℝ)
        ring
    exact (htele i₀.1 i₀.2).symm
  · have hfilt : filtrationAt F t = ⊥ := by
      rw [filtrationAt_def]
      refine eq_bot_iff.mpr (iSup₂_le fun i hi ↦ absurd ⟨i, hi⟩ hne)
    rw [hfilt, finrank_bot, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hi ↦ False.elim (hne ⟨i, hi⟩)

/-- Layer-cake representation of the Harder–Narasimhan positive degree:
`positiveDegree F = ∫ t in Set.Ioi 0, finrank K (filtrationAt F t)`. -/
theorem positiveDegree_eq_integral_Ioi {d_deg : Submodule K V → ℝ}
    (F : _root_.Submodule.HarderNarasimhanFiltration d_deg) :
    positiveDegree F =
      ∫ t in Set.Ioi (0 : ℝ), (Module.finrank K (filtrationAt F t) : ℝ) := by
  have hm_Iic : ∀ a : ℝ, NullMeasurableSet (Set.Iic a) volume :=
    fun _ ↦ (measurableSet_Iic (α := ℝ)).nullMeasurableSet
  have hfun : (fun t : ℝ ↦ (Module.finrank K (filtrationAt F t) : ℝ)) =
      fun t ↦ ∑ i : Fin F.length, (Set.Iic (F.slope i)).indicator (fun _ ↦
        (Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
          (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ)) t := by
    ext t
    rw [finrank_filtrationAt_eq_sum F t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Set.indicator_apply]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin F.length)),
      IntegrableOn ((Set.Iic (F.slope i)).indicator fun _ ↦
        (Module.finrank K (F.step i.succ : Submodule K V) : ℝ) -
          (Module.finrank K (F.step i.castSucc : Submodule K V) : ℝ))
        (Set.Ioi (0 : ℝ)) volume := by
    intro i _
    rw [integrableOn_indicator_iff (hm_Iic _), Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [hfun, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator (measurableSet_Iic (α := ℝ)), Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_comm]

end Submodule.HarderNarasimhanFiltration

namespace NormFilteredGradedAlgebra

/-! ### Number-Field `[K : ℚ]`-Basis Slope Comparison -/

/-- House constant `C_K ≥ 1` of the canonical `ℤ`-basis of `𝓞 K`. -/
@[expose] noncomputable def numberFieldHouse (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 + ∑ j : Free.ChooseBasisIndex ℤ (𝓞 K),
    ∑ w : NumberField.InfinitePlace K,
      w (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j))

@[simp]
theorem one_le_numberFieldHouse (K : Type*) [Field K] [NumberField K] :
    1 ≤ numberFieldHouse K := by
  rw [numberFieldHouse]
  have hnonneg : ∀ j : Free.ChooseBasisIndex ℤ (𝓞 K),
      0 ≤ ∑ w : NumberField.InfinitePlace K,
        w (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j)) := fun j ↦
    Finset.sum_nonneg fun w _ ↦ apply_nonneg w _
  have hsum : (0 : ℝ) ≤ ∑ j : Free.ChooseBasisIndex ℤ (𝓞 K),
      ∑ w : NumberField.InfinitePlace K,
        w (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j)) :=
    Finset.sum_nonneg fun j _ ↦ hnonneg j
  linarith

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

private lemma rat_linIndep_of_real_linIndep_equiv (L : NormFilteredGradedAlgebra K A)
    (m : ℕ) {k : ℕ} (s : Fin k → L.series m)
    (h_ind : LinearIndependent ℝ (fun i ↦ L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s i))) :
    let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
    LinearIndependent ℚ s := by
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  let D : ℕ := ∏ j : Fin k, (q j).den
  let a : Fin k → ℤ := fun j ↦ (q j).num * ∏ l ∈ Finset.univ.erase j, ((q l).den : ℤ)
  have hD_mul : ∀ j : Fin k, (D : ℚ) * q j = (a j : ℚ) := fun j ↦ by
    simp only [D, a, Nat.cast_prod, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    calc
      (∏ x : Fin k, ((q x).den : ℚ)) * q j
        = (∏ x ∈ Finset.univ.erase j, ((q x).den : ℚ)) * (q j * ((q j).den : ℚ)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ((q l).den : ℚ)) (Finset.mem_univ j)]
          ring
      _ = ((q j).num : ℚ) * ∏ x ∈ Finset.univ.erase j, ((q x).den : ℚ) := by
          rw [Rat.mul_den_eq_num, mul_comm]
  have hsum_Z : ∑ j : Fin k, a j • s j = 0 := by
    have hD_smul : (D : ℤ) • ∑ j : Fin k, q j • s j = 0 := by rw [hq, smul_zero]
    rw [Finset.smul_sum] at hD_smul
    rw [← hD_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      a j • s j = ((a j : ℤ) : ℚ) • s j := (Int.cast_smul_eq_zsmul ℚ (a j) (s j)).symm
      _ = ((D : ℚ) * q j) • s j := by rw [← hD_mul j]
      _ = (D : ℚ) • (q j • s j) := mul_smul (D : ℚ) (q j) (s j)
      _ = (D : ℤ) • (q j • s j) := by
          rw [← Int.cast_natCast D, Int.cast_smul_eq_zsmul ℚ (D : ℤ) (q j • s j)]
  have hsum_R : ∑ j : Fin k, (a j : ℝ) • L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s j) = 0 := by
    have h1 := congrArg (fun u ↦ L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] u)) hsum_Z
    rw [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_zero, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  have ha0 : a i = 0 := by
    have := (Fintype.linearIndependent_iff.mp h_ind) (fun j ↦ (a j : ℝ)) hsum_R i
    exact Int.cast_eq_zero.mp this
  simp only [a, mul_eq_zero] at ha0
  have hnum0 : (q i).num = 0 := ha0.resolve_right (Finset.prod_ne_zero_iff.mpr fun l _ ↦
    Int.natCast_ne_zero.mpr (q l).pos.ne')
  exact Rat.num_eq_zero.mp hnum0

private lemma real_linIndep_of_rat_linIndep_equiv (L : NormFilteredGradedAlgebra K A)
    (m : ℕ) {k : ℕ} (s : Fin k → L.series m) (hs_int : ∀ i, s i ∈ L.integralSections m)
    (hs_ind : let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K);
      LinearIndependent ℚ s) :
    LinearIndependent ℝ (fun i ↦ L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s i)) := by
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let z : Fin k → Fin N → ℤ := fun i ↦ (L.integralBasis m).equivFun ⟨s i, hs_int i⟩
  have hz_eq : ∀ i, L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s i) =
      WithLp.toLp 2 (fun j ↦ (z i j : ℝ)) :=
    fun i ↦ L.realExtensionEquiv_tmul_integralSection m ⟨s i, hs_int i⟩
  simp_rw [hz_eq]
  have hz_Q : LinearIndependent ℚ (fun i : Fin k ↦ fun j : Fin N ↦ (z i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq i
    let D : ℕ := ∏ l : Fin k, (q l).den
    let a : Fin k → ℤ := fun l ↦ (q l).num * ∏ r ∈ Finset.univ.erase l, ((q r).den : ℤ)
    have hD_mul : ∀ l : Fin k, (D : ℚ) * q l = (a l : ℚ) := fun l ↦ by
      simp only [D, a, Nat.cast_prod, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
      calc
        (∏ x : Fin k, ((q x).den : ℚ)) * q l
          = (∏ x ∈ Finset.univ.erase l, ((q x).den : ℚ)) * (q l * ((q l).den : ℚ)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ((q r).den : ℚ)) (Finset.mem_univ l)]
            ring
        _ = ((q l).num : ℚ) * ∏ x ∈ Finset.univ.erase l, ((q x).den : ℚ) := by
            rw [Rat.mul_den_eq_num, mul_comm]
    have hsum_Z : ∑ l : Fin k, a l • (⟨s l, hs_int l⟩ : L.integralSections m) = 0 := by
      apply (L.integralBasis m).equivFun.injective
      change (L.integralBasis m).equivFun.toLinearMap
          (∑ l : Fin k, a l • (⟨s l, hs_int l⟩ : L.integralSections m)) =
        (L.integralBasis m).equivFun.toLinearMap 0
      rw [map_zero, map_sum]
      ext j
      simp only [map_zsmul, LinearEquiv.coe_toLinearMap, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      have hj := congrFun hq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hDj : (D : ℚ) * ∑ l : Fin k, q l * (z l j : ℚ) = 0 := by rw [hj, mul_zero]
      rw [Finset.mul_sum] at hDj
      have hsumQ : ∑ l : Fin k, (a l : ℚ) * (z l j : ℚ) = 0 := by
        rw [← hDj]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_assoc, hD_mul l]
      exact_mod_cast hsumQ
    have hsum_s : ∑ l : Fin k, (a l : ℚ) • s l = 0 := by
      have h1 := congrArg Subtype.val hsum_Z
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (algebraMap ℚ K ((a l : ℤ) : ℚ)) • s l = a l • s l
      rw [map_intCast, Int.cast_smul_eq_zsmul K]
    have ha0 := (Fintype.linearIndependent_iff.mp hs_ind) (fun l ↦ (a l : ℚ)) hsum_s i
    simp only [a, Int.cast_eq_zero, mul_eq_zero] at ha0
    have hnum0 : (q i).num = 0 := ha0.resolve_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      Int.natCast_ne_zero.mpr (q r).pos.ne')
    exact Rat.num_eq_zero.mp hnum0
  let T : (Fin k → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun c j ↦ ∑ i : Fin k, c i * (z i j : ℚ)
      map_add' := fun c₁ c₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hT_ker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext i
    exact (Fintype.linearIndependent_iff.mp hz_Q) c (by
      ext j
      simpa [T] using congrFun hc j) i
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T hT_ker
  let A_mat : Fin k → Fin N → ℚ := fun i j ↦ S (Pi.single (M := fun _ ↦ ℚ) j (1 : ℚ)) i
  have hinv : ∀ i l : Fin k, ∑ j : Fin N, (A_mat i j : ℝ) * (z l j : ℝ) =
      if i = l then 1 else 0 := fun i l ↦ by
    have hQ : ∑ j : Fin N, A_mat i j * (z l j : ℚ) = if i = l then 1 else 0 := by
      have hSl : S (T (Pi.single (M := fun _ ↦ ℚ) l (1 : ℚ))) i =
          (Pi.single (M := fun _ ↦ ℚ) l (1 : ℚ)) i := by
        simpa using congrFun (congrArg (fun f ↦ f (Pi.single (M := fun _ ↦ ℚ) l (1 : ℚ))) hS) i
      have hT_single : T (Pi.single (M := fun _ ↦ ℚ) l (1 : ℚ)) =
          ∑ j : Fin N, (z l j : ℚ) • Pi.single (M := fun _ ↦ ℚ) j (1 : ℚ) := by
        ext j
        simp [T, Pi.single_apply]
      rw [hT_single, map_sum] at hSl
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hSl
      simpa [A_mat, mul_comm, Pi.single_apply, eq_comm] using hSl
    calc
      ∑ j : Fin N, (A_mat i j : ℝ) * (z l j : ℝ)
        = ((∑ j : Fin N, A_mat i j * (z l j : ℚ) : ℚ) : ℝ) := by push_cast; rfl
      _ = ((if i = l then (1 : ℚ) else 0 : ℚ) : ℝ) := congrArg Rat.cast hQ
      _ = if i = l then 1 else 0 := by split_ifs <;> simp
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc_coord : ∀ j : Fin N, ∑ l : Fin k, c l * (z l j : ℝ) = 0 := fun j ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u j) hc
    simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hsum := calc
    c i = ∑ l : Fin k, c l * (if i = l then (1 : ℝ) else 0) := by simp
    _ = ∑ l : Fin k, c l * ∑ j : Fin N, (A_mat i j : ℝ) * (z l j : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hinv i l]
    _ = ∑ j : Fin N, (A_mat i j : ℝ) * ∑ l : Fin k, c l * (z l j : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by simp [hc_coord]
  exact hsum

/-- Lower-dimensional comparison: `minimaRank L m t ≤ [K : ℚ] * finrank K (L.slice t m)`. -/
theorem minimaRank_le_finrank_slice (L : NormFilteredGradedAlgebra K A) (m : ℕ) (t : ℝ) :
    L.minimaRank m t ≤ Module.finrank ℚ K * Module.finrank K (L.slice t m) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let k := L.minimaRank m t
  by_cases hk0 : k = 0
  · dsimp only [k] at hk0; rw [hk0]; exact Nat.zero_le _
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_le : k ≤ N := L.minimaRank_le_rank m t
  have hlast_le : L.successiveMinima m ⟨k - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hk0) hk_le⟩ ≤
      Real.exp (-m * t) := by
    let I := Finset.univ.filter fun i : Fin N ↦ L.successiveMinima m i ≤ Real.exp (-m * t)
    have hI_card : I.card = k := rfl
    by_contra hgt
    have hsub : I ⊆ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k - 1 := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hle : ⟨k - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hk0) hk_le⟩ ≤ j := not_lt.mp hge
      exact hgt ((L.monotone_successiveMinima m hle).trans (Finset.mem_filter.mp hj).2)
    have hcard : k ≤ k - 1 := by
      calc
        k = I.card := hI_card.symm
        _ ≤ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k - 1).card :=
          Finset.card_le_card hsub
        _ = k - 1 := by
          have h_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k - 1) =
              Finset.Iio ⟨k - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hk0) hk_le⟩ := by
            ext j; simp [Fin.lt_def]
          rw [h_eq, Fin.card_Iio]
    omega
  obtain ⟨a_raw, ha_ind, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis))
    (L.zero_mem_interior_unitNormBody m)
  let a : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦
    a_raw ⟨i, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ lt_of_lt_of_le i.isLt hk_le⟩
  have ha_ind' : LinearIndependent ℝ a :=
    ha_ind.comp _ (fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℕ) h))
  have ha_norm : ∀ i : Fin k, L.euclideanNorm m (a i) ≤ Real.exp (-m * t) := fun i ↦ by
    let jN : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) :=
      ⟨i, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ lt_of_lt_of_le i.isLt hk_le⟩
    change L.euclideanNorm m (a_raw jN) ≤ Real.exp (-m * t)
    rw [← L.gauge_unitNormBody_eq m _, (haL jN).2]
    have hle_last : (⟨i, lt_of_lt_of_le i.isLt hk_le⟩ : Fin N) ≤
        ⟨k - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hk0) hk_le⟩ := by
      simp only [Fin.le_def]; exact Nat.le_pred_of_lt i.isLt
    exact (L.monotone_successiveMinima m hle_last).trans hlast_le
  have ha_mem : ∀ i : Fin k, ∃ s : L.series m, s ∈ L.thresholdIntegral m ((m : ℝ) * t) ∧
      L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s) = a i := fun i ↦ by
    let jN : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) :=
      ⟨i, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ lt_of_lt_of_le i.isLt hk_le⟩
    obtain ⟨z, hz⟩ := mem_stdIntLattice_iff_exists_intVec.mp (haL jN).1
    let s : L.integralSections m := (L.integralBasis m).equivFun.symm z
    refine ⟨s.1, ⟨s.2, ?_⟩, ?_⟩
    · rw [← L.euclideanNorm_intVecToEuclidean_equivFun m s,
        (L.integralBasis m).equivFun.apply_symm_apply z, hz, show a_raw jN = a i from rfl]
      simpa [neg_mul] using ha_norm i
    · rw [L.realExtensionEquiv_tmul_integralSection m s,
        (L.integralBasis m).equivFun.apply_symm_apply z, hz]
  choose s hs_mem hs_eq using ha_mem
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  have hs_ind : LinearIndependent ℚ s := by
    refine L.rat_linIndep_of_real_linIndep_equiv m s ?_
    simpa [hs_eq] using ha_ind'
  have hs_sub : ∀ i : Fin k, s i ∈ L.filtration m ((m : ℝ) * t) := fun i ↦ by
    rw [L.filtration_def]
    exact Submodule.subset_span (hs_mem i)
  have _ : IsScalarTower ℚ K (L.filtration m ((m : ℝ) * t)) :=
    { smul_assoc := fun q c x ↦ by
        apply Subtype.ext
        rw [Algebra.smul_def]
        change (algebraMap ℚ K q * c) • x.1 = (algebraMap ℚ K q) • (c • x.1)
        rw [mul_smul] }
  have _ : Module.Finite ℚ (L.filtration m ((m : ℝ) * t)) := Module.Finite.trans K _
  have hle_Q : k ≤ Module.finrank ℚ (L.filtration m ((m : ℝ) * t)) := by
    let s' : Fin k → L.filtration m ((m : ℝ) * t) := fun i ↦ ⟨s i, hs_sub i⟩
    have hs'_ind : LinearIndependent ℚ s' :=
      LinearIndependent.of_comp ((L.filtration m ((m : ℝ) * t)).subtype.restrictScalars ℚ) hs_ind
    simpa [Fintype.card_fin] using hs'_ind.fintype_card_le_finrank
  have hfin_Q : Module.finrank ℚ (L.filtration m ((m : ℝ) * t)) =
      Module.finrank ℚ K * Module.finrank K (L.filtration m ((m : ℝ) * t)) :=
    (Module.finrank_mul_finrank ℚ K (L.filtration m ((m : ℝ) * t))).symm
  have hfin_slice : Module.finrank K (L.filtration m ((m : ℝ) * t)) =
      Module.finrank K (L.slice t m) := by
    rw [L.slice_def, L.filtrationSubmodule_def]
    exact (Submodule.equivMapOfInjective (L.series m).subtype
      (L.series m).subtype_injective (L.filtration m ((m : ℝ) * t))).finrank_eq
  rwa [hfin_Q, hfin_slice] at hle_Q

/-- Number-field basis comparison:
`[K : ℚ] * finrank K (L.slice t m) ≤ L.minimaRank m (t - Real.log (numberFieldHouse K) / m)`. -/
theorem finrank_slice_le_minimaRank (L : NormFilteredGradedAlgebra K A) {m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) :
    Module.finrank ℚ K * Module.finrank K (L.slice t m) ≤
      L.minimaRank m (t - Real.log (numberFieldHouse K) / m) := by
  let d_K := Module.finrank ℚ K
  let N := d_K * Module.finrank K (L.series m)
  let V_t := L.filtration m ((m : ℝ) * t)
  have hfin_slice : Module.finrank K (L.slice t m) = Module.finrank K V_t := by
    rw [L.slice_def, L.filtrationSubmodule_def]
    exact (Submodule.equivMapOfInjective (L.series m).subtype
      (L.series m).subtype_injective V_t).finrank_eq.symm
  rw [hfin_slice]
  by_cases hV : Module.finrank K V_t = 0
  · simp [hV]
  let S : Set V_t := {y : V_t | y.1 ∈ L.thresholdIntegral m ((m : ℝ) * t)}
  have hS_span : ⊤ ≤ Submodule.span K S := by
    intro y _
    have hy : y.1 ∈ Submodule.span K (L.thresholdIntegral m ((m : ℝ) * t)) :=
      L.filtration_def m ((m : ℝ) * t) ▸ y.2
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
    have hy_eq : y = ∑ i : Fin n, f i • (⟨(g i).1, Submodule.subset_span (g i).2⟩ : V_t) := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hfg.symm
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (g i).2)
  let bV_raw := Basis.ofSpan hS_span
  let _ : Fintype ((linearIndepOn_empty K id).extend (Set.empty_subset S)) := Fintype.ofFinite _
  let r := Module.finrank K V_t
  have hr_card : Fintype.card ((linearIndepOn_empty K id).extend (Set.empty_subset S)) = r :=
    (Module.finrank_eq_card_basis bV_raw).symm
  let bV : Basis (Fin r) K V_t := bV_raw.reindex (Fintype.equivFinOfCardEq hr_card)
  have hbV_mem : ∀ i : Fin r, (bV i : L.series m) ∈ L.thresholdIntegral m ((m : ℝ) * t) := by
    intro i
    exact Basis.ofSpan_subset hS_span
      ⟨(Fintype.equivFinOfCardEq hr_card).symm i, (bV_raw.reindex_apply _ i).symm⟩
  let e_K_raw := NumberField.integralBasis K
  let _ : Fintype (Free.ChooseBasisIndex ℤ (𝓞 K)) := Fintype.ofFinite _
  have hd_K_card : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = d_K :=
    (Module.finrank_eq_card_basis e_K_raw).symm
  let e_K := e_K_raw.reindex (Fintype.equivFinOfCardEq hd_K_card)
  let u_int : Fin d_K × Fin r → L.series m := fun p ↦
    (NumberField.RingOfIntegers.basis K ((Fintype.equivFinOfCardEq hd_K_card).symm p.1)) •
      (bV p.2 : L.series m)
  have hu_mem : ∀ p : Fin d_K × Fin r, u_int p ∈ L.integralSections m := fun p ↦
    (L.integralSections m).smul_mem _ (hbV_mem p.2).1
  have hu_norm : ∀ p : Fin d_K × Fin r,
      L.sectionNorm m (u_int p) ≤ Real.exp (-m * (t - Real.log (numberFieldHouse K) / m)) := by
    intro p
    let j := (Fintype.equivFinOfCardEq hd_K_card).symm p.1
    have hhouse : ∀ w : NumberField.InfinitePlace K,
        w (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j)) ≤ numberFieldHouse K :=
      fun w ↦ by
        rw [numberFieldHouse]
        let f_w : NumberField.InfinitePlace K → ℝ := fun w' ↦
          w' (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j))
        have hterm : f_w w ≤ ∑ w' : NumberField.InfinitePlace K, f_w w' :=
          Finset.single_le_sum (f := f_w) (fun w' _ ↦ apply_nonneg w' _) (Finset.mem_univ w)
        let f_j : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ := fun j' ↦
          ∑ w' : NumberField.InfinitePlace K,
            w' (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K j'))
        have hsum : f_j j ≤ ∑ j' : Free.ChooseBasisIndex ℤ (𝓞 K), f_j j' :=
          Finset.single_le_sum (f := f_j)
            (fun j' _ ↦ Finset.sum_nonneg fun w' _ ↦ apply_nonneg w' _) (Finset.mem_univ j)
        change f_w w ≤ 1 + ∑ j' : Free.ChooseBasisIndex ℤ (𝓞 K), f_j j'
        have hfw_eq : ∑ w' : NumberField.InfinitePlace K, f_w w' = f_j j := rfl
        linarith
    have hle_places : ∀ w : NumberField.InfinitePlace K,
        L.placeNorm m w (u_int p) ≤ numberFieldHouse K * Real.exp (-((m : ℝ) * t)) := fun w ↦ by
      change L.placeNorm m w ((algebraMap (𝓞 K) K
        (NumberField.RingOfIntegers.basis K j)) • (bV p.2 : L.series m)) ≤ _
      rw [L.placeNorm_smul m w]
      refine mul_le_mul (hhouse w) ?_ (L.placeNorm_nonneg m w _)
        (by linarith [one_le_numberFieldHouse K])
      exact (L.sectionNorm_le_iff m).mp (hbV_mem p.2).2 w
    have hsec : L.sectionNorm m (u_int p) ≤ numberFieldHouse K * Real.exp (-((m : ℝ) * t)) :=
      (L.sectionNorm_le_iff m).mpr hle_places
    have hexp_eq : numberFieldHouse K * Real.exp (-((m : ℝ) * t)) =
        Real.exp (-m * (t - Real.log (numberFieldHouse K) / m)) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hC_pos : 0 < numberFieldHouse K := by linarith [one_le_numberFieldHouse K]
      conv_lhs => rw [← Real.exp_log hC_pos, ← Real.exp_add]
      congr 1
      field_simp [hm_ne]
      ring
    exact hsec.trans_eq hexp_eq
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  have hu_ind_Q : LinearIndependent ℚ u_int := by
    rw [Fintype.linearIndependent_iff]
    intro q hq p
    have hK_sum : ∑ s : Fin r,
        (∑ j : Fin d_K, q (j, s) • e_K j) • (bV s : L.series m) = 0 := by
      have h1 : ∑ s : Fin r, (∑ j : Fin d_K, q (j, s) • e_K j) • (bV s : L.series m) =
          ∑ p' : Fin d_K × Fin r, q p' • u_int p' := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heK : e_K j = algebraMap (𝓞 K) K
            (NumberField.RingOfIntegers.basis K ((Fintype.equivFinOfCardEq hd_K_card).symm j)) := by
          simp [e_K, e_K_raw, NumberField.integralBasis_apply]
        change (q (j, s) • e_K j) • (bV s : L.series m) =
          q (j, s) • ((NumberField.RingOfIntegers.basis K _) • (bV s : L.series m))
        rw [heK, Algebra.smul_def, mul_smul]
        rfl
      rw [h1, hq]
    have hV_sum : ∑ s : Fin r, (∑ j : Fin d_K, q (j, s) • e_K j) • bV s = 0 :=
      V_t.subtype_injective (by simpa [Submodule.coe_sum] using hK_sum)
    have hcoeff_s := (Fintype.linearIndependent_iff.mp bV.linearIndependent)
      (fun s ↦ ∑ j : Fin d_K, q (j, s) • e_K j) hV_sum p.2
    exact (Fintype.linearIndependent_iff.mp e_K.linearIndependent)
      (fun j ↦ q (j, p.2)) hcoeff_s p.1
  let equiv_prod : Fin (d_K * r) ≃ Fin d_K × Fin r := finProdFinEquiv.symm
  have hu_ind_R : LinearIndependent ℝ (fun q' : Fin (d_K * r) ↦
      L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] u_int (equiv_prod q'))) := by
    refine L.real_linIndep_of_rat_linIndep_equiv m _ (fun q' ↦ hu_mem (equiv_prod q')) ?_
    exact hu_ind_Q.comp _ equiv_prod.injective
  have hdr_le : d_K * r ≤ N := by
    have hsub : L.slice t m ≤ L.series m := L.slice_le_series t m
    have hfin_le := Submodule.finrank_mono hsub
    rw [hfin_slice] at hfin_le
    exact Nat.mul_le_mul_left d_K hfin_le
  have hmin_le : ∀ i : Fin (d_K * r),
      L.successiveMinima m (i.castLE hdr_le) ≤
        Real.exp (-m * (t - Real.log (numberFieldHouse K) / m)) :=
    fun i ↦ by
      let v : Fin ((i : ℕ) + 1) → EuclideanSpace ℝ (Fin N) := fun q' ↦
        L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] u_int (equiv_prod (Fin.castLE i.isLt q')))
      have hv_ind : LinearIndependent ℝ v := hu_ind_R.comp _ (Fin.castLE_injective i.isLt)
      have hv_lat : ∀ q', v q' ∈
          Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis) := fun q' ↦ by
        let s_q : L.integralSections m :=
          ⟨u_int (equiv_prod (Fin.castLE i.isLt q')), hu_mem _⟩
        change L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] s_q.1) ∈
          Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)
        rw [L.realExtensionEquiv_tmul_integralSection m s_q]
        exact intVecToEuclidean_mem_stdIntLattice N _
      have hv_K : ∀ q', v q' ∈ Real.exp (-m * (t - Real.log (numberFieldHouse K) / m)) •
          (L.unitNormBody m : Set _) := fun q' ↦ by
        let s_q : L.integralSections m :=
          ⟨u_int (equiv_prod (Fin.castLE i.isLt q')), hu_mem _⟩
        have hv_eq : v q' = WithLp.toLp 2 (fun j ↦ ((L.integralBasis m).equivFun s_q j : ℝ)) :=
          L.realExtensionEquiv_tmul_integralSection m s_q
        rw [← ConvexBody.gauge_le_iff_mem_smul (L.zero_mem_interior_unitNormBody m)
          (Real.exp_pos _), L.gauge_unitNormBody_eq m, hv_eq,
          L.euclideanNorm_intVecToEuclidean_equivFun m s_q]
        exact hu_norm _
      exact ZLattice.successiveMin_le (Real.exp_pos _).le hv_ind hv_lat hv_K
  calc
    d_K * r = (Finset.univ : Finset (Fin (d_K * r))).card := (Finset.card_fin _).symm
    _ ≤ L.minimaRank m (t - Real.log (numberFieldHouse K) / m) := by
      rw [minimaRank_def]
      refine Finset.card_le_card_of_injOn (Fin.castLE hdr_le)
        (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_le i⟩))
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))

private lemma sum_max_neg_log_eq_mul_integral (L : NormFilteredGradedAlgebra K A) {C : ℝ}
    {m : ℕ} (hm : 1 ≤ m)
    (hbound_i : ∀ i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)),
      -Real.log (L.successiveMinima m i) / m ≤ C) :
    ∑ i, max (-Real.log (L.successiveMinima m i)) 0 =
      (m : ℝ) * ∫ t in Set.Ioc 0 C, (L.minimaRank m t : ℝ) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfun : (fun t : ℝ ↦ (L.minimaRank m t : ℝ)) =
      fun t ↦ ∑ i : Fin N,
        (Set.Iic (-Real.log (L.successiveMinima m i) / m)).indicator (fun _ ↦ (1 : ℝ)) t := by
    ext t
    simp only [minimaRank_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Set.indicator_apply, Set.mem_Iic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : L.successiveMinima m i ≤ Real.exp (-m * t) ↔
        t ≤ -Real.log (L.successiveMinima m i) / m := by
      rw [← Real.log_le_iff_le_exp (L.successiveMinima_pos m i), le_div_iff₀ hm_pos]
      constructor <;> intro h <;> linarith
    simp only [hiff]
  have hm_Iic : ∀ a : ℝ, NullMeasurableSet (Set.Iic a) volume :=
    fun _ ↦ (measurableSet_Iic (α := ℝ)).nullMeasurableSet
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn ((Set.Iic (-Real.log (L.successiveMinima m i) / m)).indicator
        (fun _ ↦ (1 : ℝ))) (Set.Ioc 0 C) volume := by
    intro i _
    rw [integrableOn_indicator_iff (hm_Iic _)]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono_set Set.inter_subset_right
  rw [hfun, integral_finsetSum Finset.univ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator (measurableSet_Iic (α := ℝ))]
  have hinter : Set.Ioc 0 C ∩ Set.Iic (-Real.log (L.successiveMinima m i) / m) =
      Set.Ioc 0 (max (-Real.log (L.successiveMinima m i) / m) 0) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_max_iff]
    constructor
    · rintro ⟨⟨ht0, _⟩, hti⟩
      exact ⟨ht0, Or.inl hti⟩
    · rintro ⟨ht0, hti | h0⟩
      · exact ⟨⟨ht0, hti.trans (hbound_i i)⟩, hti⟩
      · exact absurd ht0 (not_lt.mpr h0)
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le (le_max_right _ _), sub_zero,
    mul_max_of_nonneg _ _ hm_pos.le, mul_div_cancel₀ _ hm_pos.ne', mul_zero]

/-- **Harder–Narasimhan jump-measure vs. successive-minima compatibility**:
if an Arakelov degree `d_deg` on `L.series m` has HN filtration `F` matching `L.filtration` up to
an `ε ≥ 0` slope shift, then `[K : ℚ] * m * F.positiveDegree` tracks
`∑ max (-Real.log (L.successiveMinima m i)) 0` up to an explicit `O(N * (m * ε +
  log C_K))` error. -/
theorem hn_minima_compatibility (L : NormFilteredGradedAlgebra K A) {m : ℕ} (hm : 1 ≤ m)
    {d_deg : Submodule K (L.series m) → ℝ}
    (F : Submodule.HarderNarasimhanFiltration d_deg) {ε : ℝ} (hε : 0 ≤ ε)
    (h_sub₂ : ∀ t : ℝ,
      Submodule.HarderNarasimhanFiltration.filtrationAt (K := K) (V := L.series m) F t ≤
        L.filtration m ((m : ℝ) * (t - ε))) :
    (Module.finrank ℚ K : ℝ) * (m : ℝ) *
        Submodule.HarderNarasimhanFiltration.positiveDegree (K := K) (V := L.series m) F ≤
      ∑ i, max (-Real.log (L.successiveMinima m i)) 0 +
        (Module.finrank ℚ K * Module.finrank K (L.series m) : ℝ) *
          ((m : ℝ) * ε + Real.log (numberFieldHouse K)) := by
  let fAt := Submodule.HarderNarasimhanFiltration.filtrationAt (K := K) (V := L.series m) F
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let δ := ε + Real.log (numberFieldHouse K) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_CK : 0 ≤ Real.log (numberFieldHouse K) := Real.log_nonneg (one_le_numberFieldHouse K)
  have hδ : 0 ≤ δ := add_nonneg hε (div_nonneg hlog_CK hm_pos.le)
  let C₀ : ℝ := ∑ i : Fin N, max (-Real.log (L.successiveMinima m i) / m) 0
  have hbound_i : ∀ i : Fin N, -Real.log (L.successiveMinima m i) / m ≤ C₀ := fun i ↦
    (le_max_left _ 0).trans (Finset.single_le_sum
      (f := fun j : Fin N ↦ max (-Real.log (L.successiveMinima m j) / m) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
  have hrank0_of_lt : ∀ t : ℝ, C₀ < t → L.minimaRank m t = 0 := fun t hCt ↦ by
    rw [L.minimaRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hlt : -Real.log (L.successiveMinima m i) / m < t := (hbound_i i).trans_lt hCt
    have hlog : -(m : ℝ) * t < Real.log (L.successiveMinima m i) := by
      have := (div_lt_iff₀ hm_pos).mp hlt
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (L.successiveMinima_pos m i)] at hexp
    exact not_le.mpr hexp
  have hpt : ∀ t : ℝ, (Module.finrank ℚ K : ℝ) * (Module.finrank K (fAt (t + δ)) : ℝ) ≤
      (L.minimaRank m t : ℝ) := fun t ↦ by
    have hfilt : fAt (t + δ) ≤
      L.filtration m ((m : ℝ) * (t + Real.log (numberFieldHouse K) / m)) := by
      simpa [fAt, δ, add_sub_assoc] using h_sub₂ (t + δ)
    have hfin1 : Module.finrank K (fAt (t + δ)) ≤
        Module.finrank K (L.filtration m ((m : ℝ) * (t + Real.log (numberFieldHouse K) / m))) :=
      Submodule.finrank_mono hfilt
    have hfin2 : Module.finrank K (L.filtration m ((m : ℝ) * (t +
      Real.log (numberFieldHouse K) / m))) =
        Module.finrank K (L.slice (t + Real.log (numberFieldHouse K) / m) m) := by
      rw [L.slice_def, L.filtrationSubmodule_def]
      exact (Submodule.equivMapOfInjective (L.series m).subtype (L.series m).subtype_injective
        (L.filtration m ((m : ℝ) * (t + Real.log (numberFieldHouse K) / m)))).finrank_eq
    have hmin := L.finrank_slice_le_minimaRank hm (t + Real.log (numberFieldHouse K) / m)
    rw [add_sub_cancel_right, ← hfin2] at hmin
    exact_mod_cast (Nat.mul_le_mul_left (Module.finrank ℚ K) hfin1).trans hmin
  have hm_Iic : ∀ a : ℝ, NullMeasurableSet (Set.Iic a) volume :=
    fun _ ↦ (measurableSet_Iic (α := ℝ)).nullMeasurableSet
  have hF_int : IntegrableOn (fun t : ℝ ↦ (Module.finrank K (fAt t) : ℝ))
      (Set.Ioi (0 : ℝ)) volume := by
    have hfun : (fun t : ℝ ↦ (Module.finrank K (fAt t) : ℝ)) =
        fun t ↦ ∑ i : Fin F.length, (Set.Iic (F.slope i)).indicator (fun _ ↦
          (Module.finrank K (F.step i.succ : Submodule K (L.series m)) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K (L.series m)) : ℝ)) t := by
      ext t
      rw [Submodule.HarderNarasimhanFiltration.finrank_filtrationAt_eq_sum F t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hfun]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    change IntegrableOn ((Set.Iic (F.slope i)).indicator fun _ ↦
        (Module.finrank K (F.step i.succ : Submodule K (L.series m)) : ℝ) -
          (Module.finrank K (F.step i.castSucc : Submodule K (L.series m)) : ℝ))
      (Set.Ioi (0 : ℝ)) volume
    rw [integrableOn_indicator_iff (hm_Iic _), Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hIoi_split : ∫ t in Set.Ioi (0 : ℝ), (Module.finrank K (fAt t) : ℝ) =
      (∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ)) +
        ∫ t in Set.Ioi δ, (Module.finrank K (fAt t) : ℝ) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ, setIntegral_union hdisj (measurableSet_Ioi (α := ℝ))
      (hF_int.mono_set Set.Ioc_subset_Ioi_self) (hF_int.mono_set (Set.Ioi_subset_Ioi hδ))]
  have h_head : ∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ) ≤
      δ * (Module.finrank K (L.series m) : ℝ) := by
    calc
      ∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ)
        ≤ ∫ _t in Set.Ioc 0 δ, (Module.finrank K (L.series m) : ℝ) := by
          refine setIntegral_mono_on (hF_int.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦ ?_
          exact_mod_cast Submodule.finrank_le (fAt t)
      _ = δ * (Module.finrank K (L.series m) : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ, sub_zero, smul_eq_mul]
  have h_tail_shift : ∫ t in Set.Ioi δ, (Module.finrank K (fAt t) : ℝ) =
      ∫ t in Set.Ioi (0 : ℝ), (Module.finrank K (fAt (t + δ)) : ℝ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_add_right_eq_self (fun t ↦ (Set.Ioi δ).indicator
      (fun s ↦ (Module.finrank K (fAt s) : ℝ)) t) δ]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · have htd : t + δ ∈ Set.Ioi δ := by simpa using ht
      simp [ht, htd]
    · have htd : t + δ ∉ Set.Ioi δ := by simpa using ht
      simp [ht, htd]
  have h_minima_Ioi : ∫ t in Set.Ioi (0 : ℝ), (L.minimaRank m t : ℝ) =
      ∫ t in Set.Ioc 0 C₀, (L.minimaRank m t : ℝ) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      Set.Ioc_subset_Ioi_self ?_
    refine Eventually.of_forall fun t ht ↦ ?_
    have hCt : C₀ < t := by
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
      exact ht.2 ht.1
    simp [hrank0_of_lt t hCt]
  have h_minima_Ioc_int : IntegrableOn (fun t : ℝ ↦ (L.minimaRank m t : ℝ))
      (Set.Ioc 0 C₀) volume := by
    have hanti : Antitone (fun t : ℝ ↦ (L.minimaRank m t : ℝ)) :=
      fun _ _ h ↦ Nat.cast_le.mpr (L.minimaRank_anti m h)
    refine (integrableOn_const (C := (N : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hanti.measurable.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast L.minimaRank_le_rank m t
  have h_minima_ind_int : Integrable
      ((Set.Ioc 0 C₀).indicator fun t : ℝ ↦ (L.minimaRank m t : ℝ)) volume :=
    h_minima_Ioc_int.integrable_indicator measurableSet_Ioc
  have h_minima_int : IntegrableOn (fun t : ℝ ↦ (L.minimaRank m t : ℝ))
      (Set.Ioi (0 : ℝ)) volume := by
    refine h_minima_ind_int.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    by_cases htC : t ≤ C₀
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 C₀ from ⟨ht, htC⟩)]
    · have hCt : C₀ < t := not_le.mp htC
      have hnt : t ∉ Set.Ioc 0 C₀ := fun h ↦ htC h.2
      simp [Set.indicator_of_notMem hnt, hrank0_of_lt t hCt]
  have hF_shift_int : IntegrableOn
      (fun t : ℝ ↦ (Module.finrank K (fAt (t + δ)) : ℝ))
      (Set.Ioi (0 : ℝ)) volume := by
    have hfun : (fun t : ℝ ↦ (Module.finrank K (fAt (t + δ)) : ℝ)) =
        fun t ↦ ∑ i : Fin F.length, (Set.Iic (F.slope i - δ)).indicator (fun _ ↦
          (Module.finrank K (F.step i.succ : Submodule K (L.series m)) : ℝ) -
            (Module.finrank K (F.step i.castSucc : Submodule K (L.series m)) : ℝ)) t := by
      ext t
      rw [Submodule.HarderNarasimhanFiltration.finrank_filtrationAt_eq_sum F (t + δ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle_iff : t + δ ≤ F.slope i ↔ t ≤ F.slope i - δ := le_sub_iff_add_le.symm
      simp [Set.indicator_apply, hle_iff]
    rw [hfun]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    change IntegrableOn ((Set.Iic (F.slope i - δ)).indicator fun _ ↦
        (Module.finrank K (F.step i.succ : Submodule K (L.series m)) : ℝ) -
          (Module.finrank K (F.step i.castSucc : Submodule K (L.series m)) : ℝ))
      (Set.Ioi (0 : ℝ)) volume
    rw [integrableOn_indicator_iff (hm_Iic _), Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_tail_le : ∫ t in Set.Ioi (0 : ℝ),
      (Module.finrank ℚ K : ℝ) * (Module.finrank K (fAt (t + δ)) : ℝ) ≤
      ∫ t in Set.Ioc 0 C₀, (L.minimaRank m t : ℝ) := by
    rw [← h_minima_Ioi]
    exact setIntegral_mono_on (hF_shift_int.const_mul _) h_minima_int measurableSet_Ioi
      fun t _ ↦ hpt t
  have h_all : (Module.finrank ℚ K : ℝ) *
      Submodule.HarderNarasimhanFiltration.positiveDegree (K := K) (V := L.series m) F ≤
      (Module.finrank ℚ K : ℝ) * (δ * (Module.finrank K (L.series m) : ℝ)) +
        ∫ t in Set.Ioc 0 C₀, (L.minimaRank m t : ℝ) := by
    rw [Submodule.HarderNarasimhanFiltration.positiveDegree_eq_integral_Ioi
      (K := K) (V := L.series m) F]
    calc
      (Module.finrank ℚ K : ℝ) * ∫ t in Set.Ioi (0 : ℝ), (Module.finrank K (fAt t) : ℝ)
        = (Module.finrank ℚ K : ℝ) *
            ((∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ)) +
              (∫ t in Set.Ioi δ, (Module.finrank K (fAt t) : ℝ))) := by rw [hIoi_split]
      _ = (Module.finrank ℚ K : ℝ) * (∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ)) +
            (Module.finrank ℚ K : ℝ) *
              (∫ t in Set.Ioi (0 : ℝ), (Module.finrank K (fAt (t + δ)) : ℝ)) := by
          rw [mul_add, h_tail_shift]
      _ = (Module.finrank ℚ K : ℝ) * (∫ t in Set.Ioc 0 δ, (Module.finrank K (fAt t) : ℝ)) +
            (∫ t in Set.Ioi (0 : ℝ),
              (Module.finrank ℚ K : ℝ) * (Module.finrank K (fAt (t + δ)) : ℝ)) := by
          congr 1
          exact (integral_const_mul _ _).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * (δ * (Module.finrank K (L.series m) : ℝ)) +
            ∫ t in Set.Ioc 0 C₀, (L.minimaRank m t : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h_head (Nat.cast_nonneg _)) h_tail_le
  have hmul_m := mul_le_mul_of_nonneg_left h_all hm_pos.le
  rw [mul_add, ← L.sum_max_neg_log_eq_mul_integral hm hbound_i] at hmul_m
  calc
    (Module.finrank ℚ K : ℝ) * (m : ℝ) *
        Submodule.HarderNarasimhanFiltration.positiveDegree (K := K) (V := L.series m) F
      = (m : ℝ) * ((Module.finrank ℚ K : ℝ) *
          Submodule.HarderNarasimhanFiltration.positiveDegree (K := K) (V := L.series m) F) := by
        ring
    _ ≤ (m : ℝ) * ((Module.finrank ℚ K : ℝ) * (δ * (Module.finrank K (L.series m) : ℝ))) +
        ∑ i, max (-Real.log (L.successiveMinima m i)) 0 := by linarith
    _ = ∑ i, max (-Real.log (L.successiveMinima m i)) 0 +
        (Module.finrank ℚ K * Module.finrank K (L.series m) : ℝ) *
          ((m : ℝ) * ε + Real.log (numberFieldHouse K)) := by
        dsimp [δ]
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]
        ring

/-! ### Boucksom–Chen–Yuan Arithmetic Volume Convergence -/

private lemma slice_eq_bot_of_okounkovSlice_eq_empty (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t : ℝ} (hempty : L.okounkovSlice v t = ∅)
    {m : ℕ} (hm : 1 ≤ m) :
    L.slice t m = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  by_contra hf0
  have hne_top : v.toAlgebraValuation f ≠ ⊤ := v.toAlgebraValuation.map_ne_top_iff.mpr hf0
  let γ : Lex (Fin d → ℤ) := WithTop.untop (v.toAlgebraValuation f) hne_top
  have hγ : v.toAlgebraValuation f = (γ : WithTop (Lex (Fin d → ℤ))) := (WithTop.coe_untop _ _).symm
  have hmem_semi : (γ, m) ∈ L.semigroupSlice v t := (L.mem_semigroupSlice_iff v).mpr ⟨f, hf, hγ⟩
  have hmem_ok : ((m : ℝ)⁻¹) • (coordMap d γ) ∈ L.okounkovSlice v t := by
    rw [L.okounkovSlice_def v t]
    exact AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _
      (AddSubmonoid.mem_rescaledPoints_iff.mpr
        ⟨m, hm, γ, L.semigroupSlice_def v t ▸ hmem_semi, rfl⟩)
  rw [hempty] at hmem_ok
  exact hmem_ok

/-- **Boucksom–Chen–Yuan arithmetic volume convergence theorem**:
under linear boundedness, bounded Okounkov body, and subgroup generation,
`L.h0Hat m / (m ^ (d + 1) / (d + 1)!)` converges to
`[K : ℚ] * (d + 1)! * ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0`. -/
theorem tendsto_h0Hat_div_pow_div_factorial (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)))
      atTop (𝓝 ((Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0)) := by
  obtain ⟨C, hC₀, hC⟩ := hlin
  have hseries_lim : Tendsto (fun m : ℕ ↦ (Module.finrank K (L.series m) : ℝ) / (m : ℝ) ^ d)
      atTop (𝓝 (volume.real (L.okounkovBody v))) := by
    have hklm := L.tendsto_finrank_series_div_pow_div_factorial v hbdd hgen
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hdiv := hklm.const_mul ((Nat.factorial d : ℝ)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [div_div_eq_mul_div, mul_comm (Module.finrank K (L.series m) : ℝ), mul_div_assoc,
      ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
  obtain ⟨B₀, hB₀⟩ := (hseries_lim.bddAbove_range)
  let B : ℝ := max (max B₀ (Module.finrank K (L.series 0) : ℝ)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_bound : ∀ m : ℕ, 1 ≤ m → (Module.finrank K (L.series m) : ℝ) / (m : ℝ) ^ d ≤ B :=
    fun m _ ↦ (hB₀ ⟨m, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  let F_seq : ℕ → ℝ → ℝ := fun m t ↦
    (L.minimaRank m t : ℝ) / ((Module.finrank ℚ K : ℝ) * (m : ℝ) ^ d)
  let S_ne : Set ℝ := {t : ℝ | (L.okounkovSlice v t).Nonempty}
  let g : ℝ → ℝ := fun t ↦ volume.real (L.okounkovSlice v t)
  have hF_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 C)),
      Tendsto (fun m ↦ F_seq m t) atTop (𝓝 (g t)) := by
    by_cases hS_ne : S_ne.Nonempty
    · have hS_bdd : BddAbove S_ne := ⟨C, fun t ht ↦ not_lt.mp fun hCt ↦ by
        change (L.okounkovSlice v t).Nonempty at ht
        rw [L.okounkovSlice_eq_empty_of_lt v hC hCt] at ht
        exact ht.ne_empty rfl⟩
      let t₀ : ℝ := sSup S_ne
      have hg_anti : Antitone g := L.antitone_volume_real_okounkovSlice v hbdd
      let E_null : Set ℝ := insert t₀ {t | ¬ContinuousAt g t}
      have hE_null : volume E_null = 0 :=
        ((Set.countable_singleton t₀).union hg_anti.countable_not_continuousAt).measure_zero
          volume
      rw [ae_restrict_iff' measurableSet_Ioc]
      have h_ae_compl : ∀ᵐ t ∂volume, t ∉ E_null := by
        rw [ae_iff]
        convert hE_null using 2
        ext t
        simp
      filter_upwards [h_ae_compl] with t ht_nmem ht_Ioc
      have ht_ne_t₀ : t ≠ t₀ := fun h ↦ ht_nmem (by simp [E_null, h])
      have ht_cont : ContinuousAt g t := by
        by_contra hnc
        exact ht_nmem (by simp [E_null, hnc])
      rcases lt_or_gt_of_ne ht_ne_t₀ with hlt_t₀ | hgt_t₀
      · rw [Metric.tendsto_atTop]
        intro ε hε
        rw [Metric.continuousAt_iff] at ht_cont
        obtain ⟨δ, hδ_pos, hδ_cont⟩ := ht_cont (ε / 2) (half_pos hε)
        let t' : ℝ := min (t + δ / 2) ((t + t₀) / 2)
        have htt' : t < t' := lt_min (by linarith) (by linarith)
        have ht't₀ : t' < t₀ := (min_le_right _ _).trans_lt (by linarith)
        have hgt'_diff : |g t' - g t| < ε / 2 := by
          apply hδ_cont
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htt')]
          linarith [min_le_left (t + δ / 2) ((t + t₀) / 2)]
        have hne_t : ∃ t₁, t < t₁ ∧ (L.okounkovSlice v t₁).Nonempty :=
          let ⟨t₁, ht₁_mem, ht₁⟩ := exists_lt_of_lt_csSup hS_ne hlt_t₀
          ⟨t₁, ht₁, ht₁_mem⟩
        have hne_t' : ∃ t₁, t' < t₁ ∧ (L.okounkovSlice v t₁).Nonempty :=
          let ⟨t₁, ht₁_mem, ht₁⟩ := exists_lt_of_lt_csSup hS_ne ht't₀
          ⟨t₁, ht₁, ht₁_mem⟩
        have hlim_slice_t : Tendsto (fun m : ℕ ↦ (Module.finrank K (L.slice t m) : ℝ) /
            (m : ℝ) ^ d) atTop (𝓝 (g t)) := by
          have hklm := L.tendsto_finrank_slice_div_pow_div_factorial v hbdd hgen hne_t
          have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
          have hdiv := hklm.const_mul ((Nat.factorial d : ℝ)⁻¹)
          rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m _
          rw [div_div_eq_mul_div, mul_comm (Module.finrank K (L.slice t m) : ℝ), mul_div_assoc,
            ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
        have hlim_slice_t' : Tendsto (fun m : ℕ ↦ (Module.finrank K (L.slice t' m) : ℝ) /
            (m : ℝ) ^ d) atTop (𝓝 (g t')) := by
          have hklm := L.tendsto_finrank_slice_div_pow_div_factorial v hbdd hgen hne_t'
          have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
          have hdiv := hklm.const_mul ((Nat.factorial d : ℝ)⁻¹)
          rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m _
          rw [div_div_eq_mul_div, mul_comm (Module.finrank K (L.slice t' m) : ℝ), mul_div_assoc,
            ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_slice_t (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_slice_t' (ε / 2) (half_pos hε)
        obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, 1 ≤ N₃ ∧ ∀ m : ℕ, N₃ ≤ m →
            Real.log (numberFieldHouse K) / m ≤ t' - t := by
          obtain ⟨M, hM⟩ := exists_nat_gt (Real.log (numberFieldHouse K) / (t' - t))
          refine ⟨max M 1, le_max_right _ _, fun m hm ↦ ?_⟩
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right M 1).trans hm
          have hM_lt : Real.log (numberFieldHouse K) / (t' - t) < (m : ℝ) :=
            hM.trans_le (by exact_mod_cast (le_max_left M 1).trans hm)
          exact (div_le_iff₀ (by linarith)).mpr (by
            have := (div_lt_iff₀ (sub_pos.mpr htt')).mp hM_lt
            linarith)
        refine ⟨max (max N₁ N₂) N₃, fun m hm ↦ ?_⟩
        have hm1 : 1 ≤ m := (hN₃.1).trans ((le_max_right _ _).trans hm)
        have hm_shift : t + Real.log (numberFieldHouse K) / m ≤ t' := by
          linarith [hN₃.2 m ((le_max_right _ _).trans hm)]
        have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
          exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
        have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm1) d
        have h_upper : F_seq m t ≤ (Module.finrank K (L.slice t m) : ℝ) / (m : ℝ) ^ d := by
          dsimp [F_seq]
          rw [div_le_div_iff₀ (mul_pos hdK_pos hmd_pos) hmd_pos]
          have h1 : (L.minimaRank m t : ℝ) ≤
              (Module.finrank ℚ K : ℝ) * (Module.finrank K (L.slice t m) : ℝ) := by
            exact_mod_cast L.minimaRank_le_finrank_slice m t
          nlinarith [hmd_pos]
        have h_lower : (Module.finrank K (L.slice t' m) : ℝ) / (m : ℝ) ^ d ≤ F_seq m t := by
          dsimp [F_seq]
          rw [div_le_div_iff₀ hmd_pos (mul_pos hdK_pos hmd_pos)]
          have hslice_sub : L.slice t' m ≤ L.slice (t + Real.log (numberFieldHouse K) / m) m :=
            L.slice_anti hm_shift m
          have hfin_sub : Module.finrank K (L.slice t' m) ≤
              Module.finrank K (L.slice (t + Real.log (numberFieldHouse K) / m) m) :=
            Submodule.finrank_mono hslice_sub
          have h2 := L.finrank_slice_le_minimaRank hm1 (t + Real.log (numberFieldHouse K) / m)
          rw [add_sub_cancel_right] at h2
          have h3 : (Module.finrank ℚ K : ℝ) * (Module.finrank K (L.slice t' m) : ℝ) ≤
              (L.minimaRank m t : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_left (Module.finrank ℚ K) hfin_sub).trans h2
          nlinarith [hmd_pos]
        have h1 := hN₁ m ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
        have h2 := hN₂ m ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
        rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
        rw [abs_lt] at hgt'_diff
        constructor <;> linarith
      · have hempty : L.okounkovSlice v t = ∅ := by
          by_contra hne
          have hmem : t ∈ S_ne := Set.nonempty_iff_ne_empty.mpr hne
          exact hgt_t₀.not_ge (le_csSup hS_bdd hmem)
        have hg0 : g t = 0 := by simp [g, hempty]
        rw [hg0]
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun m hm ↦ ?_
        have hbot := L.slice_eq_bot_of_okounkovSlice_eq_empty v hempty hm
        have hrank := L.minimaRank_le_finrank_slice m t
        rw [hbot, finrank_bot, mul_zero] at hrank
        simp [F_seq, Nat.eq_zero_of_le_zero hrank]
    · have hempty_all : ∀ t : ℝ, L.okounkovSlice v t = ∅ := fun t ↦ by
        by_contra hne
        exact hS_ne ⟨t, Set.nonempty_iff_ne_empty.mpr hne⟩
      refine Eventually.of_forall fun t ↦ ?_
      have hg0 : g t = 0 := by simp [g, hempty_all t]
      rw [hg0]
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun m hm ↦ ?_
      have hbot := L.slice_eq_bot_of_okounkovSlice_eq_empty v (hempty_all t) hm
      have hrank := L.minimaRank_le_finrank_slice m t
      rw [hbot, finrank_bot, mul_zero] at hrank
      simp [F_seq, Nat.eq_zero_of_le_zero hrank]
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F_seq m) (volume.restrict (Set.Ioc 0 C)) :=
    fun m ↦ by
      have hanti : Antitone (fun t : ℝ ↦ (L.minimaRank m t : ℝ)) :=
        fun _ _ h ↦ Nat.cast_le.mpr (L.minimaRank_anti m h)
      exact (hanti.measurable.div_const _).aestronglyMeasurable
  have hF_bound : ∀ m : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 C)), ‖F_seq m t‖ ≤ B := by
    intro m
    by_cases hm : 1 ≤ m
    · refine Eventually.of_forall fun t ↦ ?_
      have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
      have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm) d
      have hnonneg : 0 ≤ F_seq m t := by positivity
      rw [Real.norm_of_nonneg hnonneg]
      have h1 : (L.minimaRank m t : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (Module.finrank K (L.series m) : ℝ) := by
        exact_mod_cast L.minimaRank_le_rank m t
      calc
        F_seq m t ≤ ((Module.finrank ℚ K : ℝ) * (Module.finrank K (L.series m) : ℝ)) /
            ((Module.finrank ℚ K : ℝ) * (m : ℝ) ^ d) :=
          div_le_div_of_nonneg_right h1 (mul_pos hdK_pos hmd_pos).le
        _ = (Module.finrank K (L.series m) : ℝ) / (m : ℝ) ^ d := by
          field_simp [hdK_pos.ne']
        _ ≤ B := hB_bound m hm
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hm0
      by_cases hd0 : d = 0
      · subst hd0
        refine Eventually.of_forall fun t ↦ ?_
        have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
          exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
        have h1 : (L.minimaRank 0 t : ℝ) ≤
            (Module.finrank ℚ K : ℝ) * (Module.finrank K (L.series 0) : ℝ) := by
          exact_mod_cast L.minimaRank_le_rank 0 t
        have hnonneg : 0 ≤ F_seq 0 t := by positivity
        rw [Real.norm_of_nonneg hnonneg]
        dsimp [F_seq]
        simp only [Nat.cast_zero, pow_zero, mul_one]
        calc
          (L.minimaRank 0 t : ℝ) / (Module.finrank ℚ K : ℝ)
            ≤ (Module.finrank K (L.series 0) : ℝ) := (div_le_iff₀' hdK_pos).mpr h1
          _ ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      · refine Eventually.of_forall fun t ↦ ?_
        simp [F_seq, hd0, hB_pos.le]
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ B) hF_meas
    (integrableOn_const (by simp [Real.volume_Ioc])) hF_bound hF_ae
  have hmin_lim : Tendsto (fun m : ℕ ↦
      (∑ i, max (-Real.log (L.successiveMinima m i)) 0) /
        ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0)) := by
    have hmul := hdom.const_mul ((Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ))
    rw [L.integral_max_concaveTransformReal_zero_eq_integral_Ioc v hbdd hC₀ hC]
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hbound_i : ∀ i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)),
        -Real.log (L.successiveMinima m i) / m ≤ C := fun i ↦ by
      have hexp := L.exp_neg_mul_le_successiveMinima hC hm i
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      exact (div_le_iff₀ hm_pos).mpr (by linarith)
    rw [L.sum_max_neg_log_eq_mul_integral hm hbound_i]
    dsimp [F_seq]
    rw [integral_div]
    field_simp [hm_pos.ne', hdK_pos.ne']
    ring
  have herr_lim : Tendsto (fun m : ℕ ↦
      (3 * ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) *
        Real.log ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) + 2)) /
        ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) atTop (𝓝 0) := by
    let c_K : ℝ := (Module.finrank ℚ K : ℝ) * B
    have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hcK_pos : 0 < c_K := mul_pos hdK_pos hB_pos
    have hupper_lim : Tendsto (fun m : ℕ ↦
        (3 * (Nat.factorial (d + 1) : ℝ) * c_K) *
          (Real.log (c_K + 2) * (m : ℝ)⁻¹ + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))))
        atTop (𝓝 0) := by
      have h_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h_log : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_nhds.mul h_inv).add (tendsto_const_nhds.mul h_log)).const_mul
        (3 * (Nat.factorial (d + 1) : ℝ) * c_K))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hN_nonneg : (0 : ℝ) ≤
          ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlog_nonneg : 0 ≤ Real.log
          (((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) + 2) :=
        Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
      have h1_md : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ hm1
      let N_m : ℝ := ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ)
      have hNm_le : N_m ≤ c_K * (m : ℝ) ^ d := by
        have h1 : (Module.finrank K (L.series m) : ℝ) ≤ B * (m : ℝ) ^ d :=
          (div_le_iff₀ hmd_pos).mp (hB_bound m hm)
        calc
          N_m = (Module.finrank ℚ K : ℝ) * (Module.finrank K (L.series m) : ℝ) := by
                push_cast [N_m]; rfl
          _ ≤ (Module.finrank ℚ K : ℝ) * (B * (m : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_left h1 hdK_pos.le
          _ = c_K * (m : ℝ) ^ d := by ring
      have hNm_nonneg : 0 ≤ N_m := Nat.cast_nonneg _
      have hlog_le : Real.log (N_m + 2) ≤ Real.log (c_K + 2) + (d : ℝ) * Real.log (m : ℝ) := by
        have harg_le : N_m + 2 ≤ (c_K + 2) * (m : ℝ) ^ d := by nlinarith
        calc
          Real.log (N_m + 2) ≤ Real.log ((c_K + 2) * (m : ℝ) ^ d) :=
            Real.log_le_log (by linarith) harg_le
          _ = Real.log (c_K + 2) + Real.log ((m : ℝ) ^ d) :=
            Real.log_mul (by linarith) hmd_pos.ne'
          _ = Real.log (c_K + 2) + (d : ℝ) * Real.log (m : ℝ) := by
            rw [Real.log_pow]
      have hlog_nonneg : 0 ≤ Real.log (N_m + 2) := Real.log_nonneg (by linarith)
      have hnum_le : 3 * N_m * Real.log (N_m + 2) ≤
          3 * (c_K * (m : ℝ) ^ d) * (Real.log (c_K + 2) + (d : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNm_le (by norm_num)) hlog_le hlog_nonneg
          (by positivity)
      have hden_pos : 0 < (m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by positivity
      calc
        (3 * N_m * Real.log (N_m + 2)) /
            ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))
          ≤ (3 * (c_K * (m : ℝ) ^ d) * (Real.log (c_K + 2) + (d : ℝ) * Real.log (m : ℝ))) /
              ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = (3 * (Nat.factorial (d + 1) : ℝ) * c_K) *
              (Real.log (c_K + 2) * (m : ℝ)⁻¹ + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) := by
            rw [pow_succ]
            field_simp [hmd_pos.ne', hm_pos.ne']
  have hdiff : Tendsto (fun m : ℕ ↦
      (L.h0Hat m - ∑ i, max (-Real.log (L.successiveMinima m i)) 0) /
        ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using herr_lim.neg) herr_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hden_pos : 0 < (m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by positivity
      have hneg : -(3 * ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) *
          Real.log ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) + 2)) ≤
          L.h0Hat m - ∑ i, max (-Real.log (L.successiveMinima m i)) 0 :=
        (abs_le.mp (L.abs_h0Hat_sub_sum_max_neg_log_le m)).1
      push_cast at hneg
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hneg hden_pos.le
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hden_pos : 0 < (m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by positivity
      have hpos := (abs_le.mp (L.abs_h0Hat_sub_sum_max_neg_log_le m)).2
      exact div_le_div_of_nonneg_right hpos hden_pos.le
  simpa using (hmin_lim.add hdiff).congr' (Eventually.of_forall fun m ↦ by ring)

/-- Degree-normalized arithmetic volume convergence theorem:
`L.normalizedH0Hat m / (m ^ (d + 1) / (d + 1)!)` converges to
`(d + 1)! * ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0`. -/
theorem tendsto_normalizedH0Hat_div_pow_div_factorial (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ L.normalizedH0Hat m /
        ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)))
      atTop (𝓝 ((Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0)) := by
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlim := (L.tendsto_h0Hat_div_pow_div_factorial v hlin hbdd hgen).const_mul
    ((Module.finrank ℚ K : ℝ)⁻¹)
  have h_eq_lim : (Module.finrank ℚ K : ℝ)⁻¹ *
      ((Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0) =
      (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdK_pos.ne', one_mul]
  rw [h_eq_lim] at hlim
  refine hlim.congr (fun m ↦ ?_)
  rw [L.normalizedH0Hat_def m]
  ring

/-- **Boucksom–Chen–Yuan arithmetic volume formula**:
`L.arakelovVol d =
  [K : ℚ] * (d + 1)! * ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0`. -/
theorem arakelovVol_eq_factorial_mul_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    L.arakelovVol d = (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
      ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 :=
  L.arakelovVol_eq_of_tendsto d (L.tendsto_h0Hat_div_pow_div_factorial v hlin hbdd hgen)

/-- **Normalized Boucksom–Chen–Yuan arithmetic volume formula**:
`L.normalizedArakelovVol d =
  (d + 1)! * ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0`. -/
theorem normalizedArakelovVol_eq_factorial_mul_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    L.normalizedArakelovVol d = (Nat.factorial (d + 1) : ℝ) *
      ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 := by
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [L.normalizedArakelovVol_def d, L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen]
  field_simp [hdK_pos.ne']

end NormFilteredGradedAlgebra

end

end AlgebraicGeometry.ArithmeticOkounkovFujita
