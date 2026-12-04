module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Unit-Interval Rademacher `Lp` System and Unconditional Convergence

Develops the Rademacher sequence `(r_{n+1})_{n ≥ 0}` inside `Lp 𝕜 p (volume : Measure I)`
(`I = unitInterval`, `𝕜 ∈ {ℝ, ℂ}`, `1 ≤ p < ∞`), establishing:

1. **Atomlessness and positivity of Lebesgue measure on `unitInterval`**.
2. **Exact Rademacher-moment identity**: for every finite linear combination
   `∑ i ∈ s, a i • rademacherLp 𝕜 p i`, its `L^p([0, 1])` norm equals
   `rademacherMomentKhintchine p.toReal a` for every `0 < p < ∞`.
3. **Orthonormality at `p = 2`** and **two-sided Khintchine inequalities** in `L^p([0, 1])`
   (`1 ≤ p < ∞`) with constants `khintchineLowerConst p.toReal` and
   `khintchineUpperConst p.toReal`.
4. **Unconditional `ℓ^2` convergence characterization (`TFAE`)** for Rademacher series in
   `L^p([0, 1])` and active positive and negative `[Nontrivial]` series witnesses at `p = 1`.

## Main declarations

- `MeasureTheory.unitInterval.isAtomless_volume_unitInterval`,
  `MeasureTheory.unitInterval.volume_unitInterval_ne_zero`: atomlessness and nonvanishing of
  `volume` on
  `unitInterval`.
- `MeasureTheory.unitInterval.memLp_rademacherFun_unitInterval`,
  `MeasureTheory.unitInterval.rademacherLp`,
  `MeasureTheory.unitInterval.rademacherLp_def`, `MeasureTheory.unitInterval.coeFn_rademacherLp`,
  `MeasureTheory.unitInterval.norm_rademacherLp`, `MeasureTheory.unitInterval.rademacherLp_ne_zero`:
  the
  Rademacher system in `Lp 𝕜 p (volume : Measure unitInterval)` and its basic norm/a.e. API.
- `MeasureTheory.unitInterval.norm_fin_sum_smul_rademacherLp_eq_rademacherMoment`,
  `MeasureTheory.unitInterval.norm_sum_smul_rademacherLp_eq_rademacherMoment`: exact
  Rademacher-moment
  norm identities on `unitInterval`.
- `MeasureTheory.unitInterval.orthonormal_rademacherLp_two`: orthonormality of `rademacherLp 𝕜 2` in
  `Lp 𝕜 2 (volume : Measure unitInterval)`.
- `MeasureTheory.unitInterval.khintchine_rademacherLp_bounds`,
  `MeasureTheory.unitInterval.summable_smul_rademacherLp_iff`,
  `MeasureTheory.unitInterval.tendsto_sum_smul_rademacherLp_iff`,
  `MeasureTheory.unitInterval.tfae_sum_smul_rademacherLp`,
  `MeasureTheory.unitInterval.khintchine_tsum_rademacherLp_bounds`: two-sided finite and
  infinite-series
  Khintchine inequalities and three-way unconditional convergence characterization (`TFAE`).
- `MeasureTheory.summable_inv_succ_smul_rademacherLp_one`,
  `MeasureTheory.not_summable_inv_sqrt_succ_smul_rademacherLp_one`: positive and negative
  `[Nontrivial]`
  Rademacher series witnesses in `Lp ℝ 1 (volume : Measure unitInterval)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TauCeti Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology unitInterval

namespace MeasureTheory

section Helpers

private lemma eq_of_ofReal_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ENNReal.ofReal x = ENNReal.ofReal y) : x = y := by
  simpa [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] using congrArg ENNReal.toReal h

private lemma lp_norm_nonneg {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (f : Lp E p μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma enorm_rpow_toReal_eq_ofReal {E : Type*} [SeminormedAddCommGroup E]
    (x : E) {q : ℝ} (hq : 0 ≤ q) : ‖x‖ₑ ^ q = ENNReal.ofReal (‖x‖ ^ q) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hq, ofReal_norm]

private lemma lintegral_enorm_rpow_eq_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : Lp E p μ) :
    ∫⁻ x, ‖(f : α → E) x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (lp_norm_nonneg f) hp_pos.le, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

end Helpers

namespace unitInterval
open TauCeti.unitInterval
open PaperLib.BanachLocalTheory

/-- Lebesgue measure on `unitInterval` is atomless. -/
theorem isAtomless_volume_unitInterval : IsAtomless (volume : Measure I) :=
  isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- Lebesgue measure on `unitInterval` is nonzero. -/
theorem volume_unitInterval_ne_zero : (volume : Measure I) ≠ 0 := fun h0 ↦ by
  have h1 : (volume : Measure I) Set.univ = 1 := measure_univ
  simp [h0] at h1

section RademacherLp

/-- Membership in `MemLp · p (volume : Measure I)` of the `(n + 1)`-st Rademacher function
restricted to `unitInterval`. -/
theorem memLp_rademacherFun_unitInterval (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    MemLp (fun t : I ↦ (MeasureTheory.rademacherFun (n + 1) (t : ℝ) : 𝕜)) p
      (volume : Measure I) := by
  have hmeas :
      AEStronglyMeasurable (fun t : I ↦ (MeasureTheory.rademacherFun (n + 1) (t : ℝ) : 𝕜))
        (volume : Measure I) :=
    ((RCLike.continuous_ofReal.measurable.comp
        (MeasureTheory.measurable_rademacherFun (n + 1))).comp
      measurable_subtype_coe).aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 (Eventually.of_forall fun t ↦ ?_)
  rw [RCLike.norm_ofReal, MeasureTheory.abs_rademacherFun]

/-- The unit-interval Rademacher sequence in `Lp 𝕜 p (volume : Measure I)`. -/
def rademacherLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) : Lp 𝕜 p (volume : Measure I) :=
  (memLp_rademacherFun_unitInterval 𝕜 p n).toLp
    (fun t : I ↦ (MeasureTheory.rademacherFun (n + 1) (t : ℝ) : 𝕜))

/-- Defining formula for `MeasureTheory.unitInterval.rademacherLp`. -/
theorem rademacherLp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    rademacherLp 𝕜 p n = (memLp_rademacherFun_unitInterval 𝕜 p n).toLp
      (fun t : I ↦ (MeasureTheory.rademacherFun (n + 1) (t : ℝ) : 𝕜)) :=
  rfl

/-- Almost-everywhere pointwise representative of `MeasureTheory.unitInterval.rademacherLp`. -/
theorem coeFn_rademacherLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    (⇑(rademacherLp 𝕜 p n) : I → 𝕜) =ᵐ[volume]
      fun t : I ↦ (MeasureTheory.rademacherFun (n + 1) (t : ℝ) : 𝕜) :=
  (memLp_rademacherFun_unitInterval 𝕜 p n).coeFn_toLp

/-- Every Rademacher function `rademacherLp 𝕜 p n` has unit norm for `p ≠ 0`. -/
@[simp]
theorem norm_rademacherLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (n : ℕ) :
    ‖rademacherLp 𝕜 p n‖ = 1 := by
  have hnorm_ae :
      (fun t : I ↦ ‖(rademacherLp 𝕜 p n : I → 𝕜) t‖) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) := by
    filter_upwards [coeFn_rademacherLp 𝕜 p n] with t ht
    rw [ht, RCLike.norm_ofReal, MeasureTheory.abs_rademacherFun]
  have heLp : eLpNorm (⇑(rademacherLp 𝕜 p n)) p (volume : Measure I) =
      eLpNorm (fun _ : I ↦ (1 : ℝ)) p volume := by
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hnorm_ae,
      ← eLpNorm_norm _ aestronglyMeasurable_const]
  rw [Lp.norm_def, heLp, eLpNorm_const (1 : ℝ) hp₀ volume_unitInterval_ne_zero, measure_univ]
  simp

/-- Every Rademacher function `rademacherLp 𝕜 p n` is nonzero for `p ≠ 0`. -/
theorem rademacherLp_ne_zero (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (n : ℕ) :
    rademacherLp 𝕜 p n ≠ 0 := fun h0 ↦ by
  have h1 := norm_rademacherLp 𝕜 hp₀ n
  rw [h0, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_zero 𝕜 p volume), eLpNorm_zero,
    ENNReal.toReal_zero] at h1
  norm_num at h1

private lemma rademacherFun_succ_on_cellIdx {N i k : ℕ} (hi : i < N) (hk : k < 2 ^ N)
    {t : I} (ht1 : (t : ℝ) < 1) (hcell : cellIdx (2 ^ N) t = k) :
    MeasureTheory.rademacherFun (i + 1) (t : ℝ) = (-1 : ℝ) ^ (k / 2 ^ (N - 1 - i)) := by
  have hle_pred : k ≤ 2 ^ N - 1 := Nat.le_pred_of_lt hk
  have hk_le : (k : ℝ) / (2 : ℝ) ^ N ≤ (t : ℝ) := by
    rcases lt_or_eq_of_le hle_pred with _ | heq
    · simpa using ((cellIdx_eq_iff_of_succ_lt (by omega : k + 1 < 2 ^ N) t).1 hcell).1
    · simpa [heq] using (cellIdx_eq_sub_one_iff (Nat.two_pow_pos N) t).1 (hcell.trans heq)
  have ht_lt : (t : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ N := by
    rcases lt_or_eq_of_le hle_pred with _ | heq
    · simpa using ((cellIdx_eq_iff_of_succ_lt (by omega : k + 1 < 2 ^ N) t).1 hcell).2
    · have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hcast : ((k : ℝ) + 1) / (2 : ℝ) ^ N = 1 := by
        rw [heq, Nat.cast_sub (Nat.two_pow_pos N), Nat.cast_one]
        push_cast
        field_simp [h2N.ne']
        ring
      simpa [hcast] using ht1
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (N - 1 - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2rem_pos : (0 : ℝ) < (2 : ℝ) ^ (N - 1 - i) := by positivity
  have hdiv_le : ((k / 2 ^ (N - 1 - i) : ℕ) : ℝ) * (2 : ℝ) ^ (N - 1 - i) ≤ k := by
    exact_mod_cast Nat.div_mul_le_self k (2 ^ (N - 1 - i))
  have hlow : ((k / 2 ^ (N - 1 - i) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 1) * (t : ℝ) := by
    refine ((le_div_iff₀ h2rem_pos).2 hdiv_le).trans ?_
    rw [div_le_iff₀ h2rem_pos, mul_assoc, mul_comm (t : ℝ), ← mul_assoc, ← hpow,
      mul_comm ((2 : ℝ) ^ N) (t : ℝ)]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).1 hk_le
  have hupp : (2 : ℝ) ^ (i + 1) * (t : ℝ) < ((k / 2 ^ (N - 1 - i) : ℕ) : ℝ) + 1 := by
    have hmul_lt : (2 : ℝ) ^ (i + 1) * (t : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ (N - 1 - i) := by
      rw [lt_div_iff₀ h2rem_pos, mul_assoc, mul_comm (t : ℝ), ← mul_assoc, ← hpow,
        mul_comm ((2 : ℝ) ^ N) (t : ℝ)]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).1 ht_lt
    have hdm := Nat.div_add_mod k (2 ^ (N - 1 - i))
    have hmlt := Nat.mod_lt k (Nat.two_pow_pos (N - 1 - i))
    have hnat : k + 1 ≤ (k / 2 ^ (N - 1 - i) + 1) * 2 ^ (N - 1 - i) := by
      rw [add_mul, one_mul, mul_comm (k / _)]
      omega
    exact hmul_lt.trans_le ((div_le_iff₀ h2rem_pos).2 (by exact_mod_cast hnat))
  rw [MeasureTheory.rademacherFun_def, Int.floor_eq_iff.2 ⟨hlow, by exact_mod_cast hupp⟩,
    zpow_natCast]

private def cellToSigns (N : ℕ) (k : Fin (2 ^ N)) : Fin N → ℤˣ :=
  fun i ↦ if (k.1 / 2 ^ (N - 1 - i.1)) % 2 = 0 then 1 else -1

private lemma neg_one_pow_eq_cellToSigns {N : ℕ} (k : Fin (2 ^ N)) (i : Fin N) :
    (-1 : ℝ) ^ (k.1 / 2 ^ (N - 1 - i.1)) = ((cellToSigns N k i : ℤ) : ℝ) := by
  dsimp only [cellToSigns]
  rw [← Nat.mod_add_div (k.1 / 2 ^ (N - 1 - i.1)) 2]
  rcases Nat.mod_two_eq_zero_or_one (k.1 / 2 ^ (N - 1 - i.1)) with h | h
  · simp [h, pow_mul]
  · simp only [h]
    rw [pow_add, pow_one, pow_mul]
    norm_num

private lemma eq_zero_or_one_of_lt_two {x : ℕ} (hx : x < 2) : x = 0 ∨ x = 1 := by omega

private lemma cellToSigns_bijective (N : ℕ) : Function.Bijective (cellToSigns N) := by
  have hcard : Fintype.card (Fin (2 ^ N)) = Fintype.card (Fin N → ℤˣ) := by
    have h2 : Fintype.card ℤˣ = 2 := by decide
    simp [h2]
  refine (Fintype.bijective_iff_injective_and_card (cellToSigns N)).2 ⟨?_, hcard⟩
  clear hcard
  induction N with
  | zero => intro a b _; exact Fin.ext (by have ha := a.2; have hb := b.2; simp at ha hb; omega)
  | succ n ih =>
    intro a b hab
    have ha2 : a.1 / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using a.2)
    have hb2 : b.1 / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using b.2)
    have h0 := congrFun hab 0
    simp only [cellToSigns, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero] at h0
    have hdiv : a.1 / 2 ^ n = b.1 / 2 ^ n := by
      rcases eq_zero_or_one_of_lt_two ha2 with ha | ha <;>
        rcases eq_zero_or_one_of_lt_two hb2 with hb | hb
      · exact ha.trans hb.symm
      · exfalso; rw [ha, hb] at h0; revert h0; decide
      · exfalso; rw [ha, hb] at h0; revert h0; decide
      · exact ha.trans hb.symm
    have htail_eq : cellToSigns n ⟨a.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ =
        cellToSigns n ⟨b.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
      ext i
      have hsucc := congrFun hab i.succ
      have hmod_div (x : ℕ) :
          (x / 2 ^ (n - 1 - i.1)) % 2 = ((x % 2 ^ n) / 2 ^ (n - 1 - i.1)) % 2 := by
        have h2n : 2 ^ n = 2 ^ (i.1 + 1) * 2 ^ (n - 1 - i.1) := by
          rw [← pow_add]; congr 1; omega
        have hx_eq : x / 2 ^ (n - 1 - i.1) =
            (x % 2 ^ n) / 2 ^ (n - 1 - i.1) + 2 ^ (i.1 + 1) * (x / 2 ^ n) := by
          calc x / 2 ^ (n - 1 - i.1)
              = (x % 2 ^ n + 2 ^ (n - 1 - i.1) * (2 ^ (i.1 + 1) * (x / 2 ^ n))) /
                  2 ^ (n - 1 - i.1) := by
                congr 1
                rw [show x % 2 ^ n + 2 ^ (n - 1 - i.1) * (2 ^ (i.1 + 1) * (x / 2 ^ n)) =
                  2 ^ (i.1 + 1) * 2 ^ (n - 1 - i.1) * (x / 2 ^ n) + x % 2 ^ n by ring,
                  ← h2n, Nat.div_add_mod]
            _ = _ := Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)
        rcases dvd_pow_self 2 (Nat.succ_ne_zero i.1) with ⟨t, ht⟩
        rw [hx_eq, ht, mul_assoc, Nat.add_mul_mod_self_left]
      have hsub : n + 1 - 1 - i.succ.1 = n - 1 - i.1 := by simp only [Fin.val_succ]; omega
      simp only [cellToSigns, hsub] at hsucc ⊢
      rw [← hmod_div a.1, ← hmod_div b.1]
      exact congrArg Units.val hsucc
    have hmod : a.1 % 2 ^ n = b.1 % 2 ^ n := by simpa using congrArg Fin.val (ih htail_eq)
    exact Fin.ext (by rw [← Nat.div_add_mod a.1 (2 ^ n), ← Nat.div_add_mod b.1 (2 ^ n), hdiv, hmod])

private lemma lintegral_rademacher_fin_eq_sum {N : ℕ} (F : (Fin N → ℤˣ) → ℝ≥0∞) :
    ∫⁻ t : I, F (fun i : Fin N ↦
        if 0 ≤ MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) then 1 else -1) ∂volume =
      ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε : Fin N → ℤˣ, F ε := by
  let signs : I → Fin N → ℤˣ :=
    fun t i ↦ if 0 ≤ MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) then 1 else -1
  have hcell_eq (k : Fin (2 ^ N)) :
      ∀ᵐ t ∂((volume : Measure I).restrict (cellIdx (2 ^ N) ⁻¹' {k.1})),
        signs t = cellToSigns N k := by
    filter_upwards
      [ae_restrict_of_ae (ae_iff.2 (by simp [measure_singleton]) : ∀ᵐ t : I ∂volume, t ≠ (1 : I)),
       ae_restrict_mem (measurableSet_preimage_cellIdx (2 ^ N) k.1)] with t ht1 hcell
    ext i
    have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h ↦ ht1 (Subtype.ext h)
    have hsign : MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) = ((cellToSigns N k i : ℤ) : ℝ) := by
      rw [rademacherFun_succ_on_cellIdx i.2 k.2 ht_lt1 hcell, neg_one_pow_eq_cellToSigns k i]
    dsimp only [signs]
    rw [hsign]
    rcases Int.units_eq_one_or (cellToSigns N k i) with h | h <;> simp [h]
  have hcov : (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ N))), cellIdx (2 ^ N) ⁻¹' {k.1}) =
      Set.univ := by
    ext t
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.2
      ⟨⟨cellIdx (2 ^ N) t, cellIdx_lt (Nat.two_pow_pos N) t⟩,
       Set.mem_iUnion.2 ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ N)))
      (fun k : Fin (2 ^ N) ↦ cellIdx (2 ^ N) ⁻¹' {k.1}) := fun k₁ _ k₂ _ hne ↦
    Set.disjoint_left.2 fun t h1 h2 ↦ hne (Fin.ext (h1.symm.trans h2))
  have hterm (k : Fin (2 ^ N)) :
      ∫⁻ t in cellIdx (2 ^ N) ⁻¹' {k.1}, F (signs t) ∂volume =
        ((2 : ℝ≥0∞) ^ N)⁻¹ * F (cellToSigns N k) := by
    rw [lintegral_congr_ae ((hcell_eq k).mono fun t ht ↦ congrArg F ht), lintegral_const,
      Measure.restrict_apply .univ, Set.univ_inter, volume_preimage_cellIdx k.2, mul_comm]
    norm_cast
  rw [← setLIntegral_univ, ← hcov,
    lintegral_biUnion_finset hdisj fun k _ ↦ measurableSet_preimage_cellIdx _ _,
    Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_bijective (cellToSigns N) (cellToSigns_bijective N) _ _ fun _ ↦ rfl

/-- **Exact Rademacher-moment identity on `unitInterval` (finite tuple form).** -/
theorem norm_fin_sum_smul_rademacherLp_eq_rademacherMoment (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {N : ℕ} (a : Fin N → 𝕜) :
    ‖∑ i : Fin N, a i • rademacherLp 𝕜 p i‖ = rademacherMomentKhintchine p.toReal a := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  refine (Real.rpow_left_inj (lp_norm_nonneg (∑ i : Fin N, a i • rademacherLp 𝕜 p i))
    (rademacherMoment_nonneg_khintchine p.toReal a) hp_pos.ne').1 ?_
  refine eq_of_ofReal_eq (Real.rpow_nonneg (lp_norm_nonneg _) _)
    (Real.rpow_nonneg (rademacherMoment_nonneg_khintchine _ _) _) ?_
  have hrhs_en : ENNReal.ofReal (rademacherMomentKhintchine p.toReal a ^ p.toReal) =
      ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε : Fin N → ℤˣ, ‖∑ i : Fin N, ε i • a i‖ₑ ^ p.toReal := by
    have hcard_eq : (Fintype.card (Fin N → ℤˣ) : ℝ) = (2 : ℝ) ^ N := by
      have h2 : Fintype.card ℤˣ = 2 := by decide
      simp [h2]
    rw [rademacherMoment_rpow_khintchine hp_pos.ne', Fintype.expect_eq_sum_div_card, hcard_eq,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ENNReal.div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun ε _ ↦ (enorm_rpow_toReal_eq_ofReal _ hp_pos.le).symm
  have hae : (⇑(∑ i : Fin N, a i • rademacherLp 𝕜 p i) : I → 𝕜) =ᵐ[volume]
      fun t : I ↦ ∑ i : Fin N, a i * (MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) : 𝕜) := by
    have hterm (i : Fin N) : (⇑(a i • rademacherLp 𝕜 p i) : I → 𝕜) =ᵐ[volume]
        fun t : I ↦ a i * (MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) : 𝕜) := by
      filter_upwards [Lp.coeFn_smul (a i) (rademacherLp 𝕜 p i), coeFn_rademacherLp 𝕜 p i] with
        t h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero 𝕜 p volume] with t ht
      rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (a i • rademacherLp 𝕜 p i)
          (∑ j ∈ s, a j • rademacherLp 𝕜 p j), hterm i, ih] with t hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert hi]
  have hlint_eq :
      ∫⁻ t : I, ‖(⇑(∑ i : Fin N, a i • rademacherLp 𝕜 p i) : I → 𝕜) t‖ₑ ^ p.toReal ∂volume =
        ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε : Fin N → ℤˣ, ‖∑ i : Fin N, ε i • a i‖ₑ ^ p.toReal := by
    rw [lintegral_congr_ae (hae.mono fun t ht ↦ congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) ht)]
    let F : (Fin N → ℤˣ) → ℝ≥0∞ := fun ε ↦ ‖∑ i : Fin N, ε i • a i‖ₑ ^ p.toReal
    have hfun_eq :
        (fun t : I ↦ ‖∑ i : Fin N, a i *
            (MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) : 𝕜)‖ₑ ^ p.toReal) =
          fun t : I ↦ F (fun i : Fin N ↦
            if 0 ≤ MeasureTheory.rademacherFun (i.1 + 1) (t : ℝ) then 1 else -1) := by
      ext t
      dsimp only [F]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, mul_comm (a i)]
      congr 1
      rcases abs_eq zero_le_one |>.1 (MeasureTheory.abs_rademacherFun (i.1 + 1) (t : ℝ)) with
        h | h
      · simp [h]
      · have hn : ¬ (0 : ℝ) ≤ -1 := by norm_num
        simp [h, hn]
    rw [hfun_eq]
    exact lintegral_rademacher_fin_eq_sum F
  rw [← lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (∑ i : Fin N, a i • rademacherLp 𝕜 p i),
    hlint_eq, hrhs_en]

/-- **Exact Rademacher-moment identity on `unitInterval` (arbitrary `Finset ℕ` form).** -/
theorem norm_sum_smul_rademacherLp_eq_rademacherMoment (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ s, a i • rademacherLp 𝕜 p i‖ =
      rademacherMomentKhintchine p.toReal (fun i : s ↦ a i) := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  let N : ℕ := s.sup id + 1
  have hs_lt : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let b : Fin N → 𝕜 := fun i ↦ if (i : ℕ) ∈ s then a i else 0
  have hsum_lp : ∑ i ∈ s, a i • rademacherLp 𝕜 p i = ∑ i : Fin N, b i • rademacherLp 𝕜 p i := by
    have hsub : s ⊆ Finset.range N := fun i hi ↦ Finset.mem_range.2 (hs_lt i hi)
    rw [Finset.sum_fin_eq_sum_range (c := fun i ↦ b i • rademacherLp 𝕜 p i)]
    symm
    calc ∑ i ∈ Finset.range N, (if hi : i < N then b ⟨i, hi⟩ • rademacherLp 𝕜 p i else 0)
        = ∑ i ∈ Finset.range N, (if i ∈ s then a i else 0) • rademacherLp 𝕜 p i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [b, Finset.mem_range.1 hi]
      _ = ∑ i ∈ s, a i • rademacherLp 𝕜 p i := by
          simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  rw [hsum_lp, norm_fin_sum_smul_rademacherLp_eq_rademacherMoment 𝕜 hp₀ hp_top b]
  let rest : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (k : ℕ) ∉ s
  let e : (Fin N → ℤˣ) ≃ (s → ℤˣ) × (rest → ℤˣ) :=
    { toFun := fun ε ↦ (fun i ↦ ε ⟨i.1, hs_lt i.1 i.2⟩, fun j ↦ ε j.1)
      invFun := fun p k ↦ if hk : (k : ℕ) ∈ s then p.1 ⟨k, hk⟩
        else p.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
      left_inv := fun ε ↦ by ext k; by_cases hk : (k : ℕ) ∈ s <;> simp [hk]
      right_inv := fun p ↦ by
        ext
        · rename_i i; simp [i.2]
        · rename_i j; simp [(Finset.mem_filter.1 j.2).2] }
  let keep : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (k : ℕ) ∈ s
  let inc : s ≃ keep :=
    { toFun := fun i ↦ ⟨⟨i.1, hs_lt i.1 i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun k ↦ ⟨k.1.1, (Finset.mem_filter.1 k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_term (ε : Fin N → ℤˣ) :
      ∑ i : Fin N, ε i • b i = ∑ i : s, ε ⟨i.1, hs_lt i.1 i.2⟩ • a i.1 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun k : Fin N ↦ (k : ℕ) ∈ s) (fun i ↦ ε i • b i)
    have hrest0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) ∉ s), ε k • b k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [b, (Finset.mem_filter.1 hk).2]
    rw [← hpart, hrest0, add_zero, ← Finset.sum_coe_sort keep (fun k ↦ ε k • b k)]
    exact (Equiv.sum_comp inc fun k : keep ↦ ε k.1 • b k.1).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by simp [b, inc, i.2])
  refine (Real.rpow_left_inj (rademacherMoment_nonneg_khintchine _ _)
    (rademacherMoment_nonneg_khintchine _ _) hp_pos.ne').1 ?_
  rw [rademacherMoment_rpow_khintchine hp_pos.ne', rademacherMoment_rpow_khintchine hp_pos.ne']
  simp_rw [hsum_term]
  have hexp : (𝔼 ε : Fin N → ℤˣ, ‖∑ i : s, ε ⟨i.1, hs_lt i.1 i.2⟩ • a i.1‖ ^ p.toReal) =
      𝔼 p' : (s → ℤˣ) × (rest → ℤˣ), ‖∑ i : s, p'.1 i • a i.1‖ ^ p.toReal :=
    Fintype.expect_equiv e _ _ fun _ ↦ rfl
  rw [hexp]
  have hprod : (𝔼 p' : (s → ℤˣ) × (rest → ℤˣ), ‖∑ i : s, p'.1 i • a i.1‖ ^ p.toReal) =
      (Finset.univ : Finset (s → ℤˣ)).expect fun p1 ↦
        (Finset.univ : Finset (rest → ℤˣ)).expect fun _ ↦ ‖∑ i : s, p1 i • a i.1‖ ^ p.toReal := by
    rw [← Finset.expect_product']
    simp [Finset.univ_product_univ]
  rw [hprod]
  simp [Finset.expect_const Finset.univ_nonempty]

/-- **Orthonormality of `MeasureTheory.unitInterval.rademacherLp 𝕜 2`** in
`Lp 𝕜 2 (volume : Measure I)`. -/
theorem orthonormal_rademacherLp_two (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (rademacherLp 𝕜 2) := by
  refine orthonormal_iff_ite.2 fun m n ↦ ?_
  have h1 (k : ℕ) : ‖rademacherLp 𝕜 2 k‖ = 1 := norm_rademacherLp 𝕜 two_ne_zero k
  by_cases hmn : m = n
  · subst hmn; rw [inner_self_eq_norm_sq_to_K, h1 m]; simp
  · simp only [hmn, ↓reduceIte]
    let s : Finset ℕ := {m, n}
    have hnorm_pair (a : ℕ → 𝕜) (ham : ‖a m‖ = 1) (han : ‖a n‖ = 1) :
        ‖a m • rademacherLp 𝕜 2 m + a n • rademacherLp 𝕜 2 n‖ ^ 2 = 2 := by
      have hsum : a m • rademacherLp 𝕜 2 m + a n • rademacherLp 𝕜 2 n =
          ∑ i ∈ s, a i • rademacherLp 𝕜 2 i := by simp [s, Finset.sum_pair hmn]
      rw [hsum,
        norm_sum_smul_rademacherLp_eq_rademacherMoment 𝕜 two_ne_zero ENNReal.ofNat_ne_top s a]
      simp only [ENNReal.toReal_ofNat, rademacherMoment_two_eq_rademacherSecondMoment,
        rademacherSecondMoment_eq_norm_toLp_two 𝕜]
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : s ↦ 𝕜) (WithLp.toLp 2 (fun i : s ↦ a i.1)),
        Finset.sum_coe_sort s (fun i ↦ ‖a i‖ ^ 2), Finset.sum_pair hmn, ham, han]
      norm_num
    have hnorm_plus := hnorm_pair (fun _ ↦ 1) (by simp) (by simp)
    simp only [one_smul] at hnorm_plus
    have hpair_re : RCLike.re ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜 = 0 := by
      have hid := norm_add_sq (𝕜 := 𝕜) (rademacherLp 𝕜 2 m) (rademacherLp 𝕜 2 n)
      rw [hnorm_plus, h1 m, h1 n] at hid
      linarith
    by_cases hI : (RCLike.I : 𝕜) = 0
    · apply RCLike.ext (by simpa using hpair_re)
      have him : RCLike.im ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜 = 0 := by
        calc RCLike.im ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜
            = RCLike.im ((RCLike.re ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜 : 𝕜) +
                (RCLike.im ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜 : 𝕜) *
                  (RCLike.I : 𝕜)) := by
              rw [RCLike.re_add_im]
          _ = 0 := by rw [hI, mul_zero, add_zero, RCLike.ofReal_im]
      simpa using him
    · let aI : ℕ → 𝕜 := fun i ↦ if i = m then 1 else RCLike.I
      have haI_m : aI m = 1 := by simp [aI]
      have haI_n : aI n = RCLike.I := by simp [aI, Ne.symm hmn]
      have hnormI : ‖(RCLike.I : 𝕜)‖ = 1 := RCLike.norm_I_of_ne_zero hI
      have hnorm_I := hnorm_pair aI (by simp [haI_m]) (by simp [haI_n, hnormI])
      rw [haI_m, haI_n, one_smul] at hnorm_I
      have hidI := norm_add_sq (𝕜 := 𝕜) (rademacherLp 𝕜 2 m) ((RCLike.I : 𝕜) • rademacherLp 𝕜 2 n)
      rw [hnorm_I, h1 m, norm_smul, h1 n, hnormI, mul_one, one_pow, inner_smul_right,
        RCLike.mul_re, RCLike.I_re, zero_mul, zero_sub, RCLike.I_im'] at hidI
      exact RCLike.ext (by simpa using hpair_re) (by simpa using (by linarith :
        RCLike.im ⟪rademacherLp 𝕜 2 m, rademacherLp 𝕜 2 n⟫_𝕜 = 0))

/-- **Two-sided Khintchine inequality for `rademacherLp` (`1 ≤ p < ∞`).** -/
theorem khintchine_rademacherLp_bounds (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (s : Finset ℕ) (a : ℕ → 𝕜) :
    khintchineLowerConst p.toReal * Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) ≤
        ‖∑ i ∈ s, a i • rademacherLp 𝕜 p i‖ ∧
      ‖∑ i ∈ s, a i • rademacherLp 𝕜 p i‖ ≤
        khintchineUpperConst p.toReal * Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  rw [norm_sum_smul_rademacherLp_eq_rademacherMoment 𝕜 hp₀ hp_top s a]
  have h2_eq : ‖WithLp.toLp 2 (fun i : s ↦ a i.1)‖ = Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_coe_sort s (fun i ↦ ‖a i‖ ^ 2)
  have hbounds := khintchine_scalar_bounds hp_ge1 (fun i : s ↦ a i.1)
  rw [h2_eq] at hbounds
  exact ⟨hbounds.2.2.1, hbounds.2.2.2⟩

private lemma summable_sq_of_tendsto_sum_smul_rademacherLp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {a : ℕ → 𝕜} {f : Lp 𝕜 p (volume : Measure I)}
    (hf : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n) atTop (𝓝 f)) :
    Summable (fun n ↦ ‖a n‖ ^ 2) := by
  have hAp_pos : 0 < khintchineLowerConst p.toReal := khintchineLowerConst_pos p.toReal
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hf 1 one_pos
  let S_max : ℝ := Finset.sup' (Finset.range (N₀ + 1)) (Finset.nonempty_range_iff.2 (by omega))
    fun k ↦ ‖∑ n ∈ Finset.range k, a n • rademacherLp 𝕜 p n‖
  let M : ℝ := max S_max (‖f‖ + 1)
  have hM_bound (N : ℕ) : ‖∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n‖ ≤ M := by
    by_cases hN : N ≤ N₀
    · exact (Finset.le_sup' (fun k ↦ ‖∑ n ∈ Finset.range k, a n • rademacherLp 𝕜 p n‖)
        (Finset.mem_range.2 (by omega))).trans (le_max_left _ _)
    · push Not at hN
      have hd := hN₀ N hN.le
      rw [dist_eq_norm] at hd
      have htri := norm_add_le (∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n - f) f
      rw [sub_add_cancel] at htri
      exact (by linarith :
        ‖∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n‖ ≤ ‖f‖ + 1).trans (le_max_right _ _)
  refine summable_of_sum_range_le (c := (M / khintchineLowerConst p.toReal) ^ 2)
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hsqrt : Real.sqrt (∑ i ∈ Finset.range N, ‖a i‖ ^ 2) ≤ M / khintchineLowerConst p.toReal :=
    (le_div_iff₀' hAp_pos).2
      ((khintchine_rademacherLp_bounds 𝕜 hp_top (Finset.range N) a).1.trans (hM_bound N))
  rw [← Real.sqrt_sq (div_nonneg ((norm_nonneg _).trans (hM_bound 0)) hAp_pos.le)] at hsqrt
  exact (Real.sqrt_le_sqrt_iff (sq_nonneg _)).1 hsqrt

/-- **Unconditional series convergence ↔ `ℓ^2` characterization (`1 ≤ p < ∞`).** -/
theorem summable_smul_rademacherLp_iff (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (a : ℕ → 𝕜) :
    Summable (fun n ↦ a n • rademacherLp 𝕜 p n) ↔ Summable (fun n ↦ ‖a n‖ ^ 2) := by
  have hBp_pos : 0 < khintchineUpperConst p.toReal := khintchineUpperConst_pos p.toReal
  refine ⟨fun hsum ↦
    summable_sq_of_tendsto_sum_smul_rademacherLp hp_top hsum.hasSum.tendsto_sum_nat, fun ha2 ↦ ?_⟩
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 ha2) _
    (by positivity : 0 < (ε / khintchineUpperConst p.toReal) ^ 2)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hst := hs t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hst
  refine (khintchine_rademacherLp_bounds 𝕜 hp_top t a).2.trans_lt ?_
  have hsqrt : Real.sqrt (∑ i ∈ t, ‖a i‖ ^ 2) < ε / khintchineUpperConst p.toReal :=
    (Real.sqrt_lt' (by positivity)).2 hst
  calc khintchineUpperConst p.toReal * Real.sqrt (∑ i ∈ t, ‖a i‖ ^ 2)
      < khintchineUpperConst p.toReal * (ε / khintchineUpperConst p.toReal) :=
        mul_lt_mul_of_pos_left hsqrt hBp_pos
    _ = ε := mul_div_cancel₀ _ hBp_pos.ne'

/-- Partial-sum convergence in `Lp 𝕜 p (volume : Measure I)` (`1 ≤ p < ∞`). -/
theorem tendsto_sum_smul_rademacherLp_iff (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (a : ℕ → 𝕜) :
    (∃ f : Lp 𝕜 p (volume : Measure I),
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n) atTop (𝓝 f)) ↔
      Summable (fun n ↦ ‖a n‖ ^ 2) :=
  ⟨fun ⟨_, hf⟩ ↦ summable_sq_of_tendsto_sum_smul_rademacherLp hp_top hf, fun ha2 ↦
    ⟨_, ((summable_smul_rademacherLp_iff 𝕜 hp_top a).2 ha2).hasSum.tendsto_sum_nat⟩⟩

/-- **Three-way equivalence for Rademacher series in `L^p([0, 1])` (`1 ≤ p < ∞`).** -/
theorem tfae_sum_smul_rademacherLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (a : ℕ → 𝕜) :
    List.TFAE
      [Summable (fun n ↦ ‖a n‖ ^ 2),
       Summable (fun n ↦ a n • rademacherLp 𝕜 p n),
       ∃ f : Lp 𝕜 p (volume : Measure I),
         Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n • rademacherLp 𝕜 p n) atTop (𝓝 f)] := by
  tfae_have 1 ↔ 2 := (summable_smul_rademacherLp_iff 𝕜 hp_top a).symm
  tfae_have 1 ↔ 3 := (tendsto_sum_smul_rademacherLp_iff 𝕜 hp_top a).symm
  tfae_finish

/-- **Infinite-series two-sided Khintchine inequality on `unitInterval` (`1 ≤ p < ∞`).** -/
theorem khintchine_tsum_rademacherLp_bounds (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {a : ℕ → 𝕜} (ha : Summable (fun n ↦ ‖a n‖ ^ 2)) :
    khintchineLowerConst p.toReal * Real.sqrt (∑' n, ‖a n‖ ^ 2) ≤
        ‖∑' n, a n • rademacherLp 𝕜 p n‖ ∧
      ‖∑' n, a n • rademacherLp 𝕜 p n‖ ≤
        khintchineUpperConst p.toReal * Real.sqrt (∑' n, ‖a n‖ ^ 2) := by
  have hsum := (summable_smul_rademacherLp_iff 𝕜 hp_top a).2 ha
  exact ⟨le_of_tendsto_of_tendsto'
      ((Real.continuous_sqrt.continuousAt.tendsto.comp ha.hasSum.tendsto_sum_nat).const_mul _)
      hsum.hasSum.tendsto_sum_nat.norm fun N ↦
        (khintchine_rademacherLp_bounds 𝕜 hp_top (Finset.range N) a).1,
    le_of_tendsto_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm
      ((Real.continuous_sqrt.continuousAt.tendsto.comp ha.hasSum.tendsto_sum_nat).const_mul _)
      fun N ↦ (khintchine_rademacherLp_bounds 𝕜 hp_top (Finset.range N) a).2⟩

end RademacherLp

end unitInterval

section Witnesses

/-- Positive Rademacher series witness: `∑ n, (1 / ((n : ℝ) + 1)) • rademacherLp ℝ 1 n`
converges unconditionally in `Lp ℝ 1 (volume : Measure unitInterval)`. -/
theorem summable_inv_succ_smul_rademacherLp_one :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • unitInterval.rademacherLp ℝ 1 n) := by
  rw [unitInterval.summable_smul_rademacherLp_iff ℝ ENNReal.one_ne_top]
  have hp2 : Summable (fun n : ℕ ↦ 1 / ((n.succ : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).comp_injective Nat.succ_injective
  refine hp2.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Nat.cast_succ]

/-- Negative Rademacher series witness: `∑ n, (1 / √((n : ℝ) + 1)) • rademacherLp ℝ 1 n` fails
to converge unconditionally in `Lp ℝ 1 (volume : Measure unitInterval)`. -/
theorem not_summable_inv_sqrt_succ_smul_rademacherLp_one :
    ¬ Summable (fun n : ℕ ↦ (1 / Real.sqrt ((n : ℝ) + 1)) • unitInterval.rademacherLp ℝ 1 n) := by
  intro hs
  have hs2 := (unitInterval.summable_smul_rademacherLp_iff ℝ ENNReal.one_ne_top _).1 hs
  have hharm : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := hs2.congr fun n ↦ by
    rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
    (by simpa [Nat.cast_add, Nat.cast_one] using hharm))

end Witnesses

end MeasureTheory

end
