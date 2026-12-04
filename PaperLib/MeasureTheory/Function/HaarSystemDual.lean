module

public import PaperLib.MeasureTheory.Function.HaarSystemBasis

/-!
# Biorthogonal Dual Haar Functionals and Canonical `HaarSystemSpace` Instances

This module establishes the biorthogonal pairing and dual norm identity for the Haar system in
any Haar system space `X` over `[0, 1]`, and constructs the canonical `HaarSystemSpace` instance
on `Lᵖ([0, 1])` for `1 ≤ p < ∞`:

1. **Haar cell measures and biorthogonal dual functionals**:
   `unitInterval.haarCellMeasure n` is the Lebesgue measure of `haarSupportCell n` (`1` for
   `n = 0` and `2⁻¹ ^ (Nat.log 2 n)` for `n ≥ 1`). For `g : unitInterval.haarSpan`,
   `HaarSystemSpace.haarDualFunctional X g : StrongDual ℝ X` pairs with `x` via
   `∫ t, (toL1 X x) t * g.1 t`.
2. **Coordinate identification and biorthogonal norm identity**
   (`[Prim 2022, Proposition 2.13(d)]`): `HaarSystemSpace.haarDualVec X n` satisfies
   `(haarBasis X).coord n = (haarCellMeasure n)⁻¹ • haarDualVec X n`,
   `‖haarVec X n‖ * ‖haarDualVec X n‖ = haarCellMeasure n`, and
   `‖(haarBasis X).coord n‖ * ‖haarVec X n‖ = 1`.
3. **Canonical `Lᵖ` instance (`1 ≤ p < ∞`)**:
   `Lp.instHaarSystemSpace` equips `Lp ℝ p (volume : Measure I)` (`1 ≤ p < ∞`) with a canonical
   `HaarSystemSpace` structure.

## References

* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II: Function Spaces*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 97, Springer (1979), Proposition 2.c.1.
* R. Lechner, P. Motakis, P. F. X. Müller, and Th. Schlumprecht, *Categorization of
  rearangement-invariant Banach function spaces via the Haar system*, Forum Math. Sigma 10
  (2022), e32, Proposition 2.13(b),(d).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal unitInterval

namespace MeasureTheory

namespace unitInterval

/-- The Lebesgue measure of the `n`-th Haar support cell (`1` for `n = 0`, and
`(volume (TauCeti.unitInterval.dyadicCell n)).toReal` for `n ≥ 1`). -/
def haarCellMeasure (n : ℕ) : ℝ :=
  (volume (haarSupportCell n)).toReal

@[simp]
theorem haarCellMeasure_zero : haarCellMeasure 0 = 1 := by
  simp [haarCellMeasure]

theorem haarCellMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    haarCellMeasure n = (volume (TauCeti.unitInterval.dyadicCell n)).toReal := by
  simp [haarCellMeasure, haarSupportCell_of_ne_zero hn]

theorem haarCellMeasure_pos (n : ℕ) : 0 < haarCellMeasure n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [haarCellMeasure_of_ne_zero hn,
      TauCeti.unitInterval.volume_dyadicCell (Nat.pos_of_ne_zero hn)]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    positivity

theorem haarCellMeasure_eq_integral (n : ℕ) :
    haarCellMeasure n =
      ∫ t : I, TauCeti.unitInterval.haarFun n t * TauCeti.unitInterval.haarFun n t :=
  (integral_haarFun_mul_self n).symm

private lemma dyadicCell_two_pow_add_mem_iff (k j : ℕ) (hj : j < 2 ^ k) (t : I) :
    t ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j) ↔
      TauCeti.unitInterval.cellIdx (2 ^ k) t = j := by
  have hpos : 0 < 2 ^ k + j := Nat.add_pos_left (Nat.two_pow_pos k) j
  have hlog : Nat.log 2 (2 ^ k + j) = k := by
    refine le_antisymm
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) ?_))
      (Nat.le_log_of_pow_le (by omega) (by omega))
    calc 2 ^ k + j < 2 ^ k + 2 ^ k := Nat.add_lt_add_left hj _
      _ = 2 ^ (k + 1) := by ring
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx hpos, Set.mem_preimage,
    Set.mem_singleton_iff, hlog, Nat.add_sub_cancel_left]

private lemma dyadicStep_eval (k : ℕ) (d : ℕ → ℝ) (t : I) :
    (∑ j ∈ Finset.range (2 ^ k),
      d j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ)) t =
      d (TauCeti.unitInterval.cellIdx (2 ^ k) t) := by
  let idx := TauCeti.unitInterval.cellIdx (2 ^ k) t
  have hidx : idx < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) t
  have hmem : t ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + idx) :=
    (dyadicCell_two_pow_add_mem_iff k idx hidx t).mpr rfl
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem idx (Finset.mem_range.mpr hidx)]
  · simp [idx, Set.indicator_of_mem hmem]
  · intro r hr hrj
    have hnot : t ∉ TauCeti.unitInterval.dyadicCell (2 ^ k + r) := by
      rw [dyadicCell_two_pow_add_mem_iff k r (Finset.mem_range.mp hr) t]
      exact Ne.symm hrj
    simp [Set.indicator_of_notMem hnot]

private lemma abs_haarFun_le_one (n : ℕ) (t : I) :
    |TauCeti.unitInterval.haarFun n t| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact TauCeti.unitInterval.norm_haarFun_le n t

private lemma equimeasurableENorm_indicator_dyadicCell_haarFun {n : ℕ} (hn : n ≠ 0) :
    EquimeasurableENorm
      ((TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ))
      (volume : Measure I)
      (TauCeti.unitInterval.haarFun n)
      (volume : Measure I) := by
  refine EquimeasurableENorm.of_ae_eq_enorm (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  congr 1
  by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell n
  · rw [Set.indicator_of_mem ht, Pi.one_apply, abs_one]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [TauCeti.unitInterval.dyadicCell_eq_union hn_pos, Set.mem_union] at ht
    rcases ht with hL | hR
    · rw [TauCeti.unitInterval.haarFun_eq_one hn_pos hL, abs_one]
    · rw [TauCeti.unitInterval.haarFun_eq_neg_one hn_pos hR, abs_neg, abs_one]
  · rw [Set.indicator_of_notMem ht,
      TauCeti.unitInterval.haarFun_eq_zero (Nat.pos_of_ne_zero hn) ht]

end unitInterval

namespace HaarSystemSpace

section Dual
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [HaarSystemSpace X]

private def haarDualLinearMap (g : unitInterval.haarSpan) : X →ₗ[ℝ] ℝ where
  toFun x := ∫ t : I, (toL1 X x : I → ℝ) t * g.1 t
  map_add' x y := by
    obtain ⟨M, hM⟩ := unitInterval.bddAbove_range_abs_of_mem_haarSpan g.2
    have hM' : ∀ t : I, |g.1 t| ≤ max M 0 := fun t ↦ le_trans (hM ⟨t, rfl⟩) (le_max_left _ _)
    have hix : Integrable (fun t : I ↦ (toL1 X x : I → ℝ) t * g.1 t) volume := by
      refine Integrable.mono'
        ((Lp.memLp (toL1 X x)).integrable le_rfl |>.norm.const_mul (max M 0))
        ((Lp.aestronglyMeasurable (toL1 X x)).mul
          (unitInterval.aestronglyMeasurable_of_mem_haarSpan g.2))
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM' t) (abs_nonneg _)
    have hiy : Integrable (fun t : I ↦ (toL1 X y : I → ℝ) t * g.1 t) volume := by
      refine Integrable.mono'
        ((Lp.memLp (toL1 X y)).integrable le_rfl |>.norm.const_mul (max M 0))
        ((Lp.aestronglyMeasurable (toL1 X y)).mul
          (unitInterval.aestronglyMeasurable_of_mem_haarSpan g.2))
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM' t) (abs_nonneg _)
    rw [← integral_add hix hiy]
    refine integral_congr_ae ?_
    filter_upwards [map_add (toL1 X) x y ▸ Lp.coeFn_add (toL1 X x) (toL1 X y)] with t ht
    rw [ht, Pi.add_apply, add_mul]
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [map_smul (toL1 X) c x ▸ Lp.coeFn_smul c (toL1 X x)] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The continuous linear functional on a Haar system space `X` induced by integrating against
`g ∈ unitInterval.haarSpan` (`Lechner et al. 2022, Proposition 2.13(b)`). -/
def haarDualFunctional (g : unitInterval.haarSpan) : StrongDual ℝ X :=
  LinearMap.mkContinuous (haarDualLinearMap X g)
    (max (sSup (Set.range fun t : I ↦ |g.1 t|)) 0)
    (fun x ↦ by
      obtain ⟨M, hM⟩ := unitInterval.bddAbove_range_abs_of_mem_haarSpan g.2
      set C := max (sSup (Set.range fun t : I ↦ |g.1 t|)) 0
      have hC : ∀ t : I, |g.1 t| ≤ C := fun t ↦
        le_trans (le_csSup ⟨M, hM⟩ ⟨t, rfl⟩) (le_max_left _ _)
      have hC_nonneg : 0 ≤ C := le_max_right _ _
      calc ‖haarDualLinearMap X g x‖
          = |∫ t : I, (toL1 X x : I → ℝ) t * g.1 t| := Real.norm_eq_abs _
        _ ≤ ∫ t : I, |(toL1 X x : I → ℝ) t * g.1 t| := abs_integral_le_integral_abs
        _ = ∫ t : I, |(toL1 X x : I → ℝ) t| * |g.1 t| := by simp only [abs_mul]
        _ ≤ ∫ t : I, C * |(toL1 X x : I → ℝ) t| := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
              ((Lp.memLp (toL1 X x)).integrable le_rfl |>.norm.const_mul C)
              (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)
        _ = C * ∫ t : I, |(toL1 X x : I → ℝ) t| := integral_const_mul C _
        _ = C * ‖toL1 X x‖ := by
            congr 1
            rw [Lp.norm_def,
              eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (toL1 X x)),
              ← ofReal_integral_norm_eq_lintegral_eNorm
                ((Lp.memLp (toL1 X x)).integrable le_rfl),
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
            simp [Real.norm_eq_abs]
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (norm_toL1_apply_le X x) hC_nonneg)

theorem haarDualFunctional_apply (g : unitInterval.haarSpan) (x : X) :
    haarDualFunctional X g x = ∫ t : I, (toL1 X x : I → ℝ) t * g.1 t := by
  simp [haarDualFunctional, haarDualLinearMap]

@[simp]
theorem haarDualFunctional_embedHaarSpan (g f : unitInterval.haarSpan) :
    haarDualFunctional X g (embedHaarSpan (X := X) f) = ∫ t : I, f.1 t * g.1 t := by
  rw [haarDualFunctional_apply, toL1_embedHaarSpan]
  refine integral_congr_ae ?_
  filter_upwards [(unitInterval.memLp_of_mem_haarSpan 1 f.2).coeFn_toLp] with t ht
  rw [ht]

/-- The `n`-th unnormalized dual Haar functional on `X`, given by pairing with `haarFun n`. -/
def haarDualVec (n : ℕ) : StrongDual ℝ X :=
  haarDualFunctional X ⟨TauCeti.unitInterval.haarFun n, unitInterval.haarFun_mem_haarSpan n⟩

theorem haarDualVec_apply (n : ℕ) (x : X) :
    haarDualVec X n x = ∫ t : I, (toL1 X x : I → ℝ) t * TauCeti.unitInterval.haarFun n t :=
  haarDualFunctional_apply X _ x

@[simp]
theorem haarDualVec_embedHaarSpan (n : ℕ) (f : unitInterval.haarSpan) :
    haarDualVec X n (embedHaarSpan (X := X) f) =
      ∫ t : I, f.1 t * TauCeti.unitInterval.haarFun n t :=
  haarDualFunctional_embedHaarSpan X _ f

@[simp]
theorem haarDualVec_haarVec_self (n : ℕ) :
    haarDualVec X n (haarVec X n) = unitInterval.haarCellMeasure n := by
  rw [haarVec_def, haarDualVec_embedHaarSpan, unitInterval.haarCellMeasure_eq_integral]

theorem haarDualVec_haarVec_of_ne {n m : ℕ} (h : n ≠ m) :
    haarDualVec X n (haarVec X m) = 0 := by
  rw [haarVec_def, haarDualVec_embedHaarSpan, unitInterval.integral_haarFun_mul_of_ne h.symm]

/-- Identification of the `n`-th Schauder coordinate functional `(haarBasis X).coord n` with
`(haarCellMeasure n)⁻¹ • haarDualVec X n`. -/
theorem haarBasis_coord_eq (n : ℕ) :
    (haarBasis X).coord n = (unitInterval.haarCellMeasure n)⁻¹ • haarDualVec X n := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_eq ((haarBasis X).coord n).continuous
      ((unitInterval.haarCellMeasure n)⁻¹ • haarDualVec X n).continuous) fun f ↦ ?_
  obtain ⟨N₀, hN₀⟩ := unitInterval.exists_nat_forall_ge_dyadicProjHaarSpan_eq f
  let N := max N₀ (n + 1)
  have hN_fix : dyadicProjHaar X N (embedHaarSpan (X := X) f) = embedHaarSpan (X := X) f := by
    rw [dyadicProjHaar_embedHaarSpan, hN₀ N (le_max_left _ _)]
  have hN_sum : dyadicProjHaar X N (embedHaarSpan (X := X) f) =
      ∑ i ∈ Finset.range N, ((haarBasis X).coord i (embedHaarSpan (X := X) f)) • haarVec X i := by
    rw [← haarBasis_proj X, (haarBasis X).proj_apply]
    simp only [haarBasis_apply]
  rw [← hN_fix, hN_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← haarBasis_apply X i, (haarBasis X).ortho]
  by_cases hin : n = i
  · subst hin
    simp [haarBasis_apply, haarDualVec_haarVec_self,
      inv_mul_cancel₀ (unitInterval.haarCellMeasure_pos n).ne']
  · simp [hin, haarBasis_apply, haarDualVec_haarVec_of_ne X hin]

private lemma norm_haarDualVec_le (n : ℕ) :
    ‖haarDualVec X n‖ ≤ unitInterval.haarCellMeasure n / ‖haarVec X n‖ := by
  have hvec_pos : 0 < ‖haarVec X n‖ := norm_pos_iff.mpr (haarVec_ne_zero X n)
  have h_div_nonneg : 0 ≤ unitInterval.haarCellMeasure n / ‖haarVec X n‖ :=
    div_nonneg (unitInterval.haarCellMeasure_pos n).le hvec_pos.le
  refine ContinuousLinearMap.opNorm_le_bound _ h_div_nonneg fun x ↦ ?_
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_le (haarDualVec X n).continuous.norm
      (continuous_const.mul continuous_norm)) fun f ↦ ?_
  rw [Real.norm_eq_abs, haarDualVec_embedHaarSpan]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [unitInterval.haarCellMeasure_zero, norm_haarVec_zero, div_one, one_mul,
      TauCeti.unitInterval.haarFun_zero, Pi.one_apply, mul_one]
    exact (abs_integral_le_integral_abs).trans (eLpNorm_one_le_norm_embedHaarSpan X f)
  · let k := Nat.log 2 n
    let i₀ := n - 2 ^ k
    have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn
    have hlt_succ : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hi₀ : i₀ < 2 ^ k := by omega
    have hn_eq : 2 ^ k + i₀ = n := by omega
    obtain ⟨M, d, hd⟩ := unitInterval.exists_dyadicStep_of_mem_haarSpan f.2
    let abs_f : unitInterval.haarSpan :=
      ⟨∑ j ∈ Finset.range (2 ^ M),
          |d j| • (TauCeti.unitInterval.dyadicCell (2 ^ M + j)).indicator (1 : I → ℝ),
        Submodule.sum_mem unitInterval.haarSpan fun j _ ↦
          Submodule.smul_mem unitInterval.haarSpan _
            (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩
    have habs_f_eq : ∀ t : I, abs_f.1 t = |f.1 t| := fun t ↦ by
      dsimp only [abs_f]
      rw [hd, unitInterval.dyadicStep_eval, unitInterval.dyadicStep_eval]
    have habs_norm : ‖embedHaarSpan (X := X) abs_f‖ = ‖embedHaarSpan (X := X) f‖ := by
      refine norm_embedHaarSpan_eq_of_equimeasurableENorm abs_f f
        (EquimeasurableENorm.of_ae_eq_enorm (ae_of_all _ fun t ↦ ?_))
      dsimp only
      rw [habs_f_eq t, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
    let g := unitInterval.dyadicProjHaarSpan (2 ^ k) abs_f
    have hg_norm : ‖embedHaarSpan (X := X) g‖ ≤ ‖embedHaarSpan (X := X) f‖ :=
      (norm_embedHaarSpan_dyadicProjHaarSpan_le X (2 ^ k) abs_f).trans_eq habs_norm
    let a : ℕ → ℝ := fun i ↦
      ⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ k + i), abs_f.1 y
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      dsimp only [a]
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg (TauCeti.unitInterval.measurableSet_dyadicCell _) fun y _ ↦ by
          rw [habs_f_eq y]; exact abs_nonneg _)
    have hg_eq : g.1 = ∑ i ∈ Finset.range (2 ^ k),
        a i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ) := by
      ext t
      dsimp only [g]
      rw [unitInterval.dyadicProjHaarSpan_of_ne_zero (Nat.two_pow_pos k).ne', Submodule.coe_sum]
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      have h_ico : Finset.Ico (2 ^ k) (2 * 2 ^ k) =
          (Finset.range (2 ^ k)).map ⟨fun i ↦ 2 ^ k + i, add_right_injective _⟩ := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨m - 2 ^ k, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [h_ico, Finset.sum_map]
      rfl
    let gFlip : unitInterval.haarSpan :=
      ⟨∑ i ∈ Finset.range (2 ^ k),
          (if i = i₀ then a i else -a i) •
            (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
        Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
          Submodule.smul_mem unitInterval.haarSpan _
            (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩
    have hgFlip_norm : ‖embedHaarSpan (X := X) gFlip‖ = ‖embedHaarSpan (X := X) g‖ := by
      refine norm_embedHaarSpan_eq_of_equimeasurableENorm gFlip g
        (EquimeasurableENorm.of_ae_eq_enorm (ae_of_all _ fun t ↦ ?_))
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      congr 1
      dsimp only [gFlip]
      rw [hg_eq, unitInterval.dyadicStep_eval, unitInterval.dyadicStep_eval]
      split_ifs <;> simp
    let cellSpan : unitInterval.haarSpan :=
      ⟨(TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ),
        unitInterval.indicator_dyadicCell_mem_haarSpan n⟩
    have hcell_norm : ‖embedHaarSpan (X := X) cellSpan‖ = ‖haarVec X n‖ :=
      norm_embedHaarSpan_eq_of_equimeasurableENorm cellSpan _
        (unitInterval.equimeasurableENorm_indicator_dyadicCell_haarFun hn)
    have hhalf_eq : (1 / 2 : ℝ) • (g + gFlip) = a i₀ • cellSpan := by
      ext t
      simp only [SetLike.val_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        cellSpan]
      dsimp only [gFlip]
      rw [hg_eq, unitInterval.dyadicStep_eval, unitInterval.dyadicStep_eval]
      by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell n
      · have hidx : TauCeti.unitInterval.cellIdx (2 ^ k) t = i₀ :=
          (unitInterval.dyadicCell_two_pow_add_mem_iff k i₀ hi₀ t).mp (hn_eq.symm ▸ ht)
        rw [hidx, ite_eq_left rfl, Set.indicator_of_mem ht, Pi.one_apply]
        ring
      · have hidx : TauCeti.unitInterval.cellIdx (2 ^ k) t ≠ i₀ := fun h ↦
          ht (hn_eq ▸ (unitInterval.dyadicCell_two_pow_add_mem_iff k i₀ hi₀ t).mpr h)
        rw [ite_eq_right hidx, Set.indicator_of_notMem ht]
        ring
    have ha_bound : a i₀ * ‖haarVec X n‖ ≤ ‖embedHaarSpan (X := X) f‖ := by
      calc a i₀ * ‖haarVec X n‖
          = ‖embedHaarSpan (X := X) (a i₀ • cellSpan)‖ := by
              rw [map_smul, norm_smul, Real.norm_of_nonneg (ha_nonneg i₀), hcell_norm]
        _ = ‖(1 / 2 : ℝ) • (embedHaarSpan (X := X) g + embedHaarSpan (X := X) gFlip)‖ := by
              rw [← hhalf_eq, map_smul, map_add]
        _ ≤ (1 / 2 : ℝ) * (‖embedHaarSpan (X := X) g‖ + ‖embedHaarSpan (X := X) gFlip‖) := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖embedHaarSpan (X := X) g‖ := by rw [hgFlip_norm]; ring
        _ ≤ ‖embedHaarSpan (X := X) f‖ := hg_norm
    have hint_bound : |∫ t : I, f.1 t * TauCeti.unitInterval.haarFun n t| ≤
        unitInterval.haarCellMeasure n * a i₀ := by
      have h_eq_set : ∫ t : I, f.1 t * TauCeti.unitInterval.haarFun n t =
          ∫ t in TauCeti.unitInterval.dyadicCell n, f.1 t * TauCeti.unitInterval.haarFun n t := by
        rw [← integral_indicator (TauCeti.unitInterval.measurableSet_dyadicCell n)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell n
        · simp [ht]
        · simp [ht, TauCeti.unitInterval.haarFun_eq_zero (Nat.pos_of_ne_zero hn) ht]
      rw [h_eq_set]
      calc |∫ t in TauCeti.unitInterval.dyadicCell n, f.1 t * TauCeti.unitInterval.haarFun n t|
          ≤ ∫ t in TauCeti.unitInterval.dyadicCell n, |f.1 t * TauCeti.unitInterval.haarFun n t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in TauCeti.unitInterval.dyadicCell n, abs_f.1 t := by
            refine setIntegral_mono_on
              (((unitInterval.memLp_of_mem_haarSpan 1 f.2).integrable le_rfl).mul_bdd
                (TauCeti.unitInterval.measurable_haarFun n).aestronglyMeasurable
                (ae_of_all _ fun t ↦ by
                  simpa [Real.norm_eq_abs] using
                    unitInterval.abs_haarFun_le_one n t)).norm.integrableOn
              ((unitInterval.memLp_of_mem_haarSpan 1 abs_f.2).integrable le_rfl).integrableOn
              (TauCeti.unitInterval.measurableSet_dyadicCell n) fun t _ ↦ ?_
            rw [habs_f_eq t, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (unitInterval.abs_haarFun_le_one n t)
        _ = unitInterval.haarCellMeasure n * a i₀ := by
            dsimp only [a]
            have hvol_ne : (volume (TauCeti.unitInterval.dyadicCell n)).toReal ≠ 0 := by
              rw [← unitInterval.haarCellMeasure_of_ne_zero hn]
              exact (unitInterval.haarCellMeasure_pos n).ne'
            rw [setAverage_eq, smul_eq_mul, hn_eq, unitInterval.haarCellMeasure_of_ne_zero hn,
              measureReal_def, ← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul]
    calc |∫ t : I, f.1 t * TauCeti.unitInterval.haarFun n t|
        ≤ unitInterval.haarCellMeasure n * a i₀ := hint_bound
      _ = (unitInterval.haarCellMeasure n / ‖haarVec X n‖) * (a i₀ * ‖haarVec X n‖) := by
          field_simp
      _ ≤ (unitInterval.haarCellMeasure n / ‖haarVec X n‖) * ‖embedHaarSpan (X := X) f‖ :=
          mul_le_mul_of_nonneg_left ha_bound (by positivity)

/-- **Biorthogonal dual norm identity (`Lechner et al. 2022, Proposition 2.13(d)`)**: for every
`n : ℕ`, `‖haarVec X n‖ * ‖haarDualVec X n‖ = haarCellMeasure n`. -/
theorem norm_haarVec_mul_norm_haarDualVec (n : ℕ) :
    ‖haarVec X n‖ * ‖haarDualVec X n‖ = unitInterval.haarCellMeasure n := by
  have hvec_pos : 0 < ‖haarVec X n‖ := norm_pos_iff.mpr (haarVec_ne_zero X n)
  refine le_antisymm ?_ ?_
  · calc ‖haarVec X n‖ * ‖haarDualVec X n‖
        ≤ ‖haarVec X n‖ * (unitInterval.haarCellMeasure n / ‖haarVec X n‖) :=
          mul_le_mul_of_nonneg_left (norm_haarDualVec_le X n) hvec_pos.le
      _ = unitInterval.haarCellMeasure n := mul_div_cancel₀ _ hvec_pos.ne'
  · calc unitInterval.haarCellMeasure n
        = |haarDualVec X n (haarVec X n)| := by
            rw [haarDualVec_haarVec_self, abs_of_pos (unitInterval.haarCellMeasure_pos n)]
      _ ≤ ‖haarDualVec X n‖ * ‖haarVec X n‖ := (haarDualVec X n).le_opNorm (haarVec X n)
      _ = ‖haarVec X n‖ * ‖haarDualVec X n‖ := mul_comm _ _

/-- The normalized Haar basis and coordinate functionals satisfy
`‖(haarBasis X).coord n‖ * ‖haarVec X n‖ = 1` for every `n : ℕ`. -/
theorem norm_haarBasis_coord_mul_norm_haarVec (n : ℕ) :
    ‖(haarBasis X).coord n‖ * ‖haarVec X n‖ = 1 := by
  rw [haarBasis_coord_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (unitInterval.haarCellMeasure_pos n).le),
    inv_mul_eq_div, div_mul_eq_mul_div, mul_comm, norm_haarVec_mul_norm_haarDualVec,
    div_self (unitInterval.haarCellMeasure_pos n).ne']

end Dual
end HaarSystemSpace

namespace Lp

/-- Canonical `HaarSystemSpace` structure on `Lᵖ([0, 1])` for `1 ≤ p < ∞`
(`Lindenstrauss–Tzafriri 1979, Proposition 2.c.1`). -/
@[instance_reducible]
def instHaarSystemSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HaarSystemSpace (Lp ℝ p (volume : Measure I)) where
  embedHaarSpan :=
    { toFun := fun f ↦ (unitInterval.memLp_of_mem_haarSpan p f.2).toLp f.1
      map_add' := fun f g ↦
        (unitInterval.memLp_of_mem_haarSpan p f.2).toLp_add
          (unitInterval.memLp_of_mem_haarSpan p g.2)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(unitInterval.memLp_of_mem_haarSpan p (c • f).2).coeFn_toLp,
          Lp.coeFn_smul c ((unitInterval.memLp_of_mem_haarSpan p f.2).toLp f.1),
          (unitInterval.memLp_of_mem_haarSpan p f.2).coeFn_toLp] with t ht1 ht2 ht3
        rw [ht1, ht2, Pi.smul_apply, ht3]; rfl }
  embedHaarSpan_injective := unitInterval.toLp_haarSpan_injective p
  denseRange_embedHaarSpan := unitInterval.haarSpan_toLp_dense p hp
  norm_embedHaarSpan_eq_of_equimeasurableENorm := fun f g hfg ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    exact congrArg ENNReal.toReal
      (hfg.eLpNorm_eq (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2)
        (unitInterval.aestronglyMeasurable_of_mem_haarSpan g.2) p)
  norm_embedHaarSpan_haarFun_zero := by
    have hp_pos : p ≠ 0 := by have := Fact.out (p := 1 ≤ p); positivity
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, TauCeti.unitInterval.haarFun_zero]
    change (eLpNorm (fun _ : I ↦ (1 : ℝ)) p (volume : Measure I)).toReal = 1
    rw [eLpNorm_const (1 : ℝ) hp_pos (NeZero.ne volume), measure_univ, ENNReal.one_rpow,
      mul_one, toReal_eNorm, norm_one]

@[simp]
theorem haarSystemSpace_embedHaarSpan_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : unitInterval.haarSpan) :
    @HaarSystemSpace.embedHaarSpan (Lp ℝ p (volume : Measure I)) _ _ _
      (instHaarSystemSpace p hp) f =
      (unitInterval.memLp_of_mem_haarSpan p f.2).toLp f.1 := by
  simp [HaarSystemSpace.embedHaarSpan]

end Lp

end MeasureTheory
