module

public import PaperLib.Analysis.MaximalDuality.PositiveOperator
public import PaperLib.Analysis.MaximalDuality.SupremumDuality

/-!
# Abstract Hilbert-Space $r$-Variational and $\lambda$-Jump Inequalities

This module completes the abstract Hilbert-space theorem (`thm:abstract-hilbert-inequalities`) for
antitone sequences of positive, positivity-preserving operators `0 ≤ T (n + 1) ≤ T n ≤ 1` on
`Lp ℂ 2 μ`, building on the maximal inequality and energy estimates in
`PaperLib.Analysis.MaximalDuality.PositiveOperator` and the exact `L²` dualization identities in
`PaperLib.Analysis.MaximalDuality.SupremumDuality`:

1. **$r$-variational inequality (`2 < r`)** via dyadic amplitude shell decomposition and the `L²`
   energy estimate, with explicit constant `√33 · (1 - 2^{-(r - 2) / (2 (r - 1))})⁻¹`.
2. **$\lambda$-jump inequality** under a uniform `L∞` operator bound `K ≥ 0`, with constant
   `√(1 + 4 K)`, specializing under the sub-Markov condition `IsSubMarkov` to constant `√5`.
3. **Shifted self-adjoint contraction remark**: dropping `0 ≤ T n` in favor of self-adjointness and
   `‖T n‖ ≤ 1`, applying the theorem to `S n = (1 / 2) • (1 + T n)` yields the `r`-variational and
   sub-Markov jump inequalities with constants `2 √33 · (1 - 2^{-(r - 2) / (2 (r - 1))})⁻¹` and
   `2 √5`.

## Main declarations

- `MeasureTheory.Lp.eLpNorm_eRVariation_Icc_le`,
  `MeasureTheory.Lp.eLpNorm_eRVariation_int_le`
- `MeasureTheory.Lp.iSup_eLpNorm_eJumpCount_Icc_le_of_Linfty`,
  `MeasureTheory.Lp.iSup_eLpNorm_eJumpCount_int_le_of_Linfty`,
  `MeasureTheory.Lp.eLpNorm_eJumpCount_int_le_of_Linfty`,
  `MeasureTheory.Lp.iSup_eLpNorm_eJumpCount_int_le`,
  `MeasureTheory.Lp.eLpNorm_eJumpCount_int_le`
- `MeasureTheory.Lp.eLpNorm_eRVariation_int_le_of_isSelfAdjoint_contraction`,
  `MeasureTheory.Lp.iSup_eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction`,
  `MeasureTheory.Lp.eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction`
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace ComplexOrder NNReal ENNReal Topology

namespace MeasureTheory.Lp

section Helpers

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private noncomputable def rpowOrderIso {s : ℝ} (hs : 0 < s) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun := (· ^ s)
  invFun := (· ^ s⁻¹)
  left_inv _ := by dsimp only; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
  right_inv _ := by dsimp only; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]
  map_rel_iff' := ENNReal.rpow_le_rpow_iff hs

private lemma eLpNorm_two_iSup_nat_le (F : ℕ → α → ℝ≥0∞) (B : ℝ≥0∞)
    (hmeas : ∀ N, AEMeasurable (F N) μ) (hmono : ∀ x, Monotone (fun N ↦ F N x))
    (hbound : ∀ N, eLpNorm (F N) 2 μ ≤ B) :
    eLpNorm (fun x ↦ ⨆ N : ℕ, F N x) 2 μ ≤ B := by
  have hmeas_sup : AEStronglyMeasurable (fun x ↦ ⨆ N : ℕ, F N x) μ :=
    (AEMeasurable.iSup hmeas).aestronglyMeasurable
  have hsq : ∀ x, (⨆ N : ℕ, F N x) ^ (2 : ℝ) = ⨆ N : ℕ, (F N x) ^ (2 : ℝ) := fun x ↦
    OrderIso.map_iSup (rpowOrderIso zero_lt_two) (fun N ↦ F N x)
  have hlint : ∫⁻ x, (⨆ N : ℕ, F N x) ^ (2 : ℝ) ∂μ ≤ B ^ (2 : ℝ) := by
    simp_rw [hsq]
    rw [lintegral_iSup' (fun N ↦ (hmeas N).pow_const (2 : ℝ))
      (Eventually.of_forall fun x _ _ hN ↦ ENNReal.rpow_le_rpow (hmono x hN) zero_le_two)]
    refine iSup_le fun N ↦ ?_
    calc ∫⁻ x, (F N x) ^ (2 : ℝ) ∂μ
        = eLpNorm (F N) 2 μ ^ (2 : ℝ) := by
          rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hmeas N).aestronglyMeasurable,
            ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]; simp
      _ ≤ B ^ (2 : ℝ) := ENNReal.rpow_le_rpow (hbound N) zero_le_two
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas_sup, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm]
  calc (∫⁻ x, ‖⨆ N : ℕ, F N x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      = (∫⁻ x, (⨆ N : ℕ, F N x) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by simp
    _ ≤ (B ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlint (by norm_num)
    _ = B := by rw [← ENNReal.rpow_mul]; norm_num

private lemma sum_diff_Icc_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℤ → H →L[ℂ] H) {i j : ℤ} (hij : i ≤ j) :
    ∑ k ∈ Finset.Icc (i + 1) j, (T (k - 1) - T k) = T i - T j := by
  have hnat : ∀ n : ℕ, ∑ k ∈ Finset.Icc (i + 1) (i + n), (T (k - 1) - T k) = T i - T (i + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hset : Finset.Icc (i + 1) (i + ((n + 1 : ℕ) : ℤ)) =
          insert (i + n + 1) (Finset.Icc (i + 1) (i + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        add_sub_cancel_right, show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by omega]; abel
  rw [show j = i + ((j - i).toNat : ℤ) by omega]; exact hnat _

private lemma sub_op_eq_sum_ite_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℤ → H →L[ℂ] H) {a b i j : ℤ} (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) (v : H) :
    (T i - T j) v =
      ∑ k ∈ Finset.Icc (a + 1) b,
        (T (k - 1) - T k) (if i < k ∧ k ≤ j then v else 0) := by
  have hsub : Finset.Icc (i + 1) j ⊆ Finset.Icc (a + 1) b := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk ⊢; omega
  have hfilt : (Finset.Icc (a + 1) b).filter (fun k ↦ i < k ∧ k ≤ j) = Finset.Icc (i + 1) j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  calc (T i - T j) v
      = (∑ k ∈ Finset.Icc (i + 1) j, (T (k - 1) - T k)) v := by rw [sum_diff_Icc_eq T hij]
    _ = ∑ k ∈ Finset.Icc (i + 1) j, (T (k - 1) - T k) v := sum_apply _ _ _
    _ = ∑ k ∈ Finset.Icc (a + 1) b,
          if i < k ∧ k ≤ j then (T (k - 1) - T k) v else 0 := by
        rw [← Finset.sum_filter, hfilt]
    _ = ∑ k ∈ Finset.Icc (a + 1) b,
          (T (k - 1) - T k) (if i < k ∧ k ≤ j then v else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

private lemma sum_norm_ite_interval_sub_le (s : Finset ℤ) {i j : ℤ} (hij : i < j) (v : ℂ) :
    ∑ k ∈ s,
        ‖(if i < k + 1 ∧ k + 1 ≤ j then v else 0) - (if i < k ∧ k ≤ j then v else 0)‖ ≤
      2 * ‖v‖ := by
  have hpt : ∀ k : ℤ,
      ‖(if i < k + 1 ∧ k + 1 ≤ j then v else 0) - (if i < k ∧ k ≤ j then v else 0)‖ ≤
        (if k = i then ‖v‖ else 0) + (if k = j then ‖v‖ else 0) := fun k ↦ by
    split_ifs <;> try omega
    all_goals simp
  have hle_single : ∀ c : ℤ, (∑ k ∈ s, if k = c then ‖v‖ else 0) ≤ ‖v‖ := fun c ↦ by
    rw [Finset.sum_ite_eq']
    split_ifs <;> [exact le_rfl; exact norm_nonneg v]
  calc ∑ k ∈ s,
          ‖(if i < k + 1 ∧ k + 1 ≤ j then v else 0) - (if i < k ∧ k ≤ j then v else 0)‖
      ≤ ∑ k ∈ s, ((if k = i then ‖v‖ else 0) + (if k = j then ‖v‖ else 0)) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = (∑ k ∈ s, if k = i then ‖v‖ else 0) + (∑ k ∈ s, if k = j then ‖v‖ else 0) :=
        Finset.sum_add_distrib
    _ ≤ ‖v‖ + ‖v‖ := add_le_add (hle_single i) (hle_single j)
    _ = 2 * ‖v‖ := by ring

private lemma norm_sum_disjoint_ite_le {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hdisj : ∀ j₁ j₂ : Fin n, P j₁ → P j₂ → j₁ = j₂)
    (v : Fin n → ℂ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) :
    ‖∑ j : Fin n, if P j then v j else 0‖ ≤ M := by
  by_cases hex : ∃ j₀ : Fin n, P j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
      have hnot : ¬ P j := fun hj ↦ hne (hdisj j j₀ hj hj₀)
      simp [hnot]) (by simp)]
    simpa [hj₀] using hv j₀
  · push Not at hex; simp [hex, hM]

private lemma eRVariation_Icc_eq_subtype (a b : ℤ) (r : ℝ) (f : ℤ → ℂ) :
    eRVariation (Set.Icc a b) r f =
      eRVariation Set.univ r (fun i : Finset.Icc a b ↦ f i.1) := by
  rw [eRVariation_def, eRVariation_def]; congr 1
  have himg : (Subtype.val : ↥(Finset.Icc a b) → ℤ) '' Set.univ = Set.Icc a b := by
    ext z; simp [Set.mem_Icc, Finset.mem_Icc]
  have hcomp := ePVariationOn.comp_eq_of_monotoneOn (p := r) f (t := Set.univ)
    (Subtype.val : ↥(Finset.Icc a b) → ℤ) (fun _ _ _ _ h ↦ h)
  rw [himg] at hcomp; exact hcomp.symm

private lemma eRVariation_univ_int_eq_iSup_Icc {r : ℝ} (hr : 0 < r) (f : ℤ → ℂ) :
    eRVariation (Set.univ : Set ℤ) r f =
      ⨆ N : ℕ, eRVariation (Set.Icc (-(N : ℤ)) (N : ℤ)) r f := by
  have hpv : ePVariationOn r f (Set.univ : Set ℤ) =
      ⨆ N : ℕ, ePVariationOn r f (Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    refine le_antisymm ?_ (iSup_le fun _ ↦ ePVariationOn.mono f (Set.subset_univ _))
    rw [ePVariationOn_le_iff]; intro n u hu _
    let N : ℕ := (Finset.range (n + 1)).sup fun i ↦ (u i).natAbs
    refine le_iSup_of_le N (ePVariationOn.sum_le_of_monotoneOn_Iic hu fun i hi ↦ ?_)
    have hle : (u i).natAbs ≤ N := Finset.le_sup (f := fun k ↦ (u k).natAbs)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact Set.mem_Icc.mpr (abs_le.mp <| by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle)
  simp_rw [eRVariation_def]; rw [hpv]
  exact OrderIso.map_iSup (rpowOrderIso (one_div_pos.mpr hr)) _

private lemma eJumpCount_Icc_eq_subtype (a b : ℤ) (lam : ℝ) (f : ℤ → ℂ) :
    eJumpCount (Set.Icc a b) lam f =
      eJumpCount Set.univ lam (fun i : Finset.Icc a b ↦ f i.1) := by
  refine le_antisymm (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ ?_)
    (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ ?_)
  · exact le_iSup_of_le J (le_iSup_of_le
      ⟨fun j ↦ ⟨lo j, Finset.mem_Icc.mpr (h.1 j).1⟩,
       fun j ↦ ⟨hi j, Finset.mem_Icc.mpr (h.1 j).2⟩,
       ⟨fun _ ↦ ⟨trivial, trivial⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩ le_rfl)
  · exact le_iSup_of_le J (le_iSup_of_le
      ⟨fun j ↦ (lo j).1, fun j ↦ (hi j).1,
       ⟨fun j ↦ ⟨Finset.mem_Icc.mp (lo j).2, Finset.mem_Icc.mp (hi j).2⟩,
        h.2.1, h.2.2.1, h.2.2.2⟩⟩ le_rfl)

end Helpers

/-! ### Step 4: Abstract $r$-variational inequality on `Lp ℂ 2 μ` (`r > 2`) -/

section VariationalInequality

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma holderConjugate_of_two_lt {r : ℝ} (hr : 2 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  have hr1 : 1 < r := by linarith
  have hr_sub : 0 < r - 1 := by linarith
  refine Real.holderConjugate_iff.mpr ⟨hr1, ?_⟩
  field_simp
  ring

private lemma dual_variation_sum_le {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (a b : ℤ) {r : ℝ} (hr : 2 < r)
    (g : (σ : StrictChain (Finset.Icc a b)) → Fin σ.length → Lp ℂ 2 μ) :
    let r' : ℝ := r / (r - 1)
    let C : ℝ := Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹
    eLpNorm (fun x ↦ ∑ σ : StrictChain (Finset.Icc a b), ∑ j : Fin σ.length,
        (ContinuousLinearMap.adjoint (T (σ.nodes j.succ).1) (g σ j) x -
          ContinuousLinearMap.adjoint (T (σ.nodes j.castSucc).1) (g σ j) x)) 2 μ ≤
      ENNReal.ofReal C *
        eLpNorm (fun x ↦ ∑ σ : StrictChain (Finset.Icc a b),
          (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) 2 μ := by
  intro r' C
  let ι := Finset.Icc a b
  have hr_conj : r.HolderConjugate r' := holderConjugate_of_two_lt hr
  have hr'_pos : 0 < r' := hr_conj.symm.pos
  have hr'_gt1 : 1 < r' := hr_conj.symm.lt
  have hr'_lt2 : r' < 2 := by
    have hsub : 0 < r - 1 := by linarith
    rw [show r' = r / (r - 1) from rfl, div_lt_iff₀ hsub]; linarith
  have h2sub_pos : 0 < 2 - r' := by linarith
  have hexp_eq : -(2 - r') / 2 = -(r - 2) / (2 * (r - 1)) := by
    have hsub : (r - 1 : ℝ) ≠ 0 := by linarith
    dsimp only [r']; field_simp; ring
  set q : ℝ := (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    rw [← hexp_eq]; linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr h1q_pos.le)
  have hadj_eq : ∀ n : ℤ, ContinuousLinearMap.adjoint (T n) = T n := fun n ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 n)).isSelfAdjoint.adjoint_eq
  -- Pointwise majorant G_σ and G
  let Gsig : StrictChain ι → α → ℝ :=
    fun σ x ↦ (∑ j : Fin σ.length, ‖g σ j x‖ ^ r') ^ (1 / r')
  let Gfun : α → ℝ := fun x ↦ ∑ σ : StrictChain ι, Gsig σ x
  have hGsig_nn : ∀ σ x, 0 ≤ Gsig σ x := fun σ x ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hGfun_nn : ∀ x, 0 ≤ Gfun x := fun x ↦ Finset.sum_nonneg fun σ _ ↦ hGsig_nn σ x
  have hGsig_meas : ∀ σ, Measurable (Gsig σ) := fun σ ↦
    (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (Lp.stronglyMeasurable (g σ j)).norm.measurable.pow_const r').pow_const (1 / r')
  have hGfun_meas : Measurable Gfun :=
    Finset.measurable_fun_sum Finset.univ fun σ _ ↦ hGsig_meas σ
  have hnorm_le_Gsig : ∀ σ j x, ‖g σ j x‖ ≤ Gsig σ x := fun σ j x ↦ by
    have h1 : ‖g σ j x‖ ^ r' ≤ ∑ j' : Fin σ.length, ‖g σ j' x‖ ^ r' :=
      Finset.single_le_sum (f := fun j' ↦ ‖g σ j' x‖ ^ r')
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
    calc ‖g σ j x‖ = (‖g σ j x‖ ^ r') ^ (1 / r') := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr'_pos.ne', Real.rpow_one]
      _ ≤ Gsig σ x := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity)
  have hGsig_le_sum : ∀ σ x, Gsig σ x ≤ ∑ j : Fin σ.length, ‖g σ j x‖ := fun σ x ↦ by
    have hsum_nn : 0 ≤ ∑ j : Fin σ.length, ‖g σ j x‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpow : ∑ j : Fin σ.length, ‖g σ j x‖ ^ r' ≤ (∑ j : Fin σ.length, ‖g σ j x‖) ^ r' := by
      have hmul : ∀ u : ℝ, 0 ≤ u → u ^ r' = u * u ^ (r' - 1) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp [Real.zero_rpow hr'_pos.ne']
        · rw [← Real.rpow_one_add' hu_pos.le (by linarith : (1 : ℝ) + (r' - 1) ≠ 0)]; ring_nf
      rw [hmul _ hsum_nn, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hmul _ (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _)
          (Finset.single_le_sum (f := fun j' ↦ ‖g σ j' x‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ j)) (by linarith)) (norm_nonneg _)
    calc Gsig σ x ≤ ((∑ j : Fin σ.length, ‖g σ j x‖) ^ r') ^ (1 / r') :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hpow (by positivity)
      _ = ∑ j : Fin σ.length, ‖g σ j x‖ := by
            rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hr'_pos.ne', Real.rpow_one]
  have hG_memLp : MemLp (fun x ↦ (Gfun x : ℂ)) 2 μ := by
    let N := fun σ j ↦ normLpPositiveOperator (g σ j)
    refine (Lp.memLp (∑ σ : StrictChain ι, ∑ j : Fin σ.length, N σ j)).of_le
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hGfun_meas.aestronglyMeasurable) ?_
    have hall : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι, ∀ j : Fin σ.length, N σ j x = (‖g σ j x‖ : ℂ) :=
      ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr fun j ↦ coeFn_normLp_positive_operator (g σ j)
    have hsum_inner : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι,
        (∑ j : Fin σ.length, N σ j) x = ∑ j : Fin σ.length, N σ j x :=
      ae_all_iff.mpr fun σ ↦ coeFn_finset_sum Finset.univ (N σ)
    filter_upwards [coeFn_finset_sum Finset.univ (fun σ : StrictChain ι ↦
        ∑ j : Fin σ.length, N σ j), hsum_inner, hall] with x hsum1 hsum2 hnorm
    have hval : (∑ σ : StrictChain ι, ∑ j : Fin σ.length, N σ j) x =
        ((∑ σ : StrictChain ι, ∑ j : Fin σ.length, ‖g σ j x‖ : ℝ) : ℂ) := by
      rw [hsum1, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hsum2 σ, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun j _ ↦ hnorm σ j
    rw [hval, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hGfun_nn x),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact Finset.sum_le_sum fun σ _ ↦ hGsig_le_sum σ x
  let G : Lp ℂ 2 μ := hG_memLp.toLp (fun x ↦ (Gfun x : ℂ))
  have hG_ae : ∀ᵐ x ∂μ, G x = (Gfun x : ℂ) := hG_memLp.coeFn_toLp
  have hG_nn : ∀ᵐ x ∂μ, 0 ≤ G x := hG_ae.mono fun x hx ↦ by
    rw [hx, Complex.nonneg_iff]; exact ⟨hGfun_nn x, rfl⟩
  have hG_eLp : eLpNorm (fun x ↦ ∑ σ : StrictChain ι,
        (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) 2 μ = eLpNorm G 2 μ := by
    refine eLpNorm_congr_eNorm_ae
      ((Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
        (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          (Lp.aestronglyMeasurable (g σ j)).eNorm.pow_const r').pow_const
            (1 / r')).aestronglyMeasurable)
      (Lp.aestronglyMeasurable G) ?_
    filter_upwards [hG_ae] with x hx
    rw [eNorm_eq_self, hx, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hGfun_nn x),
      ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hGsig_nn σ x]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le]
  -- Define Δ : Lp ℂ 2 μ and relate LHS eLpNorm to ‖Δ‖
  let Δ : Lp ℂ 2 μ := ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
    (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (g σ j)
  have hΔ_eLp : eLpNorm (fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        (ContinuousLinearMap.adjoint (T (σ.nodes j.succ).1) (g σ j) x -
          ContinuousLinearMap.adjoint (T (σ.nodes j.castSucc).1) (g σ j) x)) 2 μ =
      eLpNorm Δ 2 μ := by
    refine eLpNorm_congr_ae ?_
    have hall : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι, ∀ j : Fin σ.length,
        ((T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (g σ j) : α → ℂ) x =
          T (σ.nodes j.succ).1 (g σ j) x - T (σ.nodes j.castSucc).1 (g σ j) x :=
      ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr fun j ↦
        Lp.coeFn_sub (T (σ.nodes j.succ).1 (g σ j)) (T (σ.nodes j.castSucc).1 (g σ j))
    have hsum_inner : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι,
        (∑ j : Fin σ.length, (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (g σ j)) x =
          ∑ j : Fin σ.length, (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (g σ j) x :=
      ae_all_iff.mpr fun σ ↦ coeFn_finset_sum Finset.univ _
    filter_upwards [coeFn_finset_sum Finset.univ (fun σ : StrictChain ι ↦
        ∑ j : Fin σ.length, (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (g σ j)),
      hsum_inner, hall] with x hsum1 hsum2 hsub
    dsimp only [Δ]
    rw [hsum1]
    simp_rw [hadj_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hsum2 σ]
    exact Finset.sum_congr rfl fun j _ ↦ (hsub σ j).symm
  -- Dyadic amplitude shells and remainders
  let shellFun : ℕ → (σ : StrictChain ι) → Fin σ.length → α → ℂ := fun m σ j x ↦
    if (1 / 2 : ℝ) ^ (m + 1) * Gsig σ x < ‖g σ j x‖ ∧ ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ m * Gsig σ x
    then g σ j x else 0
  let tailFun : ℕ → (σ : StrictChain ι) → Fin σ.length → α → ℂ := fun M σ j x ↦
    if ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ M * Gsig σ x then g σ j x else 0
  have hshell_memLp : ∀ m σ j, MemLp (shellFun m σ j) 2 μ := fun m σ j ↦ by
    refine (Lp.memLp (g σ j)).of_le ?_ (Eventually.of_forall fun x ↦ by
      dsimp only [shellFun]; split_ifs <;> simp)
    have hset : MeasurableSet {x | (1 / 2 : ℝ) ^ (m + 1) * Gsig σ x < ‖g σ j x‖ ∧
        ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ m * Gsig σ x} :=
      (measurableSet_lt (measurable_const.mul (hGsig_meas σ))
        (Lp.stronglyMeasurable (g σ j)).norm.measurable).inter
        (measurableSet_le (Lp.stronglyMeasurable (g σ j)).norm.measurable
          (measurable_const.mul (hGsig_meas σ)))
    exact ((Lp.stronglyMeasurable (g σ j)).ite hset stronglyMeasurable_const).aestronglyMeasurable
  have htail_memLp : ∀ M σ j, MemLp (tailFun M σ j) 2 μ := fun M σ j ↦ by
    refine (Lp.memLp (g σ j)).of_le ?_ (Eventually.of_forall fun x ↦ by
      dsimp only [tailFun]; split_ifs <;> simp)
    have hset : MeasurableSet {x | ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ M * Gsig σ x} :=
      measurableSet_le (Lp.stronglyMeasurable (g σ j)).norm.measurable
        (measurable_const.mul (hGsig_meas σ))
    exact ((Lp.stronglyMeasurable (g σ j)).ite hset stronglyMeasurable_const).aestronglyMeasurable
  let gShell : ℕ → (σ : StrictChain ι) → Fin σ.length → Lp ℂ 2 μ :=
    fun m σ j ↦ (hshell_memLp m σ j).toLp (shellFun m σ j)
  let gTail : ℕ → (σ : StrictChain ι) → Fin σ.length → Lp ℂ 2 μ :=
    fun M σ j ↦ (htail_memLp M σ j).toLp (tailFun M σ j)
  have hgShell_ae : ∀ m σ j, ∀ᵐ x ∂μ, gShell m σ j x = shellFun m σ j x :=
    fun m σ j ↦ (hshell_memLp m σ j).coeFn_toLp
  have hgTail_ae : ∀ M σ j, ∀ᵐ x ∂μ, gTail M σ j x = tailFun M σ j x :=
    fun M σ j ↦ (htail_memLp M σ j).coeFn_toLp
  -- Exact finite-prefix decomposition: g = ∑_{m < M} gShell m + gTail M
  have hdecomp_pt : ∀ M σ j x,
      g σ j x = (∑ m ∈ Finset.range M, shellFun m σ j x) + tailFun M σ j x := by
    intro M σ j x
    induction M with
    | zero =>
      simp [tailFun, hnorm_le_Gsig σ j x]
    | succ M ih =>
      rw [Finset.sum_range_succ, add_assoc, ih]
      congr 1
      have hpow_le : (1 / 2 : ℝ) ^ (M + 1) * Gsig σ x ≤ (1 / 2 : ℝ) ^ M * Gsig σ x := by
        rw [pow_succ]; nlinarith [hGsig_nn σ x, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) M]
      dsimp only [shellFun, tailFun]
      by_cases h1 : ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ (M + 1) * Gsig σ x
      · have h2 : ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ M * Gsig σ x := h1.trans hpow_le
        simp only [h1, h2, not_lt_of_ge h1, false_and, ↓reduceIte, zero_add]
      · by_cases h2 : ‖g σ j x‖ ≤ (1 / 2 : ℝ) ^ M * Gsig σ x
        · simp only [h1, h2, lt_of_not_ge h1, true_and, ↓reduceIte, add_zero]
        · simp only [h1, h2, and_false, ↓reduceIte, add_zero]
  have hdecomp_Lp : ∀ M σ j,
      g σ j = (∑ m ∈ Finset.range M, gShell m σ j) + gTail M σ j := fun M σ j ↦ by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range M, gShell m σ j) (gTail M σ j),
      coeFn_finset_sum (Finset.range M) (fun m ↦ gShell m σ j),
      (Filter.eventually_all_finset (Finset.range M)).mpr fun m _ ↦ hgShell_ae m σ j,
      hgTail_ae M σ j] with x hadd hsum hs ht
    rw [hadd, Pi.add_apply, hsum, ht, Finset.sum_congr rfl fun m hm ↦ hs m hm]
    exact hdecomp_pt M σ j x
  -- Define Δ_m and prove ‖Δ_m‖ ≤ √33 * q^m * ‖G‖ via energy estimate
  let Δm : ℕ → Lp ℂ 2 μ := fun m ↦
    ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
      (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gShell m σ j)
  have hΔm_bound : ∀ m : ℕ, ‖Δm m‖ ≤ Real.sqrt 33 * q ^ m * ‖G‖ := fun m ↦ by
    let hm : ℤ → Lp ℂ 2 μ := fun k ↦
      ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1 then gShell m σ j else 0
    have hΔm_eq : Δm m = -∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k) := by
      let Fk : ℤ → (σ : StrictChain ι) → Fin σ.length → Lp ℂ 2 μ := fun k σ j ↦
        (T (k - 1) - T k) (if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1
          then gShell m σ j else 0)
      have hterm : ∀ σ : StrictChain ι, ∀ j : Fin σ.length,
          (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gShell m σ j) =
            -∑ k ∈ Finset.Icc (a + 1) b, Fk k σ j := fun σ j ↦ by
        have hlo : a ≤ (σ.nodes j.castSucc).1 := (Finset.mem_Icc.mp (σ.nodes j.castSucc).2).1
        have hhi : (σ.nodes j.succ).1 ≤ b := (Finset.mem_Icc.mp (σ.nodes j.succ).2).2
        have hlt : (σ.nodes j.castSucc).1 ≤ (σ.nodes j.succ).1 :=
          (σ.strictMono j.castSucc_lt_succ).le
        rw [← sub_op_eq_sum_ite_Icc T hlo hlt hhi (gShell m σ j), sub_apply, sub_apply, neg_sub]
      calc Δm m
          = ∑ σ : StrictChain ι, ∑ j : Fin σ.length, -∑ k ∈ Finset.Icc (a + 1) b, Fk k σ j :=
            Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm σ j
        _ = -∑ σ : StrictChain ι, ∑ j : Fin σ.length, ∑ k ∈ Finset.Icc (a + 1) b, Fk k σ j := by
            simp only [Finset.sum_neg_distrib]
        _ = -∑ σ : StrictChain ι, ∑ k ∈ Finset.Icc (a + 1) b, ∑ j : Fin σ.length, Fk k σ j := by
            congr 1; exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
        _ = -∑ k ∈ Finset.Icc (a + 1) b, ∑ σ : StrictChain ι, ∑ j : Fin σ.length, Fk k σ j := by
            congr 1; exact Finset.sum_comm
        _ = -∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k) := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hs : (T (k - 1) - T k) (hm k) =
                ∑ σ : StrictChain ι, ∑ j : Fin σ.length, Fk k σ j := by
              dsimp only [hm, Fk]; rw [map_sum]
              exact Finset.sum_congr rfl fun σ _ ↦ map_sum _ _ _
            exact hs.symm
    have hm_ae : ∀ k : ℤ, ∀ᵐ x ∂μ, hm k x =
        ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
          if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1 then shellFun m σ j x else 0 :=
      fun k ↦ by
        let term : (σ : StrictChain ι) → Fin σ.length → Lp ℂ 2 μ := fun σ j ↦
          if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1 then gShell m σ j else 0
        have hinner : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι,
            (∑ j : Fin σ.length, term σ j) x = ∑ j : Fin σ.length, (term σ j) x :=
          ae_all_iff.mpr fun σ ↦ coeFn_finset_sum Finset.univ (term σ)
        have hall : ∀ᵐ x ∂μ, ∀ σ : StrictChain ι, ∀ j : Fin σ.length,
            gShell m σ j x = shellFun m σ j x :=
          ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr fun j ↦ hgShell_ae m σ j
        filter_upwards [coeFn_finset_sum Finset.univ (fun σ ↦ ∑ j : Fin σ.length, term σ j),
          hinner, hall, Lp.coeFn_zero ℂ 2 μ] with x hs1 hs2 hg hz
        rw [show hm k x = (∑ σ : StrictChain ι, ∑ j : Fin σ.length, term σ j) x from rfl, hs1]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hs2 σ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term]; split_ifs <;> [exact hg σ j; exact hz]
    let Hm : Lp ℂ 2 μ := (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) • G
    have hHm_nn : ∀ᵐ x ∂μ, 0 ≤ Hm x := by
      filter_upwards [Lp.coeFn_smul (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) G, hG_ae] with x hs hGx
      rw [hs, Pi.smul_apply, smul_eq_mul, hGx, ← Complex.ofReal_mul, Complex.nonneg_iff]
      exact ⟨mul_nonneg (pow_nonneg (by positivity) m) (hGfun_nn x), rfl⟩
    have hHm_norm : ‖Hm‖ = (1 / 2 : ℝ) ^ m * ‖G‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) m)]
    have hdisj : ∀ (σ : StrictChain ι) (k : ℤ) (j₁ j₂ : Fin σ.length),
        ((σ.nodes j₁.castSucc).1 < k ∧ k ≤ (σ.nodes j₁.succ).1) →
        ((σ.nodes j₂.castSucc).1 < k ∧ k ≤ (σ.nodes j₂.succ).1) → j₁ = j₂ := by
      intro σ k j₁ j₂ h₁ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (σ.nodes j₁.succ).1 ≤ (σ.nodes j₂.castSucc).1 :=
          σ.strictMono.monotone (show j₁.succ ≤ j₂.castSucc by exact hlt)
        omega
      · have hle : (σ.nodes j₂.succ).1 ≤ (σ.nodes j₁.castSucc).1 :=
          σ.strictMono.monotone (show j₂.succ ≤ j₁.castSucc by exact hgt)
        omega
    have hhm_bound : ∀ k ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖hm k x‖ ≤ (Hm x).re := fun k _ ↦ by
      filter_upwards [hm_ae k, Lp.coeFn_smul (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) G, hG_ae]
        with x hmk hs hGx
      rw [hmk, hs, Pi.smul_apply, smul_eq_mul, hGx, ← Complex.ofReal_mul, Complex.ofReal_re]
      calc ‖∑ σ : StrictChain ι, ∑ j : Fin σ.length,
              if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1
              then shellFun m σ j x else 0‖
          ≤ ∑ σ : StrictChain ι, ‖∑ j : Fin σ.length,
              if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1
              then shellFun m σ j x else 0‖ := norm_sum_le _ _
        _ ≤ ∑ σ : StrictChain ι, (1 / 2 : ℝ) ^ m * Gsig σ x :=
            Finset.sum_le_sum fun σ _ ↦ norm_sum_disjoint_ite_le (hdisj σ k)
              (fun j ↦ shellFun m σ j x) (mul_nonneg (pow_nonneg (by positivity) m) (hGsig_nn σ x))
              fun j ↦ by
                dsimp only [shellFun]; split_ifs with hcond
                · exact hcond.2
                · simp [hGsig_nn σ x]
        _ = (1 / 2 : ℝ) ^ m * Gfun x := (Finset.mul_sum _ _ _).symm
    -- Bound ‖W_m‖ where W_m = ∑ k ∈ Ico (a+1) b, normLpPositiveOperator (hm (k+1) - hm k)
    set Wm : Lp ℂ 2 μ := ∑ k ∈ Finset.Ico (a + 1) b, normLpPositiveOperator (hm (k + 1) - hm k)
    have hWm_norm : ‖Wm‖ ≤ (2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1)) * ‖G‖ := by
      have hshell_sum : ∀ σ x, ∑ j : Fin σ.length, ‖shellFun m σ j x‖ ≤
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) * Gsig σ x := fun σ x ↦ by
        rcases eq_or_lt_of_le (hGsig_nn σ x) with hG0 | hGpos
        · have h0' : ∀ j, shellFun m σ j x = 0 := fun j ↦ by
            dsimp only [shellFun]; split_ifs with hc
            · have : ‖g σ j x‖ ≤ 0 := by simpa [← hG0] using hc.2
              exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
            · rfl
          simp [h0', ← hG0]
        · have hbase_pos : 0 < (1 / 2 : ℝ) ^ (m + 1) * Gsig σ x :=
            mul_pos (pow_pos (by positivity) _) hGpos
          have hstep : ∀ j : Fin σ.length,
              ‖shellFun m σ j x‖ * ((1 / 2 : ℝ) ^ (m + 1) * Gsig σ x) ^ (r' - 1) ≤
                ‖g σ j x‖ ^ r' := fun j ↦ by
            dsimp only [shellFun]; split_ifs with hc
            · have hpos_g : 0 < ‖g σ j x‖ := hbase_pos.trans hc.1
              calc ‖g σ j x‖ * ((1 / 2 : ℝ) ^ (m + 1) * Gsig σ x) ^ (r' - 1)
                  ≤ ‖g σ j x‖ * ‖g σ j x‖ ^ (r' - 1) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hbase_pos.le hc.1.le (by linarith)) (norm_nonneg _)
                _ = ‖g σ j x‖ ^ r' := by
                    rw [← Real.rpow_one_add' hpos_g.le (by linarith : (1 : ℝ) + (r' - 1) ≠ 0)]
                    ring_nf
            · simp [Real.rpow_nonneg (norm_nonneg _) _]
          have hsum_ineq : (∑ j : Fin σ.length, ‖shellFun m σ j x‖) *
              ((1 / 2 : ℝ) ^ (m + 1) * Gsig σ x) ^ (r' - 1) ≤ Gsig σ x ^ r' := by
            rw [Finset.sum_mul]
            calc ∑ j : Fin σ.length,
                    ‖shellFun m σ j x‖ * ((1 / 2 : ℝ) ^ (m + 1) * Gsig σ x) ^ (r' - 1)
                ≤ ∑ j : Fin σ.length, ‖g σ j x‖ ^ r' := Finset.sum_le_sum fun j _ ↦ hstep j
              _ = Gsig σ x ^ r' := by
                  dsimp only [Gsig]
                  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                    Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hr'_pos.ne',
                    Real.rpow_one]
          have hfac : ((1 / 2 : ℝ) ^ (m + 1) * Gsig σ x) ^ (r' - 1) =
              ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)))⁻¹ * Gsig σ x ^ (r' - 1) := by
            rw [Real.mul_rpow (pow_nonneg (by positivity) _) hGpos.le,
              one_div, inv_pow, Real.inv_rpow (pow_nonneg zero_le_two _),
              ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul zero_le_two]
          rw [hfac] at hsum_ineq
          have hGr' : Gsig σ x ^ r' = Gsig σ x * Gsig σ x ^ (r' - 1) := by
            rw [← Real.rpow_one_add' hGpos.le (by linarith : (1 : ℝ) + (r' - 1) ≠ 0)]; ring_nf
          rw [hGr'] at hsum_ineq
          have hGpow_pos : 0 < Gsig σ x ^ (r' - 1) := Real.rpow_pos_of_pos hGpos _
          have h2pow_pos : 0 < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) :=
            Real.rpow_pos_of_pos zero_lt_two _
          have hcancel : (∑ j : Fin σ.length, ‖shellFun m σ j x‖) *
              ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)))⁻¹ ≤ Gsig σ x := by
            nlinarith
          calc ∑ j : Fin σ.length, ‖shellFun m σ j x‖
              = (∑ j : Fin σ.length, ‖shellFun m σ j x‖) *
                  ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)))⁻¹ *
                  (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) := by
                rw [mul_assoc, inv_mul_cancel₀ h2pow_pos.ne', mul_one]
            _ ≤ Gsig σ x * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) :=
                mul_le_mul_of_nonneg_right hcancel h2pow_pos.le
            _ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) * Gsig σ x := mul_comm _ _
      set cW : ℝ := (2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1))
      have hcW_nn : 0 ≤ cW := by positivity
      have hWm_ae : ∀ᵐ x ∂μ, ‖Wm x‖ ≤ ‖((cW : ℂ) • G) x‖ := by
        filter_upwards [coeFn_finset_sum (Finset.Ico (a + 1) b)
            (fun k ↦ normLpPositiveOperator (hm (k + 1) - hm k)),
          (Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦
            coeFn_normLp_positive_operator (hm (k + 1) - hm k),
          (Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦
            Lp.coeFn_sub (hm (k + 1)) (hm k),
          (Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦ hm_ae k,
          (Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦ hm_ae (k + 1),
          Lp.coeFn_smul (cW : ℂ) G, hG_ae] with x hsum hn hsub hmk hmk1 hsm hGx
        have hW_val : Wm x = ((∑ k ∈ Finset.Ico (a + 1) b, ‖hm (k + 1) x - hm k x‖ : ℝ) : ℂ) := by
          rw [hsum, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hn k hk, hsub k hk, Pi.sub_apply]
        rw [hW_val, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          hsm, Pi.smul_apply, smul_eq_mul, hGx, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hcW_nn (hGfun_nn x))]
        calc ∑ k ∈ Finset.Ico (a + 1) b, ‖hm (k + 1) x - hm k x‖
            ≤ ∑ k ∈ Finset.Ico (a + 1) b, ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
                ‖(if (σ.nodes j.castSucc).1 < k + 1 ∧ k + 1 ≤ (σ.nodes j.succ).1
                    then shellFun m σ j x else 0) -
                 (if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1
                    then shellFun m σ j x else 0)‖ := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [hmk1 k hk, hmk k hk, ← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
              rw [← Finset.sum_sub_distrib]
              exact norm_sum_le _ _
          _ = ∑ σ : StrictChain ι, ∑ j : Fin σ.length, ∑ k ∈ Finset.Ico (a + 1) b,
                ‖(if (σ.nodes j.castSucc).1 < k + 1 ∧ k + 1 ≤ (σ.nodes j.succ).1
                    then shellFun m σ j x else 0) -
                 (if (σ.nodes j.castSucc).1 < k ∧ k ≤ (σ.nodes j.succ).1
                    then shellFun m σ j x else 0)‖ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
          _ ≤ ∑ σ : StrictChain ι, ∑ j : Fin σ.length, 2 * ‖shellFun m σ j x‖ :=
              Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun j _ ↦
                sum_norm_ite_interval_sub_le _ (σ.strictMono j.castSucc_lt_succ) _
          _ = 2 * ∑ σ : StrictChain ι, ∑ j : Fin σ.length, ‖shellFun m σ j x‖ := by
              simp_rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ σ : StrictChain ι,
                (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r' - 1)) * Gsig σ x :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hshell_sum σ x) zero_le_two
          _ = cW * Gfun x := by
              rw [← Finset.mul_sum, ← mul_assoc]
              congr 1
              dsimp only [cW]
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                Real.rpow_add zero_lt_two, mul_comm ((2 : ℝ) ^ ((m : ℝ) * (r' - 1))),
                ← mul_assoc, ← Real.rpow_one_add' zero_le_two
                  (by linarith : (1 : ℝ) + (r' - 1) ≠ 0)]
              ring_nf
      calc ‖Wm‖ = (eLpNorm Wm 2 μ).toReal := Lp.norm_def Wm
        _ ≤ (eLpNorm ((cW : ℂ) • G) 2 μ).toReal :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hWm_ae)
        _ = ‖(cW : ℂ) • G‖ := (Lp.norm_def _).symm
        _ = cW * ‖G‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcW_nn]
    -- Apply energy bound
    have henergy := norm_sum_diff_sq_le_energy h0 hmono h1 hpos a b hm hHm_nn hhm_bound
    rw [show ‖Δm m‖ = ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k)‖ by
        rw [hΔm_eq, norm_neg]]
    have hpow_m : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by
      have h1' : ((1 / 2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (-(2 * (m : ℝ))) := by
        rw [← pow_mul, one_div, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg zero_le_two, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
      rw [h1']
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hr'_pos])
    have hprod_m : 4 * ((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1))) ≤
        32 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by
      have h2m : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      have hcomb : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (r' - 1)) =
          (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by
        rw [h2m, ← Real.rpow_add zero_lt_two]; congr 1; ring
      have hr'le : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hr'_lt2.le
      calc 4 * ((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1)))
          = 4 * (2 : ℝ) ^ r' * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (r' - 1))) := by ring
        _ = 4 * (2 : ℝ) ^ r' * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by rw [hcomb]
        _ ≤ 4 * (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by
            gcongr
        _ ≤ 32 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) := by
            have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
            rw [this]
            nlinarith [Real.rpow_pos_of_pos zero_lt_two (-(m : ℝ) * (2 - r'))]
    have hsq_bound : ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k)‖ ^ 2 ≤
        33 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) * ‖G‖ ^ 2 := by
      calc ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k)‖ ^ 2
          ≤ ‖Hm‖ ^ 2 + 4 * ‖Hm‖ * ‖Wm‖ := henergy
        _ ≤ ((1 / 2 : ℝ) ^ m * ‖G‖) ^ 2 +
              4 * ((1 / 2 : ℝ) ^ m * ‖G‖) *
                ((2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1)) * ‖G‖) := by
            rw [hHm_norm]
            gcongr
        _ = (((1 / 2 : ℝ) ^ m) ^ 2 +
              4 * ((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ r' * (2 : ℝ) ^ ((m : ℝ) * (r' - 1)))) *
              ‖G‖ ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ (-(m : ℝ) * (2 - r')) +
              32 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r'))) * ‖G‖ ^ 2 := by
            gcongr
        _ = 33 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) * ‖G‖ ^ 2 := by ring
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ (-(m : ℝ) * (2 - r'))) = q ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
        show q ^ m = (2 : ℝ) ^ ((-(r - 2) / (2 * (r - 1))) * (m : ℝ)) by
          dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]]
      congr 1
      rw [← hexp_eq]
      ring
    calc ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k)‖
        = Real.sqrt (‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (hm k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (33 * (2 : ℝ) ^ (-(m : ℝ) * (2 - r')) * ‖G‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt 33 * q ^ m * ‖G‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqrt_pow,
            Real.sqrt_sq (norm_nonneg _)]
  -- Tail norm bound and finite-prefix limit M → ∞
  set Ktail : ℝ := ∑ σ : StrictChain ι, ∑ _j : Fin σ.length, (2 : ℝ)
  have hKtail_nn : 0 ≤ Ktail := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_two
  have hΔ_prefix : ∀ M : ℕ, ‖Δ‖ ≤ C * ‖G‖ + Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := fun M ↦ by
    let Δtail : Lp ℂ 2 μ := ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
      (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gTail M σ j)
    have hsplit : Δ = (∑ m ∈ Finset.range M, Δm m) + Δtail := by
      have h1' : Δ = ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
          ((∑ m ∈ Finset.range M,
              (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gShell m σ j)) +
            (T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gTail M σ j)) :=
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          conv_lhs => rw [hdecomp_Lp M σ j]
          rw [map_add, map_sum]
      rw [h1']
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
    have htail_each : ∀ σ j, ‖gTail M σ j‖ ≤ (1 / 2 : ℝ) ^ M * ‖G‖ := fun σ j ↦ by
      have hae : ∀ᵐ x ∂μ, ‖gTail M σ j x‖ ≤ ‖((((1 / 2 : ℝ) ^ M : ℝ) : ℂ) • G) x‖ := by
        filter_upwards [hgTail_ae M σ j, Lp.coeFn_smul (((1 / 2 : ℝ) ^ M : ℝ) : ℂ) G, hG_ae]
          with x ht hsm hGx
        rw [ht, hsm, Pi.smul_apply, smul_eq_mul, hGx, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) M) (hGfun_nn x))]
        have hle_G : Gsig σ x ≤ Gfun x :=
          Finset.single_le_sum (f := fun σ' ↦ Gsig σ' x) (fun σ' _ ↦ hGsig_nn σ' x)
            (Finset.mem_univ σ)
        dsimp only [tailFun]; split_ifs with hc
        · exact hc.trans (mul_le_mul_of_nonneg_left hle_G (pow_nonneg (by positivity) M))
        · simp [hGfun_nn x]
      calc ‖gTail M σ j‖ = (eLpNorm (gTail M σ j) 2 μ).toReal := Lp.norm_def _
        _ ≤ (eLpNorm ((((1 / 2 : ℝ) ^ M : ℝ) : ℂ) • G) 2 μ).toReal :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)
        _ = ‖(((1 / 2 : ℝ) ^ M : ℝ) : ℂ) • G‖ := (Lp.norm_def _).symm
        _ = (1 / 2 : ℝ) ^ M * ‖G‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) M)]
    have hΔtail_le : ‖Δtail‖ ≤ Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := by
      calc ‖Δtail‖
          ≤ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
              ‖(T (σ.nodes j.succ).1 - T (σ.nodes j.castSucc).1) (gTail M σ j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ σ : StrictChain ι, ∑ j : Fin σ.length, 2 * ((1 / 2 : ℝ) ^ M * ‖G‖) := by
            refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [sub_apply]
            have hT1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
              (h0 (σ.nodes j.succ).1)).norm_apply_le_of_le_one
              (h1 (σ.nodes j.succ).1) (gTail M σ j)
            have hT2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
              (h0 (σ.nodes j.castSucc).1)).norm_apply_le_of_le_one
              (h1 (σ.nodes j.castSucc).1) (gTail M σ j)
            calc ‖T (σ.nodes j.succ).1 (gTail M σ j) - T (σ.nodes j.castSucc).1 (gTail M σ j)‖
                ≤ ‖T (σ.nodes j.succ).1 (gTail M σ j)‖ +
                    ‖T (σ.nodes j.castSucc).1 (gTail M σ j)‖ := norm_sub_le _ _
              _ ≤ ‖gTail M σ j‖ + ‖gTail M σ j‖ := add_le_add hT1 hT2
              _ = 2 * ‖gTail M σ j‖ := by ring
              _ ≤ 2 * ((1 / 2 : ℝ) ^ M * ‖G‖) :=
                  mul_le_mul_of_nonneg_left (htail_each σ j) zero_le_two
        _ = Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := by
            simp_rw [← Finset.sum_mul, mul_assoc]; rfl
    have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq hq_lt1.ne, show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
        rw [← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]]
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le M))
        (inv_nonneg.mpr h1q_pos.le)).trans_eq (one_mul _)
    calc ‖Δ‖
        ≤ ‖∑ m ∈ Finset.range M, Δm m‖ + ‖Δtail‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (∑ m ∈ Finset.range M, ‖Δm m‖) + Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ :=
          add_le_add (norm_sum_le _ _) hΔtail_le
      _ ≤ (∑ m ∈ Finset.range M, Real.sqrt 33 * q ^ m * ‖G‖) +
            Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := by
          gcongr with m _
          exact hΔm_bound m
      _ = Real.sqrt 33 * (∑ m ∈ Finset.range M, q ^ m) * ‖G‖ +
            Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C * ‖G‖ + Ktail * (1 / 2 : ℝ) ^ M * ‖G‖ := by
          dsimp only [C]
          gcongr
  have hΔ_le : ‖Δ‖ ≤ C * ‖G‖ := by
    have htend : Tendsto (fun M : ℕ ↦ C * ‖G‖ + Ktail * (1 / 2 : ℝ) ^ M * ‖G‖)
        atTop (𝓝 (C * ‖G‖)) := by
      simpa using (tendsto_const_nhds (x := C * ‖G‖)).add
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul Ktail).mul_const ‖G‖)
    exact ge_of_tendsto htend (Eventually.of_forall hΔ_prefix)
  rw [hΔ_eLp, hG_eLp, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Δ),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def Δ, ← Lp.norm_def G,
    ← ENNReal.ofReal_mul hC_nn]
  exact ENNReal.ofReal_le_ofReal hΔ_le

/-- Finite-interval `r`-variational inequality on `Lp ℂ 2 μ` (`r > 2`) for an antitone sequence
`0 ≤ T (n + 1) ≤ T n ≤ 1` of positivity-preserving operators on a `σ`-finite measure space. -/
theorem eLpNorm_eRVariation_Icc_le [SigmaFinite μ] {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (a b : ℤ) {r : ℝ} (hr : 2 < r) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ eRVariation (Set.Icc a b) r (fun n ↦ T n f x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) *
        eLpNorm f 2 μ := by
  simp_rw [eRVariation_Icc_eq_subtype a b r]
  exact eLpNorm_eRVariation_op_le_of_sum_adjoint_two_le (holderConjugate_of_two_lt hr)
    (fun i : Finset.Icc a b ↦ T i.1) (dual_variation_sum_le h0 hmono h1 hpos a b hr) f

/-- **Abstract Hilbert-space $r$-variational inequality** (`r > 2`): for a `σ`-finite measure space
`μ` and an antitone sequence `0 ≤ T (n + 1) ≤ T n ≤ 1` of positivity-preserving operators on
`Lp ℂ 2 μ`,
`‖V^r(T_n f : n ∈ ℤ)‖_{L²(μ)} ≤ √33 · (1 - 2^{-(r - 2) / (2 (r - 1))})⁻¹ · ‖f‖_{L²(μ)}`. -/
theorem eLpNorm_eRVariation_int_le [SigmaFinite μ] {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    {r : ℝ} (hr : 2 < r) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ eRVariation (Set.univ : Set ℤ) r (fun n ↦ T n f x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) *
        eLpNorm f 2 μ := by
  have hr_pos : 0 < r := by linarith
  simp_rw [eRVariation_univ_int_eq_iSup_Icc hr_pos]
  refine eLpNorm_two_iSup_nat_le
    (fun N x ↦ eRVariation (Set.Icc (-(N : ℤ)) (N : ℤ)) r (fun n ↦ T n f x)) _
    (fun N ↦ aemeasurable_eRVariation (Set.to_countable _) hr_pos (fun n x ↦ T n f x)
      (fun n _ ↦ Lp.aestronglyMeasurable (T n f)))
    (fun x N₁ N₂ hN ↦ eRVariation_mono (Set.Icc_subset_Icc (by omega) (by omega)) hr_pos.le _)
    (fun N ↦ eLpNorm_eRVariation_Icc_le h0 hmono h1 hpos (-(N : ℤ)) (N : ℤ) hr f)

end VariationalInequality

/-! ### Step 5: Abstract $\lambda$-jump inequality on `Lp ℂ 2 μ` -/

section JumpInequality

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma weighted_jump_bound_Icc {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal K * eLpNorm g ⊤ μ)
    (a b : ℤ) (f : Lp ℂ 2 μ) {lam : ℝ} (hlam : 0 < lam)
    (w : JumpChain (Finset.Icc a b) → α → ℝ)
    (hw : IsAdmissibleJumpWeight (fun i : Finset.Icc a b ↦ fun x ↦ T i.1 f x) lam w) :
    ENNReal.ofReal lam *
        eLpNorm (fun x ↦ Real.sqrt (∑ π : JumpChain (Finset.Icc a b), (π.length : ℝ) * w π x))
          2 μ ≤
      ENNReal.ofReal (Real.sqrt (1 + 4 * K)) * eLpNorm f 2 μ := by
  let ι := Finset.Icc a b
  let F : ι → α → ℂ := fun i x ↦ T i.1 f x
  let bRaw : (π : JumpChain ι) → Fin π.length → α → ℂ :=
    fun π j x ↦ T (π.lo j).1 f x - T (π.hi j).1 f x
  have hbRaw_meas : ∀ π j, StronglyMeasurable (bRaw π j) :=
    fun π j ↦ (Lp.stronglyMeasurable (T (π.lo j).1 f)).sub (Lp.stronglyMeasurable (T (π.hi j).1 f))
  have hbRaw_memLp : ∀ π j, MemLp (bRaw π j) 2 μ :=
    fun π j ↦ (Lp.memLp (T (π.lo j).1 f)).sub (Lp.memLp (T (π.hi j).1 f))
  have hbRaw_ae : ∀ π j, ∀ᵐ x ∂μ,
      bRaw π j x = ((T (π.lo j).1 - T (π.hi j).1) f : α → ℂ) x := fun π j ↦
    (Lp.coeFn_sub (T (π.lo j).1 f) (T (π.hi j).1 f)).symm
  have hw_le_one : ∀ π x, w π x ≤ 1 := fun π x ↦
    (Finset.single_le_sum (f := fun π' ↦ w π' x) (fun π' _ ↦ hw.2.1 π' x)
      (Finset.mem_univ π)).trans (hw.2.2.2 x)
  have hmem_norm_gt : ∀ π j x, x ∈ jumpChainSet F lam π → lam < ‖bRaw π j x‖ := fun π j x hx ↦ by
    have hlt := (mem_jumpChainSet_iff F lam π x).mp hx j
    rw [eDist_eq_eNorm_sub, ← ofReal_norm] at hlt
    have hpos : 0 < ‖F (π.hi j) x - F (π.lo j) x‖ :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hlam).trans hlt)
    rw [ENNReal.ofReal_lt_ofReal_iff hpos, norm_sub_rev] at hlt
    exact hlt
  have hw_le_sq : ∀ π j x, w π x ≤ lam⁻¹ ^ 2 * ‖bRaw π j x‖ ^ 2 := fun π j x ↦ by
    by_cases hx : x ∈ jumpChainSet F lam π
    · have hgt : lam < ‖bRaw π j x‖ := hmem_norm_gt π j x hx
      have h1' : 1 ≤ lam⁻¹ * ‖bRaw π j x‖ := by
        rw [← inv_mul_cancel₀ hlam.ne']
        exact mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hlam.le)
      calc w π x ≤ 1 := hw_le_one π x
        _ ≤ (lam⁻¹ * ‖bRaw π j x‖) ^ 2 := by nlinarith
        _ = lam⁻¹ ^ 2 * ‖bRaw π j x‖ ^ 2 := by ring
    · rw [hw.2.2.1 π x hx]; positivity
  have hw_int : ∀ π, Integrable (w π) μ := fun π ↦ by
    let j0 : Fin π.length := ⟨0, π.length_pos⟩
    have hsq_int : Integrable (fun x ↦ ‖bRaw π j0 x‖ ^ 2) μ := by
      refine (L2.integrable_inner (𝕜 := ℂ) ((T (π.lo j0).1 - T (π.hi j0).1) f)
          ((T (π.lo j0).1 - T (π.hi j0).1) f)).re.congr ?_
      filter_upwards [hbRaw_ae π j0] with x hx
      rw [hx, inner_self_eq_norm_sq]
    exact (hsq_int.const_mul (lam⁻¹ ^ 2)).mono' (hw.1 π).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hw.2.1 π x)]; exact hw_le_sq π j0 x)
  let Sw : α → ℝ := fun x ↦ ∑ π : JumpChain ι, (π.length : ℝ) * w π x
  have hSw_nn : ∀ x, 0 ≤ Sw x := fun x ↦
    Finset.sum_nonneg fun π _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw.2.1 π x)
  have hSw_meas : Measurable Sw :=
    Finset.measurable_fun_sum Finset.univ fun π _ ↦ measurable_const.mul (hw.1 π)
  have hSw_int : Integrable Sw μ :=
    integrable_finsetSum Finset.univ fun π _ ↦ (hw_int π).const_mul (π.length : ℝ)
  set Lw : ℝ := ∫ x, Sw x ∂μ
  have hLw_nn : 0 ≤ Lw := integral_nonneg hSw_nn
  -- Define g_raw and lift to Lp ℂ 2 μ
  let gRaw : (π : JumpChain ι) → Fin π.length → α → ℂ := fun π j x ↦
    if bRaw π j x = 0 then 0 else ((w π x / ‖bRaw π j x‖ : ℝ) : ℂ) * bRaw π j x
  have hgRaw_norm : ∀ π j x, ‖gRaw π j x‖ = w π x := fun π j x ↦ by
    by_cases hx : x ∈ jumpChainSet F lam π
    · have hb_pos : 0 < ‖bRaw π j x‖ := hlam.trans (hmem_norm_gt π j x hx)
      have hb_ne : bRaw π j x ≠ 0 := norm_pos_iff.mp hb_pos
      simp only [gRaw, hb_ne, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hw.2.1 π x) hb_pos.le),
        div_mul_cancel₀ _ hb_pos.ne']
    · have hw0 : w π x = 0 := hw.2.2.1 π x hx
      dsimp only [gRaw]; split_ifs <;> simp [hw0]
  have hgRaw_inner : ∀ π j x,
      RCLike.re ⟪gRaw π j x, bRaw π j x⟫_ℂ = w π x * ‖bRaw π j x‖ := fun π j x ↦ by
    by_cases hx : x ∈ jumpChainSet F lam π
    · have hb_pos : 0 < ‖bRaw π j x‖ := hlam.trans (hmem_norm_gt π j x hx)
      have hb_ne : bRaw π j x ≠ 0 := norm_pos_iff.mp hb_pos
      simp only [gRaw, hb_ne, ↓reduceIte, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hmul : ((w π x / ‖bRaw π j x‖ : ℝ) : ℂ) * starRingEnd ℂ (bRaw π j x) * bRaw π j x =
          ((w π x * ‖bRaw π j x‖ : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1; field_simp
      rw [mul_comm (bRaw π j x), hmul]; exact Complex.ofReal_re _
    · have hw0 : w π x = 0 := hw.2.2.1 π x hx
      dsimp only [gRaw]; split_ifs <;> simp [hw0]
  have hgRaw_memLp : ∀ π j, MemLp (gRaw π j) 2 μ := fun π j ↦ by
    have hsm : StronglyMeasurable (gRaw π j) :=
      StronglyMeasurable.ite (measurableSet_eq_fun (hbRaw_meas π j).measurable measurable_const)
        stronglyMeasurable_const
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          ((hw.1 π).div (hbRaw_meas π j).norm.measurable).stronglyMeasurable).mul (hbRaw_meas π j))
    refine ((hbRaw_memLp π j).const_mul ((lam⁻¹ : ℝ) : ℂ)).of_le hsm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [hgRaw_norm π j x, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
    by_cases hx : x ∈ jumpChainSet F lam π
    · have hgt : lam < ‖bRaw π j x‖ := hmem_norm_gt π j x hx
      calc w π x ≤ 1 := hw_le_one π x
        _ = lam⁻¹ * lam := (inv_mul_cancel₀ hlam.ne').symm
        _ ≤ lam⁻¹ * ‖bRaw π j x‖ := mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hlam.le)
    · rw [hw.2.2.1 π x hx]; positivity
  let gLp : (π : JumpChain ι) → Fin π.length → Lp ℂ 2 μ :=
    fun π j ↦ (hgRaw_memLp π j).toLp (gRaw π j)
  have hgLp_ae : ∀ π j, ∀ᵐ x ∂μ, gLp π j x = gRaw π j x := fun π j ↦ (hgRaw_memLp π j).coeFn_toLp
  -- Define h k on ℤ
  let h : ℤ → Lp ℂ 2 μ := fun k ↦
    ∑ π : JumpChain ι, ∑ j : Fin π.length,
      if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0
  have hh_ae : ∀ k : ℤ, ∀ᵐ x ∂μ, h k x =
      ∑ π : JumpChain ι, ∑ j : Fin π.length,
        if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gRaw π j x else 0 := fun k ↦ by
    let term : (π : JumpChain ι) → Fin π.length → Lp ℂ 2 μ := fun π j ↦
      if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0
    have hinner : ∀ᵐ x ∂μ, ∀ π : JumpChain ι,
        (∑ j : Fin π.length, term π j) x = ∑ j : Fin π.length, (term π j) x :=
      ae_all_iff.mpr fun π ↦ coeFn_finset_sum Finset.univ (term π)
    have hall : ∀ᵐ x ∂μ, ∀ π : JumpChain ι, ∀ j : Fin π.length, gLp π j x = gRaw π j x :=
      ae_all_iff.mpr fun π ↦ ae_all_iff.mpr fun j ↦ hgLp_ae π j
    filter_upwards [coeFn_finset_sum Finset.univ (fun π ↦ ∑ j : Fin π.length, term π j),
      hinner, hall, Lp.coeFn_zero ℂ 2 μ] with x hs1 hs2 hg hz
    rw [show h k x = (∑ π : JumpChain ι, ∑ j : Fin π.length, term π j) x from rfl, hs1]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hs2 π]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]; split_ifs <;> [exact hg π j; exact hz]
  -- Pairing inequality: lam * Lw ≤ ‖∑ D_k h_k‖ * ‖f‖
  have htele_op : ∑ π : JumpChain ι, ∑ j : Fin π.length,
        (T (π.lo j).1 - T (π.hi j).1) (gLp π j) =
      ∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k) := by
    calc ∑ π : JumpChain ι, ∑ j : Fin π.length, (T (π.lo j).1 - T (π.hi j).1) (gLp π j)
        = ∑ π : JumpChain ι, ∑ j : Fin π.length, ∑ k ∈ Finset.Icc (a + 1) b,
            (T (k - 1) - T k) (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0) :=
          Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun j _ ↦
            sub_op_eq_sum_ite_Icc T (Finset.mem_Icc.mp (π.lo j).2).1
              (π.lo_lt_hi j).le (Finset.mem_Icc.mp (π.hi j).2).2 (gLp π j)
      _ = ∑ π : JumpChain ι, ∑ k ∈ Finset.Icc (a + 1) b, ∑ j : Fin π.length,
            (T (k - 1) - T k) (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc (a + 1) b, ∑ π : JumpChain ι, ∑ j : Fin π.length,
            (T (k - 1) - T k) (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hs : (T (k - 1) - T k) (h k) = ∑ π : JumpChain ι, ∑ j : Fin π.length,
              (T (k - 1) - T k) (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gLp π j else 0) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
          exact hs.symm
  have hpair : lam * Lw ≤ ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ * ‖f‖ := by
    have hinner_eq : ∀ π j,
        ∫ x, w π x * ‖bRaw π j x‖ ∂μ =
          RCLike.re ⟪(T (π.lo j).1 - T (π.hi j).1) (gLp π j), f⟫_ℂ := fun π j ↦ by
      have hsym : ⟪gLp π j, (T (π.lo j).1 - T (π.hi j).1) f⟫_ℂ =
          ⟪(T (π.lo j).1 - T (π.hi j).1) (gLp π j), f⟫_ℂ := by
        have hsa1 :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 (π.lo j).1)).inner_left_eq_inner_right
        have hsa2 :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 (π.hi j).1)).inner_left_eq_inner_right
        simp only [sub_apply, inner_sub_left, inner_sub_right,
          hsa1 (gLp π j) f, hsa2 (gLp π j) f]
      rw [← hsym, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [hgLp_ae π j, hbRaw_ae π j] with x hg hb
      rw [hg, ← hb, hgRaw_inner π j x]
    have hterm_int : ∀ π j, Integrable (fun x ↦ w π x * ‖bRaw π j x‖) μ := fun π j ↦
      (L2.integrable_inner (𝕜 := ℂ) (gLp π j) ((T (π.lo j).1 - T (π.hi j).1) f)).re.congr <| by
        filter_upwards [hgLp_ae π j, hbRaw_ae π j] with x hg hb
        rw [hg, ← hb, hgRaw_inner π j x]
    have hlam_le : lam * Lw ≤
        ∑ π : JumpChain ι, ∑ j : Fin π.length, ∫ x, w π x * ‖bRaw π j x‖ ∂μ := by
      rw [← integral_const_mul]
      calc ∫ x, lam * Sw x ∂μ
          ≤ ∫ x, ∑ π : JumpChain ι, ∑ j : Fin π.length, w π x * ‖bRaw π j x‖ ∂μ := by
            refine integral_mono (hSw_int.const_mul lam)
              (integrable_finsetSum Finset.univ fun π _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦ hterm_int π j) fun x ↦ ?_
            dsimp only [Sw]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun π _ ↦ ?_
            rw [show lam * ((π.length : ℝ) * w π x) = ∑ _j : Fin π.length, lam * w π x by
              simp [Finset.sum_const, nsmul_eq_mul]; ring]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hx : x ∈ jumpChainSet F lam π
            · exact (mul_comm lam (w π x)).le.trans
                (mul_le_mul_of_nonneg_left (hmem_norm_gt π j x hx).le (hw.2.1 π x))
            · rw [hw.2.2.1 π x hx]; simp
        _ = ∑ π : JumpChain ι, ∑ j : Fin π.length, ∫ x, w π x * ‖bRaw π j x‖ ∂μ := by
            rw [integral_finsetSum Finset.univ fun π _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hterm_int π j]
            exact Finset.sum_congr rfl fun π _ ↦
              integral_finsetSum Finset.univ fun j _ ↦ hterm_int π j
    calc lam * Lw
        ≤ ∑ π : JumpChain ι, ∑ j : Fin π.length,
            RCLike.re ⟪(T (π.lo j).1 - T (π.hi j).1) (gLp π j), f⟫_ℂ := by
          simpa only [hinner_eq] using hlam_le
      _ = RCLike.re ⟪∑ π : JumpChain ι, ∑ j : Fin π.length,
            (T (π.lo j).1 - T (π.hi j).1) (gLp π j), f⟫_ℂ := by
          simp_rw [sum_inner, map_sum]
      _ = RCLike.re ⟪∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k), f⟫_ℂ := by
          rw [htele_op]
      _ ≤ ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ * ‖f‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  -- Disjointness of jump intervals for fixed π
  have hdisj : ∀ (π : JumpChain ι) (k : ℤ) (j₁ j₂ : Fin π.length),
      ((π.lo j₁).1 < k ∧ k ≤ (π.hi j₁).1) →
      ((π.lo j₂).1 < k ∧ k ≤ (π.hi j₂).1) → j₁ = j₂ := by
    intro π k j₁ j₂ h₁ h₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (π.hi j₁).1 ≤ (π.lo j₂).1 := π.hi_le_lo j₁ j₂ hlt
      omega
    · have hle : (π.hi j₂).1 ≤ (π.lo j₁).1 := π.hi_le_lo j₂ j₁ hgt
      omega
  -- Pointwise bound ‖h k x‖ ≤ ∑ π, w π x ≤ 1
  have hh_le_sum : ∀ k : ℤ, ∀ᵐ x ∂μ, ‖h k x‖ ≤ ∑ π : JumpChain ι, w π x := fun k ↦ by
    filter_upwards [hh_ae k] with x hhk
    rw [hhk]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ ↦
      norm_sum_disjoint_ite_le (hdisj π k) (fun j ↦ gRaw π j x) (hw.2.1 π x) fun j ↦
        (hgRaw_norm π j x).le)
  have hh_le_one : ∀ k ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖h k x‖ ≤ 1 := fun k _ ↦
    (hh_le_sum k).mono fun x hx ↦ hx.trans (hw.2.2.2 x)
  -- First term bound: ‖h (a + 1)‖^2 ≤ Lw
  have hfirst : ‖h (a + 1)‖ ^ 2 ≤ Lw := by
    have hnorm_sq : ‖h (a + 1)‖ ^ 2 = ∫ x, ‖h (a + 1) x‖ ^ 2 ∂μ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (h (a + 1)), L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_self_eq_norm_sq])
    rw [hnorm_sq]
    refine integral_mono_ae
      ((L2.integrable_inner (𝕜 := ℂ) (h (a + 1)) (h (a + 1))).re.congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_self_eq_norm_sq]))
      hSw_int ?_
    filter_upwards [hh_le_sum (a + 1)] with x hx
    have h1' : ‖h (a + 1) x‖ ≤ 1 := hx.trans (hw.2.2.2 x)
    calc ‖h (a + 1) x‖ ^ 2 ≤ ‖h (a + 1) x‖ := by nlinarith [norm_nonneg (h (a + 1) x)]
      _ ≤ ∑ π : JumpChain ι, w π x := hx
      _ ≤ Sw x := Finset.sum_le_sum fun π _ ↦ by
          have h1π : (1 : ℝ) ≤ (π.length : ℝ) := Nat.one_le_cast.mpr π.length_pos
          nlinarith [hw.2.1 π x]
  -- Discrete total variation bound: W ≤ 2 * Sw a.e., so W is integrable and ∫ W ≤ 2 * Lw
  let W : α → ℝ := fun x ↦ ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖
  have hW_le : ∀ᵐ x ∂μ, W x ≤ 2 * Sw x := by
    filter_upwards [(Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦ hh_ae k,
      (Filter.eventually_all_finset (Finset.Ico (a + 1) b)).mpr fun k _ ↦ hh_ae (k + 1)]
      with x hk hk1
    calc W x
        ≤ ∑ k ∈ Finset.Ico (a + 1) b, ∑ π : JumpChain ι, ∑ j : Fin π.length,
            ‖(if (π.lo j).1 < k + 1 ∧ k + 1 ≤ (π.hi j).1 then gRaw π j x else 0) -
             (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gRaw π j x else 0)‖ := by
          refine Finset.sum_le_sum fun k hkm ↦ ?_
          rw [hk1 k hkm, hk k hkm, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact norm_sum_le _ _
      _ = ∑ π : JumpChain ι, ∑ j : Fin π.length, ∑ k ∈ Finset.Ico (a + 1) b,
            ‖(if (π.lo j).1 < k + 1 ∧ k + 1 ≤ (π.hi j).1 then gRaw π j x else 0) -
             (if (π.lo j).1 < k ∧ k ≤ (π.hi j).1 then gRaw π j x else 0)‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ π : JumpChain ι, ∑ j : Fin π.length, 2 * ‖gRaw π j x‖ :=
          Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun j _ ↦
            sum_norm_ite_interval_sub_le _ (π.lo_lt_hi j) _
      _ = 2 * Sw x := by
          dsimp only [Sw]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp_rw [hgRaw_norm π _ x]
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hW_meas : AEStronglyMeasurable W μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((Lp.aestronglyMeasurable (h (k + 1))).sub (Lp.aestronglyMeasurable (h k))).norm
  have hW_int : Integrable W μ :=
    (hSw_int.const_mul 2).mono' hW_meas (hW_le.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]; exact hx)
  have hW_int_le : ∫ x, W x ∂μ ≤ 2 * Lw := by
    rw [← integral_const_mul]
    exact integral_mono_ae hW_int (hSw_int.const_mul 2) hW_le
  -- Apply L∞-bounded energy estimate
  have henergy := norm_sum_diff_sq_le_bounded_energy_of_Linfty hK0 h0 hmono h1 hK a b h
    hh_le_one hW_int
  have hD_sq : ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤
      (1 + 4 * K) * Lw := by
    calc ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2
        ≤ ‖h (a + 1)‖ ^ 2 + 2 * K * ∫ x, W x ∂μ := henergy
      _ ≤ Lw + 2 * K * (2 * Lw) := by gcongr
      _ = (1 + 4 * K) * Lw := by ring
  have hD_le : ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ≤
      Real.sqrt (1 + 4 * K) * Real.sqrt Lw := by
    calc ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖
        = Real.sqrt (‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + 4 * K) * Lw) := Real.sqrt_le_sqrt hD_sq
      _ = Real.sqrt (1 + 4 * K) * Real.sqrt Lw := Real.sqrt_mul (by linarith) Lw
  have hfinal_real : lam * Real.sqrt Lw ≤ Real.sqrt (1 + 4 * K) * ‖f‖ := by
    rcases eq_or_lt_of_le hLw_nn with hLw0 | hLw_pos
    · rw [← hLw0, Real.sqrt_zero, mul_zero]; positivity
    · have hsq_pos : 0 < Real.sqrt Lw := Real.sqrt_pos.mpr hLw_pos
      have hmul_le : lam * (Real.sqrt Lw * Real.sqrt Lw) ≤
          (Real.sqrt (1 + 4 * K) * ‖f‖) * Real.sqrt Lw := by
        rw [Real.mul_self_sqrt hLw_nn]
        calc lam * Lw ≤ ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ * ‖f‖ := hpair
          _ ≤ (Real.sqrt (1 + 4 * K) * Real.sqrt Lw) * ‖f‖ :=
              mul_le_mul_of_nonneg_right hD_le (norm_nonneg _)
          _ = (Real.sqrt (1 + 4 * K) * ‖f‖) * Real.sqrt Lw := by ring
      nlinarith
  have heLp_sqrt : eLpNorm (fun x ↦ Real.sqrt (Sw x)) 2 μ = ENNReal.ofReal (Real.sqrt Lw) := by
    have hsm : AEStronglyMeasurable (fun x ↦ Real.sqrt (Sw x)) μ :=
      (Real.continuous_sqrt.measurable.comp hSw_meas).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hsm, ENNReal.toReal_ofNat,
      eLpNorm'_eq_lintegral_eNorm]
    have hpt : ∀ x, ‖Real.sqrt (Sw x)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Sw x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two,
        Real.rpow_two, Real.sq_sqrt (hSw_nn x)]
    simp_rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hSw_int (Eventually.of_forall hSw_nn)]
    rw [show ∫ x, Sw x ∂μ = Lw from rfl,
      ENNReal.ofReal_rpow_of_nonneg hLw_nn (by positivity), ← Real.sqrt_eq_rpow]
  rw [heLp_sqrt, ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    ← Lp.norm_def f, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfinal_real

/-- Finite-interval `λ`-jump inequality on `Lp ℂ 2 μ` under a uniform `L∞` operator bound `K ≥ 0`,
with constant `√(1 + 4 K)`. -/
theorem iSup_eLpNorm_eJumpCount_Icc_le_of_Linfty {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal K * eLpNorm g ⊤ μ)
    (a b : ℤ) (f : Lp ℂ 2 μ) :
    (⨆ (lam : ℝ) (_ : 0 < lam),
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.Icc a b) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ) ≤
      ENNReal.ofReal (Real.sqrt (1 + 4 * K)) * eLpNorm f 2 μ := by
  simp_rw [eJumpCount_Icc_eq_subtype a b]
  exact ((eLpNorm_eJumpCount_op_le_iff_weight_le (fun i : Finset.Icc a b ↦ T i.1)
    (ENNReal.ofReal (Real.sqrt (1 + 4 * K)))).mpr fun g lam hlam w hw ↦
      weighted_jump_bound_Icc hK0 h0 hmono h1 hK a b g hlam w hw) f

/-- **Abstract Hilbert-space `λ`-jump inequality** under a uniform `L∞` operator bound `K ≥ 0`:
for an antitone sequence `0 ≤ T (n + 1) ≤ T n ≤ 1` on `Lp ℂ 2 μ` satisfying
`‖T_n g‖_{L∞} ≤ K ‖g‖_{L∞}` for `g ∈ L² ∩ L∞`,
`⨆_{λ > 0} ‖λ N_λ(T_n f : n ∈ ℤ)^{1/2}‖_{L²(μ)} ≤ √(1 + 4 K) · ‖f‖_{L²(μ)}`. -/
theorem iSup_eLpNorm_eJumpCount_int_le_of_Linfty {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal K * eLpNorm g ⊤ μ)
    (f : Lp ℂ 2 μ) :
    (⨆ (lam : ℝ) (_ : 0 < lam),
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ) ≤
      ENNReal.ofReal (Real.sqrt (1 + 4 * K)) * eLpNorm f 2 μ := by
  refine iSup_le fun lam ↦ iSup_le fun hlam ↦ ?_
  have hfun_eq : (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) =
      fun x ↦ ⨆ N : ℕ, ENNReal.ofReal lam *
        eJumpCount (Set.Icc (-(N : ℤ)) (N : ℤ)) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ) := by
    funext x
    rw [eJumpCount_univ_int_eq_iSup_Icc,
      show (⨆ N : ℕ, eJumpCount (Set.Icc (-(N : ℤ)) (N : ℤ)) lam (fun n ↦ T n f x)) ^ (1 / 2 : ℝ) =
          ⨆ N : ℕ, eJumpCount (Set.Icc (-(N : ℤ)) (N : ℤ)) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ) from
        OrderIso.map_iSup (rpowOrderIso (by norm_num : (0 : ℝ) < 1 / 2)) _,
      ENNReal.mul_iSup]
  rw [hfun_eq]
  refine eLpNorm_two_iSup_nat_le _ _
    (fun N ↦ aemeasurable_const.mul
      ((aemeasurable_eJumpCount (Set.to_countable _) lam (fun n x ↦ T n f x)
        (fun n _ ↦ Lp.aestronglyMeasurable (T n f))).pow_const (1 / 2 : ℝ)))
    (fun x N₁ N₂ hN ↦ mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow
        (eJumpCount_mono (Set.Icc_subset_Icc (by omega) (by omega)) lam _) (by norm_num))
      zero_le)
    (fun N ↦ (le_iSup₂_of_le lam hlam le_rfl).trans
      (iSup_eLpNorm_eJumpCount_Icc_le_of_Linfty hK0 h0 hmono h1 hK (-(N : ℤ)) (N : ℤ) f))

/-- Pointwise-in-`λ` form of `iSup_eLpNorm_eJumpCount_int_le_of_Linfty`. -/
theorem eLpNorm_eJumpCount_int_le_of_Linfty {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal K * eLpNorm g ⊤ μ)
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
      eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (1 + 4 * K)) * eLpNorm f 2 μ :=
  (le_iSup₂_of_le lam hlam le_rfl).trans
    (iSup_eLpNorm_eJumpCount_int_le_of_Linfty hK0 h0 hmono h1 hK f)

/-- **Abstract Hilbert-space sub-Markov `λ`-jump inequality** with sharp constant `√5`:
under `0 ≤ T (n + 1) ≤ T n ≤ 1`, positivity preservation, and `IsSubMarkov`,
`⨆_{λ > 0} ‖λ N_λ(T_n f : n ∈ ℤ)^{1/2}‖_{L²(μ)} ≤ √5 · ‖f‖_{L²(μ)}`. -/
theorem iSup_eLpNorm_eJumpCount_int_le {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hpos : ∀ n : ℤ, IsPositivityPreserving (T n)) (hsub : ∀ n : ℤ, IsSubMarkov (T n))
    (f : Lp ℂ 2 μ) :
    (⨆ (lam : ℝ) (_ : 0 < lam),
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ) ≤
      ENNReal.ofReal (Real.sqrt 5) * eLpNorm f 2 μ := by
  have hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal 1 * eLpNorm g ⊤ μ :=
    fun n g _ ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hpos n).eLpNorm_top_le_of_isSubMarkov (hsub n) g
  simpa only [show (1 : ℝ) + 4 * 1 = 5 by norm_num] using
    iSup_eLpNorm_eJumpCount_int_le_of_Linfty zero_le_one h0 hmono h1 hK f

/-- Pointwise-in-`λ` form of the sub-Markov `λ`-jump inequality `iSup_eLpNorm_eJumpCount_int_le`. -/
theorem eLpNorm_eJumpCount_int_le {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hpos : ∀ n : ℤ, IsPositivityPreserving (T n)) (hsub : ∀ n : ℤ, IsSubMarkov (T n))
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
      eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt 5) * eLpNorm f 2 μ :=
  (le_iSup₂_of_le lam hlam le_rfl).trans
    (iSup_eLpNorm_eJumpCount_int_le h0 hmono h1 hpos hsub f)

end JumpInequality

/-! ### Shifted Self-Adjoint Contractions (dropping positivity `0 ≤ T_n`) -/

section ShiftedContraction

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma shifted_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) :
    0 ≤ ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hconj2 : starRingEnd ℂ ((2⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := Complex.ext rfl (by simp)
  have hsym : (((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T)).IsSymmetric := fun x y ↦ by
    have hT : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x y
    change ⟪(((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T)) x, y⟫_ℂ =
      ⟪x, (((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T)) y⟫_ℂ
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, hconj2, hT]
  refine ⟨hsym, fun x ↦ ?_⟩
  have hre : -‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℂ := by
    have h1 : |RCLike.re ⟪T x, x⟫_ℂ| ≤ ‖x‖ ^ 2 := calc
      |RCLike.re ⟪T x, x⟫_ℂ| ≤ ‖⟪T x, x⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
      _ ≤ (1 * ‖x‖) * ‖x‖ := by gcongr
      _ = ‖x‖ ^ 2 := by ring
    exact (abs_le.mp h1).1
  have hval : RCLike.re ⟪(((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T)) x, x⟫_ℂ =
      2⁻¹ * (‖x‖ ^ 2 + RCLike.re ⟪T x, x⟫_ℂ) := by
    rw [smul_apply, add_apply, one_apply_eq_self, inner_smul_left, hconj2,
      RCLike.re_to_complex, Complex.re_ofReal_mul, inner_add_left, Complex.add_re,
      show (⟪x, x⟫_ℂ).re = RCLike.re ⟪x, x⟫_ℂ from rfl, inner_self_eq_norm_sq,
      RCLike.re_to_complex]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hval]; nlinarith

private lemma shifted_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) :
    ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T) ≤ 1 := by
  have hneg : 0 ≤ ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + (-T)) :=
    shifted_isPositive hsa.neg (by simpa using hnorm)
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
  have heq : (1 : H →L[ℂ] H) - ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T) =
      ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + (-T)) := by
    ext x; simp only [sub_apply, smul_apply, add_apply, one_apply_eq_self, neg_apply]; module
  rw [heq]; exact hneg

private lemma shifted_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : H →L[ℂ] H} (h : T₂ ≤ T₁) :
    ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T₂) ≤ ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T₁) := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  have hconj2 : starRingEnd ℂ ((2⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := Complex.ext rfl (by simp)
  have heq : ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T₁) -
        ((2⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + T₂) = ((2⁻¹ : ℝ) : ℂ) • (T₁ - T₂) := by
    ext x; simp only [sub_apply, smul_apply, add_apply, one_apply_eq_self]; module
  rw [heq]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(((2⁻¹ : ℝ) : ℂ) • (T₁ - T₂)) x, y⟫_ℂ = ⟪x, (((2⁻¹ : ℝ) : ℂ) • (T₁ - T₂)) y⟫_ℂ
    simp only [smul_apply, inner_smul_left, inner_smul_right, hconj2,
      h.inner_left_eq_inner_right x y]
  · change 0 ≤ RCLike.re ⟪(((2⁻¹ : ℝ) : ℂ) • (T₁ - T₂)) x, x⟫_ℂ
    rw [smul_apply, inner_smul_left, hconj2, RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (h.re_inner_nonneg_left x)

private lemma shifted_isPositivityPreserving {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hpos : IsPositivityPreserving T) :
    IsPositivityPreserving (((2⁻¹ : ℝ) : ℂ) • (1 + T)) := by
  have hc : (((⟨2⁻¹, by positivity⟩ : ℝ≥0) : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := rfl
  rw [← hc]
  exact (isPositivityPreserving_one.add hpos).nnreal_smul ⟨2⁻¹, by positivity⟩

private lemma shifted_isSubMarkov {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hsub : IsSubMarkov T) :
    IsSubMarkov (((2⁻¹ : ℝ) : ℂ) • (1 + T)) := by
  rw [isSubMarkov_iff]
  intro h hh
  filter_upwards [hh, (isSubMarkov_iff T).mp hsub h hh,
    Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) ((1 + T) h),
    Lp.coeFn_add h (T h)] with x hx hTx hsm hadd
  rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, add_apply, one_apply_eq_self, hadd, Pi.add_apply]
  have h1 := Complex.nonneg_iff.mp hx.1
  have h2 := Complex.nonneg_iff.mp hTx.1
  refine ⟨Complex.nonneg_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      zero_mul, sub_zero]
    nlinarith [h1.1, h2.1]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      zero_mul, add_zero, ← h1.2, ← h2.2, mul_zero]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      zero_mul, sub_zero]
    nlinarith [hx.2, hTx.2]

private lemma ae_shifted_edist_eq (T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ) :
    let S : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun n ↦ ((2⁻¹ : ℝ) : ℂ) • (1 + T n)
    ∀ᵐ x ∂μ, ∀ i j : ℤ, edist (T j f x) (T i f x) = 2 * edist (S j f x) (S i f x) := by
  intro S
  have hrel : ∀ n : ℤ, ∀ᵐ x ∂μ, T n f x = (2 : ℂ) * S n f x - f x := fun n ↦ by
    have heq : T n f = (2 : ℂ) • S n f - f := by
      dsimp only [S]
      simp only [smul_apply, add_apply, one_apply_eq_self]
      rw [smul_smul, show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by norm_num, one_smul, add_sub_cancel_left]
    filter_upwards [Lp.coeFn_sub ((2 : ℂ) • S n f) f, Lp.coeFn_smul (2 : ℂ) (S n f)] with x hsub hsm
    rw [heq, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hrel] with x hx i j
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hx j, hx i,
    show (2 : ℂ) * S j f x - f x - ((2 : ℂ) * S i f x - f x) =
      (2 : ℂ) * (S j f x - S i f x) by ring, eNorm_mul,
    show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]]

/-- **Shifted self-adjoint contraction $r$-variational inequality** (`r > 2`): for an antitone
sequence `T (n + 1) ≤ T n` of positivity-preserving self-adjoint contractions on `Lp ℂ 2 μ`
(without assuming `0 ≤ T n`),
`‖V^r(T_n f : n ∈ ℤ)‖_{L²(μ)} ≤ 2 √33 · (1 - 2^{-(r - 2) / (2 (r - 1))})⁻¹ · ‖f‖_{L²(μ)}`. -/
theorem eLpNorm_eRVariation_int_le_of_isSelfAdjoint_contraction [SigmaFinite μ]
    {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hsa : ∀ n : ℤ, IsSelfAdjoint (T n)) (hnorm : ∀ n : ℤ, ‖T n‖ ≤ 1)
    (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    {r : ℝ} (hr : 2 < r) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ eRVariation (Set.univ : Set ℤ) r (fun n ↦ T n f x)) 2 μ ≤
      ENNReal.ofReal (2 * Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) *
        eLpNorm f 2 μ := by
  let S : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun n ↦ ((2⁻¹ : ℝ) : ℂ) • (1 + T n)
  have hr_pos : 0 < r := by linarith
  have hae : (fun x ↦ eRVariation (Set.univ : Set ℤ) r (fun n ↦ T n f x)) =ᵐ[μ]
      fun x ↦ 2 * eRVariation (Set.univ : Set ℤ) r (fun n ↦ S n f x) := by
    filter_upwards [ae_shifted_edist_eq T f] with x hx
    rw [eRVariation_def, eRVariation_def, ePVariationOn_def, ePVariationOn_def]
    have hpow : (⨆ q : ℕ × { u : ℕ → ℤ // Monotone u ∧ ∀ i, u i ∈ (Set.univ : Set ℤ) },
          ∑ i ∈ Finset.range q.1, edist (T (q.2.1 (i + 1)) f x) (T (q.2.1 i) f x) ^ r) =
        (2 : ℝ≥0∞) ^ r *
          ⨆ q : ℕ × { u : ℕ → ℤ // Monotone u ∧ ∀ i, u i ∈ (Set.univ : Set ℤ) },
            ∑ i ∈ Finset.range q.1, edist (S (q.2.1 (i + 1)) f x) (S (q.2.1 i) f x) ^ r := by
      rw [ENNReal.mul_iSup]
      refine iSup_congr fun q ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hx (q.2.1 i) (q.2.1 (i + 1)), ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    rw [hpow, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  have hS := eLpNorm_eRVariation_int_le
    (fun n ↦ shifted_isPositive (hsa n) (hnorm n))
    (fun n ↦ shifted_antitone (hmono n))
    (fun n ↦ shifted_le_one (hsa n) (hnorm n))
    (fun n ↦ shifted_isPositivityPreserving (hpos n)) hr f
  have hmeas : AEStronglyMeasurable
      (fun x ↦ eRVariation (Set.univ : Set ℤ) r (fun n ↦ S n f x)) μ :=
    (aemeasurable_eRVariation (Set.to_countable _) hr_pos (fun n x ↦ S n f x)
      (fun n _ ↦ Lp.aestronglyMeasurable (S n f))).aestronglyMeasurable
  rw [eLpNorm_congr_ae hae, eLpNorm_const_mul_ennreal hmeas]
  calc (2 : ℝ≥0∞) * eLpNorm (fun x ↦ eRVariation (Set.univ : Set ℤ) r (fun n ↦ S n f x)) 2 μ
      ≤ 2 * (ENNReal.ofReal (Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) *
          eLpNorm f 2 μ) := mul_le_mul_of_nonneg_left hS zero_le
    _ = ENNReal.ofReal (2 * Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) *
          eLpNorm f 2 μ := by
        rw [← mul_assoc,
          show (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 33 *
              (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) =
            ENNReal.ofReal (2 * Real.sqrt 33 * (1 - (2 : ℝ) ^ (-(r - 2) / (2 * (r - 1))))⁻¹) by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_assoc]]

/-- **Shifted self-adjoint contraction sub-Markov `λ`-jump inequality** with constant `2 √5`:
for an antitone sequence `T (n + 1) ≤ T n` of positivity-preserving sub-Markov self-adjoint
contractions on `Lp ℂ 2 μ` (without assuming `0 ≤ T n`),
`⨆_{λ > 0} ‖λ N_λ(T_n f : n ∈ ℤ)^{1/2}‖_{L²(μ)} ≤ 2 √5 · ‖f‖_{L²(μ)}`. -/
theorem iSup_eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction
    {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hsa : ∀ n : ℤ, IsSelfAdjoint (T n)) (hnorm : ∀ n : ℤ, ‖T n‖ ≤ 1)
    (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (hsub : ∀ n : ℤ, IsSubMarkov (T n)) (f : Lp ℂ 2 μ) :
    (⨆ (lam : ℝ) (_ : 0 < lam),
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ) ≤
      ENNReal.ofReal (2 * Real.sqrt 5) * eLpNorm f 2 μ := by
  let S : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun n ↦ ((2⁻¹ : ℝ) : ℂ) • (1 + T n)
  refine iSup_le fun lam ↦ iSup_le fun hlam ↦ ?_
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hae : (fun x ↦ ENNReal.ofReal lam *
        eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) =ᵐ[μ]
      fun x ↦ 2 * (ENNReal.ofReal (lam / 2) *
        eJumpCount (Set.univ : Set ℤ) (lam / 2) (fun n ↦ S n f x) ^ (1 / 2 : ℝ)) := by
    filter_upwards [ae_shifted_edist_eq T f] with x hx
    have hlam_eq : ENNReal.ofReal lam = (2 : ℝ≥0∞) * ENNReal.ofReal (lam / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    have hjump : eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) =
        eJumpCount (Set.univ : Set ℤ) (lam / 2) (fun n ↦ S n f x) := by
      have hiff : ∀ (J : ℕ) (lo hi : Fin J → ℤ),
          IsOrderedJumpChain Set.univ lam (fun n ↦ T n f x) J lo hi ↔
            IsOrderedJumpChain Set.univ (lam / 2) (fun n ↦ S n f x) J lo hi := fun J lo hi ↦ by
        simp only [isOrderedJumpChain_iff]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          forall_congr' fun j ↦ ?_
        rw [hx (lo j) (hi j), hlam_eq]
        dsimp only [S]
        exact ⟨fun h ↦ by
          by_contra hle; push Not at hle
          exact h.not_ge (mul_le_mul_of_nonneg_left hle zero_le),
          fun h ↦ by
            have h' := ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top h
            simpa only [mul_comm _ (2 : ℝ≥0∞)] using h'⟩
      simp only [eJumpCount_def, hiff]
    rw [hjump, ← mul_assoc, ← hlam_eq]
  have hmeas : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal (lam / 2) *
      eJumpCount (Set.univ : Set ℤ) (lam / 2) (fun n ↦ S n f x) ^ (1 / 2 : ℝ)) μ :=
    (aemeasurable_const.mul
      ((aemeasurable_eJumpCount (Set.to_countable _) (lam / 2) (fun n x ↦ S n f x)
        (fun n _ ↦ Lp.aestronglyMeasurable (S n f))).pow_const (1 / 2 : ℝ))).aestronglyMeasurable
  have hS := eLpNorm_eJumpCount_int_le
    (fun n ↦ shifted_isPositive (hsa n) (hnorm n))
    (fun n ↦ shifted_antitone (hmono n))
    (fun n ↦ shifted_le_one (hsa n) (hnorm n))
    (fun n ↦ shifted_isPositivityPreserving (hpos n))
    (fun n ↦ shifted_isSubMarkov (hsub n)) hlam2 f
  rw [eLpNorm_congr_ae hae, eLpNorm_const_mul_ennreal hmeas]
  calc (2 : ℝ≥0∞) * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
        eJumpCount (Set.univ : Set ℤ) (lam / 2) (fun n ↦ S n f x) ^ (1 / 2 : ℝ)) 2 μ
      ≤ 2 * (ENNReal.ofReal (Real.sqrt 5) * eLpNorm f 2 μ) :=
        mul_le_mul_of_nonneg_left hS zero_le
    _ = ENNReal.ofReal (2 * Real.sqrt 5) * eLpNorm f 2 μ := by
        rw [← mul_assoc,
          show (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 5) = ENNReal.ofReal (2 * Real.sqrt 5) by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]]

/-- Pointwise-in-`λ` form of `iSup_eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction`. -/
theorem eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction
    {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hsa : ∀ n : ℤ, IsSelfAdjoint (T n)) (hnorm : ∀ n : ℤ, ‖T n‖ ≤ 1)
    (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (hsub : ∀ n : ℤ, IsSubMarkov (T n)) {lam : ℝ} (hlam : 0 < lam) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
      eJumpCount (Set.univ : Set ℤ) lam (fun n ↦ T n f x) ^ (1 / 2 : ℝ)) 2 μ ≤
      ENNReal.ofReal (2 * Real.sqrt 5) * eLpNorm f 2 μ :=
  (le_iSup₂_of_le lam hlam le_rfl).trans
    (iSup_eLpNorm_eJumpCount_int_le_of_isSelfAdjoint_contraction hsa hnorm hmono hpos hsub f)

end ShiftedContraction

end MeasureTheory.Lp
