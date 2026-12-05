module

public import PaperLib.Topology.Constructions.TruncatedSym.Basic
public import PaperLib.Topology.Constructions.TruncatedSym.MomentMap
public import PaperLib.AlgebraicTopology.Cellular.Cochain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.Circle.AddCircle
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.Cohomology.Reduced
import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Sign

/-!
# Mostovoy's Circle Theorem and Projective Wedge Cohomology Vanishing

Module `PaperLib.Topology.Constructions.TruncatedSym.Circle`: Mostovoy's homeomorphism identifying
`PaperLib.PointedTruncatedSym Circle 1 m` with `TauCeti.RealProjectiveSpace m`, plus high-degree
mod-2 singular cohomology vanishing for wedge sums of real projective spaces and contractible
spaces.

## Main declarations

- `PaperLib.signedStepUnitMoment`,
  `PaperLib.PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace`,
  `PaperLib.PointedTruncatedSym.circleHomeomorphRealProjectiveSpace`,
  `PaperLib.TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace`,
  `PaperLib.TruncatedSym.circleEvenHomeomorphRealProjectiveSpace`: Mostovoy's theorem for pointed
  circles and even-degree unpointed circles, with `@[simp]`/`_def` evaluation APIs.
- `PaperLib.RealProjectiveSpace.exists_open_homotopyRel_singleton`,
  `PaperLib.WedgeSum.isZero_singularCohomology_projective_or_contractible`,
  `PaperLib.WedgeSum.isZero_singularCohomology_projective_or_contractible_zmod2`: local strong
  deformation contractibility of $\mathbb{R}\mathrm{P}^n$ and mod-2 cohomology vanishing above the
  maximal projective dimension on wedge sums of projective and contractible spaces.
- `PaperLib.PointedTruncatedSym.nontrivial_circle_one`,
  `PaperLib.TruncatedSym.nontrivial_circle_two`,
  `PaperLib.WedgeSum.nontrivial_singularCohomology_zmod2_wedge_realProjectiveSpace`: non-vacuity and
  degree-sharpness witnesses.

## References

- C.-F. Bödigheimer, F. R. Cohen, and R. J. Milgram,
  *Truncated symmetric products and configuration spaces*, Math. Z. **214** (1993), 179–216,
  DOI: 10.1007/bf02572399.
- K. Borsuk and S. Ulam, *On symmetric products of topological spaces*,
  Bull. Amer. Math. Soc. **37** (1931), 875–882, DOI: 10.1090/s0002-9904-1931-05290-3.
- C. Tuffley, *Finite subset spaces of $S^1$*, Algebr. Geom. Topol. **2** (2002), 1119–1145,
  DOI: 10.2140/agt.2002.2.1119.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN: 0-521-79540-0.
-/

public section

open CategoryTheory Limits MeasureTheory Set Topology

namespace PaperLib

/-! ### Mostovoy's circle theorem -/

section MostovoyCircle
private noncomputable def realToAddCircle (T t : ℝ) : AddCircle T := ((T / 2) * (t + 1) : ℝ)

private lemma realToAddCircle_mem_Ico {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (T / 2) * (t + 1) ∈ Set.Ico (0 : ℝ) (0 + T) := by
  rw [zero_add]; exact ⟨mul_nonneg (by linarith) (by linarith [ht.1]), by nlinarith [ht.2]⟩

private lemma realToAddCircle_injOn {T : ℝ} [Fact (0 < T)] :
    Set.InjOn (realToAddCircle T) (Set.Ioo (-1 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
  have hT : (0 : ℝ) < T := Fact.out
  rw [realToAddCircle, realToAddCircle, AddCircle.coe_eq_coe_iff_of_mem_Ico
    (realToAddCircle_mem_Ico hT ht₁) (realToAddCircle_mem_Ico hT ht₂)] at h
  have := mul_left_cancel₀ (by linarith : T / 2 ≠ 0) h; linarith

private lemma realToAddCircle_eq_zero_iff_notMem_Ioo {T : ℝ} [Fact (0 < T)]
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    realToAddCircle T t = 0 ↔ t ∉ Set.Ioo (-1 : ℝ) 1 := by
  have hT : (0 : ℝ) < T := Fact.out
  refine ⟨fun h0 hIoo ↦ ?_, fun hnot ↦ ?_⟩
  · have hmem := realToAddCircle_mem_Ico hT hIoo
    have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + T) := ⟨le_rfl, by linarith⟩
    rw [realToAddCircle, ← AddCircle.coe_zero T,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hmem h0mem] at h0
    rcases mul_eq_zero.mp h0 with hT0 | ht1 <;> linarith [hIoo.1]
  · rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp [realToAddCircle]
    · rw [le_antisymm ht.2 (not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩), realToAddCircle,
        show (T / 2) * ((1 : ℝ) + 1) = T by ring]
      exact AddCircle.coe_period T

private lemma realToAddCircle_surjective_Icc {T : ℝ} [Fact (0 < T)] (y : AddCircle T) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, realToAddCircle T t = y := by
  have hT : (0 : ℝ) < T := Fact.out
  let r : ℝ := (AddCircle.equivIco T 0 y : ℝ)
  have hr : r ∈ Set.Ico (0 : ℝ) (0 + T) := (AddCircle.equivIco T 0 y).2
  have hrT : r < T := by simpa using hr.2
  have hlo : -1 ≤ 2 * r / T - 1 := by
    have := div_nonneg (by linarith [hr.1] : 0 ≤ 2 * r) hT.le; linarith
  have hhi : 2 * r / T - 1 ≤ 1 := by
    have := (div_lt_iff₀ hT).mpr (by linarith : 2 * r < 2 * T); linarith
  refine ⟨2 * r / T - 1, ⟨hlo, hhi⟩, ?_⟩
  have hT0 : T ≠ 0 := hT.ne'
  rw [realToAddCircle, show (T / 2) * ((2 * r / T - 1) + 1) = r by field_simp; ring]
  exact AddCircle.coe_equivIco (p := T) (a := (0 : ℝ)) (y := y)

private lemma continuous_realToAddCircle (T : ℝ) : Continuous (realToAddCircle T) :=
  (AddCircle.continuous_mk' T).comp (continuous_const.mul (continuous_id.add continuous_const))

private noncomputable def iccToAddCircle (T : ℝ) (t : Set.Icc (-1 : ℝ) 1) : AddCircle T :=
  realToAddCircle T t.1

private lemma pointedModTwoTupleCycle_iccToAddCircle_eq_iff {T : ℝ} [Fact (0 < T)] {m : ℕ}
    (u v : Fin m → Set.Icc (-1 : ℝ) 1) :
    pointedModTwoTupleCycle (0 : AddCircle T) (iccToAddCircle T ∘ u) =
        pointedModTwoTupleCycle (0 : AddCircle T) (iccToAddCircle T ∘ v) ↔
      (modTwoTupleCycle (fun i ↦ (u i : ℝ))).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) =
        (modTwoTupleCycle (fun i ↦ (v i : ℝ))).filter
          (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) := by
  classical
  have hchar (w : Fin m → Set.Icc (-1 : ℝ) 1) :
      pointedModTwoTupleCycle (0 : AddCircle T) (iccToAddCircle T ∘ w) =
        ((modTwoTupleCycle (fun i ↦ (w i : ℝ))).filter
          (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1)).mapDomain (realToAddCircle T) := by
    let fw := (modTwoTupleCycle (fun i ↦ (w i : ℝ))).filter fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1
    let gw := (modTwoTupleCycle (fun i ↦ (w i : ℝ))).filter
      fun t ↦ ¬ t ∈ Set.Ioo (-1 : ℝ) 1
    have hcomp : modTwoTupleCycle (fun i ↦ (w i : ℝ)) = fw + gw :=
      (Finsupp.filter_add_filter_not _ _).symm
    have hcomm : iccToAddCircle T ∘ w = realToAddCircle T ∘ fun i ↦ (w i : ℝ) := rfl
    rw [pointedModTwoTupleCycle_def, hcomm, modTwoTupleCycle_comp]
    conv_lhs => rw [hcomp, Finsupp.mapDomain_add]
    ext y; rw [Finsupp.filter_apply]; split_ifs with hy
    · rw [Finsupp.add_apply]
      have hg0 : gw.mapDomain (realToAddCircle T) y = 0 := by
        rw [← Finsupp.notMem_support_iff]; intro hm
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
        have ht_mem := Finsupp.mem_support_iff.mp ht; rw [Finsupp.filter_apply] at ht_mem
        have ht_not : t ∉ Set.Ioo (-1 : ℝ) 1 := fun hIoo ↦ by simp [hIoo] at ht_mem
        obtain ⟨i, hi⟩ : ∃ i, (w i : ℝ) = t := by
          by_contra hnone; push Not at hnone
          have h0 : modTwoTupleCycle (fun i ↦ (w i : ℝ)) t = 0 := by
            rw [modTwoTupleCycle_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
          simp [h0] at ht_mem
        exact hy ((realToAddCircle_eq_zero_iff_notMem_Ioo (hi ▸ (w i).2)).mpr ht_not)
      rw [hg0, add_zero]
    · push Not at hy; subst hy; symm; rw [← Finsupp.notMem_support_iff]; intro hm
      obtain ⟨t, ht, ht0⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
      have ht_mem := Finsupp.mem_support_iff.mp ht; rw [Finsupp.filter_apply] at ht_mem
      have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := by by_contra hn; simp [hn] at ht_mem
      exact (realToAddCircle_eq_zero_iff_notMem_Ioo (Set.Ioo_subset_Icc_self ht_Ioo)).mp
        ht0 ht_Ioo
  rw [hchar u, hchar v]
  refine ⟨fun h ↦ Finsupp.ext fun t ↦ ?_, congrArg (Finsupp.mapDomain (realToAddCircle T))⟩
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · have eval_map (w : Fin m → Set.Icc (-1 : ℝ) 1) :
        (((modTwoTupleCycle (fun i ↦ (w i : ℝ))).filter
          (fun s ↦ s ∈ Set.Ioo (-1 : ℝ) 1)).mapDomain
            (realToAddCircle T)) (realToAddCircle T t) =
        ((modTwoTupleCycle (fun i ↦ (w i : ℝ))).filter
          (fun s ↦ s ∈ Set.Ioo (-1 : ℝ) 1)) t := by
      refine Finsupp.mapDomain_apply' (Set.Ioo (-1 : ℝ) 1) _ (fun s hs ↦ ?_)
        realToAddCircle_injOn ht
      have hm := Finsupp.mem_support_iff.mp hs; rw [Finsupp.filter_apply] at hm
      by_contra hno; simp [hno] at hm
    have hval := congrArg (fun c : AddCircle T →₀ ZMod 2 ↦ c (realToAddCircle T t)) h
    rwa [eval_map u, eval_map v] at hval
  · rw [Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_right ht, ite_eq_right ht]

/-- Unit-sphere normalization of `signedStepMoment u` in
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`. -/
noncomputable def signedStepUnitMoment {m : ℕ} (u : Fin m → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖signedStepMoment u‖⁻¹ • signedStepMoment u,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (signedStepMoment_ne_zero u))⟩

/-- Definitional unfolding of `signedStepUnitMoment`. -/
theorem signedStepUnitMoment_def {m : ℕ} (u : Fin m → ℝ) :
    signedStepUnitMoment u = ⟨‖signedStepMoment u‖⁻¹ • signedStepMoment u,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (signedStepMoment_ne_zero u))⟩ := by
  rfl

@[simp] theorem coe_signedStepUnitMoment {m : ℕ} (u : Fin m → ℝ) :
    (signedStepUnitMoment u : EuclideanSpace ℝ (Fin (m + 1))) =
      ‖signedStepMoment u‖⁻¹ • signedStepMoment u := by rfl

@[continuity, fun_prop] theorem continuous_signedStepUnitMoment {m : ℕ} :
    Continuous (signedStepUnitMoment (m := m)) := by
  exact Continuous.subtype_mk ((continuous_signedStepMoment.norm.inv₀ fun u ↦
    norm_ne_zero_iff.mpr (signedStepMoment_ne_zero u)).smul continuous_signedStepMoment) _

private noncomputable def sphereL1Norm {n : ℕ} (x : AntipodalSphere n) : ℝ :=
  ∑ r : Fin n, |x.1 r|

private lemma sphereL1Norm_pos {m : ℕ} (x : AntipodalSphere (m + 1)) : 0 < sphereL1Norm x := by
  by_contra hle
  have hsum0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0
  have hsq : ∑ r : Fin (m + 1), (x.1 r) ^ 2 = 0 := Finset.sum_eq_zero fun r hr ↦ by
    simp [abs_eq_zero.mp (hzero r hr)]
  linarith [AntipodalSphere.sum_sq_val x]

private noncomputable def cutPt {m : ℕ} (x : AntipodalSphere (m + 1)) (r : Fin (m + 2)) : ℝ :=
  -1 + (2 / sphereL1Norm x) * ∑ k : Fin (m + 1), if k.1 < r.1 then |x.1 k| else 0

private lemma cutPt_zero {m : ℕ} (x : AntipodalSphere (m + 1)) : cutPt x 0 = -1 := by simp [cutPt]

private lemma cutPt_last {m : ℕ} (x : AntipodalSphere (m + 1)) :
    cutPt x (Fin.last (m + 1)) = 1 := by
  have hL1 := (sphereL1Norm_pos x).ne'
  have hsum : (∑ k : Fin (m + 1), if k.1 < (Fin.last (m + 1)).1 then |x.1 k| else 0) =
      sphereL1Norm x := Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  rw [cutPt, hsum]; field_simp; ring

private lemma cutPt_succ_sub_castSucc {m : ℕ} (x : AntipodalSphere (m + 1)) (r : Fin (m + 1)) :
    cutPt x r.succ - cutPt x r.castSucc = (2 / sphereL1Norm x) * |x.1 r| := by
  rw [cutPt, cutPt]
  have hdiff : (∑ k : Fin (m + 1), if k.1 < r.succ.1 then |x.1 k| else 0) -
      (∑ k : Fin (m + 1), if k.1 < r.castSucc.1 then |x.1 k| else 0) = |x.1 r| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · simp [Fin.val_succ, Fin.val_castSucc]
    · intro k _ hkr; have hne := Fin.val_ne_of_ne hkr
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : k.1 < r.1 + 1 <;> by_cases h2 : k.1 < r.1 <;> simp [h1, h2] <;> omega
    · exact fun hr' ↦ False.elim (hr' (Finset.mem_univ r))
  linear_combination (2 / sphereL1Norm x) * hdiff

private lemma cutPt_castSucc_le_succ {m : ℕ} (x : AntipodalSphere (m + 1)) (r : Fin (m + 1)) :
    cutPt x r.castSucc ≤ cutPt x r.succ := by
  have h := cutPt_succ_sub_castSucc x r
  have hp := mul_nonneg (div_nonneg zero_le_two (sphereL1Norm_pos x).le) (abs_nonneg (x.1 r))
  linarith

private lemma cutPt_mono {m : ℕ} (x : AntipodalSphere (m + 1)) : Monotone (cutPt x) :=
  Fin.monotone_iff_le_succ.mpr (cutPt_castSucc_le_succ x)

private lemma cutPt_mem_Icc {m : ℕ} (x : AntipodalSphere (m + 1)) (r : Fin (m + 2)) :
    cutPt x r ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨cutPt_zero x ▸ cutPt_mono x (Fin.zero_le r), cutPt_last x ▸ cutPt_mono x (Fin.le_last r)⟩

private lemma continuous_sphereCoord {n : ℕ} (k : Fin n) :
    Continuous fun x : AntipodalSphere n ↦ x.1 k :=
  (PiLp.continuous_apply 2 _ k).comp AntipodalSphere.continuous_val

private lemma continuous_sphereL1Norm {m : ℕ} : Continuous (sphereL1Norm (n := m + 1)) := by
  have _hcoord (k : Fin (m + 1)) : Continuous fun x : AntipodalSphere (m + 1) ↦ |x.1 k| :=
    (continuous_sphereCoord k).abs
  unfold sphereL1Norm; fun_prop

private lemma continuous_cutPt {m : ℕ} (r : Fin (m + 2)) :
    Continuous fun x : AntipodalSphere (m + 1) ↦ cutPt x r := by
  have _hcoord (k : Fin (m + 1)) : Continuous fun x : AntipodalSphere (m + 1) ↦ |x.1 k| :=
    (continuous_sphereCoord k).abs
  unfold cutPt
  refine continuous_const.add ((continuous_const.div continuous_sphereL1Norm
    fun x ↦ (sphereL1Norm_pos x).ne').mul ?_)
  rw [funext fun x : AntipodalSphere (m + 1) ↦ (Finset.sum_filter _ _).symm]; fun_prop

private noncomputable def oddMomentCoord {m : ℕ} (x : AntipodalSphere (m + 1))
    (j : Fin (m + 1)) : ℝ :=
  ∑ r : Fin (m + 1), Real.sign (x.1 r) *
    ((cutPt x r.succ ^ ((j : ℕ) + 1) - cutPt x r.castSucc ^ ((j : ℕ) + 1)) /
      ((j : ℕ) + 1 : ℝ))

private noncomputable def oddMomentMap {m : ℕ} (x : AntipodalSphere (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (oddMomentCoord x)

private lemma oddMomentMap_smul {m : ℕ} (g : Multiplicative (ZMod 2))
    (x : AntipodalSphere (m + 1)) :
    oddMomentMap (g • x) = zmod2Sign g • oddMomentMap x := by
  ext j; change oddMomentCoord (g • x) j = zmod2Sign g * oddMomentCoord x j
  have hcut (r : Fin (m + 2)) : cutPt (g • x) r = cutPt x r := by
    have hL1 : sphereL1Norm (g • x) = sphereL1Norm x := by
      simp only [sphereL1Norm, AntipodalSphere.val_smul_apply, abs_mul, abs_zmod2Sign, one_mul]
    simp only [cutPt, hL1, AntipodalSphere.val_smul_apply, abs_mul, abs_zmod2Sign, one_mul]
  rw [oddMomentCoord, oddMomentCoord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hcut r.succ, hcut r.castSucc, AntipodalSphere.val_smul_apply]
  rcases sq_eq_one_iff.mp (zmod2Sign_sq g) with hg | hg <;> simp [hg, Real.sign_neg]

private lemma continuous_oddMomentMap {m : ℕ} : Continuous (oddMomentMap (m := m)) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 1)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro j
  let diffPow (r : Fin (m + 1)) (x : AntipodalSphere (m + 1)) : ℝ :=
    (cutPt x r.succ ^ ((j : ℕ) + 1) - cutPt x r.castSucc ^ ((j : ℕ) + 1)) /
      ((j : ℕ) + 1 : ℝ)
  have hterm (r : Fin (m + 1)) :
      Continuous fun x : AntipodalSphere (m + 1) ↦ Real.sign (x.1 r) * diffPow r x := by
    rw [continuous_iff_continuousAt]; intro x₀
    have hdiff_cont : Continuous (diffPow r) :=
      (((continuous_cutPt r.succ).pow _).sub ((continuous_cutPt r.castSucc).pow _)).div_const _
    by_cases hx₀ : x₀.1 r = 0
    · rw [ContinuousAt, hx₀, Real.sign_zero, zero_mul, tendsto_zero_iff_abs_tendsto_zero]
      have hbound (x : AntipodalSphere (m + 1)) :
          |Real.sign (x.1 r) * diffPow r x| ≤ 2 * |x.1 r| / sphereL1Norm x := by
        have hint : diffPow r x = ∫ t in cutPt x r.castSucc..cutPt x r.succ, t ^ (j : ℕ) := by
          dsimp [diffPow]; rw [integral_pow]
        have hlen : |diffPow r x| ≤ cutPt x r.succ - cutPt x r.castSucc := by
          rw [hint]
          have hint_abs : IntervalIntegrable (fun t : ℝ ↦ |t ^ (j : ℕ)|) volume
              (cutPt x r.castSucc) (cutPt x r.succ) :=
            (continuous_pow (j : ℕ)).abs.intervalIntegrable _ _
          have hmono := intervalIntegral.integral_mono_on (cutPt_castSucc_le_succ x r)
            hint_abs intervalIntegrable_const fun t ht ↦ by
              have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 :=
                ⟨(cutPt_mem_Icc x r.castSucc).1.trans ht.1, ht.2.trans (cutPt_mem_Icc x r.succ).2⟩
              exact (abs_pow t _).trans_le (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht_Icc))
          exact (intervalIntegral.abs_integral_le_integral_abs
            (cutPt_castSucc_le_succ x r)).trans (hmono.trans_eq (by simp))
        have hsgn_le : |Real.sign (x.1 r)| ≤ 1 := by
          rcases lt_trichotomy (x.1 r) 0 with h | h | h <;>
            simp [h, Real.sign_of_neg, Real.sign_of_pos]
        calc |Real.sign (x.1 r) * diffPow r x| = |Real.sign (x.1 r)| * |diffPow r x| := abs_mul _ _
          _ ≤ 1 * (cutPt x r.succ - cutPt x r.castSucc) :=
              mul_le_mul hsgn_le hlen (abs_nonneg _) zero_le_one
          _ = 2 * |x.1 r| / sphereL1Norm x := by rw [one_mul, cutPt_succ_sub_castSucc]; ring
      have hub_cont : Continuous fun x : AntipodalSphere (m + 1) ↦ 2 * |x.1 r| / sphereL1Norm x :=
        (continuous_const.mul (continuous_sphereCoord r).abs).div continuous_sphereL1Norm
          fun x ↦ (sphereL1Norm_pos x).ne'
      have htend : Filter.Tendsto (fun x : AntipodalSphere (m + 1) ↦
          2 * |x.1 r| / sphereL1Norm x) (nhds x₀) (nhds 0) :=
        (by simp [hx₀] : 2 * |x₀.1 r| / sphereL1Norm x₀ = 0) ▸ hub_cont.continuousAt.tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ abs_nonneg _) hbound
    · rcases lt_or_gt_of_ne hx₀ with hneg | hpos
      · refine hdiff_cont.neg.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_sphereCoord r) continuous_const).mem_nhds hneg]
          with x hx; simp [Real.sign_of_neg hx]
      · refine hdiff_cont.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const (continuous_sphereCoord r)).mem_nhds hpos]
          with x hx; simp [Real.sign_of_pos hx]
  change Continuous fun x : AntipodalSphere (m + 1) ↦
    ∑ r : Fin (m + 1), Real.sign (x.1 r) * diffPow r x
  fun_prop

private lemma exists_tuple_signedStepMoment_eq_oddMomentMap {m : ℕ}
    (x : AntipodalSphere (m + 1)) :
    ∃ (u : Fin m → Set.Icc (-1 : ℝ) 1) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      oddMomentMap x = ε • signedStepMoment (fun i ↦ (u i : ℝ)) := by
  classical
  let nzFin : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ x.1 r ≠ 0
  have hnz_ne : nzFin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hx0 (r : Fin (m + 1)) : x.1 r = 0 := by
      by_contra hr; have hm : r ∈ nzFin := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
      simp [h] at hm
    have hsum := AntipodalSphere.sum_sq_val x; simp [hx0] at hsum
  let k : ℕ := nzFin.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hnz_ne
  have hk_le : k ≤ m + 1 := (Finset.card_le_univ nzFin).trans_eq (Finset.card_fin (m + 1))
  let ord := nzFin.orderEmbOfFin (rfl : nzFin.card = k)
  let sgnAt (n : ℕ) : ℝ := if hn : n < k then Real.sign (x.1 (ord ⟨n, hn⟩)) else 1
  have hsgn_nz (n : ℕ) (hn : n < k) : sgnAt n = 1 ∨ sgnAt n = -1 := by
    dsimp [sgnAt]; rw [dite_eq_left hn]
    rcases Real.sign_apply_eq_of_ne_zero _
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem nzFin rfl ⟨n, hn⟩)).2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  let diffSign (s : Fin (k - 1)) : Prop := sgnAt s.1 ≠ sgnAt (s.1 + 1)
  let c (s : Fin (k - 1)) : ℝ :=
    if diffSign s then cutPt x (ord ⟨s.1 + 1, by omega⟩).castSucc else 1
  let u₀ (i : Fin m) : ℝ := if hi : i.1 < k - 1 then c ⟨i.1, hi⟩ else 1
  have hu₀_Icc (i : Fin m) : u₀ i ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [u₀]; split_ifs with hi
    · dsimp [c]; split_ifs
      · exact cutPt_mem_Icc x _
      · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨by norm_num, le_rfl⟩
  let u : Fin m → Set.Icc (-1 : ℝ) 1 := fun i ↦ ⟨u₀ i, hu₀_Icc i⟩
  let εPad : ℝ := ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (i.1 < k - 1)), (-1 : ℝ)
  let ε : ℝ :=
    εPad * (∏ s : Fin (k - 1), if diffSign s then (1 : ℝ) else -1) * sgnAt (k - 1)
  have hε_cases : ε = 1 ∨ ε = -1 := by
    have h1 : εPad ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun _ _ ↦ by norm_num
    have h2 : (∏ s : Fin (k - 1), if diffSign s then (1 : ℝ) else -1) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num
    have h3 : sgnAt (k - 1) ^ 2 = 1 := by rcases hsgn_nz (k - 1) (by omega) with h | h <;> simp [h]
    exact sq_eq_one_iff.mp (by dsimp [ε]; rw [mul_pow, mul_pow, h1, h2, h3, mul_one, mul_one])
  have hσ_agree (s' : Fin k) {t : ℝ}
      (ht : t ∈ Set.Ioo (cutPt x (ord s').castSucc) (cutPt x (ord s').succ)) :
      signedStepProfile (fun i ↦ (u i : ℝ)) t = ε * Real.sign (x.1 (ord s')) := by
    have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨(cutPt_mem_Icc x _).1.trans_lt ht.1, ht.2.trans_le (cutPt_mem_Icc x _).2⟩
    have hstep_c (s : Fin (k - 1)) : signedStep (t - c s) =
        (if diffSign s then (1 : ℝ) else -1) *
          (if s'.1 ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) := by
      dsimp [c]; by_cases hd : diffSign s
      · rw [ite_eq_left hd, ite_eq_left hd, one_mul]
        have hcut_s : cutPt x (ord ⟨s.1, by omega⟩).succ ≤
            cutPt x (ord ⟨s.1 + 1, by omega⟩).castSucc := by
          refine cutPt_mono x ?_
          change (ord ⟨s.1, by omega⟩).1 + 1 ≤ (ord ⟨s.1 + 1, by omega⟩).1
          exact Fin.lt_def.mp (ord.strictMono (by simp [Fin.lt_def]))
        by_cases hle : s'.1 ≤ s.1
        · have hs'le : ord s' ≤ ord ⟨s.1, by omega⟩ :=
            ord.monotone (by simpa [Fin.le_def] using hle)
          rw [ite_eq_left ⟨hle, hd⟩, signedStep_of_neg (sub_neg.mpr
            (ht.2.trans_le ((cutPt_mono x (Fin.succ_le_succ_iff.mpr hs'le)).trans hcut_s)))]
        · have hge : ord ⟨s.1 + 1, by omega⟩ ≤ ord s' :=
            ord.monotone (by simpa [Fin.le_def] using show s.1 + 1 ≤ s'.1 by omega)
          rw [ite_eq_right (fun ⟨h, _⟩ ↦ hle h), signedStep_of_nonneg (sub_nonneg.mpr
            ((cutPt_mono x (Fin.castSucc_le_castSucc_iff.mpr hge)).trans ht.1.le))]
      · rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right (fun ⟨_, h⟩ ↦ hd h),
          signedStep_of_neg (sub_neg.mpr ht_Ioo.2), mul_one]
    have hpad : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (i.1 < k - 1)),
        signedStep (t - u₀ i)) = εPad := Finset.prod_congr rfl fun i hi ↦ by
      have hni := (Finset.mem_filter.mp hi).2
      dsimp [u₀]; rw [dite_eq_right hni, signedStep_of_neg (sub_neg.mpr ht_Ioo.2)]
    have hfront : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k - 1),
        signedStep (t - u₀ i)) = ∏ s : Fin (k - 1), signedStep (t - c s) :=
      Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (k - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun s _ ↦
          ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
        (fun i hi ↦ by dsimp [u₀]; rw [dite_eq_left (Finset.mem_filter.mp hi).2])
    have hteles : (∏ s : Fin (k - 1), if s'.1 ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) =
        sgnAt (k - 1) * sgnAt s'.1 := by
      have hratio : ∀ d ≤ k - 1,
          (∏ s : Fin (k - 1), if (k - 1 - d) ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) =
            sgnAt (k - 1) * sgnAt (k - 1 - d) := by
        intro d; induction d with
        | zero =>
          intro _
          have hp1 : (∏ s : Fin (k - 1),
              if k - 1 - 0 ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) = 1 :=
            Finset.prod_eq_one fun s _ ↦ by simp [not_le.mpr s.2]
          have hsq : sgnAt (k - 1) ^ 2 = 1 := by
            rcases hsgn_nz (k - 1) (by omega) with h | h <;> simp [h]
          simpa [sq] using hp1.trans hsq.symm
        | succ d ih =>
          intro hd_le
          let a := k - 1 - (d + 1); have ha_lt : a < k - 1 := by omega
          have ih' := ih (by omega); rw [show k - 1 - d = a + 1 by omega] at ih'
          have hstep : (∏ s : Fin (k - 1), if a ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) =
              (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) *
                (∏ s : Fin (k - 1), if a + 1 ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) := by
            have ha_mem : (⟨a, ha_lt⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
            rw [← Finset.mul_prod_erase Finset.univ _ ha_mem,
              ← Finset.mul_prod_erase Finset.univ _ ha_mem]
            have hfirst : (if a ≤ (⟨a, ha_lt⟩ : Fin (k - 1)).1 ∧ diffSign ⟨a, ha_lt⟩
                then (-1 : ℝ) else 1) = (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) *
                  (if a + 1 ≤ (⟨a, ha_lt⟩ : Fin (k - 1)).1 ∧ diffSign ⟨a, ha_lt⟩
                    then (-1 : ℝ) else 1) := by simp
            rw [hfirst, mul_assoc]; congr 2; refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hne : s.1 ≠ a := fun heq ↦ (Finset.mem_erase.mp hs).1 (Fin.ext heq)
            have hiff : (a ≤ s.1) ↔ (a + 1 ≤ s.1) := by omega
            by_cases hsa : a + 1 ≤ s.1 <;> simp [hsa, hiff]
          have hsgn_step : sgnAt (a + 1) =
              (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) * sgnAt a := by
            have hdf : diffSign ⟨a, ha_lt⟩ ↔ sgnAt a ≠ sgnAt (a + 1) := Iff.rfl
            rw [ite_congr (propext hdf) (fun _ ↦ rfl) (fun _ ↦ rfl)]
            rcases hsgn_nz a (by omega) with h1 | h1 <;>
              rcases hsgn_nz (a + 1) (by omega) with h2 | h2 <;> rw [h1, h2] <;> norm_num
          change (∏ s : Fin (k - 1), if a ≤ s.1 ∧ diffSign s then (-1 : ℝ) else 1) =
            sgnAt (k - 1) * sgnAt a
          have hsq : (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) ^ 2 = 1 := by
            split_ifs <;> norm_num
          linear_combination hstep + (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) * ih' +
            (if diffSign ⟨a, ha_lt⟩ then (-1 : ℝ) else 1) * sgnAt (k - 1) * hsgn_step +
            sgnAt (k - 1) * sgnAt a * hsq
      have hspec := hratio (k - 1 - s'.1) (by omega)
      rwa [show k - 1 - (k - 1 - s'.1) = s'.1 by omega] at hspec
    have hsgn_s' : sgnAt s'.1 = Real.sign (x.1 (ord s')) :=
      dite_eq_left (c := (s'.1 < k)) s'.2
    rw [signedStepProfile_apply,
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ i.1 < k - 1) _).symm,
      hpad, hfront]
    simp_rw [hstep_c, Finset.prod_mul_distrib]
    rw [hteles, hsgn_s']; dsimp [ε]; ring
  refine ⟨u, ε, hε_cases, ?_⟩
  ext j; change oddMomentCoord x j = ε * signedStepMoment (fun i ↦ (u i : ℝ)) j
  have hall_r (r : Fin (m + 1)) : Real.sign (x.1 r) *
      ((cutPt x r.succ ^ ((j : ℕ) + 1) - cutPt x r.castSucc ^ ((j : ℕ) + 1)) /
        ((j : ℕ) + 1 : ℝ)) =
      ε * ∫ t in cutPt x r.castSucc..cutPt x r.succ,
        signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ) := by
    by_cases hr : r ∈ nzFin
    · obtain ⟨s, hs⟩ := (nzFin.orderIsoOfFin rfl).surjective ⟨r, hr⟩
      have hord : ord s = r := congrArg Subtype.val hs; subst hord
      have hle := cutPt_castSucc_le_succ x (ord s)
      rw [← integral_pow, ← intervalIntegral.integral_const_mul,
        show (∫ t in cutPt x (ord s).castSucc..cutPt x (ord s).succ,
            Real.sign (x.1 (ord s)) * t ^ (j : ℕ)) =
          ∫ t in cutPt x (ord s).castSucc..cutPt x (ord s).succ,
            ε * (signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ)) from by
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [hσ_agree s ht]; rcases hε_cases with h | h <;> simp [h],
        intervalIntegral.integral_const_mul]
    · have hxr0 : x.1 r = 0 :=
        not_not.mp fun hne ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
      have hcut_eq : cutPt x r.succ = cutPt x r.castSucc := by
        have h := cutPt_succ_sub_castSucc x r; rw [hxr0, abs_zero, mul_zero] at h; linarith
      rw [hxr0, Real.sign_zero, zero_mul, hcut_eq, intervalIntegral.integral_same, mul_zero]
  let aSeq : ℕ → ℝ := fun n ↦ if hn : n ≤ m + 1 then cutPt x ⟨n, by omega⟩ else 1
  have hint_adj (n : ℕ) (hn : n < m + 1) :
      IntervalIntegrable (fun t ↦ signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ))
        volume (aSeq n) (aSeq (n + 1)) := by
    dsimp [aSeq]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact intervalIntegrable_signedStepProfile_mul _ (continuous_pow (j : ℕ)) _ _
  calc oddMomentCoord x j
      = ε * ∑ r : Fin (m + 1), ∫ t in cutPt x r.castSucc..cutPt x r.succ,
          signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ hall_r r
    _ = ε * ∑ n ∈ Finset.range (m + 1), ∫ t in aSeq n..aSeq (n + 1),
          signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ) := by
        congr 1; rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [aSeq]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; rfl
    _ = ε * ∫ t in aSeq 0..aSeq (m + 1),
          signedStepProfile (fun i ↦ (u i : ℝ)) t * t ^ (j : ℕ) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals hint_adj]
    _ = ε * signedStepMoment (fun i ↦ (u i : ℝ)) j := by
        have h0 : aSeq 0 = -1 := cutPt_zero x
        have hlast : aSeq (m + 1) = 1 := by
          change (if hn : m + 1 ≤ m + 1 then cutPt x ⟨m + 1, _⟩ else 1) = 1
          rw [dite_eq_left le_rfl]; exact cutPt_last x
        rw [h0, hlast, signedStepMoment_apply]

private lemma oddMomentMap_ne_zero {m : ℕ} (x : AntipodalSphere (m + 1)) :
    oddMomentMap x ≠ 0 := by
  obtain ⟨_, ε, hε, heq⟩ := exists_tuple_signedStepMoment_eq_oddMomentMap x
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [heq]; exact smul_ne_zero hε0 (signedStepMoment_ne_zero _)

private lemma exists_tuple_realProjectiveSpace_eq {m : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ u : Fin m → Set.Icc (-1 : ℝ) 1,
      _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun i ↦ (u i : ℝ)) =
        _root_.TauCeti.RealProjectiveSpace.mk m v := by
  by_contra hno; push Not at hno
  let Fhat : AntipodalSphere (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun x ↦ ⟨‖oddMomentMap x‖⁻¹ • oddMomentMap x,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (oddMomentMap_ne_zero x))⟩
  have hFhat_cont : Continuous Fhat := Continuous.subtype_mk
    ((continuous_oddMomentMap.norm.inv₀ fun x ↦
      norm_ne_zero_iff.mpr (oddMomentMap_ne_zero x)).smul continuous_oddMomentMap) _
  have hFhat_anti (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (m + 1)) :
      (Fhat (g • x)).1 = zmod2Sign g • (Fhat x).1 := by
    change ‖oddMomentMap (g • x)‖⁻¹ • oddMomentMap (g • x) = _
    rw [oddMomentMap_smul, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul, smul_comm]
  have hFhat_ne (x : AntipodalSphere (m + 1)) : Fhat x ≠ v ∧ Fhat x ≠ -v := by
    obtain ⟨u, ε, hε, heq⟩ := exists_tuple_signedStepMoment_eq_oddMomentMap x
    have hmk : _root_.TauCeti.RealProjectiveSpace.mk m (Fhat x) =
        _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun i ↦ (u i : ℝ)) := by
      rcases hε with rfl | rfl
      · congr 1; ext1; simp [Fhat, heq]
      · rw [show Fhat x = -signedStepUnitMoment (fun i ↦ (u i : ℝ)) by ext1; simp [Fhat, heq],
          _root_.TauCeti.RealProjectiveSpace.mk_neg]
    have hne_mk := hmk ▸ hno u
    exact ⟨fun h ↦ hne_mk (congrArg _ h),
      fun h ↦ hne_mk (by rw [h, _root_.TauCeti.RealProjectiveSpace.mk_neg])⟩
  have hv_ne0 : v.1 ≠ 0 := fun h ↦ by
    have hv1 := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at hv1; norm_num at hv1
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let iso : (ℝ ∙ v.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m hv_ne0).repr
  let projVec (x : AntipodalSphere (m + 1)) : (ℝ ∙ v.1)ᗮ :=
    ⟨(Fhat x).1 - inner ℝ v.1 (Fhat x).1 • v.1, by
      have horth (w : EuclideanSpace ℝ (Fin (m + 1))) :
          inner ℝ v.1 (w - inner ℝ v.1 w • v.1) = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp v.2, one_pow, mul_one, sub_self]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth (Fhat x).1)⟩
  have hproj_ne0 (x : AntipodalSphere (m + 1)) : projVec x ≠ 0 := fun h0 ↦ by
    have hv_eq := sub_eq_zero.mp (congrArg Subtype.val h0)
    have habs1 : |inner ℝ v.1 (Fhat x).1| = 1 := by
      have h1 := congrArg norm hv_eq
      rw [mem_sphere_zero_iff_norm.mp (Fhat x).2, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp v.2, mul_one] at h1; exact h1.symm
    rcases eq_or_eq_neg_of_abs_eq habs1 with hc | hc
    · exact (hFhat_ne x).1 (Subtype.ext (by simpa [hc] using hv_eq))
    · exact (hFhat_ne x).2 (Subtype.ext (by simpa [hc] using hv_eq))
  let G : AntipodalSphere (m + 1) → AntipodalSphere m := fun x ↦
    ⟨‖iso (projVec x)‖⁻¹ • iso (projVec x),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (by
        rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]; exact hproj_ne0 x))⟩
  have hG_cont : Continuous G := by
    have hFval := continuous_subtype_val.comp hFhat_cont
    have hinn : Continuous fun x : AntipodalSphere (m + 1) ↦ inner ℝ v.1 (Fhat x).1 :=
      (continuous_const (y := v.1)).inner hFval
    have hiso_cont : Continuous fun x ↦ iso (projVec x) :=
      iso.continuous.comp (Continuous.subtype_mk
        (hFval.sub (hinn.smul (continuous_const (y := v.1)))) _)
    exact Continuous.subtype_mk ((hiso_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr
      ((LinearIsometryEquiv.map_eq_zero_iff iso).not.mpr (hproj_ne0 x))).smul hiso_cont) _
  have hG_anti (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (m + 1)) :
      G (g • x) = g • G x := by
    have hproj_smul : projVec (g • x) = zmod2Sign g • projVec x := Subtype.ext <| by
      change (Fhat (g • x)).1 - inner ℝ v.1 (Fhat (g • x)).1 • v.1 =
        zmod2Sign g • ((Fhat x).1 - inner ℝ v.1 (Fhat x).1 • v.1)
      rw [hFhat_anti, inner_smul_right, smul_sub, mul_smul]
    apply Subtype.ext
    change ‖iso (projVec (g • x))‖⁻¹ • iso (projVec (g • x)) =
      zmod2Sign g • (‖iso (projVec x)‖⁻¹ • iso (projVec x))
    rw [hproj_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul, smul_comm]
  exact no_antipodal_map_sphere_succ m G hG_cont hG_anti

private noncomputable def iccQuotMap (T : ℝ) (m : ℕ) :
    C(Fin m → Set.Icc (-1 : ℝ) 1, PointedTruncatedSym (AddCircle T) 0 m) :=
  ⟨fun u ↦ PointedTruncatedSym.mk 0 (iccToAddCircle T ∘ u),
    PointedTruncatedSym.continuous_mk.comp (continuous_pi fun i ↦
      (continuous_realToAddCircle T).comp (continuous_subtype_val.comp (continuous_apply i)))⟩

private lemma iccQuotMap_surjective {T : ℝ} [Fact (0 < T)] (m : ℕ) :
    Function.Surjective (iccQuotMap T m) := fun y ↦ by
  induction y using PointedTruncatedSym.ind with | h f =>
  choose t ht hteq using fun i ↦ realToAddCircle_surjective_Icc (f i)
  exact ⟨fun i ↦ ⟨t i, ht i⟩, congrArg (PointedTruncatedSym.mk 0) (funext hteq)⟩

private lemma isQuotientMap_iccQuotMap {T : ℝ} [Fact (0 < T)] (m : ℕ) :
    IsQuotientMap (iccQuotMap T m) :=
  IsQuotientMap.of_surjective_continuous (iccQuotMap_surjective m) (iccQuotMap T m).continuous

private noncomputable def iccProjMap (m : ℕ) :
    C(Fin m → Set.Icc (-1 : ℝ) 1, _root_.TauCeti.RealProjectiveSpace m) :=
  ⟨fun u ↦ _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun i ↦ (u i : ℝ)),
    (_root_.TauCeti.RealProjectiveSpace.continuous_mk m).comp (continuous_signedStepUnitMoment.comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)))⟩

private lemma iccProjMap_factorsThrough {T : ℝ} [Fact (0 < T)] (m : ℕ) :
    Function.FactorsThrough (iccProjMap m) (iccQuotMap T m) := fun u v huv ↦ by
  have hq := (pointedModTwoTupleCycle_iccToAddCircle_eq_iff u v).mp
    (PointedTruncatedSym.mk_eq_mk_iff.mp huv)
  rcases (signedStepMoment_unit_eq_or_neg_iff_filter_modTwoTupleCycle_eq
    (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ))).mpr hq with h | h
  · exact (_root_.TauCeti.RealProjectiveSpace.mk_eq_mk_iff m _ _).mpr (Or.inl (Subtype.ext h))
  · exact (_root_.TauCeti.RealProjectiveSpace.mk_eq_mk_iff m _ _).mpr (Or.inr (Subtype.ext h))

private noncomputable def addCircleHomeomorphAux {T : ℝ} [Fact (0 < T)] (m : ℕ) :
    PointedTruncatedSym (AddCircle T) 0 m ≃ₜ _root_.TauCeti.RealProjectiveSpace m := by
  let Φ : C(PointedTruncatedSym (AddCircle T) 0 m, _root_.TauCeti.RealProjectiveSpace m) :=
    (isQuotientMap_iccQuotMap (T := T) m).lift (iccProjMap m) (iccProjMap_factorsThrough m)
  have hcomp (u : Fin m → Set.Icc (-1 : ℝ) 1) : Φ (iccQuotMap T m u) = iccProjMap m u :=
    congrArg (fun f : C(_, _) ↦ f u)
      ((isQuotientMap_iccQuotMap (T := T) m).lift_comp (iccProjMap m) (iccProjMap_factorsThrough m))
  have hΦ_inj : Function.Injective Φ := fun x₁ x₂ h ↦ by
    obtain ⟨u, rfl⟩ := iccQuotMap_surjective m x₁
    obtain ⟨v, rfl⟩ := iccQuotMap_surjective m x₂
    let uR : Fin m → ℝ := fun i ↦ (u i : ℝ); let vR : Fin m → ℝ := fun i ↦ (v i : ℝ)
    have hM : iccProjMap m u = iccProjMap m v := (hcomp u).symm.trans (h.trans (hcomp v))
    have hunit : ‖signedStepMoment uR‖⁻¹ • signedStepMoment uR =
          ‖signedStepMoment vR‖⁻¹ • signedStepMoment vR ∨
        ‖signedStepMoment uR‖⁻¹ • signedStepMoment uR =
          -(‖signedStepMoment vR‖⁻¹ • signedStepMoment vR) := by
      rcases (_root_.TauCeti.RealProjectiveSpace.mk_eq_mk_iff m _ _).mp hM with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    exact PointedTruncatedSym.mk_eq_mk_iff.mpr ((pointedModTwoTupleCycle_iccToAddCircle_eq_iff u v
      ).mpr ((signedStepMoment_unit_eq_or_neg_iff_filter_modTwoTupleCycle_eq uR vR).mp hunit))
  have hΦ_surj : Function.Surjective Φ := fun p ↦ by
    induction p using _root_.TauCeti.RealProjectiveSpace.inductionOn with | h v =>
    obtain ⟨u, hu⟩ := exists_tuple_realProjectiveSpace_eq v
    exact ⟨iccQuotMap T m u, (hcomp u).trans hu⟩
  exact Φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

private lemma addCircleHomeomorphAux_mk {T : ℝ} [Fact (0 < T)] (m : ℕ)
    (u : Fin m → Set.Icc (-1 : ℝ) 1) :
    addCircleHomeomorphAux (T := T) m
        (PointedTruncatedSym.mk 0 fun i ↦ (((T / 2) * ((u i : ℝ) + 1) : ℝ) : AddCircle T)) =
      _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun i ↦ (u i : ℝ)) :=
  congrArg (fun f : C(_, _) ↦ f u)
    ((isQuotientMap_iccQuotMap (T := T) m).lift_comp (iccProjMap m) (iccProjMap_factorsThrough m))

/-- Mostovoy's circle theorem for `AddCircle T` (`T > 0`): canonical homeomorphism
`PointedTruncatedSym (AddCircle T) 0 m ≃ₜ TauCeti.RealProjectiveSpace m`. -/
noncomputable def PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace {T : ℝ}
    [Fact (0 < T)] (m : ℕ) :
    PointedTruncatedSym (AddCircle T) 0 m ≃ₜ _root_.TauCeti.RealProjectiveSpace m :=
  addCircleHomeomorphAux m

@[simp] theorem PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace_mk {T : ℝ}
    [Fact (0 < T)] (m : ℕ) (u : Fin m → Set.Icc (-1 : ℝ) 1) :
    PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := T) m
        (PointedTruncatedSym.mk 0 fun i ↦ (((T / 2) * ((u i : ℝ) + 1) : ℝ) : AddCircle T)) =
      _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun i ↦ (u i : ℝ)) := by
  exact addCircleHomeomorphAux_mk m u

@[simp] theorem PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace_base {T : ℝ}
    [Fact (0 < T)] (m : ℕ) :
    PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := T) m
        (PointedTruncatedSym.base 0 m) =
      _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun _ ↦ (-1 : ℝ)) := by
  have hbase : PointedTruncatedSym.base (0 : AddCircle T) m =
      PointedTruncatedSym.mk 0
        (fun _ : Fin m ↦ (((T / 2) * (((-1 : ℝ)) + 1) : ℝ) : AddCircle T)) := by
    apply PointedTruncatedSym.toFinsupp_injective
    rw [PointedTruncatedSym.toFinsupp_base, PointedTruncatedSym.toFinsupp_mk]
    ext y; by_cases hy : y = 0
    · subst hy; simp
    · simp [pointedModTwoTupleCycle_apply_of_ne hy, modTwoTupleCycle_apply, Ne.symm hy]
  rw [hbase]
  exact PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace_mk (T := T) m
    (fun _ ↦ ⟨-1, by norm_num⟩)

/-- Mostovoy's circle theorem for `Circle` with basepoint `1`: canonical homeomorphism
`PointedTruncatedSym Circle 1 m ≃ₜ TauCeti.RealProjectiveSpace m`. -/
noncomputable def PointedTruncatedSym.circleHomeomorphRealProjectiveSpace (m : ℕ) :
    PointedTruncatedSym Circle 1 m ≃ₜ _root_.TauCeti.RealProjectiveSpace m :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (PointedTruncatedSym.homeomorphCongr (m := m)
      (e := (AddCircle.homeomorphCircle one_ne_zero).symm)
      (AddCircle.homeomorphCircle_symm_one one_ne_zero)).trans
    (PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := 1) m)

/-- Definitional unfolding of `PointedTruncatedSym.circleHomeomorphRealProjectiveSpace`. -/
theorem PointedTruncatedSym.circleHomeomorphRealProjectiveSpace_def (m : ℕ) :
    PointedTruncatedSym.circleHomeomorphRealProjectiveSpace m =
      let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
      (PointedTruncatedSym.homeomorphCongr (m := m)
          (e := (AddCircle.homeomorphCircle one_ne_zero).symm)
          (AddCircle.homeomorphCircle_symm_one one_ne_zero)).trans
        (PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := 1) m) := by rfl

@[simp] theorem PointedTruncatedSym.circleHomeomorphRealProjectiveSpace_base (m : ℕ) :
    PointedTruncatedSym.circleHomeomorphRealProjectiveSpace m (PointedTruncatedSym.base 1 m) =
      _root_.TauCeti.RealProjectiveSpace.mk m (signedStepUnitMoment fun _ ↦ (-1 : ℝ)) := by
  simp [PointedTruncatedSym.circleHomeomorphRealProjectiveSpace_def]

/-- Mostovoy's circle theorem for unpointed even-degree `AddCircle T` (`T > 0`): canonical
homeomorphism `TruncatedSym (AddCircle T) (2 * k) ≃ₜ TauCeti.RealProjectiveSpace (2 * k)`. -/
noncomputable def TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace {T : ℝ}
    [Fact (0 < T)] (k : ℕ) :
    TruncatedSym (AddCircle T) (2 * k) ≃ₜ _root_.TauCeti.RealProjectiveSpace (2 * k) :=
  (TruncatedSym.evenHomeomorphPointed (AddCircle T) 0 k).trans
    (PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := T) (2 * k))

/-- Definitional unfolding of `TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace`. -/
theorem TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace_def {T : ℝ}
    [Fact (0 < T)] (k : ℕ) :
    TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace (T := T) k =
      (TruncatedSym.evenHomeomorphPointed (AddCircle T) 0 k).trans
        (PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := T) (2 * k)) := by
  rfl

@[simp] theorem TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace_mk {T : ℝ}
    [Fact (0 < T)] (k : ℕ) (f : Fin (2 * k) → AddCircle T) :
    TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace (T := T) k (TruncatedSym.mk f) =
      PointedTruncatedSym.addCircleHomeomorphRealProjectiveSpace (T := T) (2 * k)
        (PointedTruncatedSym.mk 0 f) := by
  simp [TruncatedSym.addCircleEvenHomeomorphRealProjectiveSpace_def]

/-- Mostovoy's circle theorem for unpointed even-degree `Circle`: canonical homeomorphism
`TruncatedSym Circle (2 * k) ≃ₜ TauCeti.RealProjectiveSpace (2 * k)`. -/
noncomputable def TruncatedSym.circleEvenHomeomorphRealProjectiveSpace (k : ℕ) :
    TruncatedSym Circle (2 * k) ≃ₜ _root_.TauCeti.RealProjectiveSpace (2 * k) :=
  (TruncatedSym.evenHomeomorphPointed Circle 1 k).trans
    (PointedTruncatedSym.circleHomeomorphRealProjectiveSpace (2 * k))

/-- Definitional unfolding of `TruncatedSym.circleEvenHomeomorphRealProjectiveSpace`. -/
theorem TruncatedSym.circleEvenHomeomorphRealProjectiveSpace_def (k : ℕ) :
    TruncatedSym.circleEvenHomeomorphRealProjectiveSpace k =
      (TruncatedSym.evenHomeomorphPointed Circle 1 k).trans
        (PointedTruncatedSym.circleHomeomorphRealProjectiveSpace (2 * k)) := by rfl

@[simp] theorem TruncatedSym.circleEvenHomeomorphRealProjectiveSpace_mk (k : ℕ)
    (f : Fin (2 * k) → Circle) :
    TruncatedSym.circleEvenHomeomorphRealProjectiveSpace k (TruncatedSym.mk f) =
      PointedTruncatedSym.circleHomeomorphRealProjectiveSpace (2 * k)
        (PointedTruncatedSym.mk 1 f) := by
  simp [TruncatedSym.circleEvenHomeomorphRealProjectiveSpace_def]
end MostovoyCircle

/-! ### High-degree mod-2 singular cohomology vanishing on projective–contractible wedge sums -/

section WedgeProjectiveVanishing
private lemma exists_preimage_homotopyRel_singleton {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (a₀ : α) {U₀ : Set β} (ha₀ : e a₀ ∈ U₀)
    (hUo : IsOpen U₀)
    (H₀ : (ContinuousMap.id U₀).HomotopyRel (.const U₀ ⟨e a₀, ha₀⟩) {⟨e a₀, ha₀⟩}) :
    ∃ (U : Set α) (hxU : a₀ ∈ U), IsOpen U ∧
      Nonempty ((ContinuousMap.id U).HomotopyRel (.const U ⟨a₀, hxU⟩) {⟨a₀, hxU⟩}) := by
  let U : Set α := e ⁻¹' U₀; have hxU : a₀ ∈ U := ha₀
  have hinv_mem (z : U₀) : e.symm z.1 ∈ U := by change e (e.symm z.1) ∈ U₀; simp [z.2]
  let eU : U ≃ₜ U₀ :=
    { toFun := fun y ↦ ⟨e y.1, y.2⟩, invFun := fun z ↦ ⟨e.symm z.1, hinv_mem z⟩
      left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val)
        fun y ↦ y.2
      continuous_invFun := Continuous.subtype_mk
        (e.symm.continuous.comp continuous_subtype_val) hinv_mem }
  refine ⟨U, hxU, hUo.preimage e.continuous, ⟨{
    toFun := fun p ↦ eU.symm (H₀ (p.1, eU p.2))
    continuous_toFun := eU.symm.continuous.comp (H₀.continuous.comp
      (continuous_fst.prodMk (eU.continuous.comp continuous_snd)))
    map_zero_left := fun _ ↦ by simp [H₀.apply_zero]
    map_one_left := fun y ↦ by
      change eU.symm (H₀ (1, eU y)) = ⟨a₀, hxU⟩
      rw [H₀.apply_one]; exact Subtype.ext (e.symm_apply_apply _)
    prop' := fun t y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      change eU.symm (H₀ (t, ⟨e a₀, ha₀⟩)) = ⟨a₀, hxU⟩
      rw [H₀.eq_fst t (Set.mem_singleton _)]; exact Subtype.ext (e.symm_apply_apply _) }⟩⟩

/-- Every point `x₀ : TauCeti.RealProjectiveSpace n` admits an open neighborhood `U` that
strongly deformation retracts onto `{x₀}`. -/
theorem RealProjectiveSpace.exists_open_homotopyRel_singleton (n : ℕ)
    (x₀ : _root_.TauCeti.RealProjectiveSpace n) :
    ∃ (U : Set (_root_.TauCeti.RealProjectiveSpace n)) (hxU : x₀ ∈ U), IsOpen U ∧
      Nonempty ((ContinuousMap.id U).HomotopyRel (.const U ⟨x₀, hxU⟩) {⟨x₀, hxU⟩}) := by
  induction x₀ using _root_.TauCeti.RealProjectiveSpace.inductionOn with | h v₀ =>
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let f : Sph → ℝ := fun v ↦ |inner ℝ v₀.1 v.1|
  have hf_neg : ∀ v, f (-v) = f v := fun v ↦ by
    change |inner ℝ v₀.1 (-v.1)| = |inner ℝ v₀.1 v.1|; rw [inner_neg_right, abs_neg]
  let g : _root_.TauCeti.RealProjectiveSpace n → ℝ :=
    _root_.TauCeti.RealProjectiveSpace.lift n f hf_neg
  have hg_comp : g ∘ _root_.TauCeti.RealProjectiveSpace.mk n = f :=
    funext (_root_.TauCeti.RealProjectiveSpace.lift_mk n f hf_neg)
  have hg_cont : Continuous g :=
    (_root_.TauCeti.RealProjectiveSpace.isQuotientMap_mk n).continuous_iff.mpr
    (hg_comp ▸ (continuous_const.inner continuous_subtype_val).abs)
  let U : Set (_root_.TauCeti.RealProjectiveSpace n) := g ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U := isOpen_Ioi.preimage hg_cont
  have hmem_U (v : Sph) (hv : 0 < inner ℝ v₀.1 v.1) :
      _root_.TauCeti.RealProjectiveSpace.mk n v ∈ U := by
    change 0 < _root_.TauCeti.RealProjectiveSpace.lift n f hf_neg
      (_root_.TauCeti.RealProjectiveSpace.mk n v)
    rw [_root_.TauCeti.RealProjectiveSpace.lift_mk]; exact abs_pos.mpr (ne_of_gt hv)
  have hv₀_pos : 0 < inner ℝ v₀.1 v₀.1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v₀.2]; norm_num
  let V : Set Sph := {v | 0 < inner ℝ v₀.1 v.1}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  let φ : C(V, U) := ⟨fun v ↦ ⟨_root_.TauCeti.RealProjectiveSpace.mk n v.1, hmem_U v.1 v.2⟩,
    Continuous.subtype_mk ((_root_.TauCeti.RealProjectiveSpace.continuous_mk n).comp
      continuous_subtype_val) _⟩
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ by
    rcases (_root_.TauCeti.RealProjectiveSpace.mk_eq_mk_iff n v₁.1 v₂.1).mp (congrArg Subtype.val h)
      with heq | hneg
    · exact Subtype.ext heq
    · exfalso; have h1 : 0 < inner ℝ v₀.1 v₁.1.1 := v₁.2
      have h2 : 0 < inner ℝ v₀.1 v₂.1.1 := v₂.2
      rw [show v₁.1.1 = -v₂.1.1 from congrArg Subtype.val hneg, inner_neg_right] at h1; linarith
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩; induction y using _root_.TauCeti.RealProjectiveSpace.inductionOn with | h v =>
    have habs : 0 < |inner ℝ v₀.1 v.1| := by
      change 0 < _root_.TauCeti.RealProjectiveSpace.lift n f hf_neg
        (_root_.TauCeti.RealProjectiveSpace.mk n v) at hy
      rwa [_root_.TauCeti.RealProjectiveSpace.lift_mk] at hy
    rcases lt_or_gt_of_ne (abs_pos.mp habs) with hneg | hpos
    · refine ⟨⟨-v, ?_⟩, Subtype.ext (_root_.TauCeti.RealProjectiveSpace.mk_neg n v)⟩
      change 0 < inner ℝ v₀.1 (-v.1); rw [inner_neg_right]; linarith
    · exact ⟨⟨v, hpos⟩, Subtype.ext rfl⟩
  have hφ_open : IsOpenMap φ := fun W hW ↦ by
    rw [hU_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    have himg : Subtype.val '' (φ '' W) =
        _root_.TauCeti.RealProjectiveSpace.mk n '' (Subtype.val '' W) := by
      ext z; constructor
      · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩; exact ⟨w.1, ⟨w, hwW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩; exact ⟨φ w, ⟨w, hwW, rfl⟩, rfl⟩
    rw [himg]
    exact _root_.TauCeti.RealProjectiveSpace.isOpenMap_mk n _ (hV_open.isOpenMap_subtype_val _ hW)
  let e : V ≃ₜ U := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    φ.continuous hφ_inj hφ_open).toHomeomorphOfSurjective hφ_surj
  let v₀V : V := ⟨v₀, hv₀_pos⟩
  let rawH (p : unitInterval × V) : EuclideanSpace ℝ (Fin (n + 1)) :=
    (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • v₀.1
  have hraw_inner (p : unitInterval × V) : 0 < inner ℝ v₀.1 (rawH p) := by
    dsimp [rawH]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp v₀.2, one_pow, mul_one]
    have hp0 : 0 ≤ (p.1 : ℝ) := p.1.2.1; have hpos_v : 0 < inner ℝ v₀.1 p.2.1.1 := p.2.2
    by_cases ht : (p.1 : ℝ) = 1
    · rw [ht]; norm_num
    · have := mul_pos (sub_pos.mpr (lt_of_le_of_ne p.1.2.2 ht)) hpos_v; linarith
  have hraw_ne0 (p : unitInterval × V) : rawH p ≠ 0 := fun h0 ↦ by
    have h := hraw_inner p; rw [h0, inner_zero_right] at h; exact lt_irrefl 0 h
  let H_V : (ContinuousMap.id V).HomotopyRel (.const V v₀V) {v₀V} :=
    { toFun := fun p ↦ ⟨⟨‖rawH p‖⁻¹ • rawH p,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hraw_ne0 p))⟩, by
          change 0 < inner ℝ v₀.1 (‖rawH p‖⁻¹ • rawH p); rw [inner_smul_right]
          exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hraw_ne0 p))) (hraw_inner p)⟩
      continuous_toFun := by
        have hraw_cont : Continuous rawH :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((hraw_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hraw_ne0 p)).smul hraw_cont) _) _
      map_zero_left := fun v ↦ Subtype.ext <| Subtype.ext <| by
        change ‖rawH (0, v)‖⁻¹ • rawH (0, v) = v.1.1
        rw [show rawH (0, v) = v.1.1 by simp [rawH], mem_sphere_zero_iff_norm.mp v.1.2,
          inv_one, one_smul]
      map_one_left := fun _ ↦ Subtype.ext <| Subtype.ext <| by
        change ‖rawH (1, _)‖⁻¹ • rawH (1, _) = v₀.1
        rw [show rawH (1, _) = v₀.1 by simp [rawH], mem_sphere_zero_iff_norm.mp v₀.2,
          inv_one, one_smul]
      prop' := fun t _ hv ↦ by
        rw [Set.mem_singleton_iff] at hv; subst hv; apply Subtype.ext; apply Subtype.ext
        change ‖rawH (t, v₀V)‖⁻¹ • rawH (t, v₀V) = v₀.1
        rw [show rawH (t, v₀V) = v₀.1 by
          dsimp [rawH, v₀V]; rw [← add_smul, sub_add_cancel, one_smul],
          mem_sphere_zero_iff_norm.mp v₀.2, inv_one, one_smul] }
  have hxU : _root_.TauCeti.RealProjectiveSpace.mk n v₀ ∈ U := hmem_U v₀ hv₀_pos
  have he_symm : e.symm ⟨_root_.TauCeti.RealProjectiveSpace.mk n v₀, hxU⟩ = v₀V :=
    (Homeomorph.symm_apply_eq e).mpr rfl
  exact ⟨U, hxU, hU_open, ⟨{
    toFun := fun p ↦ e (H_V (p.1, e.symm p.2))
    continuous_toFun := e.continuous.comp (H_V.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    map_zero_left := fun _ ↦ by simp [H_V.apply_zero]
    map_one_left := fun _ ↦ by simp [H_V.apply_one]; rfl
    prop' := fun t _ hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      change e (H_V (t, e.symm ⟨_root_.TauCeti.RealProjectiveSpace.mk n v₀, hxU⟩)) = _
      rw [he_symm, H_V.eq_fst t (Set.mem_singleton _)]; rfl }⟩⟩

/-- High-degree cohomology vanishing for wedge sums of projective spaces and contractible spaces
over any commutative ring `R` with `(2 : R) = 0`. -/
theorem WedgeSum.isZero_singularCohomology_projective_or_contractible
    (R : Type) [CommRing R] (h2 : (2 : R) = 0)
    {J : Type} {X : J → Type} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)
    (M d : ℕ) (hd : M < d)
    (hX : ∀ j, (∃ m : ℕ, m ≤ M ∧ Nonempty (X j ≃ₜ _root_.TauCeti.RealProjectiveSpace m)) ∨
      (ContractibleSpace (X j) ∧ IsClosed ({x j} : Set (X j)) ∧
        ∃ (U : Set (X j)) (hxU : x j ∈ U), IsOpen U ∧
          Nonempty ((ContinuousMap.id U).HomotopyRel (.const U ⟨x j, hxU⟩) {⟨x j, hxU⟩}))) :
    IsZero ((TopCat.of (_root_.TauCeti.WedgeSum x)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) d) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hclosed (j : J) : IsClosed ({x j} : Set (X j)) := by
    rcases hX j with ⟨_, _, ⟨e⟩⟩ | ⟨_, hcl, _⟩
    · have : T2Space (X j) := e.symm.t2Space; exact isClosed_singleton
    · exact hcl
  have hnbhd (j : J) : ∃ (U : Set (X j)) (hxU : x j ∈ U), IsOpen U ∧
      Nonempty ((ContinuousMap.id U).HomotopyRel (.const U ⟨x j, hxU⟩) {⟨x j, hxU⟩}) := by
    rcases hX j with ⟨n, _, ⟨e⟩⟩ | ⟨_, _, U, hxU, hUo, hH⟩
    · obtain ⟨U₀, hxU₀, hUo, ⟨H₀⟩⟩ :=
        RealProjectiveSpace.exists_open_homotopyRel_singleton n (e (x j))
      exact exists_preimage_homotopyRel_singleton e (x j) hxU₀ hUo H₀
    · exact ⟨U, hxU, hUo, hH⟩
  choose U hxU hUo hU using hnbhd
  let eqv := _root_.TauCeti.WedgeSum.singularCohomologySuccPiEquiv
    (ModuleCat.of R R) R (ModuleCat.of R R) x hclosed hUo hxU hU m
  have hfactor (j : J) : IsZero ((TopCat.of (X j)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1)) := by
    rcases hX j with ⟨n, hnM, ⟨e⟩⟩ | ⟨hc, _⟩
    · exact (_root_.TauCeti.RealProjectiveSpace.isZero_singularCohomology_of_two_eq_zero_of_lt R h2
        (by omega : n < m + 1)).of_iso
        ((_root_.TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R)
          (m + 1)).mapIso
          (TopCat.isoOfHomeo (X := TopCat.of (X j))
            (Y := TopCat.of (_root_.TauCeti.RealProjectiveSpace n)) e).symm.op)
    · have := hc
      exact _root_.TauCeti.isZero_singularCohomology_of_contractibleSpace
        (ModuleCat.of R R) R (ModuleCat.of R R) (TopCat.of (X j)) (Nat.succ_ne_zero m)
  refine IsZero.of_iso ?_ eqv.toModuleIso
  rw [ModuleCat.isZero_iff_subsingleton]; refine ⟨fun _ _ ↦ funext fun j ↦ ?_⟩
  have := ModuleCat.isZero_iff_subsingleton.mp (hfactor j); exact Subsingleton.elim _ _

/-- Specialization of `PaperLib.WedgeSum.isZero_singularCohomology_projective_or_contractible` to
`ZMod 2`. -/
theorem WedgeSum.isZero_singularCohomology_projective_or_contractible_zmod2
    {J : Type} {X : J → Type} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)
    (M d : ℕ) (hd : M < d)
    (hX : ∀ j, (∃ m : ℕ, m ≤ M ∧ Nonempty (X j ≃ₜ _root_.TauCeti.RealProjectiveSpace m)) ∨
      (ContractibleSpace (X j) ∧ IsClosed ({x j} : Set (X j)) ∧
        ∃ (U : Set (X j)) (hxU : x j ∈ U), IsOpen U ∧
          Nonempty ((ContinuousMap.id U).HomotopyRel (.const U ⟨x j, hxU⟩) {⟨x j, hxU⟩}))) :
    IsZero ((TopCat.of (_root_.TauCeti.WedgeSum x)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) d) :=
  WedgeSum.isZero_singularCohomology_projective_or_contractible
    (ZMod 2) (by decide) x M d hd hX
end WedgeProjectiveVanishing

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
private lemma nontrivial_circle : Nontrivial Circle :=
  ⟨⟨1, -1, fun h ↦ by
    have := congrArg (fun z : Circle ↦ (z : ℂ).re) h; norm_num at this⟩⟩

/-- Non-vacuity witness: `PointedTruncatedSym Circle 1 1` is nontrivial. -/
theorem PointedTruncatedSym.nontrivial_circle_one :
    Nontrivial (PointedTruncatedSym Circle 1 1) := by have := nontrivial_circle; infer_instance

/-- Non-vacuity witness: `TruncatedSym Circle 2` is nontrivial. -/
theorem TruncatedSym.nontrivial_circle_two :
    Nontrivial (TruncatedSym Circle 2) := by have := nontrivial_circle; infer_instance

/-- Sharpness witness for `M < d` in `isZero_singularCohomology_projective_or_contractible_zmod2`:
for a one-point wedge of `RealProjectiveSpace M`, degree `d = M` has nontrivial mod-2 cohomology. -/
theorem WedgeSum.nontrivial_singularCohomology_zmod2_wedge_realProjectiveSpace (M : ℕ)
    (x₀ : _root_.TauCeti.RealProjectiveSpace M) :
    Nontrivial ((TopCat.of (_root_.TauCeti.WedgeSum (fun _ : Fin 1 ↦ x₀))).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) M) := by
  let x : Fin 1 → _root_.TauCeti.RealProjectiveSpace M := fun _ ↦ x₀
  let e : _root_.TauCeti.WedgeSum x ≃ₜ _root_.TauCeti.RealProjectiveSpace M :=
    { toFun := _root_.TauCeti.WedgeSum.proj x 0, invFun := _root_.TauCeti.WedgeSum.incl x 0
      left_inv := fun w ↦ by
        induction w using _root_.TauCeti.WedgeSum.ind with
        | base => simp | incl j _ => rw [Fin.fin_one_eq_zero j]; simp
      right_inv := fun _ ↦ by simp
      continuous_toFun := (_root_.TauCeti.WedgeSum.proj x 0).continuous
      continuous_invFun := (_root_.TauCeti.WedgeSum.incl x 0).continuous }
  have hiso : (TopCat.of (_root_.TauCeti.WedgeSum x)).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) M ≅
      (TopCat.of (_root_.TauCeti.RealProjectiveSpace M)).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) M :=
    (_root_.TauCeti.singularCohomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) M).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of (_root_.TauCeti.WedgeSum x))
          (Y := TopCat.of (_root_.TauCeti.RealProjectiveSpace M)) e).symm.op
  let eqv := hiso.toLinearEquiv.trans
    (_root_.TauCeti.RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := M) (ZMod 2)
      (by decide) (le_refl M))
  exact @Equiv.nontrivial _ (ZMod 2) eqv.toEquiv inferInstance
end Witnesses

end PaperLib
