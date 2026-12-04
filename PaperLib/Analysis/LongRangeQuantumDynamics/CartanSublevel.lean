module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Lagrange

/-!
# One-Dimensional and Multivariable Holomorphic Cartan Sublevel Measure Bounds

standard Lean axioms Lebesgue measure bounds for sublevel sets of one-dimensional and
multivariable separately
holomorphic functions via quantile node separation, Lagrange interpolation, iterated `dslope`
division, and the Maximum Modulus Principle, together with uniform sublevel measure bounds for
non-constant periodic holomorphic functions on a strip.

## Main declarations

* `MeasureTheory.exists_separated_points_in_measurableSet`
* `Complex.volume_sublevel_holomorphic_one_dim_le`,
  `Complex.volume_sublevel_holomorphic_one_dim_shifted_le`
* `Complex.volume_sublevel_holomorphic_pi_le`, `Complex.volume_sublevel_holomorphic_pi_shifted_le`
* `Complex.exists_sublevel_bound_of_nonconstant_periodic_holomorphic`,
  `Complex.exists_sublevel_measure_le_of_nonconstant_periodic_holomorphic`
* `Complex.cartan_one_dim_identity_witness`, `Complex.periodic_cosine_fin_two_sublevel_witness`,
  `Complex.constant_periodic_sublevel_counterexample`
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Polynomial Topology

/-! ### Section 1: Well-Separated Points in a Measurable Set -/

namespace MeasureTheory

private lemma lip_quantile_spec {a b μ : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hga : g a = 0) (hgb : g b = μ)
    (hlip : ∀ {x y : ℝ}, a ≤ x → x ≤ y → g y - g x ≤ y - x) :
    let q : ℝ → ℝ := fun y ↦ sInf {x ∈ Set.Icc a b | y ≤ g x}
    (∀ {y : ℝ}, 0 ≤ y → y ≤ μ → q y ∈ Set.Icc a b ∧ g (q y) = y) ∧
      (∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ → y₂ ≤ μ → q y₁ ≤ q y₂) := by
  intro q
  refine ⟨fun {y} hy0 hyμ ↦ ?_, fun {y₁ y₂} h12 hy₂μ ↦
    csInf_le_csInf ⟨a, fun x hx ↦ hx.1.1⟩ ⟨b, right_mem_Icc.mpr hab, by rwa [hgb]⟩
      fun x hx ↦ ⟨hx.1, h12.trans hx.2⟩⟩
  let S := {x ∈ Set.Icc a b | y ≤ g x}
  have hbS : b ∈ S := ⟨right_mem_Icc.mpr hab, by rwa [hgb]⟩
  have hSne : S.Nonempty := ⟨b, hbS⟩
  have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  have hqa : a ≤ q y := le_csInf hSne fun x hx ↦ hx.1.1
  have hqb : q y ≤ b := csInf_le hSbdd hbS
  have hge : y ≤ g (q y) := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (q y) hε)
    linarith [hxS.2, hlip hqa (csInf_le hSbdd hxS)]
  have hle : g (q y) ≤ y := by
    by_cases hqa_eq : q y = a
    · rw [hqa_eq, hga]; exact hy0
    · have hqa_lt : a < q y := lt_of_le_of_ne hqa (Ne.symm hqa_eq)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let x := max a (q y - ε)
      have hxq : x < q y := max_lt hqa_lt (by linarith)
      have hgx_lt : g x < y := by
        by_contra hxge; push Not at hxge
        exact not_le_of_gt hxq (csInf_le hSbdd ⟨⟨le_max_left _ _, hxq.le.trans hqb⟩, hxge⟩)
      linarith [hlip (le_max_left _ _) hxq.le, le_max_right a (q y - ε)]
  exact ⟨⟨hqa, hqb⟩, le_antisymm hle hge⟩

/-- **Well-separated points in a positive-measure subset of a compact interval**: if
$E \subseteq [a, b]$ is measurable with $\mu = \mathrm{vol}(E) > 0$ and $K \ge 1$, then there
exists a strictly increasing $t : \mathrm{Fin}\,K \to \mathbb{R}$ in $E$ with
$(l - j)\,\mu / (2 K) \le t_l - t_j$ whenever $j < l$. -/
theorem exists_separated_points_in_measurableSet {a b : ℝ} {E : Set ℝ}
    (hE_sub : E ⊆ Set.Icc a b) (hE_meas : MeasurableSet E)
    (hE_pos : 0 < (volume E).toReal) {K : ℕ} (hK : 1 ≤ K) :
    ∃ t : Fin K → ℝ, StrictMono t ∧ (∀ j, t j ∈ E) ∧
      ∀ j l : Fin K, j < l →
        ((l : ℝ) - (j : ℝ)) * ((volume E).toReal / (2 * (K : ℝ))) ≤ t l - t j := by
  let μ : ℝ := (volume E).toReal
  have hab : a ≤ b := le_of_not_gt fun hba ↦ hE_pos.ne' <| by
    rw [eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_le_of_gt hba ((hE_sub hx).1.trans (hE_sub hx).2)]; simp
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Set.Icc a b) ≠ ⊤) (measure_mono hE_sub)
  let g : ℝ → ℝ := fun x ↦ (volume (E ∩ Set.Icc a x)).toReal
  have hga : g a = 0 := by
    have hle : volume (E ∩ Set.Icc a a) ≤ volume ({a} : Set ℝ) :=
      measure_mono fun x hx ↦ by simpa only [Icc_self, mem_singleton_iff] using hx.2
    rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle; dsimp [g]; rw [hle]; simp
  have hgb : g b = μ := by dsimp [g, μ]; rw [inter_eq_left.mpr hE_sub]
  have hg_diff {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) :
      g y - g x = (volume (E ∩ Set.Ioc x y)).toReal := by
    have hdisj : Disjoint (E ∩ Set.Icc a x) (E ∩ Set.Ioc x y) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1)
    have hunion : E ∩ Set.Icc a y = (E ∩ Set.Icc a x) ∪ (E ∩ Set.Ioc x y) := by
      rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc hax hxy]
    have hadd : g y = g x + (volume (E ∩ Set.Ioc x y)).toReal := by
      dsimp [g]; rw [hunion, measure_union hdisj (hE_meas.inter measurableSet_Ioc),
        ENNReal.toReal_add (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))
          (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))]
    linarith
  have hg_lip {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) : g y - g x ≤ y - x := by
    rw [hg_diff hax hxy]
    exact (ENNReal.toReal_mono (by simp : volume (Set.Ioc x y) ≠ ⊤)
      (measure_mono inter_subset_right)).trans_eq
      (by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)])
  obtain ⟨hq_spec, hq_mono⟩ := lip_quantile_spec hab hga hgb hg_lip
  let q : ℝ → ℝ := fun y ↦ sInf {x ∈ Set.Icc a b | y ≤ g x}
  let δ : ℝ := μ / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hδ_pos : 0 < δ := div_pos hE_pos (by positivity)
  have hmul_2K : 2 * (K : ℝ) * δ = μ := mul_div_cancel₀ μ (by positivity)
  have hnode : ∀ j : Fin K, ∃ x ∈ E, q (2 * (j : ℝ) * δ) < x ∧ x ≤ q ((2 * (j : ℝ) + 1) * δ) := by
    intro j
    have hj_real : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hy1_nn : 0 ≤ 2 * (j : ℝ) * δ := by positivity
    have hy1_le : 2 * (j : ℝ) * δ ≤ (2 * (j : ℝ) + 1) * δ := by nlinarith
    have hy2_le : (2 * (j : ℝ) + 1) * δ ≤ μ := by nlinarith
    have hq1 := hq_spec hy1_nn (hy1_le.trans hy2_le)
    have hq2 := hq_spec (hy1_nn.trans hy1_le) hy2_le
    have hvol : (volume (E ∩ Set.Ioc (q (2 * (j : ℝ) * δ))
        (q ((2 * (j : ℝ) + 1) * δ)))).toReal = δ := by
      rw [← hg_diff hq1.1.1 (hq_mono hy1_le hy2_le), hq1.2, hq2.2]; ring
    have hne : (E ∩ Set.Ioc (q (2 * (j : ℝ) * δ)) (q ((2 * (j : ℝ) + 1) * δ))).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty, ENNReal.toReal_zero] at hvol; linarith
    obtain ⟨x, hxE, hxI⟩ := hne; exact ⟨x, hxE, hxI.1, hxI.2⟩
  choose t htE htl htr using hnode
  have hsep : ∀ j l : Fin K, j < l → ((l : ℝ) - (j : ℝ)) * δ ≤ t l - t j := fun j l hjl ↦ by
    have hjl_real : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ l from hjl)
    have hl_real : (l : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast l.isLt
    have hyj_nn : 0 ≤ (2 * (j : ℝ) + 1) * δ := by positivity
    have hy_le : (2 * (j : ℝ) + 1) * δ ≤ 2 * (l : ℝ) * δ := by nlinarith
    have hyl_le : 2 * (l : ℝ) * δ ≤ μ := by nlinarith
    have hqj := hq_spec hyj_nn (hy_le.trans hyl_le)
    have hql := hq_spec (hyj_nn.trans hy_le) hyl_le
    have hlip := hg_lip hqj.1.1 (hq_mono hy_le hyl_le)
    rw [hqj.2, hql.2] at hlip; nlinarith [htr j, htl l]
  refine ⟨t, fun j l hjl ↦ ?_, htE, hsep⟩
  have hjl_real : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ l from hjl)
  nlinarith [hsep j l hjl]

end MeasureTheory

/-! ### Section 2: One-Dimensional Holomorphic Cartan Sublevel Bound -/

namespace Complex

private lemma measurableSet_inter_lt_of_continuousOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} (hs : IsClosed s)
    {f : α → ℝ} (hf : ContinuousOn f s) (c : ℝ) :
    MeasurableSet {x : α | x ∈ s ∧ f x < c} := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_Iio.preimage hf.domRestrict)
  have heq : {x : α | x ∈ s ∧ f x < c} = s ∩ U := Set.ext fun x ↦
    ⟨fun ⟨hxs, hfx⟩ ↦ ⟨hxs, by
      change (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → α) ⁻¹' U; rwa [hU_eq]⟩,
     fun ⟨hxs, hxU⟩ ↦ ⟨hxs, by
      have h : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → α) ⁻¹' U := hxU; rwa [hU_eq] at h⟩⟩
  exact heq ▸ hs.measurableSet.inter hU_open.measurableSet

private noncomputable def divNodes : List ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | [], f => f
  | c :: cs, f => divNodes cs (dslope f c)

private lemma divNodes_differentiableOn_and_mul_eq {U : Set ℂ} (hU : IsOpen U)
    {cs : List ℂ} (hnodup : cs.Nodup) (hmem : ∀ c ∈ cs, c ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hzero : ∀ c ∈ cs, f c = 0) :
    DifferentiableOn ℂ (divNodes cs f) U ∧
      ∀ z : ℂ, (cs.map fun c ↦ z - c).prod * divNodes cs f z = f z := by
  induction cs generalizing f with
  | nil => exact ⟨hf, fun _ ↦ by simp [divNodes]⟩
  | cons c cs ih =>
      obtain ⟨hc_not_mem, hcs_nodup⟩ := List.nodup_cons.mp hnodup
      have hf' : DifferentiableOn ℂ (dslope f c) U :=
        (Complex.differentiableOn_dslope (hU.mem_nhds (hmem c List.mem_cons_self))).mpr hf
      have hmul_c : ∀ z : ℂ, (z - c) * dslope f c z = f z := fun z ↦ by
        simpa only [smul_eq_mul] using sub_smul_dslope_of_zero (hzero c List.mem_cons_self) z
      have hzero' : ∀ c' ∈ cs, dslope f c c' = 0 := fun c' hc' ↦ by
        have hne : c' - c ≠ 0 := sub_ne_zero.mpr fun heq ↦ hc_not_mem (heq ▸ hc')
        have h0 : (c' - c) * dslope f c c' = 0 := by
          rw [hmul_c, hzero c' (List.mem_cons_of_mem c hc')]
        exact (mul_eq_zero.mp h0).resolve_left hne
      obtain ⟨hd_cs, hmul_cs⟩ :=
        ih hcs_nodup (fun c' hc' ↦ hmem c' (List.mem_cons_of_mem c hc')) hf' hzero'
      refine ⟨hd_cs, fun z ↦ ?_⟩
      simp only [divNodes, List.map_cons, List.prod_cons, mul_assoc]
      rw [hmul_cs z, hmul_c z]

private lemma pow_le_exp_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [zero_add, Nat.cast_one, one_pow, Nat.factorial_one, mul_one]
        exact Real.one_le_exp zero_le_one
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
          calc (1 + 1 / (n : ℝ)) ^ n
              ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
            _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne']
        have h2 : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
          rw [← show (1 + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) + 1 by field_simp [hn_pos.ne'], mul_pow]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        calc (((n + 1 : ℕ) : ℝ)) ^ (n + 1)
            = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by push_cast; rw [pow_succ']
          _ ≤ ((n : ℝ) + 1) * (Real.exp 1 * (Real.exp (n : ℝ) * (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (h2.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le)) (by positivity)
          _ = Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; rw [Real.exp_add]; ring

private lemma prod_range_sub_eq_factorial : ∀ K : ℕ,
    (∏ l ∈ Finset.range K, ((K : ℝ) - (l : ℝ))) = (K.factorial : ℝ)
  | 0 => by simp
  | K + 1 => by
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero,
        Finset.prod_congr rfl fun k _ ↦ (by push_cast; ring :
          (((K + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = (K : ℝ) - (k : ℝ)),
        prod_range_sub_eq_factorial K, Nat.factorial_succ]
      push_cast; ring

private lemma prod_erase_abs_sub_eq_mul_factorial : ∀ (K m : ℕ), m < K →
    (∏ l ∈ (Finset.range K).erase m, |(m : ℝ) - (l : ℝ)|) =
      (m.factorial : ℝ) * ((K - 1 - m).factorial : ℝ)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | K + 1, m, hm => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
      · rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self,
          Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
          ← prod_range_sub_eq_factorial m]
        refine Finset.prod_congr rfl fun l hl ↦ abs_of_nonneg ?_
        have hl' : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hl).le
        linarith
      · have hK_mem : K ∈ (Finset.range (K + 1)).erase m :=
          Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_range.mpr (Nat.lt_succ_self K)⟩
        have her : ((Finset.range (K + 1)).erase m).erase K = (Finset.range K).erase m := by
          ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [← Finset.mul_prod_erase _ _ hK_mem, her, prod_erase_abs_sub_eq_mul_factorial K m hlt]
        have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmK), ← Nat.cast_sub hlt.le,
          Nat.add_sub_cancel, show K - m = (K - 1 - m) + 1 by omega]
        push_cast [Nat.factorial_succ (K - 1 - m)]; ring

private lemma prod_fin_erase_abs_sub_ge {K : ℕ} (hK : 2 ≤ K) (j : Fin K) :
    ((K : ℝ) / (4 * Real.exp 1)) ^ (K - 1) ≤
      ∏ l ∈ (Finset.univ : Finset (Fin K)).erase j, |(j : ℝ) - (l : ℝ)| := by
  have hprod_eq : (∏ l ∈ (Finset.univ : Finset (Fin K)).erase j, |(j : ℝ) - (l : ℝ)|) =
      (j.1.factorial : ℝ) * ((K - 1 - j.1).factorial : ℝ) := by
    rw [← prod_erase_abs_sub_eq_mul_factorial K j.1 j.2]
    refine Finset.prod_bij (fun l _ ↦ l.1)
      (fun l hl ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h), Finset.mem_range.mpr l.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hmj, hmr⟩ := Finset.mem_erase.mp hm
    exact ⟨⟨m, Finset.mem_range.mp hmr⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ hmj (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
  have hj_le : j.1 ≤ K - 1 := Nat.le_sub_one_of_lt j.2
  have hchoose_id : ((K - 1).choose j.1 : ℝ) * (j.1.factorial : ℝ) *
      ((K - 1 - j.1).factorial : ℝ) = ((K - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
  have hchoose_le : ((K - 1).choose j.1 : ℝ) ≤ 2 ^ (K - 1) := by
    exact_mod_cast (Nat.sum_range_choose (K - 1) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) : (K - 1).choose j.1 ≤ 2 ^ (K - 1))
  rw [hprod_eq, div_pow, div_le_iff₀ (by positivity)]
  calc (K : ℝ) ^ (K - 1)
      ≤ (2 : ℝ) ^ (K - 1) * ((K - 1 : ℕ) : ℝ) ^ (K - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg K)
          (by exact_mod_cast (show K ≤ 2 * (K - 1) by omega)) _
    _ ≤ (2 : ℝ) ^ (K - 1) * (Real.exp ((K - 1 : ℕ) : ℝ) * ((K - 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (pow_le_exp_mul_factorial (K - 1)) (by positivity)
    _ = (2 : ℝ) ^ (K - 1) * (Real.exp 1) ^ (K - 1) *
          (((K - 1).choose j.1 : ℝ) * (j.1.factorial : ℝ) * ((K - 1 - j.1).factorial : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_one, hchoose_id]; ring
    _ ≤ (2 : ℝ) ^ (K - 1) * (Real.exp 1) ^ (K - 1) *
          ((2 : ℝ) ^ (K - 1) * (j.1.factorial : ℝ) * ((K - 1 - j.1).factorial : ℝ)) := by gcongr
    _ = ((j.1.factorial : ℝ) * ((K - 1 - j.1).factorial : ℝ)) * (4 * Real.exp 1) ^ (K - 1) := by
        rw [show (4 : ℝ) * Real.exp 1 = 2 * 2 * Real.exp 1 by ring, mul_pow, mul_pow]; ring

private lemma four_sevenths_le_exp_neg_half : (4 / 7 : ℝ) ≤ Real.exp (-1 / 2) := by
  have hlt : (Real.exp (1 / 2)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hle : Real.exp (1 / 2) ≤ (4 / 7 : ℝ)⁻¹ :=
    (show Real.exp (1 / 2) ≤ 7 / 4 by nlinarith [Real.exp_pos (1 / 2)]).trans_eq (by norm_num)
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr hle

private lemma four_mul_le_four_pow : ∀ K : ℕ, 2 ≤ K → 4 * (K : ℝ) ≤ (4 : ℝ) ^ K
  | 0, h | 1, h => absurd h (by omega)
  | 2, _ => by norm_num
  | K + 3, _ => by
      have ih := four_mul_le_four_pow (K + 2) (by omega)
      have hpow_ge : (4 : ℝ) ≤ (4 : ℝ) ^ (K + 2) :=
        (pow_one (4 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hstep : (4 : ℝ) ^ (K + 3) = 4 * (4 : ℝ) ^ (K + 2) := by ring
      calc 4 * ((K + 3 : ℕ) : ℝ) = 4 * ((K + 2 : ℕ) : ℝ) + 4 := by push_cast; ring
        _ ≤ (4 : ℝ) ^ (K + 3) := by linarith

private lemma lagrange_norm_le_on_closedBall {K : ℕ} (hK : 2 ≤ K) {r μ B : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hB : 0 ≤ B) {t : Fin K → ℝ} (ht_mono : StrictMono t)
    (ht_Icc : ∀ j, t j ∈ Set.Icc (-r / 3) (r / 3))
    (ht_sep : ∀ j l : Fin K, j < l → ((l : ℝ) - (j : ℝ)) * (μ / (2 * (K : ℝ))) ≤ t l - t j)
    {g : ℂ → ℂ} (hg_le : ∀ j, ‖g (t j : ℂ)‖ ≤ B)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) :
    ‖(Lagrange.interpolate Finset.univ (fun j : Fin K ↦ (t j : ℂ))
        (fun j ↦ g (t j : ℂ))).eval w‖ ≤
      (K : ℝ) * B * (16 * Real.exp 1 * r / μ) ^ (K - 1) := by
  let v : Fin K → ℂ := fun j ↦ (t j : ℂ)
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [show (Lagrange.interpolate Finset.univ v (fun j ↦ g (v j))).eval w =
      ∑ j : Fin K, g (v j) * (Lagrange.basis Finset.univ v j).eval w by
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp]
  have hterm : ∀ j : Fin K, ‖g (v j) * (Lagrange.basis Finset.univ v j).eval w‖ ≤
      B * (16 * Real.exp 1 * r / μ) ^ (K - 1) := fun j ↦ by
    rw [norm_mul]
    have hcard_er : (Finset.univ.erase j : Finset (Fin K)).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hb_eq : (Lagrange.basis Finset.univ v j).eval w =
        ∏ l ∈ Finset.univ.erase j, (v j - v l)⁻¹ * (w - v l) := by
      rw [Lagrange.basis, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [Lagrange.basisDivisor]
    have hnum : (∏ l ∈ Finset.univ.erase j, ‖w - v l‖) ≤ (2 * r) ^ (K - 1) := by
      calc (∏ l ∈ Finset.univ.erase j, ‖w - v l‖)
          ≤ ∏ _l ∈ Finset.univ.erase j, (2 * r) :=
            Finset.prod_le_prod₀ (fun l _ ↦ norm_nonneg (w - v l)) fun l _ ↦ by
              have hvl : ‖v l‖ ≤ r / 3 := by
                dsimp [v]; rw [Complex.norm_real, Real.norm_eq_abs]
                exact abs_le.mpr ⟨by linarith [(ht_Icc l).1], by linarith [(ht_Icc l).2]⟩
              linarith [norm_sub_le w (v l)]
        _ = (2 * r) ^ (K - 1) := by rw [Finset.prod_const, hcard_er]
    have hden_sep : ∀ l ∈ (Finset.univ : Finset (Fin K)).erase j,
        |(j : ℝ) - (l : ℝ)| * (μ / (2 * (K : ℝ))) ≤ ‖v j - v l‖ := fun l hl ↦ by
      rw [show ‖v j - v l‖ = |t j - t l| by
        dsimp [v]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hl).1 with hlt | hgt
      · have hjl : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt.le
        rw [abs_of_nonneg (sub_nonneg.mpr hjl), abs_of_nonneg (by linarith [ht_mono hlt])]
        exact ht_sep l j hlt
      · have hlj : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hgt.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlj), abs_sub_comm,
          abs_of_nonneg (by linarith [ht_mono hgt])]
        exact ht_sep j l hgt
    have hden_lb : (μ / (8 * Real.exp 1)) ^ (K - 1) ≤ ∏ l ∈ Finset.univ.erase j, ‖v j - v l‖ := by
      have h1 : (∏ l ∈ Finset.univ.erase j, |(j : ℝ) - (l : ℝ)|) *
          (μ / (2 * (K : ℝ))) ^ (K - 1) ≤ ∏ l ∈ Finset.univ.erase j, ‖v j - v l‖ := by
        rw [show (μ / (2 * (K : ℝ))) ^ (K - 1) =
          ∏ _l ∈ Finset.univ.erase j, (μ / (2 * (K : ℝ))) by rw [Finset.prod_const, hcard_er],
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀
          (fun l _ ↦ mul_nonneg (abs_nonneg ((j : ℝ) - (l : ℝ))) (by positivity)) hden_sep
      have h2 := mul_le_mul_of_nonneg_right (prod_fin_erase_abs_sub_ge hK j)
        (by positivity : 0 ≤ (μ / (2 * (K : ℝ))) ^ (K - 1))
      have h3 : ((K : ℝ) / (4 * Real.exp 1)) ^ (K - 1) * (μ / (2 * (K : ℝ))) ^ (K - 1) =
          (μ / (8 * Real.exp 1)) ^ (K - 1) := by
        rw [← mul_pow]; congr 1; field_simp [hK_pos.ne', (Real.exp_pos 1).ne']; ring
      exact (h3 ▸ h2).trans h1
    have hbasis : ‖(Lagrange.basis Finset.univ v j).eval w‖ ≤
        (16 * Real.exp 1 * r / μ) ^ (K - 1) := by
      rw [hb_eq, norm_prod]; simp only [norm_mul, norm_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, inv_mul_eq_div]
      exact (div_le_div₀ (by positivity) hnum (by positivity) hden_lb).trans_eq
        (by rw [← div_pow]; congr 1; field_simp [hμ.ne', (Real.exp_pos 1).ne']; ring)
    exact mul_le_mul (hg_le j) hbasis (norm_nonneg _) hB
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))

private lemma cartan_one_dim_algebra_bound {K : ℕ} {r μ M m H : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hmM : m ≤ M) (hH : 0 < H)
    (hK_lb : 4 * (M - m + 1) ≤ (K : ℝ)) (hK_ub : (K : ℝ) ≤ 5 * (M - m + 1)) (hK_gt3 : 3 < K)
    (hdiff : Real.exp m ≤ (K : ℝ) * Real.exp (m - H) * (16 * Real.exp 1 * r / μ) ^ (K - 1) +
      (4 / 7 : ℝ) ^ K * (Real.exp M +
        (K : ℝ) * Real.exp (m - H) * (16 * Real.exp 1 * r / μ) ^ (K - 1)))
    (hμ_le_r : μ ≤ r) :
    μ ≤ 200 * r * Real.exp (-(1 / 5 : ℝ) * H / (M - m + 1)) := by
  let D : ℝ := M - m + 1; have hK_ge2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let ratio : ℝ := 16 * Real.exp 1 * r / μ
  have hratio_ge1 : 1 ≤ ratio := (one_le_div hμ).mpr (by nlinarith [Real.one_le_exp zero_le_one])
  let B_L : ℝ := (K : ℝ) * Real.exp (m - H) * ratio ^ (K - 1)
  have h47_M : (4 / 7 : ℝ) ^ K * Real.exp M ≤ (1 / 2) * Real.exp m := by
    have hpow : (4 / 7 : ℝ) ^ K ≤ Real.exp (-(K : ℝ) / 2) :=
      (pow_le_pow_left₀ (by norm_num) four_sevenths_le_exp_neg_half K).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf)
    have hexp_neg2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith [Real.add_one_le_exp 2])
    calc (4 / 7 : ℝ) ^ K * Real.exp M ≤ Real.exp (-(K : ℝ) / 2) * Real.exp M := by gcongr
      _ = Real.exp (M - (K : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (m - 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2) * Real.exp m := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 / 2) * Real.exp m := by gcongr
  have hmain_x0 : Real.exp m ≤ 2 * B_L + (1 / 2) * Real.exp m := by
    have h47_le1 : (4 / 7 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hB_nn : 0 ≤ B_L := by positivity
    nlinarith [show Real.exp m ≤ B_L + (4 / 7 : ℝ) ^ K * (Real.exp M + B_L) from hdiff]
  have hBL_pow : B_L ≤ (K : ℝ) * Real.exp (m - H) * ratio ^ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio_ge1 (Nat.sub_le K 1)) (by positivity)
  have hexpH_pow : (Real.exp (H / (K : ℝ))) ^ K ≤ (200 * r / μ) ^ K := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hK_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (show (1 / 2) * Real.exp m ≤ 2 * ((K : ℝ) * Real.exp (m - H) * ratio ^ K) by linarith)
      (by positivity : 0 ≤ 2 * Real.exp (H - m))
    have heq1 : 2 * Real.exp (H - m) * ((1 / 2) * Real.exp m) = Real.exp H := by
      rw [show 2 * Real.exp (H - m) * ((1 / 2) * Real.exp m) =
        Real.exp (H - m) * Real.exp m by ring, ← Real.exp_add]; ring_nf
    have heq2 : 2 * Real.exp (H - m) * (2 * ((K : ℝ) * Real.exp (m - H) * ratio ^ K)) =
        4 * (K : ℝ) * ratio ^ K := by
      rw [show 2 * Real.exp (H - m) * (2 * ((K : ℝ) * Real.exp (m - H) * ratio ^ K)) =
        4 * (K : ℝ) * (Real.exp (H - m) * Real.exp (m - H)) * ratio ^ K by ring,
        ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]
    rw [heq1, heq2] at hmul
    calc Real.exp H ≤ (4 : ℝ) ^ K * ratio ^ K :=
          hmul.trans (mul_le_mul_of_nonneg_right (four_mul_le_four_pow K hK_ge2) (by positivity))
      _ = (64 * Real.exp 1 * r / μ) ^ K := by rw [← mul_pow]; congr 1; dsimp [ratio]; ring
      _ ≤ (200 * r / μ) ^ K :=
          pow_le_pow_left₀ (by positivity) (by gcongr; linarith [Real.exp_one_lt_d9]) K
  have hroot : Real.exp (H / (K : ℝ)) ≤ 200 * r / μ :=
    le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by positivity) hexpH_pow
  have h2 : μ ≤ 200 * r * Real.exp (-(H / (K : ℝ))) := by
    rw [Real.exp_neg]; exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr
      (by rwa [le_div_iff₀ hμ, mul_comm] at hroot)
  have hdiv_le : (1 / 5 : ℝ) * H / D ≤ H / (K : ℝ) := by
    rw [show (1 / 5 : ℝ) * H / D = H / (5 * D) by field_simp [show D ≠ 0 by linarith]]
    exact div_le_div_of_nonneg_left hH.le hK_pos hK_ub
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((by ring : -(1 / 5 : ℝ) * H / D = -((1 / 5 : ℝ) * H / D)) ▸
      neg_le_neg hdiv_le)) (by positivity))

/-- **One-dimensional holomorphic Cartan sublevel measure bound**: if $r > 0$,
$g : \mathbb{C} \to \mathbb{C}$ is complex differentiable on $B(0, 2 r)$, $m \le M$, $H > 0$,
$\|g(z)\| \le e^M$ on $\overline{B}(0, 3 r / 2)$, and $e^m \le \|g(x_0)\|$ for some
$x_0 \in [-r / 3, r / 3]$, then
$\mathrm{vol}(\{x \in [-r / 3, r / 3] : \|g(x)\| < e^{m - H}\}) \le 200 r e^{-H / (5(M - m + 1))}$.
-/
theorem volume_sublevel_holomorphic_one_dim_le {r M m H : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (2 * r))) (hmM : m ≤ M)
    (hH : 0 < H) (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * r / 2), ‖g z‖ ≤ Real.exp M)
    (hm : ∃ x₀ ∈ Set.Icc (-r / 3) (r / 3), Real.exp m ≤ ‖g (x₀ : ℂ)‖) :
    volume {x : ℝ | x ∈ Set.Icc (-r / 3) (r / 3) ∧ ‖g (x : ℂ)‖ < Real.exp (m - H)} ≤
      ENNReal.ofReal (200 * r * Real.exp (-(1 / 5 : ℝ) * H / (M - m + 1))) := by
  let E : Set ℝ := {x : ℝ | x ∈ Set.Icc (-r / 3) (r / 3) ∧ ‖g (x : ℂ)‖ < Real.exp (m - H)}
  have hIcc_ball : ∀ x ∈ Set.Icc (-r / 3) (r / 3), (x : ℂ) ∈ Metric.ball (0 : ℂ) (2 * r) := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hE_meas : MeasurableSet E := measurableSet_inter_lt_of_continuousOn isClosed_Icc
    (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_ball).norm _
  have hE_sub : E ⊆ Set.Icc (-r / 3) (r / 3) := fun _ hx ↦ hx.1
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Set.Icc (-r / 3) (r / 3)) ≠ ⊤) (measure_mono hE_sub)
  let μ : ℝ := (volume E).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ μ) with hμ0 | hμ_pos
  · rw [(ENNReal.toReal_eq_zero_iff (volume E)).mp hμ0.symm |>.resolve_right hE_fin]; simp
  · have hμ_le_r : μ ≤ r := by
      have hle := ENNReal.toReal_mono
        (by simp : volume (Set.Icc (-r / 3) (r / 3)) ≠ ⊤) (measure_mono hE_sub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    let D : ℝ := M - m + 1; have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith
    let K : ℕ := Nat.ceil (4 * D); have hK_lb : 4 * D ≤ (K : ℝ) := Nat.le_ceil (4 * D)
    have hK_gt3 : 3 < K := by exact_mod_cast (show (3 : ℝ) < (K : ℝ) by linarith)
    have hK_ub : (K : ℝ) ≤ 5 * D := by
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * D)).le]
    obtain ⟨t, ht_mono, htE, ht_sep⟩ := MeasureTheory.exists_separated_points_in_measurableSet
      hE_sub hE_meas hμ_pos (show 1 ≤ K by omega)
    let v : Fin K → ℂ := fun j ↦ (t j : ℂ)
    have hv_inj : Function.Injective v := fun _ _ h ↦ ht_mono.injective (Complex.ofReal_injective h)
    let L_poly : ℂ[X] := Lagrange.interpolate Finset.univ v (fun j ↦ g (v j))
    let cs : List ℂ := (List.finRange K).map v
    obtain ⟨hQ_diff, hQ_mul⟩ := divNodes_differentiableOn_and_mul_eq isOpen_ball
      ((List.nodup_finRange K).map hv_inj)
      (fun c hc ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact hIcc_ball _ (htE j).1)
      (hg.sub L_poly.differentiableOn)
      (fun c hc ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; dsimp [L_poly]
        rw [Lagrange.eval_interpolate_at_node _ hv_inj.injOn (Finset.mem_univ j), sub_self])
    let Q : ℂ → ℂ := divNodes cs (g - fun z ↦ L_poly.eval z)
    have hQ_eq : ∀ z : ℂ, (∏ j : Fin K, (z - v j)) * Q z = g z - L_poly.eval z := fun z ↦ by
      rw [Fin.prod_univ_def, show (List.finRange K).map (fun j ↦ z - v j) =
        cs.map (fun c ↦ z - c) by simp [cs, List.map_map]]; exact hQ_mul z
    let B_L : ℝ := (K : ℝ) * Real.exp (m - H) * (16 * Real.exp 1 * r / μ) ^ (K - 1)
    have hL_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (3 * r / 2), ‖L_poly.eval w‖ ≤ B_L :=
      fun w hw ↦ lagrange_norm_le_on_closedBall (by omega) hr hμ_pos (Real.exp_pos _).le ht_mono
        (fun j ↦ (htE j).1) ht_sep (fun j ↦ (htE j).2.le) hw
    have hQ_dcc : DiffContOnCl ℂ Q (Metric.ball (0 : ℂ) (3 * r / 2)) :=
      ⟨hQ_diff.mono (Metric.ball_subset_ball (by linarith)),
        (hQ_diff.mono (closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by linarith)))).continuousOn⟩
    have hQ_front : ∀ z ∈ frontier (Metric.ball (0 : ℂ) (3 * r / 2)),
        ‖Q z‖ ≤ (Real.exp M + B_L) / (7 * r / 6) ^ K := fun z hz ↦ by
      have hzs := frontier_ball_subset_sphere hz; have hzc := sphere_subset_closedBall hzs
      have hz_norm : ‖z‖ = 3 * r / 2 := by simpa [dist_zero_right] using hzs
      have hprod_lb : (7 * r / 6) ^ K ≤ ∏ j : Fin K, ‖z - v j‖ := by
        calc (7 * r / 6) ^ K = ∏ _j : Fin K, (7 * r / 6) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin K, ‖z - v j‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
                have hvj : ‖v j‖ ≤ r / 3 := by
                  dsimp [v]; rw [Complex.norm_real, Real.norm_eq_abs]
                  exact abs_le.mpr ⟨by linarith [(htE j).1.1], by linarith [(htE j).1.2]⟩
                linarith [norm_sub_norm_le z (v j)]
      have hmul_norm : (∏ j : Fin K, ‖z - v j‖) * ‖Q z‖ ≤ Real.exp M + B_L := by
        rw [← norm_prod, ← norm_mul, hQ_eq z]
        exact (norm_sub_le _ _).trans (add_le_add (hM z hzc) (hL_bound z hzc))
      exact ((le_div_iff₀' (lt_of_lt_of_le (by positivity) hprod_lb)).mpr hmul_norm).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb)
    obtain ⟨x₀, hx₀_Icc, hx₀_lb⟩ := hm
    have hx₀_cl : (x₀ : ℂ) ∈ closure (Metric.ball (0 : ℂ) (3 * r / 2)) :=
      subset_closure (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith [hx₀_Icc.1], by linarith [hx₀_Icc.2]⟩)
    have hQ_x0 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQ_dcc hQ_front hx₀_cl
    have hprod_x0 : (∏ j : Fin K, ‖(x₀ : ℂ) - v j‖) ≤ (2 * r / 3) ^ K := by
      calc (∏ j : Fin K, ‖(x₀ : ℂ) - v j‖) ≤ ∏ _j : Fin K, (2 * r / 3) :=
            Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg ((x₀ : ℂ) - v j)) fun j _ ↦ by
              dsimp [v]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact abs_le.mpr
                ⟨by linarith [hx₀_Icc.1, (htE j).1.2], by linarith [hx₀_Icc.2, (htE j).1.1]⟩
        _ = (2 * r / 3) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiff_x0 : ‖g (x₀ : ℂ) - L_poly.eval (x₀ : ℂ)‖ ≤
        (4 / 7 : ℝ) ^ K * (Real.exp M + B_L) := by
      rw [← hQ_eq (x₀ : ℂ), norm_mul, norm_prod]
      calc (∏ j : Fin K, ‖(x₀ : ℂ) - v j‖) * ‖Q (x₀ : ℂ)‖
          ≤ (2 * r / 3) ^ K * ((Real.exp M + B_L) / (7 * r / 6) ^ K) :=
            mul_le_mul hprod_x0 hQ_x0 (norm_nonneg _) (by positivity)
        _ = ((2 * r / 3) ^ K / (7 * r / 6) ^ K) * (Real.exp M + B_L) := by ring
        _ = (4 / 7 : ℝ) ^ K * (Real.exp M + B_L) := by
            rw [← div_pow,
              show (2 * r / 3) / (7 * r / 6) = (4 / 7 : ℝ) by field_simp [hr.ne']; ring]
    have hgx0 : Real.exp m ≤ B_L + (4 / 7 : ℝ) ^ K * (Real.exp M + B_L) := by
      have htri : ‖g (x₀ : ℂ)‖ ≤ ‖L_poly.eval (x₀ : ℂ)‖ + ‖g (x₀ : ℂ) - L_poly.eval (x₀ : ℂ)‖ := by
        simpa using norm_add_le (L_poly.eval (x₀ : ℂ)) (g (x₀ : ℂ) - L_poly.eval (x₀ : ℂ))
      linarith [hL_bound (x₀ : ℂ) (closure_ball_subset_closedBall hx₀_cl)]
    rw [← ENNReal.ofReal_toReal hE_fin]
    exact ENNReal.ofReal_le_ofReal
      (cartan_one_dim_algebra_bound hr hμ_pos hmM hH hK_lb hK_ub hK_gt3 hgx0 hμ_le_r)

/-- Shifted one-dimensional holomorphic Cartan sublevel measure bound centered at `x₀_c : ℝ`. -/
theorem volume_sublevel_holomorphic_one_dim_shifted_le {r M m H : ℝ} (x₀_c : ℝ) (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (x₀_c : ℂ) (2 * r))) (hmM : m ≤ M)
    (hH : 0 < H) (hM : ∀ z ∈ Metric.closedBall (x₀_c : ℂ) (3 * r / 2), ‖g z‖ ≤ Real.exp M)
    (hm : ∃ x₀ ∈ Set.Icc (x₀_c - r / 3) (x₀_c + r / 3), Real.exp m ≤ ‖g (x₀ : ℂ)‖) :
    volume {x : ℝ | x ∈ Set.Icc (x₀_c - r / 3) (x₀_c + r / 3) ∧
        ‖g (x : ℂ)‖ < Real.exp (m - H)} ≤
      ENNReal.ofReal (200 * r * Real.exp (-(1 / 5 : ℝ) * H / (M - m + 1))) := by
  let g₀ : ℂ → ℂ := fun z ↦ g ((x₀_c : ℂ) + z)
  have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball (0 : ℂ) (2 * r)) :=
    hg.comp (differentiable_id.const_add (x₀_c : ℂ)).differentiableOn
      fun z hz ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hz
  obtain ⟨x₀, hx₀_Icc, hx₀_lb⟩ := hm
  rw [show {x : ℝ | x ∈ Set.Icc (x₀_c - r / 3) (x₀_c + r / 3) ∧ ‖g (x : ℂ)‖ < Real.exp (m - H)} =
      (fun x : ℝ ↦ -x₀_c + x) ⁻¹'
        {y : ℝ | y ∈ Set.Icc (-r / 3) (r / 3) ∧ ‖g₀ (y : ℂ)‖ < Real.exp (m - H)} by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, g₀]
    rw [show (x₀_c : ℂ) + ((-x₀_c + x : ℝ) : ℂ) = (x : ℂ) by push_cast; ring]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩, measure_preimage_add]
  exact volume_sublevel_holomorphic_one_dim_le hr hg₀_diff hmM hH
    (fun z hz ↦ hM _ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
    ⟨x₀ - x₀_c, ⟨by linarith [hx₀_Icc.1], by linarith [hx₀_Icc.2]⟩,
      by simpa [g₀, Complex.ofReal_sub] using hx₀_lb⟩

/-! ### Section 3: Multivariable Holomorphic Cartan Sublevel Bound -/

section MultiDimHelpers

private lemma volume_cube_pi {b : ℕ} {a c : ℝ} (hac : a ≤ c) :
    volume {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc a c} = ENNReal.ofReal ((c - a) ^ b) := by
  rw [show {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc a c} =
      Set.pi Set.univ fun _ : Fin b ↦ Set.Icc a c by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi], MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (sub_nonneg.mpr hac)]

private lemma isClosed_cube_pi (b : ℕ) (a c : ℝ) :
    IsClosed {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc a c} := by
  rw [show {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc a c} =
    ⋂ i : Fin b, (fun x : Fin b → ℝ ↦ x i) ⁻¹' Set.Icc a c by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)

private lemma measurableSet_sublevel_cube {b : ℕ} {r c : ℝ} (hr : 0 < r) {g : (Fin b → ℂ) → ℂ}
    (hg_cont : ContinuousOn g
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)}) :
    MeasurableSet {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧
      ‖g (fun i ↦ (x i : ℂ))‖ < c} := by
  refine measurableSet_inter_lt_of_continuousOn (isClosed_cube_pi b (-r / 3) (r / 3))
    (hg_cont.comp (continuous_pi fun i ↦
      Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn fun x hx i ↦ ?_).norm c
  rw [Metric.mem_closedBall, dist_zero_right, Function.comp_apply, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma insertNth_zero_update_succ_complex {b : ℕ} (y : ℂ) (w : Fin b → ℂ) (j : Fin b)
    (z : ℂ) :
    @Fin.insertNth b (fun _ ↦ ℂ) 0 y (Function.update w j z) =
      Function.update (@Fin.insertNth b (fun _ ↦ ℂ) 0 y w) (Fin.succAbove 0 j) z := by
  ext k; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm])
    (fun i ↦ by by_cases hij : i = j <;> simp [hij]) k

private lemma insertNth_zero_eq_update_complex {b : ℕ} (y₀ z : ℂ) (w : Fin b → ℂ) :
    @Fin.insertNth b (fun _ ↦ ℂ) 0 z w =
      Function.update (@Fin.insertNth b (fun _ ↦ ℂ) 0 y₀ w) 0 z := by
  ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k

private lemma cartan_step_exponents_le {n : ℕ} (hn : 1 ≤ n) {m M H w_exp : ℝ}
    (hmM : m ≤ M) (hw_ge2 : 2 ≤ w_exp) (hu_eq : w_exp ^ (n + 1) = H / (M - m + 1)) :
    let D := M - m + 1; let T := w_exp ^ n * D; let c_next := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ n
    0 < T ∧ T < H ∧
      -((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (T / D) ^ ((n : ℝ)⁻¹) ≤ -c_next * w_exp ∧
      -(1 / 5 : ℝ) * (H - T) / (M - (m - T) + 1) ≤ -c_next * w_exp := by
  intro D T c_next
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_ge2 : 2 ≤ w_exp ^ n := (pow_one (2 : ℝ)).symm.le.trans
    ((pow_le_pow_right₀ (by norm_num) hn).trans (pow_le_pow_left₀ (by norm_num) hw_ge2 n))
  have hH_eq : H = w_exp ^ (n + 1) * D := by rw [hu_eq]; exact (div_mul_cancel₀ H hD_pos.ne').symm
  have hT_lt_H : T < H := by
    rw [hH_eq, pow_succ]; exact mul_lt_mul_of_pos_right (by nlinarith) hD_pos
  have hs_rpow : (T / D) ^ ((n : ℝ)⁻¹) = w_exp := by
    rw [mul_div_cancel_right₀ (w_exp ^ n) hD_pos.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have hexp1 : -((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (T / D) ^ ((n : ℝ)⁻¹) ≤
      -c_next * w_exp := by
    rw [hs_rpow]; dsimp [c_next]
    nlinarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (Nat.sub_le n 1)]
  have hratio_2 : w_exp / 4 ≤ (H - T) / (M - (m - T) + 1) := by
    rw [show H - T = w_exp ^ n * (w_exp - 1) * D by rw [hH_eq, pow_succ]; dsimp [T]; ring,
      show M - (m - T) + 1 = (1 + w_exp ^ n) * D by dsimp [T, D]; ring,
      mul_div_mul_right _ _ hD_pos.ne', div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hexp2 : -(1 / 5 : ℝ) * (H - T) / (M - (m - T) + 1) ≤ -c_next * w_exp := by
    have hpow : (1 / 4 : ℝ) ^ n ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (pow_one _)
    have h1 := mul_le_mul_of_nonneg_left hratio_2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [show -(1 / 5 : ℝ) * (H - T) / (M - (m - T) + 1) =
      -((1 / 5 : ℝ) * ((H - T) / (M - (m - T) + 1))) by ring]; dsimp [c_next]; nlinarith
  exact ⟨by positivity, hT_lt_H, hexp1, hexp2⟩

private lemma volume_sublevel_pi_succ_step {n : ℕ} (hn1 : 1 ≤ n)
    (ih : ∀ {r M m H : ℝ}, 0 < r → ∀ {g : (Fin n → ℂ) → ℂ},
      ContinuousOn g {w : Fin n → ℂ | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)} →
      (∀ w : Fin n → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
        ∀ i : Fin n, DifferentiableOn ℂ (fun z ↦ g (Function.update w i z))
          (Metric.ball (0 : ℂ) (2 * r))) → m ≤ M → 0 < H →
      (∀ w : Fin n → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) → ‖g w‖ ≤ Real.exp M) →
      (∃ x₀ : Fin n → ℝ, (∀ i, x₀ i ∈ Set.Icc (-r / 3) (r / 3)) ∧
        Real.exp m ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) →
      volume {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧
          ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} ≤
        ENNReal.ofReal (200 * (n : ℝ) * r ^ n *
          Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (H / (M - m + 1)) ^ ((n : ℝ)⁻¹))))
    {r M m H : ℝ} (hr : 0 < r) {g : (Fin (n + 1) → ℂ) → ℂ}
    (hg_cont : ContinuousOn g
      {w : Fin (n + 1) → ℂ | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)})
    (hg_diff : ∀ w : Fin (n + 1) → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
      ∀ i : Fin (n + 1), DifferentiableOn ℂ (fun z ↦ g (Function.update w i z))
        (Metric.ball (0 : ℂ) (2 * r)))
    (hmM : m ≤ M) (hH : 0 < H)
    (hM : ∀ w : Fin (n + 1) → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
      ‖g w‖ ≤ Real.exp M)
    (hm : ∃ x₀ : Fin (n + 1) → ℝ, (∀ i, x₀ i ∈ Set.Icc (-r / 3) (r / 3)) ∧
      Real.exp m ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) :
    volume {x : Fin (n + 1) → ℝ | (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧
        ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} ≤
      ENNReal.ofReal (200 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ n) *
          (H / (M - m + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))) := by
  let D : ℝ := M - m + 1; have hD_pos : 0 < D := by dsimp [D]; linarith
  let u : ℝ := H / D; have hu_pos : 0 < u := div_pos hH hD_pos
  let b1 : ℝ := ((n + 1 : ℕ) : ℝ); have hb1_pos : 0 < b1 := by positivity
  let w_exp : ℝ := u ^ (b1⁻¹); let c_next : ℝ := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ n
  let E_full : Set (Fin (n + 1) → ℝ) := {x : Fin (n + 1) → ℝ |
    (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧ ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)}
  by_cases hw_lt2 : w_exp < 2
  · have hsub_cube : E_full ⊆ {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)} :=
      fun _ hx ↦ hx.1
    have hcube_le : volume {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)} ≤
        ENNReal.ofReal (r ^ (n + 1)) := by
      rw [volume_cube_pi (by linarith : -r / 3 ≤ r / 3)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) (n + 1))
    refine ((measure_mono hsub_cube).trans hcube_le).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc_le : c_next ≤ 1 / 5 := by dsimp [c_next]; linarith
    have he_neg1 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hw_nn : 0 ≤ w_exp := by positivity
    have hexp_ge : 1 / 3 ≤ Real.exp (-c_next * w_exp) :=
      he_neg1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hC_ge : (3 : ℝ) ≤ 200 * b1 := by dsimp [b1]; push_cast; linarith
    exact (le_mul_of_one_le_left (by positivity)
      (by nlinarith [Real.exp_pos (-c_next * w_exp)] :
        1 ≤ 200 * b1 * Real.exp (-c_next * w_exp))).trans_eq
      (by dsimp [b1, c_next, w_exp, u, D]; ring)
  · push Not at hw_lt2
    have hu_eq : w_exp ^ (n + 1) = u := by
      dsimp [w_exp]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le,
        inv_mul_cancel₀ hb1_pos.ne', Real.rpow_one]
    obtain ⟨hT_pos, hT_lt_H, hexp1_le, hexp2_le⟩ :=
      cartan_step_exponents_le hn1 hmM hw_lt2 hu_eq
    let T : ℝ := w_exp ^ n * D
    obtain ⟨x₀, hx₀_Icc, hx₀_lb⟩ := hm
    let y₀ : ℝ := x₀ 0; have hy₀_Icc : y₀ ∈ Set.Icc (-r / 3) (r / 3) := hx₀_Icc 0
    have hy₀_cb : (y₀ : ℂ) ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hy₀_Icc.1], by linarith [hy₀_Icc.2]⟩
    let insC : ℂ → (Fin n → ℂ) → (Fin (n + 1) → ℂ) := @Fin.insertNth n (fun _ ↦ ℂ) 0
    let g_tail : (Fin n → ℂ) → ℂ := fun w' ↦ g (insC (y₀ : ℂ) w')
    have hinsC_cb : ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) →
        ∀ {w' : Fin n → ℂ}, (∀ j, w' j ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
        ∀ i, insC z w' i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := fun {z} hz {w'} hw' i ↦
      Fin.cases (by simpa [insC] using hz) (fun j ↦ by simpa [insC] using hw' j) i
    have hg_tail_cont : ContinuousOn g_tail
        {w' : Fin n → ℂ | ∀ j, w' j ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)} :=
      hg_cont.comp (continuous_pi fun i ↦ Fin.cases (by simpa [insC] using continuous_const)
        (fun j ↦ by simpa [insC] using continuous_apply j) i).continuousOn
        fun _ hw' ↦ hinsC_cb hy₀_cb hw'
    have hg_tail_diff : ∀ w' : Fin n → ℂ, (∀ j, w' j ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
        ∀ j : Fin n, DifferentiableOn ℂ (fun z ↦ g_tail (Function.update w' j z))
          (Metric.ball (0 : ℂ) (2 * r)) := fun w' hw' j ↦
      (hg_diff (insC (y₀ : ℂ) w') (hinsC_cb hy₀_cb hw') (Fin.succAbove 0 j)).congr
        fun z _ ↦ congrArg g (insertNth_zero_update_succ_complex (y₀ : ℂ) w' j z)
    have hB'_vol := ih hr hg_tail_cont hg_tail_diff hmM hT_pos
      (fun _ hw' ↦ hM _ (hinsC_cb hy₀_cb hw'))
      ⟨fun j ↦ x₀ j.succ, fun j ↦ hx₀_Icc j.succ, hx₀_lb.trans_eq (congrArg (fun u ↦ ‖g u‖)
        (funext fun i ↦ Fin.cases (by simp [insC, y₀]) (fun _ ↦ by simp [insC]) i))⟩
    let Q_n : Set (Fin n → ℝ) := {x' : Fin n → ℝ | ∀ j, x' j ∈ Set.Icc (-r / 3) (r / 3)}
    let B' : Set (Fin n → ℝ) := {x' ∈ Q_n | ‖g_tail (fun j ↦ (x' j : ℂ))‖ < Real.exp (m - T)}
    have hB'_meas : MeasurableSet B' := measurableSet_sublevel_cube hr hg_tail_cont
    let e_split : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hE_meas : MeasurableSet E_full := measurableSet_sublevel_cube hr hg_cont
    let S_prod : Set (ℝ × (Fin n → ℝ)) := e_split.symm ⁻¹' E_full
    have hvol_eq : volume E_full =
        ∫⁻ x' : Fin n → ℝ, volume ((fun y : ℝ ↦ (y, x')) ⁻¹' S_prod) ∂volume := by
      rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        |>.measure_preimage hE_meas.nullMeasurableSet)]
      exact Measure.prod_apply_symm (hE_meas.preimage e_split.symm.measurable)
    let C_1d : ℝ := 200 * r * Real.exp (-(1 / 5 : ℝ) * (H - T) / (M - (m - T) + 1))
    have hslice_le : ∀ x' : Fin n → ℝ, volume ((fun y : ℝ ↦ (y, x')) ⁻¹' S_prod) ≤
        B'.indicator (fun _ ↦ ENNReal.ofReal r) x' +
          Q_n.indicator (fun _ ↦ ENNReal.ofReal C_1d) x' := fun x' ↦ by
      have hslice_eq : (fun y : ℝ ↦ (y, x')) ⁻¹' S_prod = {y : ℝ |
          (y ∈ Set.Icc (-r / 3) (r / 3) ∧ x' ∈ Q_n) ∧
          ‖g (insC (y : ℂ) (fun j ↦ (x' j : ℂ)))‖ < Real.exp (m - H)} := by
        ext y; simp only [S_prod, E_full, e_split, Set.mem_preimage, Set.mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Q_n, insC]
        refine and_congr ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩,
          fun ⟨h0, hj⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using hj j) i⟩ ?_
        rw [show (fun i : Fin (n + 1) ↦ ((@Fin.insertNth n (fun _ ↦ ℝ) 0 y x' i : ℝ) : ℂ)) =
          @Fin.insertNth n (fun _ ↦ ℂ) 0 (y : ℂ) (fun j ↦ (x' j : ℂ)) from
          funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i]
      by_cases hx'_Q : x' ∈ Q_n
      · by_cases hx'_B : x' ∈ B'
        · rw [Set.indicator_of_mem hx'_B, Set.indicator_of_mem hx'_Q, hslice_eq]
          have hsub_sl : {y : ℝ | (y ∈ Set.Icc (-r / 3) (r / 3) ∧ x' ∈ Q_n) ∧
              ‖g (insC (y : ℂ) (fun j ↦ (x' j : ℂ)))‖ < Real.exp (m - H)} ⊆
              Set.Icc (-r / 3) (r / 3) := fun _ hy ↦ hy.1.1
          exact (measure_mono hsub_sl).trans
            (Real.volume_Icc.trans_le ((ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add))
        · rw [Set.indicator_of_notMem hx'_B, Set.indicator_of_mem hx'_Q, zero_add, hslice_eq]
          have hx'_good : Real.exp (m - T) ≤ ‖g_tail (fun j ↦ (x' j : ℂ))‖ :=
            not_lt.mp fun hlt ↦ hx'_B ⟨hx'_Q, hlt⟩
          have hx'_cb : ∀ j, ((x' j : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := fun j ↦ by
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith [(hx'_Q j).1], by linarith [(hx'_Q j).2]⟩
          let f1 : ℂ → ℂ := fun z ↦ g (insC z (fun j ↦ (x' j : ℂ)))
          have hf1_diff : DifferentiableOn ℂ f1 (Metric.ball (0 : ℂ) (2 * r)) :=
            (hg_diff (insC 0 (fun j ↦ (x' j : ℂ)))
              (hinsC_cb (Metric.mem_closedBall_self (by positivity)) hx'_cb) 0).congr
              fun z _ ↦ congrArg g (insertNth_zero_eq_update_complex 0 z _)
          rw [show {y : ℝ | (y ∈ Set.Icc (-r / 3) (r / 3) ∧ x' ∈ Q_n) ∧
                ‖g (insC (y : ℂ) (fun j ↦ (x' j : ℂ)))‖ < Real.exp (m - H)} =
              {y : ℝ | y ∈ Set.Icc (-r / 3) (r / 3) ∧
                ‖f1 (y : ℂ)‖ < Real.exp ((m - T) - (H - T))} by
            ext y; simp only [Set.mem_ofPred_eq, hx'_Q, and_true, f1, sub_sub_sub_cancel_right]]
          exact volume_sublevel_holomorphic_one_dim_le hr hf1_diff (by linarith)
            (sub_pos.mpr hT_lt_H) (fun z hz ↦ hM _ (hinsC_cb hz hx'_cb)) ⟨y₀, hy₀_Icc, hx'_good⟩
      · have hx'_notB : x' ∉ B' := fun h ↦ hx'_Q h.1
        rw [Set.indicator_of_notMem hx'_notB, Set.indicator_of_notMem hx'_Q, add_zero, hslice_eq]
        simp [hx'_Q]
    have hint_le : volume E_full ≤
        ENNReal.ofReal r * volume B' + ENNReal.ofReal C_1d * volume Q_n := by
      rw [hvol_eq]; exact (lintegral_mono hslice_le).trans_eq (by
        rw [lintegral_add_left (measurable_const.indicator hB'_meas),
          lintegral_indicator_const hB'_meas,
          lintegral_indicator_const (isClosed_cube_pi n (-r / 3) (r / 3)).measurableSet])
    have hQn_le : volume Q_n ≤ ENNReal.ofReal (r ^ n) := by
      rw [volume_cube_pi (by linarith : -r / 3 ≤ r / 3)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)
    calc volume E_full
        ≤ ENNReal.ofReal r * ENNReal.ofReal (200 * (n : ℝ) * r ^ n *
              Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (T / D) ^ ((n : ℝ)⁻¹))) +
            ENNReal.ofReal C_1d * ENNReal.ofReal (r ^ n) :=
          hint_le.trans (add_le_add (mul_le_mul_right hB'_vol _) (mul_le_mul_right hQn_le _))
      _ = ENNReal.ofReal (200 * (n : ℝ) * r ^ (n + 1) *
              Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (T / D) ^ ((n : ℝ)⁻¹)) +
            C_1d * r ^ n) := by
          rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [pow_succ]; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have he1 := Real.exp_le_exp.mpr hexp1_le
          have he2 := Real.exp_le_exp.mpr hexp2_le
          have hC1d_rn : C_1d * r ^ n ≤ 200 * r ^ (n + 1) * Real.exp (-c_next * w_exp) := by
            dsimp [C_1d]; exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left he2 (by positivity)) (by positivity)).trans_eq
              (by rw [pow_succ]; ring)
          have hterm1 : 200 * (n : ℝ) * r ^ (n + 1) *
                Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) * (T / D) ^ ((n : ℝ)⁻¹)) ≤
              200 * (n : ℝ) * r ^ (n + 1) * Real.exp (-c_next * w_exp) := by gcongr
          exact (add_le_add hterm1 hC1d_rn).trans_eq
            (by dsimp [c_next, w_exp, b1, u, D]; push_cast; ring)

end MultiDimHelpers

/-- **Multivariable holomorphic Cartan sublevel measure bound**: for $b \ge 1$, $r > 0$,
$m \le M$, and $H > 0$, if $g : (\mathrm{Fin}\,b \to \mathbb{C}) \to \mathbb{C}$ is continuous on
$\overline{B}(0, 3 r / 2)^b$, separately complex differentiable on $B(0, 2 r)$ in each coordinate
when the remaining coordinates lie in $\overline{B}(0, 3 r / 2)$, satisfies $\|g(w)\| \le e^M$ on
$\overline{B}(0, 3 r / 2)^b$, and satisfies $e^m \le \|g(x_0)\|$ at some
$x_0 \in [-r / 3, r / 3]^b$, then
$$\mathrm{vol}\bigl(\{x \in [-r / 3, r / 3]^b : \|g(x)\| < e^{m - H}\}\bigr)
  \le 200\,b\,r^b\,\exp\!\Bigl(-\frac{1}{5 \cdot 4^{b - 1}}
    \Bigl(\frac{H}{M - m + 1}\Bigr)^{1 / b}\Bigr).$$ -/
theorem volume_sublevel_holomorphic_pi_le : ∀ {b : ℕ}, 1 ≤ b → ∀ {r M m H : ℝ}, 0 < r →
    ∀ {g : (Fin b → ℂ) → ℂ},
    ContinuousOn g {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)} →
    (∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g (Function.update w i z))
        (Metric.ball (0 : ℂ) (2 * r))) → m ≤ M → 0 < H →
    (∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) → ‖g w‖ ≤ Real.exp M) →
    (∃ x₀ : Fin b → ℝ, (∀ i, x₀ i ∈ Set.Icc (-r / 3) (r / 3)) ∧
      Real.exp m ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) →
    volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧
        ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} ≤
      ENNReal.ofReal (200 * (b : ℝ) * r ^ b *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) * (H / (M - m + 1)) ^ ((b : ℝ)⁻¹)))
  | 0, hb, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hb (by omega)
  | 1, _, r, M, m, H, hr, g, _, hg_diff, hmM, hH, hM, hm => by
      let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
      have hmp : MeasurePreserving e volume volume :=
        measurePreserving_piUnique (fun _ : Fin 1 ↦ volume)
      let g₁ : ℂ → ℂ := fun z ↦ g (fun _ : Fin 1 ↦ z)
      have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) (2 * r)) :=
        (hg_diff (fun _ ↦ 0) (fun _ ↦ Metric.mem_closedBall_self (by positivity)) 0).congr
          fun z _ ↦ congrArg g (funext fun i ↦ by rw [Fin.eq_zero i]; simp)
      obtain ⟨x₀, hx₀_Icc, hx₀_lb⟩ := hm
      have h1d := volume_sublevel_holomorphic_one_dim_le hr hg₁_diff hmM hH
        (fun z hz ↦ hM (fun _ ↦ z) (fun _ ↦ hz)) ⟨x₀ 0, hx₀_Icc 0,
          hx₀_lb.trans_eq (congrArg (fun u ↦ ‖g u‖) (funext fun i ↦ by rw [Fin.eq_zero i]))⟩
      have hmeas1 : MeasurableSet
          {y : ℝ | y ∈ Set.Icc (-r / 3) (r / 3) ∧ ‖g₁ (y : ℂ)‖ < Real.exp (m - H)} :=
        measurableSet_inter_lt_of_continuousOn isClosed_Icc
          (hg₁_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy ↦ by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
            exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).norm _
      rw [show {x : Fin 1 → ℝ | (∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)) ∧
            ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} =
          e ⁻¹' {y : ℝ | y ∈ Set.Icc (-r / 3) (r / 3) ∧ ‖g₁ (y : ℂ)‖ < Real.exp (m - H)} by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, MeasurableEquiv.piUnique_apply,
          Fin.default_eq_zero, g₁]
        refine and_congr ⟨fun h ↦ h 0, fun h i ↦ Fin.eq_zero i ▸ h⟩ ?_
        rw [show (fun i : Fin 1 ↦ (x i : ℂ)) = fun _ : Fin 1 ↦ (x 0 : ℂ) from
          funext fun i ↦ by rw [Fin.eq_zero i]],
        hmp.measure_preimage hmeas1.nullMeasurableSet]
      refine h1d.trans_eq ?_; congr 1
      simp only [Nat.cast_one, pow_one, mul_one, Nat.sub_self, pow_zero, inv_one, Real.rpow_one]
      ring_nf
  | k + 2, _, _, _, _, _, hr, _, hg_cont, hg_diff, hmM, hH, hM, hm =>
      volume_sublevel_pi_succ_step (n := k + 1) (by omega)
        (volume_sublevel_holomorphic_pi_le (b := k + 1) (by omega))
        hr hg_cont hg_diff hmM hH hM hm

/-- Shifted multivariable holomorphic Cartan sublevel measure bound centered at `x_center`. -/
theorem volume_sublevel_holomorphic_pi_shifted_le {b : ℕ} (hb : 1 ≤ b)
    (x_center : Fin b → ℝ) {r M m H : ℝ} (hr : 0 < r) {g : (Fin b → ℂ) → ℂ}
    (hg_cont : ContinuousOn g
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_center i : ℂ) (3 * r / 2)})
    (hg_diff : ∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.closedBall (x_center i : ℂ) (3 * r / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g (Function.update w i z))
        (Metric.ball (x_center i : ℂ) (2 * r)))
    (hmM : m ≤ M) (hH : 0 < H)
    (hM : ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.closedBall (x_center i : ℂ) (3 * r / 2)) → ‖g w‖ ≤ Real.exp M)
    (hm : ∃ x₀ : Fin b → ℝ, (∀ i, x₀ i ∈ Set.Icc (x_center i - r / 3) (x_center i + r / 3)) ∧
      Real.exp m ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) :
    volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (x_center i - r / 3) (x_center i + r / 3)) ∧
        ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} ≤
      ENNReal.ofReal (200 * (b : ℝ) * r ^ b *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) * (H / (M - m + 1)) ^ ((b : ℝ)⁻¹))) := by
  classical
  let g₀ : (Fin b → ℂ) → ℂ := fun w ↦ g (fun i ↦ (x_center i : ℂ) + w i)
  have hshift_cb : ∀ {w : Fin b → ℂ}, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
      ∀ i, (x_center i : ℂ) + w i ∈ Metric.closedBall (x_center i : ℂ) (3 * r / 2) :=
    fun hw i ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hw i
  have hg₀_cont : ContinuousOn g₀
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)} :=
    hg_cont.comp (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).continuousOn
      fun _ hw ↦ hshift_cb hw
  have hg₀_diff : ∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.closedBall (0 : ℂ) (3 * r / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g₀ (Function.update w i z))
        (Metric.ball (0 : ℂ) (2 * r)) := fun w hw i ↦
    ((hg_diff _ (hshift_cb hw) i).comp
      (differentiable_id.const_add (x_center i : ℂ)).differentiableOn fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        simpa [Metric.mem_ball, dist_eq_norm] using hz).congr
      fun z _ ↦ congrArg g (funext fun j ↦ by by_cases hji : j = i <;> simp [hji])
  obtain ⟨x₀, hx₀_Icc, hx₀_lb⟩ := hm
  rw [show {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (x_center i - r / 3) (x_center i + r / 3)) ∧
        ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m - H)} =
      (fun x : Fin b → ℝ ↦ (-x_center) + x) ⁻¹'
        {y : Fin b → ℝ | (∀ i, y i ∈ Set.Icc (-r / 3) (r / 3)) ∧
          ‖g₀ (fun i ↦ (y i : ℂ))‖ < Real.exp (m - H)} by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, Set.mem_Icc, g₀]
    rw [show (fun i ↦ (x_center i : ℂ) + ((-x_center i + x i : ℝ) : ℂ)) = fun i ↦ (x i : ℂ) from
      funext fun i ↦ by push_cast; ring]
    exact and_congr ⟨fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
      fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩ Iff.rfl, measure_preimage_add]
  exact volume_sublevel_holomorphic_pi_le hb hr hg₀_cont hg₀_diff hmM hH
    (fun _ hw ↦ hM _ (hshift_cb hw)) ⟨fun i ↦ x₀ i - x_center i,
      fun i ↦ ⟨by linarith [(hx₀_Icc i).1], by linarith [(hx₀_Icc i).2]⟩,
      hx₀_lb.trans_eq (congrArg (fun u ↦ ‖g u‖) (funext fun i ↦ by push_cast; ring))⟩

/-! ### Section 4: Uniform Sublevel Bounds for Non-Constant Periodic Holomorphic Functions -/

private noncomputable abbrev gridCenter {b N : ℕ} (k : Fin b → Fin (2 * N + 1)) (i : Fin b) : ℝ :=
  ((k i : ℕ) : ℝ) / (2 * (N : ℝ))

private noncomputable abbrev gridRadius (N : ℕ) : ℝ := 3 / (2 * (N : ℝ))

private def gridCube {b N : ℕ} (k : Fin b → Fin (2 * N + 1)) : Set (Fin b → ℝ) :=
  {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc
    (gridCenter k i - gridRadius N / 3) (gridCenter k i + gridRadius N / 3)}

private def gridStep {N : ℕ} (target current : Fin (2 * N + 1)) : Fin (2 * N + 1) :=
  if h1 : current.1 < target.1 then ⟨current.1 + 1, by have := target.2; omega⟩
  else if target.1 < current.1 then ⟨current.1 - 1, by have := current.2; omega⟩
  else current

private lemma gridStep_adj {N : ℕ} (target current : Fin (2 * N + 1)) :
    (gridStep target current).1 ≤ current.1 + 1 ∧ current.1 ≤ (gridStep target current).1 + 1 := by
  have := current.2; have := target.2
  dsimp [gridStep]; split_ifs <;> [(simp only; omega); (simp only; omega); omega]

private lemma gridStep_dist {N : ℕ} (target current : Fin (2 * N + 1)) :
    max ((gridStep target current).1 - target.1) (target.1 - (gridStep target current).1) =
      max (current.1 - target.1) (target.1 - current.1) - 1 := by
  have := current.2; have := target.2
  dsimp [gridStep]; split_ifs <;> [(simp only; omega); (simp only; omega); omega]

private lemma gridStep_iterate_eq_target {N : ℕ} (target current : Fin (2 * N + 1)) :
    (gridStep target)^[2 * N] current = target := by
  have hiter : ∀ t : ℕ, max (((gridStep target)^[t] current).1 - target.1)
      (target.1 - ((gridStep target)^[t] current).1) =
      max (current.1 - target.1) (target.1 - current.1) - t := fun t ↦ by
    induction t generalizing current with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply, ih, gridStep_dist]; omega
  have hd := hiter (2 * N); have := current.2; have := target.2; ext; omega

private lemma overlap_cube_volume_ge {b N : ℕ} (hN : 0 < N) (k k' : Fin b → Fin (2 * N + 1))
    (hadj : ∀ i, (k' i).1 ≤ (k i).1 + 1 ∧ (k i).1 ≤ (k' i).1 + 1) :
    ENNReal.ofReal ((gridRadius N / 3) ^ b) ≤ volume (gridCube k ∩ gridCube k') := by
  let r : ℝ := gridRadius N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr3_eq : r / 3 = 1 / (2 * (N : ℝ)) := by dsimp [r, gridRadius]; ring
  have hr3_pos : 0 < r / 3 := by rw [hr3_eq]; positivity
  let a : Fin b → ℝ := fun i ↦ max (gridCenter k i - r / 3) (gridCenter k' i - r / 3)
  let d : Fin b → ℝ := fun i ↦ min (gridCenter k i + r / 3) (gridCenter k' i + r / 3)
  have hgap : ∀ i, r / 3 ≤ d i - a i := fun i ↦ by
    have h1R : ((k' i : ℕ) : ℝ) ≤ ((k i : ℕ) : ℝ) + 1 := by exact_mod_cast (hadj i).1
    have h2R : ((k i : ℕ) : ℝ) ≤ ((k' i : ℕ) : ℝ) + 1 := by exact_mod_cast (hadj i).2
    have hdiff1 : gridCenter k' i - gridCenter k i ≤ r / 3 := by
      dsimp [gridCenter]; rw [hr3_eq, ← sub_div]; gcongr; linarith
    have hdiff2 : gridCenter k i - gridCenter k' i ≤ r / 3 := by
      dsimp [gridCenter]; rw [hr3_eq, ← sub_div]; gcongr; linarith
    dsimp [a, d]
    rcases max_cases (gridCenter k i - r / 3) (gridCenter k' i - r / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases min_cases (gridCenter k i + r / 3) (gridCenter k' i + r / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith
  have hsub : Set.pi Set.univ (fun i ↦ Set.Icc (a i) (d i)) ⊆ gridCube k ∩ gridCube k' :=
    fun x hx ↦ ⟨fun i ↦ ⟨(le_max_left _ _).trans (hx i (Set.mem_univ i)).1,
      (hx i (Set.mem_univ i)).2.trans (min_le_left _ _)⟩,
      fun i ↦ ⟨(le_max_right _ _).trans (hx i (Set.mem_univ i)).1,
        (hx i (Set.mem_univ i)).2.trans (min_le_right _ _)⟩⟩
  calc ENNReal.ofReal ((r / 3) ^ b)
      = ∏ _i : Fin b, ENNReal.ofReal (r / 3) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hr3_pos.le]
    _ ≤ ∏ i : Fin b, ENNReal.ofReal (d i - a i) :=
          Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (hgap i)
    _ = volume (Set.pi Set.univ fun i ↦ Set.Icc (a i) (d i)) := by
          rw [MeasureTheory.volume_pi_pi]; simp only [Real.volume_Icc]
    _ ≤ volume (gridCube k ∩ gridCube k') := measure_mono hsub

private lemma cover_unitCube_by_gridCube {b N : ℕ} (hN : 0 < N) {x : Fin b → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : ∃ k : Fin b → Fin (2 * N + 1), x ∈ gridCube k := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h_idx : ∀ i : Fin b, Nat.floor (x i * (2 * (N : ℝ))) < 2 * N + 1 := fun i ↦
    Nat.lt_succ_of_le (Nat.floor_le_of_le (by push_cast; nlinarith [(hx i).2, h2N_pos]))
  refine ⟨fun i ↦ ⟨Nat.floor (x i * (2 * (N : ℝ))), h_idx i⟩, fun i ↦ ?_⟩
  have hfl_le := Nat.floor_le (mul_nonneg (hx i).1 h2N_pos.le)
  have hlt_fl := Nat.lt_floor_add_one (x i * (2 * (N : ℝ)))
  dsimp [gridCube, gridCenter, gridRadius]
  rw [show (3 / (2 * (N : ℝ))) / 3 = 1 / (2 * (N : ℝ)) by ring]
  exact ⟨by linarith [(div_le_iff₀ h2N_pos).mpr hfl_le, div_pos zero_lt_one h2N_pos],
    by rw [← add_div]; exact (le_div_iff₀ h2N_pos).mpr hlt_fl.le⟩

private lemma propagate_grid_lower_bound {b N : ℕ} (hb : 1 ≤ b) (hN : 0 < N)
    {M_unif m₀ : ℝ} (hm₀ : m₀ ≤ M_unif) {g : (Fin b → ℂ) → ℂ}
    (hg_cont : ∀ k : Fin b → Fin (2 * N + 1), ContinuousOn g
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)})
    (hg_diff : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g (Function.update w i z))
        (Metric.ball (gridCenter k i : ℂ) (2 * gridRadius N)))
    (hg_M : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)) →
      ‖g w‖ ≤ Real.exp M_unif)
    (k_s : Fin b → Fin (2 * N + 1))
    (hx_s : ∃ x₀ ∈ gridCube k_s, Real.exp m₀ ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) :
    let C_b : ℝ := 200 * (b : ℝ)
    let c_b : ℝ := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)
    let A_b : ℝ := ((max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) / c_b) ^ b
    let m_unif : ℝ := M_unif + 1 - (1 + A_b) ^ (2 * N) * (M_unif - m₀ + 1)
    ∀ k_t : Fin b → Fin (2 * N + 1),
      ∃ x_k ∈ gridCube k_t, Real.exp m_unif ≤ ‖g (fun i ↦ (x_k i : ℂ))‖ := by
  intro C_b c_b A_b m_unif k_t
  let r : ℝ := gridRadius N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : 0 < r := by dsimp [r, gridRadius]; positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hCb_pos : 0 < C_b := by positivity
  have hcb_pos : 0 < c_b := by positivity
  have hAb_pos : 0 < A_b := by positivity
  have hprop_step : ∀ (k k' : Fin b → Fin (2 * N + 1)) (m_cur : ℝ), m_cur ≤ M_unif →
      (∀ i, (k' i).1 ≤ (k i).1 + 1 ∧ (k i).1 ≤ (k' i).1 + 1) →
      (∃ x₀ ∈ gridCube k, Real.exp m_cur ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖) →
      ∃ x₁ ∈ gridCube k', Real.exp (m_cur - A_b * (M_unif - m_cur + 1)) ≤
        ‖g (fun i ↦ (x₁ i : ℂ))‖ := fun k k' m_cur hm_cur hadj hxk ↦ by
    let D_cur : ℝ := M_unif - m_cur + 1; have hD_cur_pos : 0 < D_cur := by dsimp [D_cur]; linarith
    let H_step : ℝ := A_b * D_cur
    have hcartan := volume_sublevel_holomorphic_pi_shifted_le hb (gridCenter k) hr_pos
      (hg_cont k) (hg_diff k) hm_cur (mul_pos hAb_pos hD_cur_pos) (hg_M k) hxk
    have hoverlap := overlap_cube_volume_ge hN k k' hadj
    have hsmall : C_b * r ^ b * Real.exp (-c_b * (H_step / D_cur) ^ ((b : ℝ)⁻¹)) < (r / 3) ^ b := by
      have hHD : H_step / D_cur = A_b := mul_div_cancel_right₀ A_b hD_cur_pos.ne'
      have hrpow_Ab : A_b ^ ((b : ℝ)⁻¹) = (max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) / c_b := by
        dsimp [A_b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hb_pos.ne', Real.rpow_one]
      have hexp_lt : Real.exp (-c_b * (H_step / D_cur) ^ ((b : ℝ)⁻¹)) ≤
          1 / (2 * 3 ^ b * C_b) := by
        rw [hHD, hrpow_Ab, show -c_b * ((max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) / c_b) =
          -(max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) by field_simp [hcb_pos.ne']]
        have hneg : -(max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) ≤
            Real.log (1 / (2 * 3 ^ b * C_b)) := by
          rw [one_div, Real.log_inv]; linarith [le_max_right 0 (Real.log (2 * 3 ^ b * C_b))]
        exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by positivity))
      have halg : ∀ x c : ℝ, c ≠ 0 → c * x ^ b * (1 / (2 * 3 ^ b * c)) = (1 / 2) * (x / 3) ^ b :=
        fun x c hc ↦ by
          rw [mul_one_div, mul_comm (2 * 3 ^ b) c, mul_div_mul_left _ _ hc, div_pow,
            div_mul_div_comm, one_mul]
      have hprod_le : C_b * r ^ b * Real.exp (-c_b * (H_step / D_cur) ^ ((b : ℝ)⁻¹)) ≤
          (1 / 2) * (r / 3) ^ b :=
        (mul_le_mul_of_nonneg_left hexp_lt (by positivity)).trans_eq (halg r C_b hCb_pos.ne')
      linarith [pow_pos (div_pos hr_pos (by norm_num : (0 : ℝ) < 3)) b]
    by_contra hnone; push Not at hnone
    have hsub_ov : gridCube k ∩ gridCube k' ⊆
        {x ∈ gridCube k | ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m_cur - H_step)} :=
      fun x hx ↦ ⟨hx.1, hnone x hx.2⟩
    have hvol_le := hoverlap.trans ((measure_mono hsub_ov).trans hcartan)
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    dsimp [C_b, c_b, r, gridRadius] at hsmall hreal_le; linarith
  let stepVec : (Fin b → Fin (2 * N + 1)) → (Fin b → Fin (2 * N + 1)) :=
    fun k i ↦ gridStep (k_t i) (k i)
  let mSeq : ℕ → ℝ := fun t ↦ M_unif + 1 - (1 + A_b) ^ t * (M_unif - m₀ + 1)
  have hseq : ∀ t : ℕ, mSeq t ≤ M_unif ∧
      ∃ x_t ∈ gridCube (stepVec^[t] k_s), Real.exp (mSeq t) ≤ ‖g (fun i ↦ (x_t i : ℂ))‖ := by
    intro t; induction t with
    | zero => rw [show mSeq 0 = m₀ by dsimp [mSeq]; ring]; exact ⟨hm₀, hx_s⟩
    | succ t ih =>
        obtain ⟨hm_le, hxt⟩ := ih
        have hm_next : mSeq (t + 1) ≤ M_unif := by
          have h1 : 1 ≤ (1 + A_b) ^ (t + 1) * (M_unif - m₀ + 1) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
          dsimp [mSeq]; linarith
        obtain ⟨x_next, hx_mem, hx_lb⟩ := hprop_step (stepVec^[t] k_s) (stepVec (stepVec^[t] k_s))
          (mSeq t) hm_le (fun i ↦ gridStep_adj (k_t i) _) hxt
        rw [show mSeq t - A_b * (M_unif - mSeq t + 1) = mSeq (t + 1) by
          dsimp [mSeq]; rw [pow_succ']; ring] at hx_lb
        rw [Function.iterate_succ_apply']; exact ⟨hm_next, x_next, hx_mem, hx_lb⟩
  have htarget_eq : stepVec^[2 * N] k_s = k_t := by
    ext i
    have hcoord : ∀ t : ℕ, (stepVec^[t] k_s) i = (gridStep (k_t i))^[t] (k_s i) := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          dsimp only [stepVec]; rw [ih]
    rw [hcoord (2 * N), gridStep_iterate_eq_target]
  obtain ⟨_, x_end, hx_mem, hx_lb⟩ := hseq (2 * N)
  rw [htarget_eq] at hx_mem; exact ⟨x_end, hx_mem, hx_lb⟩

private lemma volume_sublevel_unitCube_of_all_cubes {b N : ℕ} (hb : 1 ≤ b) (hN_pos : 0 < N)
    {M_unif m_unif : ℝ} (hm_unif_le_M : m_unif ≤ M_unif) {g_E : (Fin b → ℂ) → ℂ}
    (hgE_cont : ∀ k : Fin b → Fin (2 * N + 1), ContinuousOn g_E
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)})
    (hgE_diff : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g_E (Function.update w i z))
        (Metric.ball (gridCenter k i : ℂ) (2 * gridRadius N)))
    (hgE_M : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * gridRadius N / 2)) →
      ‖g_E w‖ ≤ Real.exp M_unif)
    (hall_cubes : ∀ k : Fin b → Fin (2 * N + 1),
      ∃ x_k ∈ gridCube k, Real.exp m_unif ≤ ‖g_E (fun i ↦ (x_k i : ℂ))‖)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    let C_b : ℝ := 200 * (b : ℝ); let c_b : ℝ := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)
    let c_final : ℝ := c_b * (1 / (2 * (M_unif - m_unif + 1))) ^ ((b : ℝ)⁻¹)
    let C_final : ℝ := max (((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * (gridRadius N) ^ b)
      (Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹))) + 1
    volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ‖g_E (fun i ↦ (x i : ℂ))‖ < η} ≤
      ENNReal.ofReal (C_final * Real.exp (-c_final * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹))) := by
  intro C_b c_b c_final C_final
  let r : ℝ := gridRadius N; have hr_pos : 0 < r := by dsimp [r, gridRadius]; positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let D_unif : ℝ := M_unif - m_unif + 1; have hD_unif_pos : 0 < M_unif - m_unif + 1 := by linarith
  have hc_final_pos : 0 < c_final := by positivity
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη.1 hη.2)
  by_cases hlog_small : Real.log (1 / η) ≤ 2 * |m_unif| + 2
  · have hsub_u : {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
        ‖g_E (fun i ↦ (x i : ℂ))‖ < η} ⊆
        {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := fun _ hx ↦ hx.1
    refine ((measure_mono hsub_u).trans_eq
      (by rw [volume_cube_pi zero_le_one, sub_zero, one_pow])).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrpow_le : (Real.log (1 / η)) ^ ((b : ℝ)⁻¹) ≤ (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹) :=
      Real.rpow_le_rpow hlog_pos.le hlog_small (by positivity)
    have hC_ge : Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹)) ≤ C_final := by
      dsimp [C_final]; linarith [le_max_right (((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * r ^ b)
        (Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹)))]
    calc (1 : ℝ) = Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹)) *
            Real.exp (-c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹)) := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
      _ ≤ C_final * Real.exp (-c_final * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹)) :=
          mul_le_mul hC_ge (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  · push Not at hlog_small
    let H_η : ℝ := Real.log (1 / η) + m_unif
    have hH_half : (1 / 2) * Real.log (1 / η) ≤ H_η := by dsimp [H_η]; linarith [neg_abs_le m_unif]
    have hH_pos : 0 < H_η := by linarith
    have hexp_eta : Real.exp (m_unif - H_η) = η := by
      rw [show m_unif - H_η = Real.log η by dsimp [H_η]; rw [one_div, Real.log_inv]; ring,
        Real.exp_log hη.1]
    let sub_k : (Fin b → Fin (2 * N + 1)) → Set (Fin b → ℝ) := fun k ↦
      {x ∈ gridCube k | ‖g_E (fun i ↦ (x i : ℂ))‖ < Real.exp (m_unif - H_η)}
    have hcover_sub : {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
        ‖g_E (fun i ↦ (x i : ℂ))‖ < η} ⊆ ⋃ k, sub_k k := fun x ⟨hx_Icc, hx_lt⟩ ↦ by
      obtain ⟨k, hxk⟩ := cover_unitCube_by_gridCube hN_pos hx_Icc
      exact Set.mem_iUnion.mpr ⟨k, hxk, by rwa [hexp_eta]⟩
    let B_single : ℝ := C_b * r ^ b * Real.exp (-c_final * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹))
    have hsingle_le : ∀ k : Fin b → Fin (2 * N + 1),
        volume (sub_k k) ≤ ENNReal.ofReal B_single := fun k ↦ by
      refine (volume_sublevel_holomorphic_pi_shifted_le hb (gridCenter k) hr_pos
        (hgE_cont k) (hgE_diff k) hm_unif_le_M hH_pos (hgE_M k) (hall_cubes k)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hrpow_lb : (1 / (2 * D_unif)) ^ ((b : ℝ)⁻¹) * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹) ≤
          (H_η / D_unif) ^ ((b : ℝ)⁻¹) := by
        rw [← Real.mul_rpow (by positivity) hlog_pos.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [show (1 / (2 * D_unif)) * Real.log (1 / η) =
          ((1 / 2) * Real.log (1 / η)) / D_unif by field_simp [hD_unif_pos.ne']]
        exact div_le_div_of_nonneg_right hH_half hD_unif_pos.le
      have hmul_c := mul_le_mul_of_nonneg_left hrpow_lb (by positivity : 0 ≤ c_b)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by dsimp [c_final, D_unif, c_b] at hmul_c ⊢; linarith))
        (by positivity)
    have hcard_k : (Fintype.card (Fin b → Fin (2 * N + 1)) : ℝ) = ((2 * N + 1 : ℕ) ^ b : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    calc volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ‖g_E (fun i ↦ (x i : ℂ))‖ < η}
        ≤ ∑ k : Fin b → Fin (2 * N + 1), volume (sub_k k) :=
          (measure_mono hcover_sub).trans (MeasureTheory.measure_iUnion_fintype_le volume sub_k)
      _ ≤ ∑ _k : Fin b → Fin (2 * N + 1), ENNReal.ofReal B_single :=
          Finset.sum_le_sum fun k _ ↦ hsingle_le k
      _ = ENNReal.ofReal (((2 * N + 1 : ℕ) ^ b : ℝ) * B_single) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, hcard_k, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
          have hC_ge : ((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * r ^ b ≤ C_final := by
            dsimp [C_final]; linarith [le_max_left (((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * r ^ b)
              (Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹)))]
          dsimp [B_single]
          exact (by ring : ((2 * N + 1 : ℕ) ^ b : ℝ) *
              (C_b * r ^ b * Real.exp (-c_final * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹))) =
            (((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * r ^ b) *
              Real.exp (-c_final * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹))).trans_le
            (mul_le_mul_of_nonneg_right hC_ge (by positivity))

/-- **Uniform stretched-exponential sublevel measure bound for non-constant periodic holomorphic
functions**: if $b \ge 1$, $\rho > 0$, $v : (\mathrm{Fin}\,b \to \mathbb{C}) \to \mathbb{C}$ is
continuous on $\{w : \forall i,\,|\mathrm{Im}\,w_i| \le \rho\}$, separately complex differentiable
in each variable on $\{z : |\mathrm{Im}\,z| < 2 \rho\}$, $\mathbb{Z}^b$-periodic on $\mathbb{R}^b$,
and non-constant on $\mathbb{R}^b$, then there exist $C, c > 0$ such that for all
$E \in \mathbb{R}$ and $\eta \in (0, 1)$,
$\mathrm{vol}(\{x \in [0, 1]^b : \|v(x) - E\| < \eta\}) \le C\exp(-c(\log(1 / \eta))^{1 / b})$. -/
theorem exists_sublevel_bound_of_nonconstant_periodic_holomorphic {b : ℕ} (hb : 1 ≤ b)
    {ρ : ℝ} (hρ : 0 < ρ) {v : (Fin b → ℂ) → ℂ}
    (hcont : ContinuousOn v {w : Fin b → ℂ | ∀ i, |(w i).im| ≤ ρ})
    (hdiff : ∀ w : Fin b → ℂ, (∀ i, |(w i).im| ≤ ρ) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ v (Function.update w i z)) {z : ℂ | |z.im| < 2 * ρ})
    (hper : ∀ (x : Fin b → ℝ) (n : Fin b → ℤ),
      v (fun i ↦ ((x i + (n i : ℝ) : ℝ) : ℂ)) = v (fun i ↦ (x i : ℂ)))
    (hne : ∃ x₁ x₂ : Fin b → ℝ, v (fun i ↦ (x₁ i : ℂ)) ≠ v (fun i ↦ (x₂ i : ℂ))) :
    ∃ C > 0, ∃ c > 0, ∀ (E : ℝ) (η : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 →
      volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} ≤
        ENNReal.ofReal (C * Real.exp (-c * (Real.log (1 / η)) ^ ((b : ℝ)⁻¹))) := by
  classical
  obtain ⟨x₁_raw, x₂_raw, hne_raw⟩ := hne
  let y₁ : Fin b → ℝ := fun i ↦ Int.fract (x₁_raw i)
  let y₂ : Fin b → ℝ := fun i ↦ Int.fract (x₂_raw i)
  have hy₁_Icc : ∀ i, y₁ i ∈ Set.Icc 0 1 := fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy₂_Icc : ∀ i, y₂ i ∈ Set.Icc 0 1 := fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hv_fract : ∀ x_r : Fin b → ℝ,
      v (fun i ↦ ((Int.fract (x_r i) : ℝ) : ℂ)) = v (fun i ↦ (x_r i : ℂ)) := fun x_r ↦ by
    rw [show (fun i ↦ ((Int.fract (x_r i) : ℝ) : ℂ)) =
      fun i ↦ ((x_r i + ((-⌊x_r i⌋ : ℤ) : ℝ) : ℝ) : ℂ) by ext i; rw [Int.fract]; push_cast; ring,
      hper]
  have hne_cube : v (fun i ↦ (y₁ i : ℂ)) ≠ v (fun i ↦ (y₂ i : ℂ)) := by
    dsimp only [y₁, y₂]; rwa [hv_fract x₁_raw, hv_fract x₂_raw]
  let δ₀ : ℝ := ‖v (fun i ↦ (y₁ i : ℂ)) - v (fun i ↦ (y₂ i : ℂ))‖ / 2
  have hδ₀_pos : 0 < δ₀ := div_pos (norm_sub_pos_iff.mpr hne_cube) (by norm_num)
  let N : ℕ := Nat.ceil (3 / ρ) + 1; have hN_pos : 0 < N := by omega
  have h3_lt_Nρ : 3 < (N : ℝ) * ρ := (div_lt_iff₀ hρ).mp
    (by have := Nat.le_ceil (3 / ρ); dsimp [N]; push_cast; linarith)
  let r : ℝ := gridRadius N; have hr_pos : 0 < r := by dsimp [r, gridRadius]; positivity
  have hr32_le_ρ : 3 * r / 2 ≤ ρ := by
    dsimp [r, gridRadius]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2),
      show 3 * (3 / (2 * (N : ℝ))) = 9 / (2 * (N : ℝ)) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]; nlinarith
  have h2r_lt_2ρ : 2 * r < 2 * ρ := by
    have : r < ρ := by
      dsimp [r, gridRadius]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]; nlinarith
    linarith
  let S_box : Set (Fin b → ℂ) :=
    Metric.closedBall (0 : Fin b → ℂ) (1 + 2 * ρ) ∩ {w : Fin b → ℂ | ∀ i, |(w i).im| ≤ ρ}
  have hstrip_closed : IsClosed {w : Fin b → ℂ | ∀ i, |(w i).im| ≤ ρ} := by
    rw [show {w : Fin b → ℂ | ∀ i, |(w i).im| ≤ ρ} =
      ⋂ i : Fin b, (fun w : Fin b → ℂ ↦ |(w i).im|) ⁻¹' Set.Iic ρ by ext w; simp]
    exact isClosed_iInter fun i ↦
      isClosed_Iic.preimage (Complex.continuous_im.comp (continuous_apply i)).abs
  obtain ⟨V_raw, hV_raw⟩ := ((isCompact_closedBall (0 : Fin b → ℂ) (1 + 2 * ρ)).inter_right
    hstrip_closed).exists_bound_of_continuousOn (hcont.mono inter_subset_right)
  let V : ℝ := max V_raw 1; have hV_ge1 : 1 ≤ V := le_max_right _ _
  have hV_bound : ∀ w ∈ S_box, ‖v w‖ ≤ V := fun w hw ↦ (hV_raw w hw).trans (le_max_left _ _)
  have hpolydisc_Sbox : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * r / 2)) → w ∈ S_box := by
    intro k w hw; refine ⟨?_, fun i ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; have hwi := Metric.mem_closedBall.mp (hw i); rw [dist_eq_norm] at hwi
      have hki : ((k i : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (k i).2
      have hck : ‖(gridCenter k i : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).mpr hki
      linarith [norm_le_norm_sub_add (w i) (gridCenter k i : ℂ)]
    · have hwi := Metric.mem_closedBall.mp (hw i); rw [dist_eq_norm] at hwi
      rw [show (w i).im = (w i - (gridCenter k i : ℂ)).im by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]]
      exact (Complex.abs_im_le_norm _).trans (hwi.trans hr32_le_ρ)
  let C_b : ℝ := 200 * (b : ℝ); let c_b : ℝ := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)
  let A_b : ℝ := ((max 0 (Real.log (2 * 3 ^ b * C_b)) + 1) / c_b) ^ b
  let M_unif : ℝ := Real.log (2 * V + 2); let m₀ : ℝ := min M_unif (Real.log δ₀)
  have hm₀_le_M : m₀ ≤ M_unif := min_le_left _ _
  let m_unif : ℝ := M_unif + 1 - (1 + A_b) ^ (2 * N) * (M_unif - m₀ + 1)
  have hm_unif_le_M : m_unif ≤ M_unif := by
    have hAb_nn : 0 ≤ A_b := by positivity
    have h1 : 1 ≤ (1 + A_b) ^ (2 * N) * (M_unif - m₀ + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    dsimp [m_unif]; linarith
  have hD_unif_pos : 0 < M_unif - m_unif + 1 := by linarith
  let c_final : ℝ := c_b * (1 / (2 * (M_unif - m_unif + 1))) ^ ((b : ℝ)⁻¹)
  let C_final : ℝ := max (((2 * N + 1 : ℕ) ^ b : ℝ) * C_b * r ^ b)
    (Real.exp (c_final * (2 * |m_unif| + 2) ^ ((b : ℝ)⁻¹))) + 1
  refine ⟨C_final, by dsimp [C_final, r, gridRadius]; positivity, c_final, by positivity,
    fun E η hη ↦ ?_⟩
  by_cases hE_large : V + 1 < ‖(E : ℂ)‖
  · have hemp : {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
        ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hx
      have hx_Sbox : (fun i ↦ (x i : ℂ)) ∈ S_box := ⟨by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
        linarith [(hx i).2], fun _ ↦ by simp [hρ.le]⟩
      have htri := norm_sub_norm_le (E : ℂ) (v (fun i ↦ (x i : ℂ)))
      rw [norm_sub_rev] at htri; linarith [hV_bound _ hx_Sbox, hη.2]
    rw [hemp, measure_empty]; simp
  · push Not at hE_large
    let g_E : (Fin b → ℂ) → ℂ := fun w ↦ v w - (E : ℂ)
    have hgE_cont : ∀ k : Fin b → Fin (2 * N + 1), ContinuousOn g_E
        {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * r / 2)} :=
      fun k ↦ (hcont.mono fun w hw ↦ (hpolydisc_Sbox k w hw).2).sub continuousOn_const
    have hgE_diff : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
        (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * r / 2)) →
        ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ g_E (Function.update w i z))
          (Metric.ball (gridCenter k i : ℂ) (2 * r)) := fun k w hw i ↦
      ((hdiff w (hpolydisc_Sbox k w hw).2 i).mono fun z hz ↦ by
        have hz' := Metric.mem_ball.mp hz; rw [dist_eq_norm] at hz'
        change |z.im| < 2 * ρ
        rw [show z.im = (z - (gridCenter k i : ℂ)).im by
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero]]
        exact (Complex.abs_im_le_norm _).trans_lt (hz'.trans h2r_lt_2ρ)).sub
        (differentiableOn_const (E : ℂ))
    have hgE_M : ∀ (k : Fin b → Fin (2 * N + 1)) (w : Fin b → ℂ),
        (∀ i, w i ∈ Metric.closedBall (gridCenter k i : ℂ) (3 * r / 2)) →
        ‖g_E w‖ ≤ Real.exp M_unif := fun k w hw ↦
      ((norm_sub_le _ _).trans (add_le_add (hV_bound w (hpolydisc_Sbox k w hw)) hE_large)).trans
        ((by linarith : V + (V + 1) ≤ 2 * V + 2).trans_eq (Real.exp_log (by positivity)).symm)
    have hex_start : ∃ x_s : Fin b → ℝ, (∀ i, x_s i ∈ Set.Icc (0 : ℝ) 1) ∧
        Real.exp m₀ ≤ ‖g_E (fun i ↦ (x_s i : ℂ))‖ := by
      have hsum : 2 * δ₀ ≤ ‖g_E (fun i ↦ (y₁ i : ℂ))‖ + ‖g_E (fun i ↦ (y₂ i : ℂ))‖ :=
        (show 2 * δ₀ = ‖g_E (fun i ↦ (y₁ i : ℂ)) - g_E (fun i ↦ (y₂ i : ℂ))‖ by
          dsimp [δ₀, g_E]; ring_nf).trans_le (norm_sub_le _ _)
      have hexp_m0 : Real.exp m₀ ≤ δ₀ :=
        (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq (Real.exp_log hδ₀_pos)
      by_cases h1 : δ₀ ≤ ‖g_E (fun i ↦ (y₁ i : ℂ))‖
      · exact ⟨y₁, hy₁_Icc, hexp_m0.trans h1⟩
      · exact ⟨y₂, hy₂_Icc, hexp_m0.trans (by linarith)⟩
    obtain ⟨x_s, hx_s_Icc, hx_s_lb⟩ := hex_start
    obtain ⟨k_s, hk_s⟩ := cover_unitCube_by_gridCube hN_pos hx_s_Icc
    have hall_cubes := propagate_grid_lower_bound hb hN_pos hm₀_le_M hgE_cont hgE_diff hgE_M
      k_s ⟨x_s, hk_s, hx_s_lb⟩
    exact volume_sublevel_unitCube_of_all_cubes hb hN_pos hm_unif_le_M
      hgE_cont hgE_diff hgE_M hall_cubes hη

/-- **Uniform small-measure threshold corollary for non-constant periodic holomorphic functions**:
under the hypotheses of `exists_sublevel_bound_of_nonconstant_periodic_holomorphic`, for every
$\delta > 0$ there exists $\eta > 0$ such that for all $E \in \mathbb{R}$,
$\mathrm{vol}(\{x \in [0, 1]^b : \|v(x) - E\| < \eta\}) \le \delta$. -/
theorem exists_sublevel_measure_le_of_nonconstant_periodic_holomorphic {b : ℕ} (hb : 1 ≤ b)
    {ρ : ℝ} (hρ : 0 < ρ) {v : (Fin b → ℂ) → ℂ}
    (hcont : ContinuousOn v {w : Fin b → ℂ | ∀ i, |(w i).im| ≤ ρ})
    (hdiff : ∀ w : Fin b → ℂ, (∀ i, |(w i).im| ≤ ρ) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ v (Function.update w i z))
        {z : ℂ | |z.im| < 2 * ρ})
    (hper : ∀ (x : Fin b → ℝ) (n : Fin b → ℤ),
      v (fun i ↦ ((x i + (n i : ℝ) : ℝ) : ℂ)) = v (fun i ↦ (x i : ℂ)))
    (hne : ∃ x₁ x₂ : Fin b → ℝ,
      v (fun i ↦ (x₁ i : ℂ)) ≠ v (fun i ↦ (x₂ i : ℂ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ E : ℝ,
      volume {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, c, hc, hbound⟩ :=
    exists_sublevel_bound_of_nonconstant_periodic_holomorphic hb hρ hcont hdiff hper hne
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let L : ℝ := (max 0 (Real.log (C / δ)) + 1) / c; have hL_pos : 0 < L := by positivity
  let η : ℝ := Real.exp (-(L ^ b))
  have hη_lt1 : η < 1 := Real.exp_lt_one_iff.mpr (by linarith [pow_pos hL_pos b])
  refine ⟨η, Real.exp_pos _, fun E ↦ (hbound E η ⟨Real.exp_pos _, hη_lt1⟩).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hrpow_L : (Real.log (1 / η)) ^ ((b : ℝ)⁻¹) = L := by
    rw [show Real.log (1 / η) = L ^ b by
        dsimp [η]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp],
      ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, mul_inv_cancel₀ hb_pos.ne', Real.rpow_one]
  have hexp_le : Real.exp (-c * L) ≤ δ / C := by
    have harg : -c * L ≤ Real.log (δ / C) := by
      rw [show -c * L = -(max 0 (Real.log (C / δ)) + 1) by dsimp [L]; field_simp [hc.ne'],
        show δ / C = (C / δ)⁻¹ by field_simp [hC.ne', hδ.ne'], Real.log_inv]
      linarith [le_max_right 0 (Real.log (C / δ))]
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (div_pos hδ hC))
  rw [hrpow_L]; exact (mul_le_mul_of_nonneg_left hexp_le hC.le).trans_eq (mul_div_cancel₀ δ hC.ne')

/-! ### Section 5: Nontrivial Witnesses and Non-Constancy Sharpness Counterexample -/

/-- Active one-dimensional witness for `volume_sublevel_holomorphic_one_dim_le`: for $g(z) = z$ on
$B(0, 6)$ ($r = 3$) with $M = \log 5$, $m = 0$ at $x_0 = 1$, and $H = \log 2$, the sublevel set
$\{x \in [-1, 1] : |x| < 1 / 2\} = (-1 / 2, 1 / 2)$ has positive measure $1$. -/
theorem cartan_one_dim_identity_witness :
    let E : Set ℝ := {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ ‖(x : ℂ)‖ < 1 / 2}
    volume E = 1 ∧ volume E ≤ ENNReal.ofReal
      (200 * 3 * Real.exp (-(1 / 5 : ℝ) * Real.log 2 / (Real.log 5 - 0 + 1))) := by
  intro E
  have hE_eq : E = Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have hcartan := volume_sublevel_holomorphic_one_dim_le (r := 3) (M := Real.log 5) (m := 0)
    (H := Real.log 2) (g := id) (by norm_num) differentiableOn_id
    (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num))
    (fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Real.exp_log (by norm_num)]; exact hz.trans (by norm_num)) ⟨1, by norm_num, by simp⟩
  rw [show {x : ℝ | x ∈ Set.Icc (-(3 : ℝ) / 3) (3 / 3) ∧
      ‖(id (x : ℂ))‖ < Real.exp (0 - Real.log 2)} = E by
    ext x; simp only [E, id_eq, zero_sub, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num] at hcartan
  exact ⟨by rw [hE_eq, Real.volume_Ioo]; norm_num, hcartan⟩

/-- Active two-dimensional periodic real-analytic witness on $\mathrm{Fin}\,2 \to \mathbb{C}$:
$v(w_0, w_1) = \cos(2 \pi w_0)$ is entire, $\mathbb{Z}^2$-periodic on $\mathbb{R}^2$, and
non-constant ($v(0, 0) = 1 \ne -1 = v(1 / 2, 0)$), satisfying both uniform sublevel bounds. -/
theorem periodic_cosine_fin_two_sublevel_witness :
    let v : (Fin 2 → ℂ) → ℂ := fun w ↦ Complex.cos (2 * Real.pi * w 0)
    (∃ C > 0, ∃ c > 0, ∀ (E : ℝ) (η : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 →
      volume {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} ≤
        ENNReal.ofReal (C * Real.exp (-c * (Real.log (1 / η)) ^ ((2 : ℝ)⁻¹)))) ∧
    (∀ δ > 0, ∃ η > 0, ∀ E : ℝ,
      volume {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} ≤ ENNReal.ofReal δ) := by
  intro v
  have hv_cont : ContinuousOn v {w : Fin 2 → ℂ | ∀ i, |(w i).im| ≤ 1} :=
    (Complex.continuous_cos.comp (continuous_const.mul (continuous_apply 0))).continuousOn
  have hv_diff : ∀ w : Fin 2 → ℂ, (∀ i, |(w i).im| ≤ 1) →
      ∀ i : Fin 2, DifferentiableOn ℂ (fun z ↦ v (Function.update w i z))
        {z : ℂ | |z.im| < 2 * 1} := fun w _ i ↦ by
    fin_cases i
    · exact (Complex.differentiable_cos.comp
        (differentiable_id.const_mul (2 * (Real.pi : ℂ)))).differentiableOn.congr
        fun z _ ↦ by simp [v]
    · exact (differentiableOn_const (v w)).congr fun z _ ↦ by
        dsimp [v]; rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hv_per : ∀ (x : Fin 2 → ℝ) (n : Fin 2 → ℤ),
      v (fun i ↦ ((x i + (n i : ℝ) : ℝ) : ℂ)) = v (fun i ↦ (x i : ℂ)) := fun x n ↦ by
    dsimp [v]; rw [show (2 : ℂ) * (Real.pi : ℂ) * ((x 0 + (n 0 : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * x 0 + (n 0 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * (Real.pi : ℂ) * (x 0 : ℂ) = ((2 * Real.pi * x 0 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_add_int_mul_two_pi]
  have hv_ne : ∃ x₁ x₂ : Fin 2 → ℝ, v (fun i ↦ (x₁ i : ℂ)) ≠ v (fun i ↦ (x₂ i : ℂ)) := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun heq ↦ ?_⟩; dsimp [v] at heq
    have h0 : Complex.cos ((2 : ℂ) * (Real.pi : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hhalf : Complex.cos ((2 : ℂ) * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
    have h12 : (1 : ℂ) = -1 := h0.symm.trans (heq.trans hhalf); norm_num at h12
  exact ⟨exists_sublevel_bound_of_nonconstant_periodic_holomorphic (b := 2) (by omega) zero_lt_one
    hv_cont hv_diff hv_per hv_ne, fun δ hδ ↦
    exists_sublevel_measure_le_of_nonconstant_periodic_holomorphic (b := 2) (by omega) zero_lt_one
      hv_cont hv_diff hv_per hv_ne hδ⟩

/-- Hypothesis-sharpness counterexample showing that non-constancy in
`exists_sublevel_measure_le_of_nonconstant_periodic_holomorphic` cannot be dropped: for the
constant entire $\mathbb{Z}^2$-periodic function $v \equiv 0$, every $\eta > 0$ yields
$\mathrm{vol}(\{x \in [0, 1]^2 : \|v(x) - 0\| < \eta\}) = 1 > 1 / 2$. -/
theorem constant_periodic_sublevel_counterexample :
    let v : (Fin 2 → ℂ) → ℂ := fun _ ↦ 0
    ¬ ∃ η > 0, ∀ E : ℝ, volume {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
        ‖v (fun i ↦ (x i : ℂ)) - (E : ℂ)‖ < η} ≤ ENNReal.ofReal (1 / 2) := by
  intro v ⟨η, hη, hle⟩; have h0 := hle 0
  rw [show {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖v (fun i ↦ (x i : ℂ)) - ((0 : ℝ) : ℂ)‖ < η} =
      {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} by ext x; simp [v, hη],
    volume_cube_pi zero_le_one, sub_zero, one_pow] at h0
  have hbad := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h0
  norm_num at hbad

end Complex
