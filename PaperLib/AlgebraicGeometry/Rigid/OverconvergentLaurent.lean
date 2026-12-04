module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Ring.Ultra

import TauCeti.Analysis.Normed.Group.NullFamily

/-!
# Overconvergent Bilateral Laurent Series Algebras and Unit-Circle Gauss Norm
Overconvergent bilateral Laurent series over ultrametric normed rings, their bilateral
Cauchy-convolution algebra structure, the unit-circle Gauss norm, the integral subalgebra over
`Subring.unitClosedBall`, and geometric-unit and separation witnesses.

## Main declarations
- `PaperLib.AlgebraicGeometry.IsOverconvergentLaurentRadius`,
  `PaperLib.AlgebraicGeometry.IsOverconvergentLaurent`,
  `PaperLib.AlgebraicGeometry.IsIntegralOverconvergentLaurent`,
  `PaperLib.AlgebraicGeometry.laurentConv`
- `PaperLib.AlgebraicGeometry.OverconvergentLaurent`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.C`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.varTUnit`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.involutionAlgEquiv`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.nonnegSubalgebra`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.instNormedCommRing`,
  `PaperLib.AlgebraicGeometry.OverconvergentLaurent.instNormMulClass`
- `PaperLib.AlgebraicGeometry.IntegralOverconvergentLaurent`,
  `PaperLib.AlgebraicGeometry.integralOverconvergentLaurentTUnit`,
  `PaperLib.AlgebraicGeometry.padicGeometricOverconvergentLaurentUnit`
-/

public section

namespace PaperLib.AlgebraicGeometry

section PredicatesSeminormed

variable {R : Type*} [SeminormedRing R]

/-- Overconvergence of radius $r \in \mathbb{R}$: $\|a_n\| r^{|n|} \to 0$ cofinally on
$\mathbb{Z}$. -/
@[expose] def IsOverconvergentLaurentRadius (r : ℝ) (a : ℤ → R) : Prop :=
  Filter.Tendsto (fun n : ℤ ↦ ‖a n‖ * r ^ n.natAbs) Filter.cofinite (nhds 0)

@[simp, grind =] lemma isOverconvergentLaurentRadius_iff {r : ℝ} {a : ℤ → R} :
    IsOverconvergentLaurentRadius r a ↔
      Filter.Tendsto (fun n : ℤ ↦ ‖a n‖ * r ^ n.natAbs) Filter.cofinite (nhds 0) := Iff.rfl

/-- Overconvergent bilateral Laurent series: $\exists r > 1$ with $\|a_n\| r^{|n|} \to 0$. -/
@[expose] def IsOverconvergentLaurent (a : ℤ → R) : Prop :=
  ∃ r : ℝ, 1 < r ∧ IsOverconvergentLaurentRadius r a

@[grind =] lemma isOverconvergentLaurent_iff {a : ℤ → R} :
    IsOverconvergentLaurent a ↔ ∃ r : ℝ, 1 < r ∧ IsOverconvergentLaurentRadius r a := Iff.rfl

/-- Integral overconvergent Laurent series: $\|a_n\| \le 1$ for all $n \in \mathbb{Z}$ and
overconvergent. -/
@[expose] def IsIntegralOverconvergentLaurent (a : ℤ → R) : Prop :=
  (∀ n : ℤ, ‖a n‖ ≤ 1) ∧ IsOverconvergentLaurent a

@[grind =] lemma isIntegralOverconvergentLaurent_iff {a : ℤ → R} :
    IsIntegralOverconvergentLaurent a ↔ (∀ n : ℤ, ‖a n‖ ≤ 1) ∧ IsOverconvergentLaurent a := Iff.rfl

/-- Monotonicity of radius-$r$ overconvergence in the radius parameter when $0 \le r_1 \le r_2$. -/
lemma IsOverconvergentLaurentRadius.mono {r₁ r₂ : ℝ} (hr₀ : 0 ≤ r₁) (hle : r₁ ≤ r₂) {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r₂ a) : IsOverconvergentLaurentRadius r₁ a :=
  squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀ _))
    (fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hle _) (norm_nonneg _)) ha

/-- Radius-$r$ overconvergence is preserved under negation. -/
lemma IsOverconvergentLaurentRadius.neg {r : ℝ} {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) : IsOverconvergentLaurentRadius r (-a) := by
  simpa [IsOverconvergentLaurentRadius] using ha

/-- Radius-$r$ overconvergence is preserved under pointwise addition when $0 \le r$. -/
lemma IsOverconvergentLaurentRadius.add {r : ℝ} (hr : 0 ≤ r) {a b : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) (hb : IsOverconvergentLaurentRadius r b) :
    IsOverconvergentLaurentRadius r (a + b) :=
  squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    (fun _ ↦ (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr _)).trans_eq
      (add_mul _ _ _))
    (by simpa using Filter.Tendsto.add ha hb)

/-- Any sequence overconvergent of radius $r$ admits a uniform bound $M \ge 1$ on
$\|a_n\| r^{|n|}$. -/
lemma IsOverconvergentLaurentRadius.exists_forall_le {r : ℝ} {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℤ, ‖a n‖ * r ^ n.natAbs ≤ M := by
  classical
  have hfin : {n : ℤ | ¬ ‖a n‖ * r ^ n.natAbs < 1}.Finite :=
    Filter.eventually_cofinite.mp (ha.eventually (gt_mem_nhds zero_lt_one))
  have hnn : 0 ≤ ∑ i ∈ hfin.toFinset, |‖a i‖ * r ^ i.natAbs| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨1 + ∑ n ∈ hfin.toFinset, |‖a n‖ * r ^ n.natAbs|, by linarith, fun n ↦ ?_⟩
  by_cases hn : ‖a n‖ * r ^ n.natAbs < 1
  · linarith
  · linarith [le_abs_self (‖a n‖ * r ^ n.natAbs), Finset.single_le_sum
      (f := fun i : ℤ ↦ |‖a i‖ * r ^ i.natAbs|) (fun _ _ ↦ abs_nonneg _) (hfin.mem_toFinset.mpr hn)]

/-- Every finitely supported bilateral sequence is overconvergent. -/
lemma isOverconvergentLaurent_of_finite_support {a : ℤ → R} (hfin : (Function.support a).Finite) :
    IsOverconvergentLaurent a :=
  ⟨2, one_lt_two, tendsto_nhds_of_eventually_eq <|
    Filter.eventually_cofinite.mpr (hfin.subset fun _ hn ha0 ↦ hn (by simp [ha0]))⟩

/-- Overconvergence is preserved under negation. -/
lemma IsOverconvergentLaurent.neg {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    IsOverconvergentLaurent (-a) := let ⟨r, hr, har⟩ := ha; ⟨r, hr, har.neg⟩

/-- Overconvergence is preserved under pointwise addition (using a common radius). -/
lemma IsOverconvergentLaurent.add {a b : ℤ → R} (ha : IsOverconvergentLaurent a)
    (hb : IsOverconvergentLaurent b) : IsOverconvergentLaurent (a + b) := by
  obtain ⟨r₁, hr₁, ha₁⟩ := ha; obtain ⟨r₂, hr₂, hb₂⟩ := hb
  have hr : 1 < min r₁ r₂ := lt_min hr₁ hr₂; have hr₀ : 0 ≤ min r₁ r₂ := zero_le_one.trans hr.le
  exact ⟨min r₁ r₂, hr, (ha₁.mono hr₀ (min_le_left _ _)).add hr₀ (hb₂.mono hr₀ (min_le_right _ _))⟩

/-- Overconvergence is preserved under index negation $n \mapsto -n$. -/
lemma IsOverconvergentLaurent.comp_neg {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    IsOverconvergentLaurent (fun n : ℤ ↦ a (-n)) :=
  let ⟨r, hr, har⟩ := ha
  ⟨r, hr, (har.comp (Equiv.neg ℤ).injective.tendsto_cofinite).congr fun _ ↦ by simp⟩

/-- Every bilateral sequence overconvergent of radius $r > 1$ is absolutely summable. -/
theorem IsOverconvergentLaurentRadius.summable_norm {r : ℝ} (hr : 1 < r) {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) : Summable (fun n : ℤ ↦ ‖a n‖) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hgeo_nat : Summable (fun k : ℕ ↦ r⁻¹ ^ k) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hr_pos.le) (inv_lt_one_of_one_lt₀ hr)
  have hgeo : Summable (fun n : ℤ ↦ r⁻¹ ^ n.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hgeo_nat, by simpa using hgeo_nat⟩
  refine Summable.of_norm_bounded_eventually hgeo
    ((ha.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖a n‖ = (‖a n‖ * r ^ n.natAbs) * r⁻¹ ^ n.natAbs := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
    _ ≤ 1 * r⁻¹ ^ n.natAbs :=
        mul_le_mul_of_nonneg_right hn.le (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)
    _ = r⁻¹ ^ n.natAbs := one_mul _

/-- Every overconvergent bilateral sequence is absolutely summable. -/
lemma IsOverconvergentLaurent.summable_norm {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    Summable (fun n : ℤ ↦ ‖a n‖) := let ⟨_, hr, har⟩ := ha; har.summable_norm hr

private lemma summable_norm_mul_sub {a b : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (m : ℤ) : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖) := by
  have hbm : Summable (fun n : ℤ ↦ ‖b (m - n)‖) := (Equiv.subLeft m).summable_iff.mpr hb
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hbm.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)))
    (ha.mul_right (∑' k : ℤ, ‖b (m - k)‖))

end PredicatesSeminormed

section ConvolutionNormedRing

variable {R : Type*} [NormedRing R]

/-- Radius-$r$ overconvergence is preserved under left scalar multiplication when $0 \le r$. -/
lemma IsOverconvergentLaurentRadius.smul {r : ℝ} (hr : 0 ≤ r) (c : R) {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) : IsOverconvergentLaurentRadius r (c • a) :=
  squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    (fun _ ↦ (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hr _)).trans_eq
      (mul_assoc _ _ _))
    (by simpa using ha.const_mul ‖c‖)

/-- Overconvergence is preserved under left scalar multiplication. -/
lemma IsOverconvergentLaurent.smul (c : R) {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    IsOverconvergentLaurent (c • a) :=
  let ⟨r, hr, har⟩ := ha; ⟨r, hr, har.smul (zero_le_one.trans hr.le) c⟩

variable [CompleteSpace R]

private lemma summable_mul_sub_of_summable_norm {a b : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (m : ℤ) : Summable (fun n : ℤ ↦ a n * b (m - n)) :=
  Summable.of_norm (summable_norm_mul_sub ha hb m)

/-- For overconvergent $a, b : \mathbb{Z} \to R$ over a complete normed ring $R$, the convolution
family $n \mapsto a_n b_{m - n}$ is unconditionally summable for every $m \in \mathbb{Z}$. -/
theorem IsOverconvergentLaurent.summable_mul_sub {a b : ℤ → R} (ha : IsOverconvergentLaurent a)
    (hb : IsOverconvergentLaurent b) (m : ℤ) : Summable (fun n : ℤ ↦ a n * b (m - n)) :=
  summable_mul_sub_of_summable_norm ha.summable_norm hb.summable_norm m

/-- Bilateral Cauchy convolution over a complete normed ring $R$, guarded by absolute summability
of $n \mapsto a_n b_{m - n}$. -/
@[expose] noncomputable def laurentConv (a b : ℤ → R) (m : ℤ) : R := by
  classical exact
    if h : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖) then (Summable.of_norm h).choose else 0

/-- Definitional expansion of `laurentConv`. -/
lemma laurentConv_def (a b : ℤ → R) (m : ℤ) :
    laurentConv a b m = by
      classical exact
        if h : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖) then (Summable.of_norm h).choose else 0 :=
  rfl

/-- Under absolute summability of $n \mapsto a_n b_{m - n}$, `laurentConv a b m` equals
$\sum_{n \in \mathbb{Z}} a_n b_{m - n}$. -/
lemma laurentConv_eq_tsum {a b : ℤ → R} {m : ℤ} (h : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖)) :
    laurentConv a b m = ∑' n : ℤ, a n * b (m - n) := by
  classical
  simp only [laurentConv, h, ↓reduceDIte]
  exact (Summable.of_norm h).choose_spec.tsum_eq.symm

/-- Overconvergence of radius $r > 1$ is preserved under bilateral Cauchy convolution in a
complete ultrametric normed ring. -/
theorem IsOverconvergentLaurentRadius.laurentConv [IsUltrametricDist R] {r : ℝ} (hr : 1 < r)
    {a b : ℤ → R} (ha : IsOverconvergentLaurentRadius r a)
    (hb : IsOverconvergentLaurentRadius r b) :
    IsOverconvergentLaurentRadius r (PaperLib.AlgebraicGeometry.laurentConv a b) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  obtain ⟨Ma, hMa1, hMa⟩ := ha.exists_forall_le; obtain ⟨Mb, _, hMb⟩ := hb.exists_forall_le
  let M : ℝ := max Ma Mb
  have hM_pos : 0 < M := zero_lt_one.trans_le (hMa1.trans (le_max_left _ _))
  rw [IsOverconvergentLaurentRadius, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
  have hSa : {n : ℤ | ¬ ‖a n‖ * r ^ n.natAbs < δ}.Finite :=
    Filter.eventually_cofinite.mp (ha.eventually (gt_mem_nhds hδ))
  have hSb : {k : ℤ | ¬ ‖b k‖ * r ^ k.natAbs < δ}.Finite :=
    Filter.eventually_cofinite.mp (hb.eventually (gt_mem_nhds hδ))
  rw [Filter.eventually_cofinite]; refine (hSa.image2 (· + ·) hSb).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _)), not_lt] at hm
  by_contra hnot
  have hbound : ∀ n : ℤ, ‖a n * b (m - n)‖ ≤ (ε / 2) / r ^ m.natAbs := fun n ↦ by
    have hr_pow : r ^ m.natAbs ≤ r ^ n.natAbs * r ^ (m - n).natAbs := by
      rw [← pow_add]; exact pow_le_pow_right₀ hr.le (by simpa using Int.natAbs_add_le n (m - n))
    have hprod : (‖a n‖ * r ^ n.natAbs) * (‖b (m - n)‖ * r ^ (m - n).natAbs) ≤ δ * M := by
      by_cases hna : ‖a n‖ * r ^ n.natAbs < δ
      · exact mul_le_mul hna.le ((hMb (m - n)).trans (le_max_right Ma Mb))
          (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _)) hδ.le
      · have hnb : ‖b (m - n)‖ * r ^ (m - n).natAbs < δ := by
          by_contra hnb_ge; exact hnot ⟨n, hna, m - n, hnb_ge, add_sub_cancel n m⟩
        simpa only [mul_comm δ M] using mul_le_mul ((hMa n).trans (le_max_left Ma Mb)) hnb.le
          (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _)) hM_pos.le
    have hδM : δ * M = ε / 2 := by dsimp [δ, M]; field_simp [hM_pos.ne']
    rw [le_div_iff₀ (pow_pos hr_pos _)]
    calc ‖a n * b (m - n)‖ * r ^ m.natAbs
        ≤ (‖a n‖ * ‖b (m - n)‖) * (r ^ n.natAbs * r ^ (m - n).natAbs) :=
          mul_le_mul (norm_mul_le _ _) hr_pow (pow_nonneg hr_pos.le _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖a n‖ * r ^ n.natAbs) * (‖b (m - n)‖ * r ^ (m - n).natAbs) := by ring
      _ ≤ ε / 2 := hprod.trans_eq hδM
  have htsum : ‖PaperLib.AlgebraicGeometry.laurentConv a b m‖ ≤ (ε / 2) / r ^ m.natAbs := by
    rw [laurentConv_eq_tsum (summable_norm_mul_sub (ha.summable_norm hr) (hb.summable_norm hr) m)]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (half_pos hε).le (pow_nonneg hr_pos.le _)) hbound
  linarith [(le_div_iff₀ (pow_pos hr_pos _)).mp htsum]

/-- Overconvergence is preserved under bilateral Cauchy convolution in a complete ultrametric
normed ring. -/
theorem IsOverconvergentLaurent.laurentConv [IsUltrametricDist R] {a b : ℤ → R}
    (ha : IsOverconvergentLaurent a) (hb : IsOverconvergentLaurent b) :
    IsOverconvergentLaurent (PaperLib.AlgebraicGeometry.laurentConv a b) := by
  obtain ⟨r₁, hr₁, hf₁⟩ := ha; obtain ⟨r₂, hr₂, hg₂⟩ := hb
  have hr : 1 < min r₁ r₂ := lt_min hr₁ hr₂; have hr₀ : 0 ≤ min r₁ r₂ := zero_le_one.trans hr.le
  exact ⟨min r₁ r₂, hr,
    (hf₁.mono hr₀ (min_le_left _ _)).laurentConv hr (hg₂.mono hr₀ (min_le_right _ _))⟩

/-- Convolution on the left by a degree-$0$ singleton sequence scales pointwise on the left. -/
lemma laurentConv_single_zero_left (c : R) (a : ℤ → R) : laurentConv (Pi.single 0 c) a = c • a := by
  ext m
  have hs : Summable (fun n : ℤ ↦ ‖(Pi.single 0 c : ℤ → R) n * a (m - n)‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn)]
  rw [laurentConv_eq_tsum hs, tsum_eq_single 0]
  · simp
  · exact fun n hn ↦ by simp [Pi.single_eq_of_ne hn]

/-- Convolution on the right by a degree-$0$ singleton sequence multiplies pointwise on the
right. -/
lemma laurentConv_single_zero_right (a : ℤ → R) (c : R) :
    laurentConv a (Pi.single 0 c) = fun m ↦ a m * c := by
  ext m
  have hs : Summable (fun n : ℤ ↦ ‖a n * (Pi.single 0 c : ℤ → R) (m - n)‖) :=
    summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by
      have hne : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.notMem_singleton.mp hn))
      simp [Pi.single_eq_of_ne hne]
  rw [laurentConv_eq_tsum hs, tsum_eq_single m]
  · simp
  · exact fun n hn ↦ by simp [Pi.single_eq_of_ne (sub_ne_zero.mpr (Ne.symm hn))]

@[simp, grind =] lemma laurentConv_zero_left (a : ℤ → R) : laurentConv 0 a = 0 := by
  simpa [Pi.single_zero] using laurentConv_single_zero_left (0 : R) a

@[simp, grind =] lemma laurentConv_zero_right (a : ℤ → R) : laurentConv a 0 = 0 := by
  simpa [Pi.single_zero] using (laurentConv_single_zero_right a (0 : R)).trans (by ext; simp)

@[simp, grind =] lemma laurentConv_one_left (a : ℤ → R) : laurentConv (Pi.single 0 1) a = a := by
  simpa using laurentConv_single_zero_left (1 : R) a

@[simp, grind =] lemma laurentConv_one_right (a : ℤ → R) : laurentConv a (Pi.single 0 1) = a := by
  simpa using laurentConv_single_zero_right a (1 : R)

/-- Right additivity of `laurentConv` for absolutely summable sequences. -/
lemma laurentConv_add_right {a b c : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (hc : Summable (fun n : ℤ ↦ ‖c n‖)) :
    laurentConv a (b + c) = laurentConv a b + laurentConv a c := by
  have hbc : Summable (fun n : ℤ ↦ ‖(b + c) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_add_le (b n) (c n)) (hb.add hc)
  ext m; dsimp only [Pi.add_apply]
  rw [laurentConv_eq_tsum (summable_norm_mul_sub ha hbc m),
    laurentConv_eq_tsum (summable_norm_mul_sub ha hb m),
    laurentConv_eq_tsum (summable_norm_mul_sub ha hc m)]
  simpa [mul_add] using (summable_mul_sub_of_summable_norm ha hb m).tsum_add
    (summable_mul_sub_of_summable_norm ha hc m)

/-- Left additivity of `laurentConv` for absolutely summable sequences. -/
lemma laurentConv_add_left {a b c : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (hc : Summable (fun n : ℤ ↦ ‖c n‖)) :
    laurentConv (a + b) c = laurentConv a c + laurentConv b c := by
  have hab : Summable (fun n : ℤ ↦ ‖(a + b) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_add_le (a n) (b n)) (ha.add hb)
  ext m; dsimp only [Pi.add_apply]
  rw [laurentConv_eq_tsum (summable_norm_mul_sub hab hc m),
    laurentConv_eq_tsum (summable_norm_mul_sub ha hc m),
    laurentConv_eq_tsum (summable_norm_mul_sub hb hc m)]
  simpa [add_mul] using (summable_mul_sub_of_summable_norm ha hc m).tsum_add
    (summable_mul_sub_of_summable_norm hb hc m)

private lemma summable_laurentConv_triple {a b c : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (hc : Summable (fun n : ℤ ↦ ‖c n‖)) (m : ℤ) :
    Summable (fun p : ℤ × ℤ ↦ a p.1 * b p.2 * c (m - p.1 - p.2)) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_mul₃_le.trans (mul_le_mul_of_nonneg_left
      (hc.le_tsum _ fun _ _ ↦ norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    ((ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      (∑' k : ℤ, ‖c k‖))

private lemma summable_norm_laurentConv {b c : ℤ → R} (hb : Summable (fun n : ℤ ↦ ‖b n‖))
    (hc : Summable (fun n : ℤ ↦ ‖c n‖)) : Summable (fun n : ℤ ↦ ‖laurentConv b c n‖) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun q ↦ (q.1 + q.2, q.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp only; omega) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp only; omega) }
  have hprod : Summable (fun p : ℤ × ℤ ↦ ‖b p.2 * c (p.1 - p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      (e.summable_iff.mpr (hb.mul_of_nonneg hc (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod.prod
  rw [laurentConv_eq_tsum (summable_norm_mul_sub hb hc n)]
  exact norm_tsum_le_tsum_norm (summable_norm_mul_sub hb hc n)

private lemma tsum_prod_laurentConv {a b c : ℤ → R} {m : ℤ} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (hc : Summable (fun n : ℤ ↦ ‖c n‖)) :
    (∑' p : ℤ × ℤ, a p.1 * b p.2 * c (m - p.1 - p.2)) = laurentConv a (laurentConv b c) m := by
  have hF := summable_laurentConv_triple ha hb hc m
  rw [hF.tsum_prod' fun n ↦ hF.comp_injective fun _ _ h ↦ Prod.mk.inj h |>.2,
    laurentConv_eq_tsum (summable_norm_mul_sub ha (summable_norm_laurentConv hb hc) m)]
  refine tsum_congr fun n ↦ ?_
  rw [laurentConv_eq_tsum (summable_norm_mul_sub hb hc (m - n)),
    ← (summable_mul_sub_of_summable_norm hb hc (m - n)).tsum_mul_left (a n)]
  exact tsum_congr fun k ↦ mul_assoc (a n) (b k) (c (m - n - k))

end ConvolutionNormedRing

section ConvolutionComm

variable {R : Type*} [NormedCommRing R] [CompleteSpace R]

/-- Bilateral Cauchy convolution is commutative over a complete normed commutative ring. -/
lemma laurentConv_comm (a b : ℤ → R) : laurentConv a b = laurentConv b a := by
  classical
  ext m
  have hiff : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖) ↔
      Summable (fun n : ℤ ↦ ‖b n * a (m - n)‖) := by
    rw [← (Equiv.subLeft m).summable_iff]; exact summable_congr fun _ ↦ by simp [mul_comm]
  by_cases h : Summable (fun n : ℤ ↦ ‖a n * b (m - n)‖)
  · rw [laurentConv_eq_tsum h, laurentConv_eq_tsum (hiff.mp h), ← (Equiv.subLeft m).tsum_eq]
    exact tsum_congr fun _ ↦ by simp [mul_comm]
  · simp only [laurentConv, h, mt hiff.mpr h, ↓reduceDIte]

/-- Associativity of bilateral Cauchy convolution for absolutely summable sequences over a
complete normed commutative ring. -/
theorem laurentConv_assoc {a b c : ℤ → R} (ha : Summable (fun n : ℤ ↦ ‖a n‖))
    (hb : Summable (fun n : ℤ ↦ ‖b n‖)) (hc : Summable (fun n : ℤ ↦ ‖c n‖)) :
    laurentConv (laurentConv a b) c = laurentConv a (laurentConv b c) := by
  ext m
  rw [laurentConv_comm (laurentConv a b) c, laurentConv_comm a b,
    ← tsum_prod_laurentConv hc hb ha, ← tsum_prod_laurentConv ha hb hc]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (m - p.1 - p.2, p.2), invFun := fun q ↦ (m - q.1 - q.2, q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp only; omega) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp only; omega) rfl }
  rw [← e.tsum_eq]; refine tsum_congr fun p ↦ ?_
  simp only [e, Equiv.coe_fn_mk]; rw [(by omega : m - (m - p.1 - p.2) - p.2 = p.1)]; ring

end ConvolutionComm

/-- The space $R\langle T^{\pm 1}\rangle^\dagger = \{a : \mathbb{Z} \to R \mid
\exists r > 1,\; \|a_n\| r^{|n|} \to 0\}$ of overconvergent bilateral Laurent series over $R$. -/
@[expose] def OverconvergentLaurent (R : Type*) [SeminormedRing R] : Type _ :=
  {a : ℤ → R // IsOverconvergentLaurent a}

namespace OverconvergentLaurent

section SeminormedRing

variable {R : Type*} [SeminormedRing R]

/-- The $n$-th Laurent coefficient $a_n \in R$ of $f \in R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] def coeff (f : OverconvergentLaurent R) (n : ℤ) : R := f.1 n

/-- Definitional expansion of `coeff`. -/
lemma coeff_def (f : OverconvergentLaurent R) (n : ℤ) : f.coeff n = f.1 n := rfl

@[simp, grind =]
lemma coeff_mk (a : ℤ → R) (ha : IsOverconvergentLaurent a) (n : ℤ) : coeff ⟨a, ha⟩ n = a n := rfl

/-- Coefficient sequence of `f : OverconvergentLaurent R` is overconvergent. -/
lemma isOverconvergent (f : OverconvergentLaurent R) : IsOverconvergentLaurent f.coeff := f.2

/-- Two overconvergent Laurent series are equal if all their coefficients coincide. -/
@[ext] lemma ext {f g : OverconvergentLaurent R} (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g :=
  Subtype.ext (funext h)

/-- Single-monomial Laurent series $c T^k \in R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] def monomial (k : ℤ) (c : R) : OverconvergentLaurent R :=
  ⟨Pi.single k c, isOverconvergentLaurent_of_finite_support
    ((Set.finite_singleton k).subset Pi.support_single_subset)⟩

/-- Definitional expansion of `monomial`. -/
lemma monomial_def (k : ℤ) (c : R) :
    monomial k c = ⟨Pi.single k c, isOverconvergentLaurent_of_finite_support
      ((Set.finite_singleton k).subset Pi.support_single_subset)⟩ := rfl

@[simp, grind =] lemma coeff_monomial (k n : ℤ) (c : R) :
    (monomial k c).coeff n = (Pi.single k c : ℤ → R) n := rfl

/-- Nontriviality of $R\langle T^{\pm 1}\rangle^\dagger$ over a nontrivial seminormed ring $R$. -/
@[expose] instance instNontrivial [Nontrivial R] : Nontrivial (OverconvergentLaurent R) :=
  ⟨⟨monomial 0 0, monomial 0 1, fun h ↦ zero_ne_one (α := R) <| by
    simpa only [coeff_monomial, Pi.single_eq_same] using congrArg (fun f ↦ f.coeff 0) h⟩⟩

variable (R) in
/-- The coordinate element $T \in R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] def varT : OverconvergentLaurent R := monomial 1 1

/-- Definitional expansion of `varT`. -/
lemma varT_def : varT R = monomial 1 1 := rfl

@[simp, grind =]
lemma coeff_varT (n : ℤ) : (varT R).coeff n = (Pi.single 1 (1 : R) : ℤ → R) n := rfl

variable (R) in
/-- The inverse coordinate element $T^{-1} \in R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] def varTInv : OverconvergentLaurent R := monomial (-1) 1

/-- Definitional expansion of `varTInv`. -/
lemma varTInv_def : varTInv R = monomial (-1) 1 := rfl

@[simp, grind =]
lemma coeff_varTInv (n : ℤ) : (varTInv R).coeff n = (Pi.single (-1) (1 : R) : ℤ → R) n := rfl

/-- Coefficient norms $\|f_n\|$ tend to $0$ along the cofinite filter on $\mathbb{Z}$. -/
theorem tendsto_norm_coeff_cofinite (f : OverconvergentLaurent R) :
    Filter.Tendsto (fun n : ℤ ↦ ‖f.coeff n‖) Filter.cofinite (nhds 0) := by
  obtain ⟨r, hr, hrf⟩ := f.isOverconvergent; simpa using hrf.mono zero_le_one hr.le

/-- Coefficients $f_n$ tend to $0$ along the cofinite filter on $\mathbb{Z}$. -/
theorem tendsto_coeff_cofinite (f : OverconvergentLaurent R) :
    Filter.Tendsto f.coeff Filter.cofinite (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_coeff_cofinite f)

/-- Each coefficient norm $\|f_n\|$ is bounded by $\sup_{m \in \mathbb{Z}} \|f_m\|$. -/
lemma norm_coeff_le_ciSup (f : OverconvergentLaurent R) (n : ℤ) :
    ‖f.coeff n‖ ≤ ⨆ m : ℤ, ‖f.coeff m‖ :=
  le_ciSup (tendsto_norm_coeff_cofinite f).bddAbove_range_of_cofinite n

/-- The supremum $\sup_{n \in \mathbb{Z}} \|f_n\|$ is nonnegative. -/
lemma ciSup_norm_coeff_nonneg (f : OverconvergentLaurent R) : 0 ≤ ⨆ n : ℤ, ‖f.coeff n‖ :=
  (norm_nonneg (f.coeff 0)).trans (norm_coeff_le_ciSup f 0)

/-- Underlying Laurent inversion map $f(T) \mapsto f(T^{-1})$ negating indices. -/
@[expose] def involutionFun (f : OverconvergentLaurent R) : OverconvergentLaurent R :=
  ⟨fun n ↦ f.coeff (-n), f.isOverconvergent.comp_neg⟩

@[simp, grind =] lemma coeff_involutionFun (f : OverconvergentLaurent R) (n : ℤ) :
    (involutionFun f).coeff n = f.coeff (-n) := rfl

variable (R) in
/-- The additive subgroup of overconvergent bilateral sequences in $\mathbb{Z} \to R$. -/
@[expose] def addSubgroup : AddSubgroup (ℤ → R) where
  carrier := {a | IsOverconvergentLaurent a}
  zero_mem' := ⟨2, one_lt_two, by simp [IsOverconvergentLaurentRadius]⟩
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg

end SeminormedRing

section AlgebraAndGaussNorm

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- Commutative ring structure on $R\langle T^{\pm 1}\rangle^\dagger$ via Cauchy convolution. -/
noncomputable instance instCommRing : CommRing (OverconvergentLaurent R) :=
  { (addSubgroup R).toAddCommGroup with
    one := monomial 0 1
    mul f g := ⟨laurentConv f.1 g.1, f.2.laurentConv g.2⟩
    mul_assoc f g h := Subtype.ext
      (laurentConv_assoc f.2.summable_norm g.2.summable_norm h.2.summable_norm)
    one_mul f := Subtype.ext (laurentConv_one_left f.1)
    mul_one f := Subtype.ext ((laurentConv_comm f.1 _).trans (laurentConv_one_left f.1))
    zero_mul f := Subtype.ext (laurentConv_zero_left f.1)
    mul_zero f := Subtype.ext ((laurentConv_comm f.1 0).trans (laurentConv_zero_left f.1))
    left_distrib f g h := Subtype.ext
      (laurentConv_add_right f.2.summable_norm g.2.summable_norm h.2.summable_norm)
    right_distrib f g h := Subtype.ext <|
      ((laurentConv_comm (f.1 + g.1) h.1).trans
        (laurentConv_add_right h.2.summable_norm f.2.summable_norm g.2.summable_norm)).trans
        (congrArg₂ (· + ·) (laurentConv_comm h.1 f.1) (laurentConv_comm h.1 g.1))
    mul_comm f g := Subtype.ext (laurentConv_comm f.1 g.1) }

@[simp, grind =] lemma coeff_zero (n : ℤ) : (0 : OverconvergentLaurent R).coeff n = 0 := rfl

@[simp, grind =] lemma coeff_one (n : ℤ) :
    (1 : OverconvergentLaurent R).coeff n = (Pi.single 0 (1 : R) : ℤ → R) n := rfl

@[simp, grind =] lemma coeff_add (f g : OverconvergentLaurent R) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp, grind =]
lemma coeff_neg (f : OverconvergentLaurent R) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

@[simp, grind =] lemma coeff_sub (f g : OverconvergentLaurent R) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp, grind =] lemma coeff_mul (f g : OverconvergentLaurent R) (m : ℤ) :
    (f * g).coeff m = ∑' n : ℤ, f.coeff n * g.coeff (m - n) :=
  laurentConv_eq_tsum (summable_norm_mul_sub f.2.summable_norm g.2.summable_norm m)

@[simp, grind =]
lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → OverconvergentLaurent R) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] lemma monomial_zero_right (k : ℤ) : monomial k (0 : R) = 0 := by
  ext n; simp [Pi.single_zero]

/-- Constant Laurent series inclusion $C : R \to R\langle T^{\pm 1}\rangle^\dagger$, $c \mapsto
c T^0$. -/
@[expose] noncomputable def C : R →+* OverconvergentLaurent R where
  toFun c := monomial 0 c
  map_zero' := by ext n; simp
  map_one' := rfl
  map_add' a b := by ext n; simp [Pi.single_add]
  map_mul' a b := by
    ext m; rw [coeff_mul, coeff_monomial]; dsimp [monomial]
    rw [tsum_eq_single 0]
    · by_cases hm : m = 0 <;> simp [hm]
    · exact fun n hn ↦ by simp [Pi.single_eq_of_ne hn]

/-- Definitional expansion of `C`. -/
lemma C_def (c : R) : C c = monomial 0 c := rfl

@[simp, grind =] lemma coeff_C (c : R) (n : ℤ) :
    (C c : OverconvergentLaurent R).coeff n = (Pi.single 0 c : ℤ → R) n := rfl

@[simp, grind =] lemma monomial_zero_eq_C (c : R) : monomial (0 : ℤ) c = C c := rfl

/-- The constant Laurent series inclusion $C : R \to R\langle T^{\pm 1}\rangle^\dagger$ is
injective. -/
theorem C_injective : Function.Injective (C (R := R)) := fun _ _ hab ↦ by
  simpa using congrArg (fun f ↦ f.coeff 0) hab

/-- Canonical $R$-algebra structure on $R\langle T^{\pm 1}\rangle^\dagger$. -/
noncomputable instance instAlgebra : Algebra R (OverconvergentLaurent R) where
  smul c f := ⟨c • f.1, f.2.smul c⟩
  algebraMap := C
  commutes' _ _ := mul_comm _ _
  smul_def' c f := Subtype.ext (laurentConv_single_zero_left c f.1).symm

@[simp, grind =] lemma algebraMap_eq_C (c : R) :
    algebraMap R (OverconvergentLaurent R) c = C c := rfl

@[simp, grind =] lemma coeff_smul (c : R) (f : OverconvergentLaurent R) (n : ℤ) :
    (c • f).coeff n = c * f.coeff n := rfl

@[simp, grind =] lemma monomial_mul_monomial (j k : ℤ) (a b : R) :
    monomial j a * monomial k b = monomial (j + k) (a * b) := by
  ext m; rw [coeff_mul, coeff_monomial]; dsimp [monomial]
  rw [tsum_eq_single j]
  · by_cases hm : m = j + k
    · subst hm; simp
    · simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne (by omega : m - j ≠ k)]
  · exact fun n hn ↦ by simp [Pi.single_eq_of_ne hn]

@[simp, grind =] lemma C_mul_monomial (a b : R) (k : ℤ) :
    C a * monomial k b = monomial k (a * b) := by
  rw [← monomial_zero_eq_C, monomial_mul_monomial, zero_add]

@[simp, grind =] lemma monomial_mul_C (k : ℤ) (a b : R) :
    monomial k a * C b = monomial k (a * b) := by
  rw [← monomial_zero_eq_C, monomial_mul_monomial, add_zero]

@[simp, grind =] lemma smul_monomial (c a : R) (k : ℤ) :
    c • monomial k a = monomial k (c * a) := by
  rw [Algebra.smul_def, algebraMap_eq_C, C_mul_monomial]

/-- Factor a monomial $c T^k$ as $C(c) \cdot 1 T^k$. -/
lemma monomial_eq_C_mul_monomial_one (k : ℤ) (c : R) : monomial k c = C c * monomial k 1 := by
  rw [C_mul_monomial, mul_one]

@[simp, grind =] lemma varT_pow_eq_monomial (k : ℕ) : (varT R) ^ k = monomial (k : ℤ) 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, varT, monomial_mul_monomial, Nat.cast_succ, mul_one]

/-- The coordinate $T$ and inverse coordinate $T^{-1}$ satisfy $T \cdot T^{-1} = 1$. -/
@[simp, grind =] theorem varT_mul_varTInv : varT R * varTInv R = 1 := by
  rw [varT, varTInv, monomial_mul_monomial, add_neg_cancel, mul_one, monomial_zero_eq_C, map_one]

@[simp, grind =] lemma varTInv_mul_varT : varTInv R * varT R = 1 := by
  rw [mul_comm, varT_mul_varTInv]

variable (R) in
/-- Explicit coordinate unit $T \in (R\langle T^{\pm 1}\rangle^\dagger)^\times$ with inverse
$T^{-1}$. -/
@[expose] noncomputable def varTUnit : (OverconvergentLaurent R)ˣ :=
  ⟨varT R, varTInv R, varT_mul_varTInv, varTInv_mul_varT⟩

@[simp, grind =] lemma val_varTUnit :
    ((varTUnit R : (OverconvergentLaurent R)ˣ) : OverconvergentLaurent R) = varT R := rfl

@[simp, grind =] lemma val_inv_varTUnit :
    (((varTUnit R)⁻¹ : (OverconvergentLaurent R)ˣ) : OverconvergentLaurent R) = varTInv R := rfl

/-- Integral powers of the coordinate unit $T$ equal the unit monomials $1 T^k$. -/
@[simp, grind =] lemma zpow_varTUnit_eq_monomial (k : ℤ) :
    ((varTUnit R ^ k : (OverconvergentLaurent R)ˣ) : OverconvergentLaurent R) = monomial k 1 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_varTUnit,
      varT_pow_eq_monomial]
  | negSucc n =>
    refine (varTUnit R ^ (n + 1)).isUnit.mul_right_inj.mp ?_
    rw [zpow_negSucc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Units.val_pow_eq_pow_val,
      val_varTUnit, varT_pow_eq_monomial, monomial_mul_monomial, mul_one,
      (by rfl : Int.negSucc n = -((n + 1 : ℕ) : ℤ)), add_neg_cancel, monomial_zero_eq_C, map_one]

variable (R) in
/-- Laurent inversion $R$-algebra automorphism $f(T) \mapsto f(T^{-1})$ negating indices. -/
@[expose] noncomputable def involutionAlgEquiv :
    OverconvergentLaurent R ≃ₐ[R] OverconvergentLaurent R where
  toFun := involutionFun
  invFun := involutionFun
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp
  map_mul' f g := by
    ext m; rw [coeff_involutionFun, coeff_mul, coeff_mul,
      ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ f.coeff n * g.coeff (-m - n))]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, coeff_involutionFun]; congr 2; omega
  map_add' _ _ := rfl
  commutes' c := by
    ext n; simp only [algebraMap_eq_C, coeff_involutionFun, coeff_C]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne (neg_ne_zero.mpr hn)]

/-- Definitional expansion of `involutionAlgEquiv`. -/
lemma involutionAlgEquiv_def (f : OverconvergentLaurent R) :
    involutionAlgEquiv R f = ⟨fun n ↦ f.coeff (-n), f.isOverconvergent.comp_neg⟩ := rfl

@[simp, grind =] lemma coeff_involutionAlgEquiv (f : OverconvergentLaurent R) (n : ℤ) :
    (involutionAlgEquiv R f).coeff n = f.coeff (-n) := rfl

@[simp] lemma involutionAlgEquiv_symm : (involutionAlgEquiv R).symm = involutionAlgEquiv R := rfl

@[simp, grind =] lemma involutionAlgEquiv_apply_apply (f : OverconvergentLaurent R) :
    involutionAlgEquiv R (involutionAlgEquiv R f) = f := (involutionAlgEquiv R).left_inv f

@[simp, grind =] lemma involutionAlgEquiv_monomial (k : ℤ) (c : R) :
    involutionAlgEquiv R (monomial k c) = monomial (-k) c := by
  ext n; simp only [coeff_involutionAlgEquiv, coeff_monomial]
  by_cases h : n = -k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hnk ↦ h (by omega) : -n ≠ k)]

@[simp, grind =] lemma involutionAlgEquiv_C (c : R) :
    involutionAlgEquiv R (C c) = C c :=
  (involutionAlgEquiv R).commutes c

@[simp, grind =] lemma involutionAlgEquiv_varT : involutionAlgEquiv R (varT R) = varTInv R :=
  involutionAlgEquiv_monomial 1 1

@[simp, grind =] lemma involutionAlgEquiv_varTInv : involutionAlgEquiv R (varTInv R) = varT R := by
  rw [varTInv_def, involutionAlgEquiv_monomial, neg_neg, ← varT_def]

variable (R) in
/-- Analytic ($n \ge 0$) $R$-subalgebra $R\langle T\rangle^\dagger \subseteq
R\langle T^{\pm 1}\rangle^\dagger$ of series with vanishing negative-degree coefficients. -/
@[expose] noncomputable def nonnegSubalgebra : Subalgebra R (OverconvergentLaurent R) where
  carrier := {f | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  mul_mem' {f g} hf hg m hm := by
    rw [coeff_mul]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    by_cases hn : n < 0
    · simp [hf n hn]
    · simp [hg (m - n) (by omega)]
  one_mem' n hn := by rw [coeff_one]; simp [Pi.single_eq_of_ne (ne_of_lt hn)]
  add_mem' {f g} hf hg n hn := by rw [coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' _ _ := rfl
  algebraMap_mem' c n hn := by
    rw [algebraMap_eq_C, coeff_C]; simp [Pi.single_eq_of_ne (ne_of_lt hn)]

@[grind =] lemma mem_nonnegSubalgebra_iff {f : OverconvergentLaurent R} :
    f ∈ nonnegSubalgebra R ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 := Iff.rfl

variable (R) in
/-- The coordinate $T$ viewed in the analytic subalgebra $R\langle T\rangle^\dagger$. -/
@[expose] noncomputable def nonnegVarT : nonnegSubalgebra R :=
  ⟨varT R, fun n hn ↦ by
    rw [coeff_varT]; simp [Pi.single_eq_of_ne (ne_of_lt (hn.trans zero_lt_one))]⟩

@[simp, grind =] lemma coe_nonnegVarT :
    ((nonnegVarT R : nonnegSubalgebra R) : OverconvergentLaurent R) = varT R := rfl

/-- Over a nontrivial complete ultrametric normed commutative ring $R$, the coordinate $T$ is not a
unit in the analytic subalgebra $R\langle T\rangle^\dagger$. -/
theorem not_isUnit_nonnegVarT [Nontrivial R] : ¬ IsUnit (nonnegVarT R) := by
  rintro ⟨u, hu⟩
  have hmul : varT R * (((u⁻¹ : (nonnegSubalgebra R)ˣ) : nonnegSubalgebra R).1) = 1 :=
    congrArg Subtype.val (hu ▸ u.mul_inv)
  have h0 := congrArg (fun f : OverconvergentLaurent R ↦ f.coeff 0) hmul
  rw [coeff_mul, coeff_one, Pi.single_eq_same, tsum_eq_single 1] at h0
  · have hneg : (((u⁻¹ : (nonnegSubalgebra R)ˣ) : nonnegSubalgebra R).1).coeff (0 - 1) = 0 :=
      ((u⁻¹ : (nonnegSubalgebra R)ˣ) : nonnegSubalgebra R).2 (0 - 1) (by omega)
    rw [coeff_varT, Pi.single_eq_same, hneg, mul_zero] at h0; exact zero_ne_one h0
  · exact fun n hn ↦ by simp [coeff_varT, Pi.single_eq_of_ne hn]

/-- Ultrametric supremum inequality for coefficient norms of sums. -/
lemma ciSup_norm_coeff_add_le_max (f g : OverconvergentLaurent R) :
    (⨆ n : ℤ, ‖(f + g).coeff n‖) ≤ max (⨆ n : ℤ, ‖f.coeff n‖) (⨆ n : ℤ, ‖g.coeff n‖) :=
  ciSup_le fun n ↦ (IsUltrametricDist.norm_add_le_max (f.coeff n) (g.coeff n)).trans
    (max_le_max (norm_coeff_le_ciSup f n) (norm_coeff_le_ciSup g n))

/-- Unit-circle Gauss norm $\|f\| = \sup_{n \in \mathbb{Z}} \|f_n\|$ making
$R\langle T^{\pm 1}\rangle^\dagger$ a normed commutative ring extending `instCommRing`. -/
noncomputable instance instNormedCommRing : NormedCommRing (OverconvergentLaurent R) :=
  { RingNorm.toNormedRing
      { toFun f := ⨆ n : ℤ, ‖f.coeff n‖
        map_zero' := by simp [coeff_zero, ciSup_const]
        add_le' f g := (ciSup_norm_coeff_add_le_max f g).trans
          (max_le_add_of_nonneg (ciSup_norm_coeff_nonneg f) (ciSup_norm_coeff_nonneg g))
        neg' f := by simp [coeff_neg]
        mul_le' f g := ciSup_le fun m ↦ by
          rw [coeff_mul]
          exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
            (mul_nonneg (ciSup_norm_coeff_nonneg f) (ciSup_norm_coeff_nonneg g)) fun n ↦
            norm_mul_le_of_le (norm_coeff_le_ciSup f n) (norm_coeff_le_ciSup g (m - n))
        eq_zero_of_map_eq_zero' f hf := by
          ext n; rw [coeff_zero, ← norm_eq_zero]
          exact le_antisymm ((norm_coeff_le_ciSup f n).trans_eq hf) (norm_nonneg _) } with
    mul_comm := mul_comm }

/-- Explicit supremum formula for the unit-circle Gauss norm $\|f\| = \sup_{n \in \mathbb{Z}}
\|f_n\|$. -/
lemma norm_def (f : OverconvergentLaurent R) : ‖f‖ = ⨆ n : ℤ, ‖f.coeff n‖ := rfl

/-- Each coefficient norm $\|f_n\|$ is at most the unit-circle Gauss norm $\|f\|$. -/
lemma norm_coeff_le_norm (f : OverconvergentLaurent R) (n : ℤ) : ‖f.coeff n‖ ≤ ‖f‖ :=
  norm_coeff_le_ciSup f n

/-- Every overconvergent bilateral Laurent series attains its unit-circle Gauss norm at some
$n \in \mathbb{Z}$. -/
theorem exists_norm_coeff_eq_norm (f : OverconvergentLaurent R) : ∃ n : ℤ, ‖f.coeff n‖ = ‖f‖ :=
  (tendsto_coeff_cofinite f).exists_norm_eq_ciSup

/-- Non-strict upper bound characterization for the unit-circle Gauss norm when $0 \le b$. -/
lemma norm_le_iff {f : OverconvergentLaurent R} {b : ℝ} (hb : 0 ≤ b) :
    ‖f‖ ≤ b ↔ ∀ n : ℤ, ‖f.coeff n‖ ≤ b :=
  ⟨fun h n ↦ (norm_coeff_le_norm f n).trans h, fun h ↦ Real.iSup_le h hb⟩

/-- Strict upper bound characterization for the unit-circle Gauss norm by attained coefficients. -/
lemma norm_lt_iff {f : OverconvergentLaurent R} {b : ℝ} : ‖f‖ < b ↔ ∀ n : ℤ, ‖f.coeff n‖ < b := by
  refine ⟨fun h n ↦ (norm_coeff_le_norm f n).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_norm f; exact hn ▸ h n

@[simp, grind =] lemma norm_monomial (k : ℤ) (c : R) : ‖monomial k c‖ = ‖c‖ := by
  refine le_antisymm ((norm_le_iff (norm_nonneg c)).mpr fun n ↦ ?_)
    (by simpa using norm_coeff_le_norm (monomial k c) k)
  rw [coeff_monomial]; by_cases h : n = k <;> simp [h]

@[simp, grind =] lemma norm_C (c : R) : ‖C c‖ = ‖c‖ := by rw [C_def, norm_monomial]

/-- The algebra structure map $R \to R\langle T^{\pm 1}\rangle^\dagger$ preserves norms. -/
lemma norm_algebraMap (c : R) : ‖algebraMap R (OverconvergentLaurent R) c‖ = ‖c‖ := norm_C c

/-- The constant Laurent inclusion $C : R \to R\langle T^{\pm 1}\rangle^\dagger$ is an isometry. -/
theorem isometry_C : Isometry (C (R := R)) := AddMonoidHomClass.isometry_of_norm C norm_C

@[simp, grind =]
lemma norm_varT [NormOneClass R] : ‖varT R‖ = 1 := by rw [varT_def, norm_monomial, norm_one]

@[simp, grind =]
lemma norm_varTInv [NormOneClass R] : ‖varTInv R‖ = 1 := by
  rw [varTInv_def, norm_monomial, norm_one]

/-- Laurent inversion preserves the unit-circle Gauss norm. -/
@[simp, grind =]
lemma norm_involutionAlgEquiv (f : OverconvergentLaurent R) : ‖involutionAlgEquiv R f‖ = ‖f‖ := by
  refine le_antisymm ((norm_le_iff (norm_nonneg f)).mpr fun n ↦ ?_)
    ((norm_le_iff (norm_nonneg _)).mpr fun n ↦ ?_)
  · rw [coeff_involutionAlgEquiv]; exact norm_coeff_le_norm f (-n)
  · simpa using norm_coeff_le_norm (involutionAlgEquiv R f) (-n)

/-- The unit-circle Gauss norm on $R\langle T^{\pm 1}\rangle^\dagger$ is ultrametric. -/
@[expose] instance instIsUltrametricDist : IsUltrametricDist (OverconvergentLaurent R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm ciSup_norm_coeff_add_le_max

/-- When $\|1\| = 1$ in $R$, $\|1\| = 1$ in $R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] instance instNormOneClass [NormOneClass R] : NormOneClass (OverconvergentLaurent R) where
  norm_one := by rw [← map_one C, norm_C, norm_one]

private lemma exists_max_norm_coeff_eq_norm {f : OverconvergentLaurent R} (hf : f ≠ 0) :
    ∃ i : ℤ, ‖f.coeff i‖ = ‖f‖ ∧ ∀ n : ℤ, i < n → ‖f.coeff n‖ < ‖f‖ := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨i₀, hi₀⟩ := exists_norm_coeff_eq_norm f
  have hfin : {n : ℤ | ‖f‖ ≤ ‖f.coeff n‖}.Finite := by
    simpa only [Filter.eventually_cofinite, Real.dist_0_eq_abs, abs_norm, not_lt] using
      (tendsto_norm_coeff_cofinite f).eventually (gt_mem_nhds hf_pos)
  obtain ⟨i, hi_mem, himax⟩ := Set.exists_max_image _ id hfin ⟨i₀, hi₀.ge⟩
  exact ⟨i, le_antisymm (norm_coeff_le_norm f i) hi_mem,
    fun n hn ↦ (norm_coeff_le_norm f n).lt_of_ne fun h_eq ↦ hn.not_ge (himax n h_eq.ge)⟩

/-- Multiplicativity of the unit-circle Gauss norm when the base norm on $R$ is multiplicative. -/
@[expose] instance instNormMulClass [NormMulClass R] : NormMulClass (OverconvergentLaurent R) where
  norm_mul f g := by
    rcases eq_or_ne f 0 with rfl | hf; · simp
    rcases eq_or_ne g 0 with rfl | hg; · simp
    obtain ⟨i, hi, himax⟩ := exists_max_norm_coeff_eq_norm hf
    obtain ⟨j, hj, hjmax⟩ := exists_max_norm_coeff_eq_norm hg
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    refine le_antisymm (norm_mul_le f g) ?_
    have hsum : HasSum (fun n : ℤ ↦ f.coeff n * g.coeff (i + j - n)) ((f * g).coeff (i + j)) := by
      rw [coeff_mul]; exact (f.2.summable_mul_sub g.2 (i + j)).hasSum
    have hdom : ‖(f * g).coeff (i + j)‖ = ‖f.coeff i * g.coeff (i + j - i)‖ :=
      hsum.norm_eq_of_forall_norm_lt i fun n hni ↦ by
        rw [norm_mul, norm_mul, add_sub_cancel_left, hi, hj]
        rcases lt_or_gt_of_ne hni with hlt | hgt
        · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (norm_coeff_le_norm f n)
            (hjmax _ (by omega)) (norm_nonneg _) hf_pos
        · rw [mul_comm ‖f‖ ‖g‖, mul_comm ‖f.coeff n‖ _]
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (norm_coeff_le_norm g _)
            (himax n hgt) (norm_nonneg _) hg_pos
    have hij : ‖(f * g).coeff (i + j)‖ = ‖f‖ * ‖g‖ := by
      rwa [norm_mul, add_sub_cancel_left, hi, hj] at hdom
    exact hij ▸ norm_coeff_le_norm (f * g) (i + j)

end AlgebraAndGaussNorm

end OverconvergentLaurent

section IntegralOverconvergent

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]

/-- Membership in the closed unit ball of `OverconvergentLaurent R` holds iff every coefficient
has norm at most $1$. -/
@[grind =] lemma mem_unitClosedBall_overconvergentLaurent_iff {f : OverconvergentLaurent R} :
    f ∈ Subring.unitClosedBall (OverconvergentLaurent R) ↔ ∀ n : ℤ, ‖f.coeff n‖ ≤ 1 := by
  rw [Subring.mem_unitClosedBall, OverconvergentLaurent.norm_le_iff zero_le_one]

/-- Integral overconvergence of `f.coeff` is equivalent to membership of `f` in the closed unit
ball of `OverconvergentLaurent R`. -/
lemma isIntegralOverconvergentLaurent_iff_mem_unitClosedBall (f : OverconvergentLaurent R) :
    IsIntegralOverconvergentLaurent f.coeff ↔
      f ∈ Subring.unitClosedBall (OverconvergentLaurent R) := by
  rw [isIntegralOverconvergentLaurent_iff, mem_unitClosedBall_overconvergentLaurent_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.isOverconvergent⟩⟩

variable (R) in
/-- Integral overconvergent Laurent algebra $R^\circ\langle T^{\pm 1}\rangle^\dagger$ over
$R^\circ$, defined as the closed unit ball subring `Subring.unitClosedBall` of
$R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] def IntegralOverconvergentLaurent : Type _ :=
  ↥(Subring.unitClosedBall (OverconvergentLaurent R))

namespace IntegralOverconvergentLaurent

/-- Commutative ring structure on $R^\circ\langle T^{\pm 1}\rangle^\dagger$. -/
noncomputable instance instCommRing : CommRing (IntegralOverconvergentLaurent R) :=
  (Subring.unitClosedBall (OverconvergentLaurent R)).toCommRing

/-- Coercion from $R^\circ\langle T^{\pm 1}\rangle^\dagger$ to
$R\langle T^{\pm 1}\rangle^\dagger$. -/
instance instCoeOut :
    CoeOut (IntegralOverconvergentLaurent R) (OverconvergentLaurent R) :=
  ⟨Subtype.val⟩

/-- Two integral overconvergent Laurent series are equal if their underlying series in
`OverconvergentLaurent R` coincide. -/
@[ext] lemma ext {f g : IntegralOverconvergentLaurent R}
    (h : (f : OverconvergentLaurent R) = (g : OverconvergentLaurent R)) : f = g :=
  Subtype.ext h

@[simp] lemma coe_zero :
    ((0 : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) = 0 := rfl

@[simp] lemma coe_one :
    ((1 : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) = 1 := rfl

@[simp, grind =] lemma coe_add (f g : IntegralOverconvergentLaurent R) :
    ((f + g : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      (f : OverconvergentLaurent R) + (g : OverconvergentLaurent R) := rfl

@[simp, grind =] lemma coe_neg (f : IntegralOverconvergentLaurent R) :
    ((-f : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      -(f : OverconvergentLaurent R) := rfl

@[simp, grind =] lemma coe_sub (f g : IntegralOverconvergentLaurent R) :
    ((f - g : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      (f : OverconvergentLaurent R) - (g : OverconvergentLaurent R) := rfl

@[simp, grind =] lemma coe_mul (f g : IntegralOverconvergentLaurent R) :
    ((f * g : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      (f : OverconvergentLaurent R) * (g : OverconvergentLaurent R) := rfl

/-- Nontriviality of $R^\circ\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] instance instNontrivial : Nontrivial (IntegralOverconvergentLaurent R) := by
  have : Nontrivial R := NormOneClass.nontrivial
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) ?_⟩⟩
  have hc : (0 : OverconvergentLaurent R).coeff 0 = (1 : OverconvergentLaurent R).coeff 0 :=
    congrArg (fun f : IntegralOverconvergentLaurent R ↦ f.1.coeff 0) h
  simpa only [OverconvergentLaurent.coeff_zero, OverconvergentLaurent.coeff_one,
    Pi.single_eq_same] using hc

/-- Canonical constant inclusion $R^\circ \to R^\circ\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] noncomputable def C :
    Subring.unitClosedBall R →+* IntegralOverconvergentLaurent R where
  toFun c := ⟨OverconvergentLaurent.C c.1, Subring.mem_unitClosedBall.mpr
    (by rw [OverconvergentLaurent.norm_C]; exact Subring.mem_unitClosedBall.mp c.2)⟩
  map_zero' := Subtype.ext (map_zero OverconvergentLaurent.C)
  map_one' := Subtype.ext (map_one OverconvergentLaurent.C)
  map_add' a b := Subtype.ext (map_add OverconvergentLaurent.C a.1 b.1)
  map_mul' a b := Subtype.ext (map_mul OverconvergentLaurent.C a.1 b.1)

/-- Definitional expansion of `IntegralOverconvergentLaurent.C`. -/
lemma C_def (c : Subring.unitClosedBall R) :
    (C c : IntegralOverconvergentLaurent R) = ⟨OverconvergentLaurent.C c.1,
      Subring.mem_unitClosedBall.mpr (by
        rw [OverconvergentLaurent.norm_C]; exact Subring.mem_unitClosedBall.mp c.2)⟩ := rfl

@[simp, grind =] lemma coe_C (c : Subring.unitClosedBall R) :
    ((C c : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      OverconvergentLaurent.C c.1 := rfl

/-- Coercing `C c` to `OverconvergentLaurent R` yields `OverconvergentLaurent.C c.1`. -/
lemma val_C (c : Subring.unitClosedBall R) :
    (C c : IntegralOverconvergentLaurent R).1 = OverconvergentLaurent.C c.1 := rfl

/-- Canonical $R^\circ$-algebra structure on $R^\circ\langle T^{\pm 1}\rangle^\dagger$. -/
noncomputable instance instAlgebraUnitClosedBall :
    Algebra (Subring.unitClosedBall R) (IntegralOverconvergentLaurent R) where
  smul c f := ⟨c.1 • f.1, Subring.mem_unitClosedBall.mpr <| by
    rw [Algebra.smul_def, OverconvergentLaurent.algebraMap_eq_C]
    refine (norm_mul_le _ _).trans ?_
    rw [OverconvergentLaurent.norm_C]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Subring.mem_unitClosedBall.mp c.2)).trans
      (Subring.mem_unitClosedBall.mp f.2)⟩
  algebraMap := C
  commutes' _ _ := mul_comm _ _
  smul_def' c f := Subtype.ext (Algebra.smul_def c.1 f.1)

@[simp, grind =] lemma algebraMap_eq_C (c : Subring.unitClosedBall R) :
    algebraMap (Subring.unitClosedBall R) (IntegralOverconvergentLaurent R) c = C c := rfl

@[simp, grind =]
lemma coe_smul (c : Subring.unitClosedBall R) (f : IntegralOverconvergentLaurent R) :
    ((c • f : IntegralOverconvergentLaurent R) : OverconvergentLaurent R) =
      c.1 • (f : OverconvergentLaurent R) := rfl

/-- Coercing `c • f` to `OverconvergentLaurent R` yields `c.1 • f.1`. -/
lemma val_smul (c : Subring.unitClosedBall R) (f : IntegralOverconvergentLaurent R) :
    (c • f).1 = c.1 • f.1 := rfl

variable (R) in
/-- Canonical subring inclusion $R^\circ\langle T^{\pm 1}\rangle^\dagger \hookrightarrow
R\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] noncomputable def toOverconvergentLaurent :
    IntegralOverconvergentLaurent R →+* OverconvergentLaurent R :=
  (Subring.unitClosedBall (OverconvergentLaurent R)).subtype

/-- Definitional expansion of `toOverconvergentLaurent`. -/
lemma toOverconvergentLaurent_def :
    toOverconvergentLaurent R = (Subring.unitClosedBall (OverconvergentLaurent R)).subtype := rfl

@[simp, grind =] lemma coe_toOverconvergentLaurent (f : IntegralOverconvergentLaurent R) :
    toOverconvergentLaurent R f = (f : OverconvergentLaurent R) := rfl

/-- Evaluation of `toOverconvergentLaurent R` at `f`. -/
lemma val_toOverconvergentLaurent (f : IntegralOverconvergentLaurent R) :
    toOverconvergentLaurent R f = f.1 := rfl

end IntegralOverconvergentLaurent

variable (R) in
/-- Explicit coordinate unit $T \in (R^\circ\langle T^{\pm 1}\rangle^\dagger)^\times$. -/
@[expose] noncomputable def integralOverconvergentLaurentTUnit :
    (IntegralOverconvergentLaurent R)ˣ where
  val := ⟨OverconvergentLaurent.varT R,
    Subring.mem_unitClosedBall.mpr OverconvergentLaurent.norm_varT.le⟩
  inv := ⟨OverconvergentLaurent.varTInv R,
    Subring.mem_unitClosedBall.mpr OverconvergentLaurent.norm_varTInv.le⟩
  val_inv := Subtype.ext OverconvergentLaurent.varT_mul_varTInv
  inv_val := Subtype.ext OverconvergentLaurent.varTInv_mul_varT

@[simp, grind =] lemma val_integralOverconvergentLaurentTUnit :
    ((integralOverconvergentLaurentTUnit R).val : OverconvergentLaurent R) =
      OverconvergentLaurent.varT R := rfl

@[simp, grind =] lemma inv_integralOverconvergentLaurentTUnit :
    (((integralOverconvergentLaurentTUnit R)⁻¹).val : OverconvergentLaurent R) =
      OverconvergentLaurent.varTInv R := rfl

end IntegralOverconvergent

section Witnesses

/-- Bilateral geometric series witness: for $0 < \|\varpi\| < 1$ in a normed ring with $\|1\| = 1$,
$n \mapsto \varpi^{|n|}$ is an integral overconvergent Laurent series. -/
theorem isIntegralOverconvergentLaurent_bilateral_geometric {R : Type*} [NormedRing R]
    [NormOneClass R] {ϖ : R} (hpos : 0 < ‖ϖ‖) (hlt : ‖ϖ‖ < 1) :
    IsIntegralOverconvergentLaurent (fun n : ℤ ↦ ϖ ^ n.natAbs) := by
  have hinv : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
  refine ⟨fun n ↦ (norm_pow_le ϖ n.natAbs).trans (pow_le_one₀ hpos.le hlt.le),
    (1 + ‖ϖ‖⁻¹) / 2, by linarith, ?_⟩
  let r : ℝ := (1 + ‖ϖ‖⁻¹) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hprod_lt : ‖ϖ‖ * r < 1 := by
    dsimp [r]; have h1 : ‖ϖ‖ * ((1 + ‖ϖ‖⁻¹) / 2) = (‖ϖ‖ + 1) / 2 := by field_simp [hpos.ne']
    linarith
  have hgeo : Filter.Tendsto (fun k : ℕ ↦ (‖ϖ‖ * r) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hpos.le hr_pos.le) hprod_lt
  have hnatAbs : Filter.Tendsto Int.natAbs Filter.cofinite Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_cofinite.mpr <|
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet.subset fun n hn ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hn
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  refine squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))
    (fun n ↦ ?_) (hgeo.comp hnatAbs)
  dsimp [Function.comp]; rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_pow_le ϖ n.natAbs) (pow_nonneg hr_pos.le _)

/-- Unilateral geometric series witness: for $0 < \|\varpi\| < 1$ in a normed ring with
$\|1\| = 1$, $n \mapsto [n \ge 0]\,\varpi^{|n|}$ is an integral overconvergent Laurent series. -/
theorem isIntegralOverconvergentLaurent_geometric {R : Type*} [NormedRing R] [NormOneClass R]
    {ϖ : R} (hpos : 0 < ‖ϖ‖) (hlt : ‖ϖ‖ < 1) :
    IsIntegralOverconvergentLaurent (fun n : ℤ ↦ if 0 ≤ n then ϖ ^ n.natAbs else 0) := by
  obtain ⟨hbd, r, hr, hlim⟩ := isIntegralOverconvergentLaurent_bilateral_geometric hpos hlt
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  refine ⟨fun n ↦ ?_, r, hr,
    squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) (fun n ↦ ?_) hlim⟩
  · dsimp only; split_ifs
    · exact hbd n
    · simp
  · dsimp only; split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

/-- When $\varpi^k \ne 0$ for all $k \in \mathbb{N}$, $n \mapsto [n \ge 0]\,\varpi^{|n|}$ has
infinite support. -/
theorem infinite_support_geometric_laurent_of_pow_ne_zero {R : Type*} [SeminormedRing R] {ϖ : R}
    (hpow : ∀ k : ℕ, ϖ ^ k ≠ 0) :
    (Function.support (fun n : ℤ ↦ if 0 ≤ n then ϖ ^ n.natAbs else 0)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℤ)) Nat.cast_injective fun k ↦ by
    rw [Function.mem_support]; simp only [Nat.cast_nonneg k, ↓reduceIte, Int.natAbs_natCast]
    exact hpow k

/-- When $\varpi^k \ne 0$ for all $k \in \mathbb{N}$, $n \mapsto \varpi^{|n|}$ has infinite
support. -/
theorem infinite_support_bilateral_geometric_laurent_of_pow_ne_zero {R : Type*} [SeminormedRing R]
    {ϖ : R} (hpow : ∀ k : ℕ, ϖ ^ k ≠ 0) :
    (Function.support (fun n : ℤ ↦ ϖ ^ n.natAbs)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℤ)) Nat.cast_injective fun k ↦ by
    rw [Function.mem_support, Int.natAbs_natCast]; exact hpow k

/-- Over a normed field $K$, $n \mapsto [n \ge 0]\,\varpi^{|n|}$ for $\varpi \ne 0$ has infinite
support. -/
theorem infinite_support_geometric_laurent {K : Type*} [NormedField K] {ϖ : K} (hne : ϖ ≠ 0) :
    (Function.support (fun n : ℤ ↦ if 0 ≤ n then ϖ ^ n.natAbs else 0)).Infinite :=
  infinite_support_geometric_laurent_of_pow_ne_zero fun k ↦ pow_ne_zero k hne

/-- Over a normed field $K$, $n \mapsto \varpi^{|n|}$ for $\varpi \ne 0$ has infinite support. -/
theorem infinite_support_bilateral_geometric_laurent {K : Type*} [NormedField K] {ϖ : K}
    (hne : ϖ ≠ 0) : (Function.support (fun n : ℤ ↦ ϖ ^ n.natAbs)).Infinite :=
  infinite_support_bilateral_geometric_laurent_of_pow_ne_zero fun k ↦ pow_ne_zero k hne

/-- Over $\mathbb{Q}_p$, $n \mapsto [n \ge 0]\, p^{|n|}$ is an integral overconvergent Laurent
series. -/
theorem isIntegralOverconvergentLaurent_padic_geometric (p : ℕ) [Fact (Nat.Prime p)] :
    IsIntegralOverconvergentLaurent (fun n : ℤ ↦ if 0 ≤ n then (p : ℚ_[p]) ^ n.natAbs else 0) :=
  isIntegralOverconvergentLaurent_geometric
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Padic.norm_p_lt_one

/-- Concrete element $\sum_{n \ge 0} p^n T^n \in \mathbb{Z}_p\langle T^{\pm 1}\rangle^\dagger$. -/
@[expose] noncomputable def padicGeometricOverconvergentLaurent (p : ℕ) [Fact (Nat.Prime p)] :
    IntegralOverconvergentLaurent ℚ_[p] :=
  ⟨⟨fun n : ℤ ↦ if 0 ≤ n then (p : ℚ_[p]) ^ n.natAbs else 0,
    (isIntegralOverconvergentLaurent_padic_geometric p).2⟩,
    (isIntegralOverconvergentLaurent_iff_mem_unitClosedBall _).mp
      (isIntegralOverconvergentLaurent_padic_geometric p)⟩

/-- Definitional expansion of `padicGeometricOverconvergentLaurent`. -/
lemma padicGeometricOverconvergentLaurent_def (p : ℕ) [Fact (Nat.Prime p)] :
    padicGeometricOverconvergentLaurent p =
      ⟨⟨fun n : ℤ ↦ if 0 ≤ n then (p : ℚ_[p]) ^ n.natAbs else 0,
        (isIntegralOverconvergentLaurent_padic_geometric p).2⟩,
        (isIntegralOverconvergentLaurent_iff_mem_unitClosedBall _).mp
          (isIntegralOverconvergentLaurent_padic_geometric p)⟩ := rfl

@[simp, grind =] lemma coeff_padicGeometricOverconvergentLaurent (p : ℕ) [Fact (Nat.Prime p)]
    (n : ℤ) : ((padicGeometricOverconvergentLaurent p).1).coeff n =
      if 0 ≤ n then (Nat.cast p : ℚ_[p]) ^ n.natAbs else 0 := rfl

/-- Over $\mathbb{Q}_p$, $(1 - p T) \cdot \sum_{n \ge 0} p^n T^n = 1$ in
$\mathbb{Q}_p\langle T^{\pm 1}\rangle^\dagger$. -/
lemma one_sub_p_varT_mul_padicGeometricOverconvergentLaurent (p : ℕ) [Fact (Nat.Prime p)] :
    (1 - OverconvergentLaurent.C (p : ℚ_[p]) * OverconvergentLaurent.varT ℚ_[p]) *
      (padicGeometricOverconvergentLaurent p).1 = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]; ext m
  rw [OverconvergentLaurent.coeff_add, OverconvergentLaurent.coeff_one,
    OverconvergentLaurent.coeff_mul, coeff_padicGeometricOverconvergentLaurent]
  have hterm : ∀ n : ℤ,
      (OverconvergentLaurent.C (p : ℚ_[p]) * OverconvergentLaurent.varT ℚ_[p]).coeff n =
        (Pi.single 1 (p : ℚ_[p]) : ℤ → ℚ_[p]) n := fun n ↦ by
    rw [OverconvergentLaurent.varT, ← OverconvergentLaurent.monomial_eq_C_mul_monomial_one,
      OverconvergentLaurent.coeff_monomial]
  simp_rw [hterm]; rw [tsum_eq_single 1]
  · simp only [Pi.single_eq_same, coeff_padicGeometricOverconvergentLaurent]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Pi.single_eq_of_ne hm0, zero_add]
      split_ifs with hm_pos hm1 hm1
      · rw [(by omega : m.natAbs = (m - 1).natAbs + 1), pow_succ']
      · omega
      · omega
      · simp
  · exact fun n hn ↦ by simp [Pi.single_eq_of_ne hn]

/-- Explicit unit $1 - p T \in (\mathbb{Z}_p\langle T^{\pm 1}\rangle^\dagger)^\times$ with inverse
$\sum_{n \ge 0} p^n T^n$. -/
@[expose] noncomputable def padicGeometricOverconvergentLaurentUnit (p : ℕ) [Fact (Nat.Prime p)] :
    (IntegralOverconvergentLaurent ℚ_[p])ˣ where
  val := ⟨1 - OverconvergentLaurent.C (p : ℚ_[p]) * OverconvergentLaurent.varT ℚ_[p], by
    refine Subring.sub_mem _ (Subring.one_mem _) (Subring.mul_mem _ ?_
      (integralOverconvergentLaurentTUnit ℚ_[p]).1.2)
    rw [Subring.mem_unitClosedBall, OverconvergentLaurent.norm_C]
    exact (Padic.norm_p_lt_one (p := p)).le⟩
  inv := padicGeometricOverconvergentLaurent p
  val_inv := Subtype.ext (one_sub_p_varT_mul_padicGeometricOverconvergentLaurent p)
  inv_val := Subtype.ext ((mul_comm _ _).trans
    (one_sub_p_varT_mul_padicGeometricOverconvergentLaurent p))

@[simp, grind =] lemma val_padicGeometricOverconvergentLaurentUnit (p : ℕ) [Fact (Nat.Prime p)] :
    ((padicGeometricOverconvergentLaurentUnit p).val : OverconvergentLaurent ℚ_[p]) =
      1 - OverconvergentLaurent.C (p : ℚ_[p]) * OverconvergentLaurent.varT ℚ_[p] := rfl

@[simp, grind =] lemma inv_padicGeometricOverconvergentLaurentUnit (p : ℕ) [Fact (Nat.Prime p)] :
    ((padicGeometricOverconvergentLaurentUnit p)⁻¹).val = padicGeometricOverconvergentLaurent p :=
  rfl

/-- Over $\mathbb{Q}_p$, $n \mapsto [n \ge 0]\, p^{|n|}$ has infinite support. -/
theorem infinite_support_padic_geometric_laurent (p : ℕ) [Fact (Nat.Prime p)] :
    (Function.support (fun n : ℤ ↦ if 0 ≤ n then (p : ℚ_[p]) ^ n.natAbs else 0)).Infinite :=
  infinite_support_geometric_laurent (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Over $\mathbb{Q}_p$, the constant Laurent series $p^{-1} T^0$ is overconvergent. -/
theorem isOverconvergentLaurent_padic_inv_const (p : ℕ) [Fact (Nat.Prime p)] :
    IsOverconvergentLaurent (Pi.single (0 : ℤ) ((Nat.cast p : ℚ_[p])⁻¹)) :=
  isOverconvergentLaurent_of_finite_support
    ((Set.finite_singleton 0).subset Pi.support_single_subset)

/-- Over $\mathbb{Q}_p$, the overconvergent constant Laurent series $p^{-1} T^0$ is not integral. -/
theorem not_isIntegralOverconvergentLaurent_padic_inv_const (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ IsIntegralOverconvergentLaurent (Pi.single (0 : ℤ) ((p : ℚ_[p])⁻¹)) := by
  intro hint; have h0 := hint.1 0
  simp only [Pi.single_eq_same, norm_inv, Padic.norm_p, inv_inv] at h0
  linarith [(by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)]

/-- Separation witness: there exists an overconvergent Laurent series over a complete ultrametric
field that is not integral. -/
theorem exists_isOverconvergentLaurent_and_not_integral :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (a : ℤ → K), IsOverconvergentLaurent a ∧ ¬ IsIntegralOverconvergentLaurent a := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, Pi.single (0 : ℤ) ((2 : ℚ_[2])⁻¹),
    isOverconvergentLaurent_padic_inv_const 2,
    not_isIntegralOverconvergentLaurent_padic_inv_const 2⟩

/-- In any seminormed ring $R$ with $\|1\| = 1$, the constant sequence $n \mapsto 1$ is not
overconvergent. -/
theorem not_isOverconvergentLaurent_const_one (R : Type*) [SeminormedRing R] [NormOneClass R] :
    ¬ IsOverconvergentLaurent (fun _ : ℤ ↦ (1 : R)) := by
  rintro ⟨r, hr, hlim⟩
  have hfin : {n : ℤ | ¬ ‖(1 : R)‖ * r ^ n.natAbs < 1}.Finite :=
    Filter.eventually_cofinite.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  have huniv : {n : ℤ | ¬ ‖(1 : R)‖ * r ^ n.natAbs < 1} = Set.univ := by
    ext n; simp [not_lt, one_le_pow₀ hr.le]
  exact Set.infinite_univ (huniv ▸ hfin)

end Witnesses

end PaperLib.AlgebraicGeometry
