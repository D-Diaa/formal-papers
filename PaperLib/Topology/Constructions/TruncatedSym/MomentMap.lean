module

public import PaperLib.Topology.Constructions.TruncatedSym.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Signed-Step Polynomial Moment Map (`PaperLib.Topology.Constructions.TruncatedSym.MomentMap`)

Signed-step polynomial moment map on `ℝ^m` and its exact mod-2 interior cycle injectivity
characterization on `(-1, 1)`.

## Main declarations

- `PaperLib.signedStep`, `PaperLib.signedStepProfile`, `PaperLib.signedStepMoment`: signed step
  function, product sign profile, and polynomial moment map
  `u ↦ (∫_{-1}^1 σᵤ(t) t^j dt)_{j=0}^m` into `EuclideanSpace ℝ (Fin (m + 1))`.
- `PaperLib.intervalIntegrable_signedStepProfile_mul`, `PaperLib.signedStepMoment_ne_zero`,
  `PaperLib.abs_signedStepMoment_sub_le`, `PaperLib.continuous_signedStepMoment`: integrability,
  nonvanishing, coordinatewise Lipschitz bound, and continuity of `PaperLib.signedStepMoment`.
- `PaperLib.signedStepMoment_collinear_iff_filter_modTwoTupleCycle_eq`,
  `PaperLib.signedStepMoment_eq_or_neg_iff_filter_modTwoTupleCycle_eq`,
  `PaperLib.signedStepMoment_unit_eq_or_neg_iff_filter_modTwoTupleCycle_eq`: collinearity,
  sign-ambiguity, and unit-sphere characterizations of interior mod-2 tuple cycles on `(-1, 1)`.

## References

- C.-F. Bödigheimer, F. R. Cohen, and R. J. Milgram,
  *Truncated symmetric products and configuration spaces*, Math. Z. **214** (1993), 179–216,
  DOI: 10.1007/bf02572399.
- K. Borsuk and S. Ulam, *On symmetric products of topological spaces*,
  Bull. Amer. Math. Soc. **37** (1931), 875–882, DOI: 10.1090/s0002-9904-1931-05290-3.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN: 0-521-79540-0.
-/

public section

open MeasureTheory Set Topology

namespace PaperLib

/-! ### Signed-step polynomial moment map on `[-1, 1]^m` -/

section SignedStepMoments
/-- Signed step function taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def signedStep (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

/-- Definitional unfolding of `signedStep`. -/
theorem signedStep_def (r : ℝ) : signedStep r = if 0 ≤ r then 1 else -1 := by rfl

@[simp, grind =] theorem signedStep_of_nonneg {r : ℝ} (hr : 0 ≤ r) : signedStep r = 1 := by
  simp [signedStep_def, hr]

@[simp, grind =] theorem signedStep_of_neg {r : ℝ} (hr : r < 0) : signedStep r = -1 := by
  simp [signedStep_def, not_le.mpr hr]

@[simp] theorem signedStep_mul_self (r : ℝ) : signedStep r * signedStep r = 1 := by
  by_cases hr : 0 ≤ r <;> simp [hr, not_le.mp]

@[simp] theorem signedStep_sq (r : ℝ) : signedStep r ^ 2 = 1 := by rw [sq, signedStep_mul_self]

@[simp] theorem abs_signedStep (r : ℝ) : |signedStep r| = 1 := by
  by_cases hr : 0 ≤ r <;> simp [hr, not_le.mp]

/-- `signedStep r` is nonzero for every `r : ℝ`. -/
theorem signedStep_ne_zero (r : ℝ) : signedStep r ≠ 0 := by
  by_cases hr : 0 ≤ r <;> simp [hr, not_le.mp]

/-- Product identity `signedStep r * r = |r|` for all `r : ℝ`. -/
theorem signedStep_mul_self_arg (r : ℝ) : signedStep r * r = |r| := by
  by_cases hr : 0 ≤ r <;> simp [hr, not_le.mp, abs_of_nonneg, abs_of_neg]

/-- Signed step profile `σᵤ(t) = ∏ i, signedStep (t - u i)` of `u : Fin m → ℝ`. -/
noncomputable def signedStepProfile {m : ℕ} (u : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin m, signedStep (t - u i)

/-- Definitional unfolding of `signedStepProfile`. -/
theorem signedStepProfile_def {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    signedStepProfile u t = ∏ i : Fin m, signedStep (t - u i) := by rfl

@[grind =] theorem signedStepProfile_apply {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    signedStepProfile u t = ∏ i : Fin m, signedStep (t - u i) := by rfl

@[simp] theorem abs_signedStepProfile {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    |signedStepProfile u t| = 1 := by
  rw [signedStepProfile_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ abs_signedStep (t - u i)

@[simp] theorem signedStepProfile_sq {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    signedStepProfile u t ^ 2 = 1 := by rw [← sq_abs, abs_signedStepProfile, one_pow]

/-- Every value of `signedStepProfile u` is `1` or `-1`. -/
theorem signedStepProfile_eq_one_or_neg_one {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    signedStepProfile u t = 1 ∨ signedStepProfile u t = -1 :=
  sq_eq_one_iff.mp (signedStepProfile_sq u t)

private lemma measurable_signedStep_sub (c : ℝ) :
    Measurable fun t : ℝ ↦ signedStep (t - c) := by
  have h : (fun t : ℝ ↦ signedStep (t - c)) = fun t ↦ if c ≤ t then (1 : ℝ) else -1 := by
    ext t; simp [signedStep_def, sub_nonneg]
  rw [h]; exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- For continuous `g : ℝ → ℝ`, `t ↦ signedStepProfile u t * g t` is interval-integrable. -/
theorem intervalIntegrable_signedStepProfile_mul {m : ℕ} (u : Fin m → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ signedStepProfile u t * g t) volume a b := by
  have hm := Finset.measurable_prod Finset.univ fun i _ ↦ measurable_signedStep_sub (u i)
  exact ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by simp)).mul_continuousOn hg.continuousOn

/-- Polynomial moment vector `μₘ(u) ∈ EuclideanSpace ℝ (Fin (m + 1))` with `j`-th coordinate
`∫ t in (-1 : ℝ)..1, signedStepProfile u t * t ^ (j : ℕ)`. -/
noncomputable def signedStepMoment {m : ℕ} (u : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun j : Fin (m + 1) ↦
    ∫ t in (-1 : ℝ)..1, signedStepProfile u t * t ^ (j : ℕ)

/-- Definitional unfolding of `signedStepMoment`. -/
theorem signedStepMoment_def {m : ℕ} (u : Fin m → ℝ) :
    signedStepMoment u = WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ∫ t in (-1 : ℝ)..1, signedStepProfile u t * t ^ (j : ℕ) := by rfl

@[simp, grind =] theorem signedStepMoment_apply {m : ℕ} (u : Fin m → ℝ) (j : Fin (m + 1)) :
    signedStepMoment u j = ∫ t in (-1 : ℝ)..1, signedStepProfile u t * t ^ (j : ℕ) := by rfl

private lemma zmod_two_eq_zero_or_one' : ∀ c : ZMod 2, c = 0 ∨ c = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private noncomputable def interiorOddSupport {m : ℕ} (u : Fin m → ℝ) : Finset ℝ := by
  classical exact ((modTwoTupleCycle u).filter fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1).support

private lemma card_interiorOddSupport_le {m : ℕ} (u : Fin m → ℝ) :
    (interiorOddSupport u).card ≤ m := by
  classical refine (Finset.card_le_card ?_).trans (card_support_modTwoTupleCycle_le u)
  rw [interiorOddSupport, Finsupp.support_filter]; exact Finset.filter_subset _ _

private lemma mem_interiorOddSupport_iff {m : ℕ} (u : Fin m → ℝ) (c : ℝ) :
    c ∈ interiorOddSupport u ↔ c ∈ Set.Ioo (-1 : ℝ) 1 ∧ modTwoTupleCycle u c = 1 := by
  classical rw [interiorOddSupport, Finsupp.mem_support_iff, Finsupp.filter_apply]
  by_cases hc : c ∈ Set.Ioo (-1 : ℝ) 1 <;>
    simp [hc, ← mem_support_modTwoTupleCycle_iff u c, Finsupp.mem_support_iff]

private lemma interiorOddSupport_eq_iff_filter_eq {m : ℕ} (u v : Fin m → ℝ) :
    interiorOddSupport u = interiorOddSupport v ↔
      (modTwoTupleCycle u).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) =
        (modTwoTupleCycle v).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) := by
  classical refine ⟨fun h ↦ Finsupp.ext fun x ↦ ?_, congrArg Finsupp.support⟩
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · have hmem : x ∈ interiorOddSupport u ↔ x ∈ interiorOddSupport v := by rw [h]
    rw [mem_interiorOddSupport_iff, mem_interiorOddSupport_iff] at hmem
    have h1 : modTwoTupleCycle u x = 1 ↔ modTwoTupleCycle v x = 1 :=
      ⟨fun hu ↦ (hmem.mp ⟨hx, hu⟩).2, fun hv ↦ (hmem.mpr ⟨hx, hv⟩).2⟩
    rw [Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_left hx, ite_eq_left hx]
    rcases zmod_two_eq_zero_or_one' (modTwoTupleCycle u x) with hu | hu <;>
      rcases zmod_two_eq_zero_or_one' (modTwoTupleCycle v x) with hv | hv
    · rw [hu, hv]
    · exfalso; exact absurd (h1.mpr hv) (by rw [hu]; decide)
    · exfalso; exact absurd (h1.mp hu) (by rw [hv]; decide)
    · rw [hu, hv]
  · rw [Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_right hx, ite_eq_right hx]

private noncomputable def signedStepBoundarySign {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, if 1 ≤ u i then (-1 : ℝ) else 1

private lemma signedStepBoundarySign_sq {m : ℕ} (u : Fin m → ℝ) :
    signedStepBoundarySign u ^ 2 = 1 := by
  rw [signedStepBoundarySign, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num

private lemma pow_eq_ite_zmod_two {x : ℝ} (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ n = if (n : ZMod 2) = 1 then x else 1 := by
  have hmod : x ^ n = x ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul, hx, one_pow, one_mul]
  have hcast : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hmod, hcast]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp

private lemma signedStepProfile_eq_boundarySign_mul_prod {m : ℕ} (u : Fin m → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    signedStepProfile u t =
      signedStepBoundarySign u * ∏ c ∈ interiorOddSupport u, signedStep (t - c) := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ u i ∈ Set.Ioo (-1 : ℝ) 1
  have hsplit : signedStepProfile u t =
      (∏ i ∈ Finset.univ \ A, signedStep (t - u i)) * (∏ i ∈ A, signedStep (t - u i)) := by
    rw [signedStepProfile_def]; exact (Finset.prod_sdiff (Finset.subset_univ A)).symm
  have houter : (∏ i ∈ Finset.univ \ A, signedStep (t - u i)) = signedStepBoundarySign u := by
    rw [signedStepBoundarySign, ← Finset.prod_sdiff (s₁ := A) (s₂ := Finset.univ)
      (f := fun i ↦ if 1 ≤ u i then (-1 : ℝ) else 1) (Finset.subset_univ A)]
    have hA1 : (∏ i ∈ A, (if 1 ≤ u i then (-1 : ℝ) else 1)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [not_le.mpr ((Finset.mem_filter.mp hi).2).2]
    rw [hA1, mul_one]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnot : u i ∉ Set.Ioo (-1 : ℝ) 1 := fun hm ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot; rcases hnot with hle | hge
    · rw [ite_eq_right (not_le.mpr (hle.trans_lt (by norm_num))),
        signedStep_of_nonneg (by linarith [ht.1])]
    · rw [ite_eq_left hge, signedStep_of_neg (by linarith [ht.2])]
  have hinner : (∏ i ∈ A, signedStep (t - u i)) =
      ∏ c ∈ interiorOddSupport u, signedStep (t - c) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := u) fun i hi ↦ Finset.mem_image_of_mem u hi]
    have hfib : ∀ c ∈ A.image u,
        (∏ i ∈ A.filter (fun i ↦ u i = c), signedStep (t - u i)) =
          if c ∈ interiorOddSupport u then signedStep (t - c) else 1 := by
      intro c hc; obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hc
      have hcIoo : u i₀ ∈ Set.Ioo (-1 : ℝ) 1 := (Finset.mem_filter.mp hi₀).2
      have hsub : A.filter (fun i ↦ u i = u i₀) =
          Finset.univ.filter (fun i ↦ u i = u i₀) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hcIoo, h⟩⟩
      have hcard : ((A.filter (fun i ↦ u i = u i₀)).card : ZMod 2) =
          modTwoTupleCycle u (u i₀) := by
        rw [modTwoTupleCycle_apply, hsub, Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : u i = u i₀ <;> simp [h]
      rw [show (∏ i ∈ A.filter (fun i ↦ u i = u i₀), signedStep (t - u i)) =
          signedStep (t - u i₀) ^ (A.filter (fun i ↦ u i = u i₀)).card by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        pow_eq_ite_zmod_two (signedStep_sq _), hcard]
      by_cases hm : u i₀ ∈ interiorOddSupport u
      · simp [hm, ((mem_interiorOddSupport_iff u (u i₀)).mp hm).2]
      · simp [hm, show modTwoTupleCycle u (u i₀) ≠ 1 from fun h1 ↦
          hm ((mem_interiorOddSupport_iff u (u i₀)).mpr ⟨hcIoo, h1⟩)]
    rw [Finset.prod_congr rfl hfib, Finset.prod_ite_mem]; congr 1; ext c
    simp only [Finset.mem_inter, Finset.mem_image, mem_interiorOddSupport_iff]
    refine ⟨fun h ↦ h.2, fun ⟨hcIoo, hcyc⟩ ↦ ⟨?_, hcIoo, hcyc⟩⟩
    by_contra hnone
    have hzero : modTwoTupleCycle u c = 0 := by
      rw [modTwoTupleCycle_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show u i ≠ c from fun heq ↦ hnone
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hcIoo⟩, heq⟩]
    exact zero_ne_one (hzero ▸ hcyc)
  rw [hsplit, houter, hinner]

private lemma sum_coeff_mul_signedStepMoment {m : ℕ} (u : Fin m → ℝ)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ m) :
    ∑ j : Fin (m + 1), P.coeff j * signedStepMoment u j =
      ∫ t in (-1 : ℝ)..1, signedStepProfile u t * P.eval t := by
  have heval (t : ℝ) : P.eval t = ∑ j : Fin (m + 1), P.coeff j * t ^ (j : ℕ) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
  have hint (j : Fin (m + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (m + 1)))) :
      IntervalIntegrable (fun t ↦ P.coeff j * (signedStepProfile u t * t ^ (j : ℕ)))
        volume (-1) 1 :=
    (intervalIntegrable_signedStepProfile_mul u (continuous_pow (j : ℕ)) (-1) 1).const_mul _
  calc ∑ j : Fin (m + 1), P.coeff j * signedStepMoment u j
      = ∑ j : Fin (m + 1),
          ∫ t in (-1 : ℝ)..1, P.coeff j * (signedStepProfile u t * t ^ (j : ℕ)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [signedStepMoment_apply, intervalIntegral.integral_const_mul]
    _ = ∫ t in (-1 : ℝ)..1,
          ∑ j : Fin (m + 1), P.coeff j * (signedStepProfile u t * t ^ (j : ℕ)) :=
        (intervalIntegral.integral_finsetSum hint).symm
    _ = ∫ t in (-1 : ℝ)..1, signedStepProfile u t * P.eval t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [heval t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For every `u : Fin m → ℝ`, `signedStepMoment u` is nonzero. -/
theorem signedStepMoment_ne_zero {m : ℕ} (u : Fin m → ℝ) : signedStepMoment u ≠ 0 := by
  classical
  let S := interiorOddSupport u
  let P : Polynomial ℝ := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hdeg : P.natDegree ≤ m :=
    (Polynomial.natDegree_prod_le (s := S) (f := fun c ↦ Polynomial.X - Polynomial.C c)).trans
      (by simpa using card_interiorOddSupport_le u)
  have hsum : signedStepBoundarySign u * ∑ j : Fin (m + 1), P.coeff j * signedStepMoment u j =
      ∫ t in (-1 : ℝ)..1, ∏ c ∈ S, |t - c| := by
    rw [sum_coeff_mul_signedStepMoment u P hdeg, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [signedStepProfile_eq_boundarySign_mul_prod u ht,
      show P.eval t = ∏ c ∈ S, (t - c) by simp [P, Polynomial.eval_prod],
      ← mul_assoc, ← mul_assoc, ← sq, signedStepBoundarySign_sq u, one_mul,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ signedStep_mul_self_arg (t - c)
  obtain ⟨t₀, ht₀Ioo, ht₀S⟩ : ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 1, t₀ ∉ S :=
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff S.finite_toSet).nonempty
  have hpos : 0 < ∫ t in (-1 : ℝ)..1, ∏ c ∈ S, |t - c| :=
    intervalIntegral.integral_pos (by norm_num) (by fun_prop)
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      ⟨t₀, Set.Ioo_subset_Icc_self ht₀Ioo, Finset.prod_pos fun c hc ↦
        abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ ht₀S (heq ▸ hc))⟩
  exact fun hzero ↦ hpos.ne' (hsum.symm.trans (by simp [hzero]))

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hf' : ∀ i ∈ s, |f i| ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, |g i| ≤ 1 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hpg : |∏ i ∈ s, g i| ≤ 1 :=
      (Finset.abs_prod s g).trans_le (Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) hg')
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) +
            (f a - g a) * ∏ i ∈ s, g i| := by ring_nf
      _ ≤ |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ i ∈ s, |f i - g i|) + |f a - g a| * 1 := add_le_add
          (mul_le_mul (hf a (Finset.mem_insert_self a s)) (ih hf' hg') (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hpg (abs_nonneg _))
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

private lemma intervalIntegrable_abs_signedStep_sub (a b c d : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |signedStep (t - a) - signedStep (t - b)|) volume c d := by
  have hm := continuous_abs.measurable.comp
    ((measurable_signedStep_sub a).sub (measurable_signedStep_sub b))
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs, abs_abs] using (abs_sub (signedStep (t - a)) (signedStep (t - b))).trans
    (by simp; norm_num)

private lemma integral_abs_signedStep_sub_le (a b : ℝ) :
    ∫ t in (-1 : ℝ)..1, |signedStep (t - a) - signedStep (t - b)| ≤ 2 * |a - b| := by
  let I : Set ℝ := Set.Ico (min a b) (max a b)
  have hind_int : IntervalIntegrable (I.indicator fun _ ↦ (2 : ℝ)) volume (-1) 1 := by
    refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
      ((measurable_const.indicator measurableSet_Ico).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ I <;> simp [ht]
  have hpt (t : ℝ) :
      |signedStep (t - a) - signedStep (t - b)| ≤ I.indicator (fun _ ↦ 2) t := by
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht]; exact (abs_sub _ _).trans (by simp; norm_num)
    · rw [Set.indicator_of_notMem ht]; rw [Set.mem_Ico, not_and_or, not_le, not_lt] at ht
      rcases ht with hlt | hge
      · simp [sub_neg.mpr (hlt.trans_le (min_le_left a b)),
          sub_neg.mpr (hlt.trans_le (min_le_right a b))]
      · simp [sub_nonneg.mpr ((le_max_left a b).trans hge),
          sub_nonneg.mpr ((le_max_right a b).trans hge)]
  refine (intervalIntegral.integral_mono (by norm_num)
    (intervalIntegrable_abs_signedStep_sub a b (-1) 1) hind_int hpt).trans ?_
  rw [intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.setIntegral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_comm]
  have hfin : volume I ≠ ⊤ := by simp [I, Real.volume_Ico]
  have hmeas : volume.real (Set.Ioc (-1 : ℝ) 1 ∩ I) ≤ volume.real I :=
    MeasureTheory.measureReal_mono Set.inter_subset_right hfin
  have hvol : volume.real I = |a - b| := by
    simp [I, MeasureTheory.measureReal_def, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
  linarith

/-- Coordinatewise Lipschitz bound for `signedStepMoment`: for all `u, v : Fin m → ℝ` and
`j : Fin (m + 1)`, `|signedStepMoment u j - signedStepMoment v j| ≤ 2 * ∑ i, |u i - v i|`. -/
theorem abs_signedStepMoment_sub_le {m : ℕ} (u v : Fin m → ℝ) (j : Fin (m + 1)) :
    |signedStepMoment u j - signedStepMoment v j| ≤ 2 * ∑ i : Fin m, |u i - v i| := by
  have hint_u := intervalIntegrable_signedStepProfile_mul u (continuous_pow (j : ℕ)) (-1) 1
  have hint_v := intervalIntegrable_signedStepProfile_mul v (continuous_pow (j : ℕ)) (-1) 1
  have hint_diff : IntervalIntegrable
      (fun t ↦ (signedStepProfile u t - signedStepProfile v t) * t ^ (j : ℕ)) volume (-1) 1 :=
    (hint_u.sub hint_v).congr fun _ _ ↦ by ring
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ i : Fin m, |signedStep (t - u i) - signedStep (t - v i)|) volume (-1) 1 :=
    (IntervalIntegrable.sum Finset.univ fun i _ ↦
      intervalIntegrable_abs_signedStep_sub (u i) (v i) (-1) 1).congr fun _ _ ↦ by simp
  calc |signedStepMoment u j - signedStepMoment v j|
      = |∫ t in (-1 : ℝ)..1,
          (signedStepProfile u t - signedStepProfile v t) * t ^ (j : ℕ)| := by
        rw [signedStepMoment_apply, signedStepMoment_apply,
          ← intervalIntegral.integral_sub hint_u hint_v]
        exact congrArg abs (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    _ ≤ ∫ t in (-1 : ℝ)..1,
          |(signedStepProfile u t - signedStepProfile v t) * t ^ (j : ℕ)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (-1 : ℝ)..1, ∑ i : Fin m, |signedStep (t - u i) - signedStep (t - v i)| := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_diff.abs hint_sum
          fun t ht ↦ ?_
        have hp := (abs_pow t (j : ℕ)).trans_le (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
        refine ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hp (abs_nonneg _))).trans ?_
        rw [mul_one, signedStepProfile_def, signedStepProfile_def]
        exact abs_prod_sub_prod_le Finset.univ _ _ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    _ = ∑ i : Fin m, ∫ t in (-1 : ℝ)..1, |signedStep (t - u i) - signedStep (t - v i)| :=
        intervalIntegral.integral_finsetSum fun i _ ↦
          intervalIntegrable_abs_signedStep_sub (u i) (v i) (-1) 1
    _ ≤ 2 * ∑ i : Fin m, |u i - v i| :=
        (Finset.sum_le_sum fun i _ ↦ integral_abs_signedStep_sub_le (u i) (v i)).trans_eq
          (Finset.mul_sum _ _ _).symm

/-- `signedStepMoment : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1))` is continuous. -/
@[continuity, fun_prop]
theorem continuous_signedStepMoment {m : ℕ} : Continuous (signedStepMoment (m := m)) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 1)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro j; rw [Metric.continuous_iff]; intro u ε hε
  let δ := ε / (2 * ((m : ℝ) + 1))
  refine ⟨δ, by positivity, fun v hv ↦ ?_⟩
  rw [dist_pi_lt_iff (by positivity)] at hv
  have hsum : ∑ i : Fin m, |u i - v i| < ((m : ℝ) + 1) * δ := by
    by_cases hm : m = 0
    · subst hm; simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
    · calc ∑ i : Fin m, |u i - v i|
          = ∑ i : Fin m, dist (v i) (u i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.dist_eq, abs_sub_comm]
        _ < ∑ _i : Fin m, δ := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)))
            fun i _ ↦ hv i
        _ = (m : ℝ) * δ := by simp
        _ < ((m : ℝ) + 1) * δ := by gcongr; exact lt_add_one _
  change dist (signedStepMoment v j) (signedStepMoment u j) < ε
  rw [Real.dist_eq, abs_sub_comm]
  have hlt : 2 * ∑ i : Fin m, |u i - v i| < 2 * (((m : ℝ) + 1) * δ) := by linarith
  exact (abs_signedStepMoment_sub_le u v j).trans_lt (hlt.trans_eq (by dsimp [δ]; field_simp))

private lemma exists_isolating_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) (K : Finset ℝ) :
    ∃ α β : ℝ, a ≤ α ∧ α < t₀ ∧ t₀ < β ∧ β ≤ b ∧
      (∀ z ∈ K, z ∉ Set.Ioo α t₀) ∧ ∀ z ∈ K, z ∉ Set.Ioo t₀ β := by
  classical
  let Kl := K.filter (· < t₀); let Kr := K.filter (t₀ < ·)
  let α : ℝ := if h : Kl.Nonempty then max a (Kl.max' h) else a
  let β : ℝ := if h : Kr.Nonempty then min b (Kr.min' h) else b
  refine ⟨α, β, by dsimp [α]; split_ifs <;> simp, ?_, ?_, by dsimp [β]; split_ifs <;> simp,
    fun z hz ⟨h1, h2⟩ ↦ ?_, fun z hz ⟨h1, h2⟩ ↦ ?_⟩
  · dsimp [α]; split_ifs with h
    · exact max_lt ht₀.1 (Finset.mem_filter.mp (Finset.max'_mem Kl h)).2
    · exact ht₀.1
  · dsimp [β]; split_ifs with h
    · exact lt_min ht₀.2 (Finset.mem_filter.mp (Finset.min'_mem Kr h)).2
    · exact ht₀.2
  · have hm : z ∈ Kl := Finset.mem_filter.mpr ⟨hz, h2⟩
    have hle : z ≤ α := by
      dsimp [α]; rw [dite_eq_left ⟨z, hm⟩]
      exact (Finset.le_max' Kl z hm).trans (le_max_right _ _)
    linarith
  · have hm : z ∈ Kr := Finset.mem_filter.mpr ⟨hz, h1⟩
    have hge : β ≤ z := by
      dsimp [β]; rw [dite_eq_left ⟨z, hm⟩]
      exact (min_le_right _ _).trans (Finset.min'_le Kr z hm)
    linarith

private lemma exists_signChange_finset_aux :
    ∀ (n : ℕ) {ψ : ℝ → ℝ} {a : ℝ} (A B K : Finset ℝ),
      A ∪ B ⊆ K → (∀ c ∈ K, a < c ∧ c < 1) → A.card + B.card ≤ n →
      (∀ x y : ℝ, x ∈ Set.Ioo a 1 → y ∈ Set.Ioo a 1 → x ≤ y →
        (∀ c ∈ K, ¬ (x ≤ c ∧ c ≤ y)) → ψ x = ψ y) →
      (∀ x y : ℝ, x ∈ Set.Ioo a 1 → y ∈ Set.Ioo a 1 → x < y → x ∉ K → y ∉ K →
        ψ x * ψ y < 0 →
        (∃ c ∈ A, x < c ∧ c ≤ y) ∧ (∃ d ∈ B, x < d ∧ d ≤ y)) →
      ∃ (Z : Finset ℝ) (σ : ℝ), (∀ z ∈ Z, (∃ c ∈ K, c ≤ z) ∧ z < 1) ∧
        2 * Z.card ≤ A.card + B.card ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ t ∈ Set.Ioo a 1, t ∉ K → 0 ≤ σ * ψ t * ∏ z ∈ Z, (t - z)
  | n, ψ, a, A, B, K, hABK, hK, hcard, hconst, hdouble => by
      classical
      by_cases hsame : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ t ∈ Set.Ioo a 1, t ∉ K → 0 ≤ σ * ψ t
      · obtain ⟨σ, hσ, hall⟩ := hsame
        exact ⟨∅, σ, by simp, by simp, hσ, fun t ht hnot ↦ by simpa using hall t ht hnot⟩
      · have hex_opp : ∃ x ∈ Set.Ioo a 1, x ∉ K ∧
            ∃ y ∈ Set.Ioo a 1, y ∉ K ∧ x < y ∧ ψ x * ψ y < 0 := by
          push Not at hsame
          obtain ⟨t₁, ht₁, ht₁K, _⟩ := hsame 1 (Or.inl rfl)
          obtain ⟨t₂, ht₂, ht₂K, _⟩ := hsame (-1) (Or.inr rfl)
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
          · exact ⟨t₁, ht₁, ht₁K, t₂, ht₂, ht₂K, hlt,
              mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
          · exfalso; linarith
          · exact ⟨t₂, ht₂, ht₂K, t₁, ht₁, ht₁K, hgt,
              mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
        obtain ⟨x₀, hx₀, hx₀K, y₀, hy₀, hy₀K, hx₀y₀, hprod₀⟩ := hex_opp
        obtain ⟨⟨c₀, hc₀A, hx₀c₀, _⟩, _⟩ :=
          hdouble x₀ y₀ hx₀ hy₀ hx₀y₀ hx₀K hy₀K hprod₀
        cases n with
        | zero => exact absurd (Finset.card_pos.mpr ⟨c₀, hc₀A⟩) (by omega)
        | succ n =>
          let K_nz : Finset ℝ := K.filter fun c ↦ ∃ t ∈ Set.Ioo a c, t ∉ K ∧ ψ t ≠ 0
          have hKnz_ne : K_nz.Nonempty := ⟨c₀, Finset.mem_filter.mpr
            ⟨hABK (Finset.mem_union_left B hc₀A), x₀, ⟨hx₀.1, hx₀c₀⟩, hx₀K,
              fun h0 ↦ by simp [h0] at hprod₀⟩⟩
          let c₁ := K_nz.min' hKnz_ne
          obtain ⟨hc₁K, x₁, hx₁_ac₁, hx₁K, hψx₁_ne⟩ :=
            Finset.mem_filter.mp (Finset.min'_mem _ hKnz_ne)
          have hc₁_Ioo := hK c₁ hc₁K
          have hx₁_Ioo : x₁ ∈ Set.Ioo a 1 :=
            ⟨hx₁_ac₁.1, hx₁_ac₁.2.trans hc₁_Ioo.2⟩
          let σ₁ : ℝ := if 0 < ψ x₁ then 1 else -1
          have hσ₁_cases : σ₁ = 1 ∨ σ₁ = -1 := by dsimp [σ₁]; split_ifs <;> simp
          have hσ₁_pos : 0 < σ₁ * ψ x₁ := by
            dsimp [σ₁]; split_ifs with hp
            · linarith
            · have := lt_of_le_of_ne (not_lt.mp hp) hψx₁_ne; linarith
          have hall_before_c₁ (t : ℝ) (ht : t ∈ Set.Ioo a c₁) (htK : t ∉ K) :
              0 ≤ σ₁ * ψ t := by
            by_cases hψt : ψ t = 0
            · simp [hψt]
            · have hnoK (c : ℝ) (hcK : c ∈ K) : ¬ (min t x₁ ≤ c ∧ c ≤ max t x₁) :=
                  fun ⟨hmin, hmax⟩ ↦ by
                have hc_gt : min t x₁ < c := lt_of_le_of_ne hmin fun heq ↦ by
                  rcases min_choice t x₁ with hm | hm <;> rw [hm] at heq
                  · exact htK (heq ▸ hcK)
                  · exact hx₁K (heq ▸ hcK)
                refine not_le.mpr (hmax.trans_lt (max_lt ht.2 hx₁_ac₁.2))
                  (Finset.min'_le K_nz c (Finset.mem_filter.mpr ⟨hcK, ?_⟩))
                rcases min_choice t x₁ with hm | hm
                · exact ⟨t, ⟨ht.1, hm ▸ hc_gt⟩, htK, hψt⟩
                · exact ⟨x₁, ⟨hx₁_ac₁.1, hm ▸ hc_gt⟩, hx₁K, hψx₁_ne⟩
              have heq := hconst _ _
                ⟨lt_min ht.1 hx₁_ac₁.1, (min_le_left _ _).trans_lt (ht.2.trans hc₁_Ioo.2)⟩
                ⟨(lt_min ht.1 hx₁_ac₁.1).trans_le min_le_max,
                  (max_lt ht.2 hx₁_ac₁.2).trans hc₁_Ioo.2⟩ min_le_max hnoK
              have htx₁ : ψ t = ψ x₁ := by
                rcases le_total t x₁ with hle | hge
                · rwa [min_eq_left hle, max_eq_right hle] at heq
                · rw [min_eq_right hge, max_eq_left hge] at heq; exact heq.symm
              rw [htx₁]; exact hσ₁_pos.le
          let S_opp : Set ℝ := {y ∈ Set.Ioo a 1 | y ∉ K ∧ σ₁ * ψ y < 0}
          have hS_ne : S_opp.Nonempty := by
            by_contra hno; exact hsame ⟨σ₁, hσ₁_cases, fun y hy hyK ↦
              not_lt.mp fun hlt ↦ hno ⟨y, hy, hyK, hlt⟩⟩
          have hc₁_lb : ∀ y ∈ S_opp, c₁ ≤ y := fun y ⟨hy, hyK, hyneg⟩ ↦ by
            by_contra hlt; exact not_le.mpr hyneg (hall_before_c₁ y ⟨hy.1, not_le.mp hlt⟩ hyK)
          have hS_bdd : BddBelow S_opp := ⟨c₁, hc₁_lb⟩
          let b := sInf S_opp
          have hc₁_le_b : c₁ ≤ b := le_csInf hS_ne hc₁_lb
          have hb_lt_one : b < 1 :=
            let ⟨y, hyS⟩ := hS_ne; (csInf_le hS_bdd hyS).trans_lt hyS.1.2
          have hb_Ioo : b ∈ Set.Ioo a 1 := ⟨hc₁_Ioo.1.trans_le hc₁_le_b, hb_lt_one⟩
          have hall_before_b (t : ℝ) (ht : t ∈ Set.Ioo a b) (htK : t ∉ K) :
              0 ≤ σ₁ * ψ t := by
            by_contra hneg; exact not_le.mpr ht.2
              (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans hb_lt_one⟩, htK, not_le.mp hneg⟩)
          let K_after : Finset ℝ := K.filter (b < ·)
          let r_right : ℝ := if hKa : K_after.Nonempty then K_after.min' hKa else 1
          have hb_lt_r : b < r_right := by
            dsimp [r_right]; split_ifs with hKa
            · exact (Finset.mem_filter.mp (Finset.min'_mem K_after hKa)).2
            · exact hb_lt_one
          obtain ⟨y₂, hy₂S, hy₂_lt_r⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hb_lt_r
          have hy₂_gt_b : b < y₂ := lt_of_le_of_ne (csInf_le hS_bdd hy₂S) fun heq ↦ by
            obtain ⟨α, _, hαa, hαy₂, _, _, hno_l, _⟩ := exists_isolating_Ioo hy₂S.1 K
            let zm := (α + y₂) / 2
            have hzm_lt : zm < y₂ := by dsimp [zm]; linarith
            have hzm_gt : α < zm := by dsimp [zm]; linarith
            have hzm_Ioo : zm ∈ Set.Ioo a 1 := ⟨hαa.trans_lt hzm_gt, hzm_lt.trans hy₂S.1.2⟩
            have hno : ∀ c ∈ K, ¬ (zm ≤ c ∧ c ≤ y₂) := fun c hcK ⟨hzc, hcy⟩ ↦
              hno_l c hcK ⟨hzm_gt.trans_le hzc,
                lt_of_le_of_ne hcy fun hc_eq ↦ hy₂S.2.1 (hc_eq ▸ hcK)⟩
            have hzS : zm ∈ S_opp := ⟨hzm_Ioo, fun hzK ↦ hno zm hzK ⟨le_rfl, hzm_lt.le⟩,
              (hconst zm y₂ hzm_Ioo hy₂S.1 hzm_lt.le hno) ▸ hy₂S.2.2⟩
            linarith [csInf_le hS_bdd hzS, heq]
          have hno_after_b (c : ℝ) (hcK : c ∈ K) : ¬ (b < c ∧ c ≤ y₂) :=
              fun ⟨hbc, _⟩ ↦ by
            have hcKa : c ∈ K_after := Finset.mem_filter.mpr ⟨hcK, hbc⟩
            have hr_le : r_right ≤ c := by
              dsimp [r_right]; rw [dite_eq_left ⟨c, hcKa⟩]; exact Finset.min'_le K_after c hcKa
            linarith
          have hprod₁₂ : ψ x₁ * ψ y₂ < 0 := by
            have hmul := mul_neg_of_pos_of_neg hσ₁_pos hy₂S.2.2
            rcases hσ₁_cases with h | h <;> simp [h] at hmul ⊢ <;> nlinarith
          have hx₁_lt_y₂ : x₁ < y₂ := (hx₁_ac₁.2.trans_le hc₁_le_b).trans hy₂_gt_b
          obtain ⟨⟨cA, hcA, _, hcAy₂⟩, ⟨dB, hdB, _, hdBy₂⟩⟩ :=
            hdouble x₁ y₂ hx₁_Ioo hy₂S.1 hx₁_lt_y₂ hx₁K hy₂S.2.1 hprod₁₂
          have hcA_le_b : cA ≤ b := not_lt.mp fun hgt ↦
            hno_after_b cA (hABK (Finset.mem_union_left B hcA)) ⟨hgt, hcAy₂⟩
          have hdB_le_b : dB ≤ b := not_lt.mp fun hgt ↦
            hno_after_b dB (hABK (Finset.mem_union_right A hdB)) ⟨hgt, hdBy₂⟩
          let A' := A.filter (b < ·); let B' := B.filter (b < ·)
          have hA'_lt : A'.card < A.card := Finset.card_lt_card ⟨Finset.filter_subset _ _,
            fun hs ↦ not_lt.mpr hcA_le_b (Finset.mem_filter.mp (hs hcA)).2⟩
          have hB'_lt : B'.card < B.card := Finset.card_lt_card ⟨Finset.filter_subset _ _,
            fun hs ↦ not_lt.mpr hdB_le_b (Finset.mem_filter.mp (hs hdB)).2⟩
          have hABK' : A' ∪ B' ⊆ K_after := fun c hc ↦ by
            rcases Finset.mem_union.mp hc with hm | hm
            · exact Finset.mem_filter.mpr ⟨hABK (Finset.mem_union_left B
                (Finset.mem_filter.mp hm).1), (Finset.mem_filter.mp hm).2⟩
            · exact Finset.mem_filter.mpr ⟨hABK (Finset.mem_union_right A
                (Finset.mem_filter.mp hm).1), (Finset.mem_filter.mp hm).2⟩
          obtain ⟨Z', σ', hZ'_bounds, hZ'_card, hσ'_cases, hZ'_nonneg⟩ :=
            exists_signChange_finset_aux n A' B' K_after hABK'
              (fun c hc ↦ ⟨(Finset.mem_filter.mp hc).2, (hK c (Finset.mem_filter.mp hc).1).2⟩)
              (by omega)
              (fun x y hx hy hxy hno ↦ hconst x y ⟨hb_Ioo.1.trans hx.1, hx.2⟩
                ⟨hb_Ioo.1.trans hy.1, hy.2⟩ hxy fun c hcK ⟨hxc, hcy⟩ ↦
                hno c (Finset.mem_filter.mpr ⟨hcK, hx.1.trans_le hxc⟩) ⟨hxc, hcy⟩)
              (fun x y hx hy hxy hxKa hyKa hp ↦ by
                obtain ⟨⟨c, hc, hxc, hcy⟩, ⟨d, hd, hxd, hdy⟩⟩ := hdouble x y
                  ⟨hb_Ioo.1.trans hx.1, hx.2⟩ ⟨hb_Ioo.1.trans hy.1, hy.2⟩ hxy
                  (fun hm ↦ hxKa (Finset.mem_filter.mpr ⟨hm, hx.1⟩))
                  (fun hm ↦ hyKa (Finset.mem_filter.mpr ⟨hm, hy.1⟩)) hp
                exact ⟨⟨c, Finset.mem_filter.mpr ⟨hc, hx.1.trans hxc⟩, hxc, hcy⟩,
                  ⟨d, Finset.mem_filter.mpr ⟨hd, hx.1.trans hxd⟩, hxd, hdy⟩⟩)
          have hr_le_Z' : ∀ z ∈ Z', r_right ≤ z := fun z hz ↦ by
            obtain ⟨⟨c, hcKa, hcz⟩, _⟩ := hZ'_bounds z hz
            dsimp [r_right]; rw [dite_eq_left ⟨c, hcKa⟩]
            exact (Finset.min'_le K_after c hcKa).trans hcz
          have hb_lt_Z' : ∀ z ∈ Z', b < z := fun z hz ↦ hb_lt_r.trans_le (hr_le_Z' z hz)
          have hb_not_Z' : b ∉ Z' := fun hbZ ↦ (hb_lt_Z' b hbZ).ne rfl
          have hprod_neg (t : ℝ) (ht : ∀ z ∈ Z', t < z) :
              ∃ p > 0, (∏ z ∈ Z', (t - z)) = (-1 : ℝ) ^ Z'.card * p :=
            ⟨∏ z ∈ Z', (z - t), Finset.prod_pos fun z hz ↦ sub_pos.mpr (ht z hz), by
              rw [show (∏ z ∈ Z', (t - z)) = ∏ z ∈ Z', ((-1 : ℝ) * (z - t)) from
                Finset.prod_congr rfl fun _ _ ↦ by ring,
                Finset.prod_mul_distrib, Finset.prod_const]⟩
          obtain ⟨py₂, hpy₂_pos, hpy₂_eq⟩ :=
            hprod_neg y₂ fun z hz ↦ hy₂_lt_r.trans_le (hr_le_Z' z hz)
          have hZ'_y₂ := hZ'_nonneg y₂ ⟨hy₂_gt_b, hy₂S.1.2⟩
            fun hm ↦ hy₂S.2.1 (Finset.mem_filter.mp hm).1
          have hσ'_sign : σ' * (-1 : ℝ) ^ Z'.card = -σ₁ := by
            rw [hpy₂_eq] at hZ'_y₂
            have h1 : 0 ≤ (σ' * (-1 : ℝ) ^ Z'.card) * ψ y₂ := nonneg_of_mul_nonneg_left
              (by linarith : 0 ≤ ((σ' * (-1 : ℝ) ^ Z'.card) * ψ y₂) * py₂) hpy₂_pos
            have h2 : σ₁ * ψ y₂ < 0 := hy₂S.2.2
            have hsq : ((-1 : ℝ) ^ Z'.card) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have hL_cases : σ' * (-1 : ℝ) ^ Z'.card = 1 ∨ σ' * (-1 : ℝ) ^ Z'.card = -1 :=
              sq_eq_one_iff.mp (by rw [mul_pow, hsq, mul_one]
                                   rcases hσ'_cases with h | h <;> simp [h])
            rcases hL_cases with hL | hL <;> rcases hσ₁_cases with hR | hR <;>
              rw [hL] at h1 ⊢ <;> rw [hR] at h2 ⊢ <;> linarith
          refine ⟨insert b Z', σ', ?_, by rw [Finset.card_insert_of_notMem hb_not_Z']; omega,
            hσ'_cases, fun t ht htK ↦ ?_⟩
          · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨⟨cA, hABK (Finset.mem_union_left B hcA), hcA_le_b⟩, hb_lt_one⟩
            · obtain ⟨⟨c, hcKa, hcz⟩, hz1⟩ := hZ'_bounds z hz'
              exact ⟨⟨c, (Finset.mem_filter.mp hcKa).1, hcz⟩, hz1⟩
          · rw [Finset.prod_insert hb_not_Z']
            rcases lt_trichotomy t b with htb | rfl | hbt
            · have ht_lt_Z' : ∀ z ∈ Z', t < z := fun z hz ↦ htb.trans (hb_lt_Z' z hz)
              obtain ⟨pt, hpt_pos, hpt_eq⟩ := hprod_neg t ht_lt_Z'
              calc 0 ≤ (σ₁ * ψ t) * (-(t - b) * pt) :=
                    mul_nonneg (hall_before_b t ⟨ht.1, htb⟩ htK)
                      (mul_nonneg (by linarith) hpt_pos.le)
                _ = σ' * ψ t * ((t - b) * ((-1 : ℝ) ^ Z'.card * pt)) := by
                    rw [show σ₁ = -(σ' * (-1 : ℝ) ^ Z'.card) by linarith [hσ'_sign]]; ring
                _ = σ' * ψ t * ((t - b) * ∏ z ∈ Z', (t - z)) := by rw [← hpt_eq]
            · simp
            · have hind := hZ'_nonneg t ⟨hbt, ht.2⟩ fun hm ↦ htK (Finset.mem_filter.mp hm).1
              calc 0 ≤ (t - b) * (σ' * ψ t * ∏ z ∈ Z', (t - z)) :=
                    mul_nonneg (sub_nonneg.mpr hbt.le) hind
                _ = σ' * ψ t * ((t - b) * ∏ z ∈ Z', (t - z)) := by ring

private lemma step_prod_const_of_no_jump {S : Finset ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hno : ∀ c ∈ S, ¬ (x ≤ c ∧ c ≤ y)) :
    (∏ c ∈ S, signedStep (x - c)) = ∏ c ∈ S, signedStep (y - c) := by
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  by_cases hcx : c ≤ x
  · rw [signedStep_of_nonneg (sub_nonneg.mpr hcx),
      signedStep_of_nonneg (sub_nonneg.mpr (hcx.trans hxy))]
  · have hxc : x < c := not_le.mp hcx
    rw [signedStep_of_neg (sub_neg.mpr hxc),
      signedStep_of_neg (sub_neg.mpr (not_le.mp fun hge ↦ hno c hc ⟨hxc.le, hge⟩))]

private lemma exists_jump_of_step_prod_ne {S : Finset ℝ} {x y : ℝ} (hxy : x < y) (hx : x ∉ S)
    (hne : (∏ c ∈ S, signedStep (x - c)) ≠ ∏ c ∈ S, signedStep (y - c)) :
    ∃ c ∈ S, x < c ∧ c ≤ y := by
  by_contra hno; push Not at hno
  exact hne (step_prod_const_of_no_jump hxy.le fun c hc ⟨hxc, hcy⟩ ↦
    not_le.mpr (hno c hc (lt_of_le_of_ne hxc fun heq ↦ hx (heq ▸ hc))) hcy)

private lemma signedStepMoment_eq_boundarySign_smul {m : ℕ} {u v : Fin m → ℝ}
    (hS : interiorOddSupport u = interiorOddSupport v) :
    signedStepMoment u =
      (signedStepBoundarySign u * signedStepBoundarySign v) • signedStepMoment v := by
  ext j
  change signedStepMoment u j =
    (signedStepBoundarySign u * signedStepBoundarySign v) * signedStepMoment v j
  rw [signedStepMoment_apply, signedStepMoment_apply, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [signedStepProfile_eq_boundarySign_mul_prod u ht,
    signedStepProfile_eq_boundarySign_mul_prod v ht, hS]
  have hv2 := signedStepBoundarySign_sq v
  linear_combination -(signedStepBoundarySign u *
    (∏ c ∈ interiorOddSupport v, signedStep (t - c)) * t ^ (j : ℕ)) * hv2

private lemma ne_of_pm_mul_neg {a b₁ b₂ c : ℝ} (ha : a = 1 ∨ a = -1)
    (hb₁ : b₁ = 1 ∨ b₁ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1) (hc : |c| ≤ 1) :
    0 ≤ (a - c * b₁) * (a - c * b₂) := by
  have hcb := abs_le.mp hc
  rcases ha with rfl | rfl <;> rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
    nlinarith

/-- Two tuples `u, v : Fin m → ℝ` have collinear signed-step moment vectors
(`∃ c : ℝ, c ≠ 0 ∧ signedStepMoment u = c • signedStepMoment v`) iff their interior
mod-2 cycles on `(-1, 1)` coincide. -/
theorem signedStepMoment_collinear_iff_filter_modTwoTupleCycle_eq {m : ℕ} (u v : Fin m → ℝ) :
    (∃ c : ℝ, c ≠ 0 ∧ signedStepMoment u = c • signedStepMoment v) ↔
      (modTwoTupleCycle u).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) =
        (modTwoTupleCycle v).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) := by
  classical
  rw [← interiorOddSupport_eq_iff_filter_eq]; refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨c, hc0, hcol⟩
    let Su := interiorOddSupport u; let Sv := interiorOddSupport v; let K := Su ∪ Sv
    let ψ : ℝ → ℝ := fun t ↦ signedStepProfile u t - c * signedStepProfile v t
    have hK_Ioo : ∀ z ∈ K, -1 < z ∧ z < 1 := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with h | h
      · exact ((mem_interiorOddSupport_iff u z).mp h).1
      · exact ((mem_interiorOddSupport_iff v z).mp h).1
    have hint_ortho (P : Polynomial ℝ) (hP : P.natDegree ≤ m) :
        ∫ t in (-1 : ℝ)..1, ψ t * P.eval t = 0 := by
      have hlin : ∑ j : Fin (m + 1), P.coeff j * signedStepMoment u j =
          c * ∑ j : Fin (m + 1), P.coeff j * signedStepMoment v j := by
        rw [hcol, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change P.coeff j * (c * signedStepMoment v j) = c * (P.coeff j * signedStepMoment v j); ring
      rw [sum_coeff_mul_signedStepMoment u P hP, sum_coeff_mul_signedStepMoment v P hP,
        ← intervalIntegral.integral_const_mul] at hlin
      have hPc : Continuous fun t : ℝ ↦ P.eval t := by
        rw [funext Polynomial.eval_eq_sum_range]; fun_prop
      have hint1 := intervalIntegrable_signedStepProfile_mul u hPc (-1) 1
      have hint2 := (intervalIntegrable_signedStepProfile_mul v hPc (-1) 1).const_mul c
      rw [show (∫ t in (-1 : ℝ)..1, ψ t * P.eval t) = ∫ t in (-1 : ℝ)..1,
          (signedStepProfile u t * P.eval t - c * (signedStepProfile v t * P.eval t)) from
        intervalIntegral.integral_congr fun t _ ↦ by
          change (signedStepProfile u t - c * signedStepProfile v t) * P.eval t = _; ring,
        intervalIntegral.integral_sub hint1 hint2, hlin, sub_self]
    have hψ_const (x y : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
        (hxy : x ≤ y) (hno : ∀ z ∈ K, ¬ (x ≤ z ∧ z ≤ y)) : ψ x = ψ y := by
      have hpr (w : Fin m → ℝ) (hw : interiorOddSupport w ⊆ K) :
          signedStepProfile w x = signedStepProfile w y := by
        rw [signedStepProfile_eq_boundarySign_mul_prod w hx,
          signedStepProfile_eq_boundarySign_mul_prod w hy]
        exact congrArg (signedStepBoundarySign w * ·)
          (step_prod_const_of_no_jump hxy fun z hz h ↦ hno z (hw hz) h)
      change signedStepProfile u x - c * signedStepProfile v x =
        signedStepProfile u y - c * signedStepProfile v y
      rw [hpr u Finset.subset_union_left, hpr v Finset.subset_union_right]
    have hjump (w : Fin m → ℝ) (hw : interiorOddSupport w ⊆ K) {x y : ℝ}
        (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hxy : x < y)
        (hxK : x ∉ K) (hne : signedStepProfile w x ≠ signedStepProfile w y) :
        ∃ a ∈ interiorOddSupport w, x < a ∧ a ≤ y :=
      exists_jump_of_step_prod_ne hxy (fun hm ↦ hxK (hw hm)) fun heq ↦ hne <| by
        rw [signedStepProfile_eq_boundarySign_mul_prod w hx,
          signedStepProfile_eq_boundarySign_mul_prod w hy, heq]
    have hex_AB : ∃ A B : Finset ℝ, A ∪ B ⊆ K ∧ A.card + B.card ≤ 2 * m ∧
        ∀ x y : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 → x < y →
          x ∉ K → y ∉ K → ψ x * ψ y < 0 →
          (∃ a ∈ A, x < a ∧ a ≤ y) ∧ (∃ b ∈ B, x < b ∧ b ≤ y) := by
      have hne_u (hle : |c| ≤ 1) {x y : ℝ} (hp : ψ x * ψ y < 0) :
          signedStepProfile u x ≠ signedStepProfile u y := fun heq ↦ not_lt.mpr (by
        change _ ≤ (signedStepProfile u x - c * signedStepProfile v x) *
          (signedStepProfile u y - c * signedStepProfile v y)
        rw [← heq]; exact ne_of_pm_mul_neg (signedStepProfile_eq_one_or_neg_one u x)
          (signedStepProfile_eq_one_or_neg_one v x)
          (signedStepProfile_eq_one_or_neg_one v y) hle) hp
      have hne_v (hge : 1 ≤ |c|) {x y : ℝ} (hp : ψ x * ψ y < 0) :
          signedStepProfile v x ≠ signedStepProfile v y := fun heq ↦ not_lt.mpr (by
        have hinv : |c⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hge
        have hnn := ne_of_pm_mul_neg (signedStepProfile_eq_one_or_neg_one v x)
          (signedStepProfile_eq_one_or_neg_one u x) (signedStepProfile_eq_one_or_neg_one u y) hinv
        have hid : (signedStepProfile u x - c * signedStepProfile v x) *
            (signedStepProfile u y - c * signedStepProfile v x) =
            c ^ 2 * ((signedStepProfile v x - c⁻¹ * signedStepProfile u x) *
              (signedStepProfile v x - c⁻¹ * signedStepProfile u y)) := by field_simp [hc0]; ring
        change _ ≤ (signedStepProfile u x - c * signedStepProfile v x) *
          (signedStepProfile u y - c * signedStepProfile v y)
        rw [← heq, hid]; exact mul_nonneg (sq_nonneg c) hnn) hp
      rcases lt_trichotomy |c| 1 with hlt | habs1 | hgt
      · exact ⟨Su, Su, by simp [K], by linarith [card_interiorOddSupport_le u],
          fun x y hx hy hxy hxK _ hp ↦ ⟨hjump u Finset.subset_union_left hx hy hxy hxK
            (hne_u hlt.le hp), hjump u Finset.subset_union_left hx hy hxy hxK (hne_u hlt.le hp)⟩⟩
      · exact ⟨Su, Sv, le_rfl,
          by linarith [card_interiorOddSupport_le u, card_interiorOddSupport_le v],
          fun x y hx hy hxy hxK _ hp ↦ ⟨hjump u Finset.subset_union_left hx hy hxy hxK
            (hne_u habs1.le hp), hjump v Finset.subset_union_right hx hy hxy hxK
            (hne_v habs1.ge hp)⟩⟩
      · exact ⟨Sv, Sv, by simp [K], by linarith [card_interiorOddSupport_le v],
          fun x y hx hy hxy hxK _ hp ↦ ⟨hjump v Finset.subset_union_right hx hy hxy hxK
            (hne_v hgt.le hp), hjump v Finset.subset_union_right hx hy hxy hxK (hne_v hgt.le hp)⟩⟩
    obtain ⟨A, B, hABK, hAB_card, hAB_double⟩ := hex_AB
    obtain ⟨Z, σ, _, hZ_card, hσ_cases, hZ_nonneg⟩ :=
      exists_signChange_finset_aux (2 * m) A B K hABK hK_Ioo hAB_card hψ_const hAB_double
    let Q : Polynomial ℝ := ∏ z ∈ Z, (Polynomial.X - Polynomial.C z)
    have hQ_deg : Q.natDegree ≤ m :=
      (Polynomial.natDegree_prod_le (s := Z)
        (f := fun z ↦ Polynomial.X - Polynomial.C z)).trans (by simp; omega)
    have hQ_int0 : ∫ t in (-1 : ℝ)..1, σ * (ψ t * Q.eval t) = 0 := by
      rw [intervalIntegral.integral_const_mul, hint_ortho Q hQ_deg, mul_zero]
    by_contra hSu_ne_Sv
    have hex_pt : ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 1, t₀ ∉ K ∧ ψ t₀ ≠ 0 := by
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hSu_ne_Sv)
      obtain ⟨ld, rd, hld_ge, hld_lt, hrd_gt, hrd_le, hno_l, hno_r⟩ :=
        exists_isolating_Ioo (hK_Ioo d (Finset.symmDiff_subset_union hd)) K
      let tl := (ld + d) / 2; let tr := (d + rd) / 2
      have htl_lt_d : tl < d := by dsimp [tl]; linarith
      have hld_lt_tl : ld < tl := by dsimp [tl]; linarith
      have hd_lt_tr : d < tr := by dsimp [tr]; linarith
      have htr_lt_rd : tr < rd := by dsimp [tr]; linarith
      have htl_Ioo : tl ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨hld_ge.trans_lt hld_lt_tl, (htl_lt_d.trans hd_lt_tr).trans (htr_lt_rd.trans_le hrd_le)⟩
      have htr_Ioo : tr ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨(hld_ge.trans_lt (hld_lt_tl.trans htl_lt_d)).trans hd_lt_tr, htr_lt_rd.trans_le hrd_le⟩
      have hjump_across (S : Finset ℝ) (hSK : S ⊆ K) :
          (∏ z ∈ S, signedStep (tr - z)) =
            (if d ∈ S then -1 else 1) * ∏ z ∈ S, signedStep (tl - z) := by
        have herase (T : Finset ℝ) (hTK : T ⊆ K) (hdT : d ∉ T) :
            (∏ z ∈ T, signedStep (tr - z)) = ∏ z ∈ T, signedStep (tl - z) :=
          (step_prod_const_of_no_jump (htl_lt_d.trans hd_lt_tr).le fun z hz ⟨hzl, hzr⟩ ↦ by
            rcases lt_or_gt_of_ne (fun heq : z = d ↦ hdT (heq ▸ hz)) with hlt | hgt
            · exact hno_l z (hTK hz) ⟨hld_lt_tl.trans_le hzl, hlt⟩
            · exact hno_r z (hTK hz) ⟨hgt, hzr.trans_lt htr_lt_rd⟩).symm
        by_cases hdS : d ∈ S
        · rw [← Finset.mul_prod_erase S _ hdS, ← Finset.mul_prod_erase S _ hdS,
            ite_eq_left hdS, signedStep_of_nonneg (sub_nonneg.mpr hd_lt_tr.le),
            signedStep_of_neg (sub_neg.mpr htl_lt_d),
            herase (S.erase d) ((Finset.erase_subset d S).trans hSK) (Finset.notMem_erase d S)]
          ring
        · rw [ite_eq_right hdS, one_mul, herase S hSK hdS]
      have hrel (w : Fin m → ℝ) (hw : interiorOddSupport w ⊆ K) :
          signedStepProfile w tr =
            (if d ∈ interiorOddSupport w then -1 else 1) * signedStepProfile w tl := by
        rw [signedStepProfile_eq_boundarySign_mul_prod w htr_Ioo,
          signedStepProfile_eq_boundarySign_mul_prod w htl_Ioo, hjump_across _ hw]; ring
      by_contra hall0; push Not at hall0
      have hψl : signedStepProfile u tl - c * signedStepProfile v tl = 0 :=
        hall0 tl htl_Ioo fun hm ↦ hno_l tl hm ⟨hld_lt_tl, htl_lt_d⟩
      have hψr : signedStepProfile u tr - c * signedStepProfile v tr = 0 :=
        hall0 tr htr_Ioo fun hm ↦ hno_r tr hm ⟨hd_lt_tr, htr_lt_rd⟩
      rw [hrel u Finset.subset_union_left, hrel v Finset.subset_union_right] at hψr
      have hux0 : signedStepProfile u tl = 0 := by
        rcases Finset.mem_symmDiff.mp hd with ⟨hdSu, hdSv⟩ | ⟨hdSv, hdSu⟩
        · rw [ite_eq_left hdSu, ite_eq_right hdSv] at hψr; linarith
        · rw [ite_eq_right hdSu, ite_eq_left hdSv] at hψr; linarith
      have habs := abs_signedStepProfile u tl; rw [hux0] at habs; norm_num at habs
    obtain ⟨t₀, ht₀_Ioo, ht₀K, hψt₀⟩ := hex_pt
    obtain ⟨α₀, β₀, hα₀_ge, hα₀_lt, hβ₀_gt, hβ₀_le, hno_l₀, hno_r₀⟩ :=
      exists_isolating_Ioo ht₀_Ioo K
    have hIoo_disj_K : ∀ t ∈ Set.Ioo α₀ β₀, t ∉ K := fun t ht hmK ↦ by
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · exact hno_l₀ t hmK ⟨ht.1, hlt⟩
      · exact ht₀K hmK
      · exact hno_r₀ t hmK ⟨hgt, ht.2⟩
    have hψ_on_αβ : ∀ t ∈ Set.Ioo α₀ β₀, ψ t = ψ t₀ := fun t ht ↦ by
      have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨hα₀_ge.trans_lt ht.1, ht.2.trans_le hβ₀_le⟩
      rcases le_total t t₀ with hle | hge
      · exact hψ_const t t₀ ht_Ioo ht₀_Ioo hle fun z hzK ⟨hzt, hzt₀⟩ ↦
          hIoo_disj_K z ⟨ht.1.trans_le hzt, hzt₀.trans_lt hβ₀_gt⟩ hzK
      · exact (hψ_const t₀ t ht₀_Ioo ht_Ioo hge fun z hzK ⟨hzt₀, hzt⟩ ↦
          hIoo_disj_K z ⟨hα₀_lt.trans_le hzt₀, hzt.trans_lt ht.2⟩ hzK).symm
    let p₁ := (2 * α₀ + β₀) / 3; let p₂ := (α₀ + 2 * β₀) / 3
    have hp₁_lt_p₂ : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
    have hp_sub : Set.Icc p₁ p₂ ⊆ Set.Ioo α₀ β₀ := fun t ht ↦ by
      refine ⟨?_, ?_⟩ <;> dsimp [p₁, p₂] at ht <;> linarith [ht.1, ht.2]
    obtain ⟨w₀, hw₀_Ioo, hw₀Z⟩ : ∃ w₀ ∈ Set.Ioo p₁ p₂, w₀ ∉ Z :=
      ((Set.Ioo_infinite hp₁_lt_p₂).sdiff Z.finite_toSet).nonempty
    have hQ_eval (t : ℝ) : Q.eval t = ∏ z ∈ Z, (t - z) := by simp [Q, Polynomial.eval_prod]
    have hQ_cont : Continuous fun t : ℝ ↦ Q.eval t := by rw [funext hQ_eval]; fun_prop
    have hint_fn : IntervalIntegrable (fun t ↦ σ * (ψ t * Q.eval t)) volume (-1) 1 := by
      have h1 := intervalIntegrable_signedStepProfile_mul u hQ_cont (-1) 1
      have h2 := (intervalIntegrable_signedStepProfile_mul v hQ_cont (-1) 1).const_mul c
      exact ((h1.sub h2).congr fun t _ ↦ by
        change signedStepProfile u t * Q.eval t - c * (signedStepProfile v t * Q.eval t) =
          (signedStepProfile u t - c * signedStepProfile v t) * Q.eval t; ring).const_mul σ
    have hae_nonneg :
        0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] fun t ↦ σ * (ψ t * Q.eval t) := by
      have hf : (↑K ∪ {(1 : ℝ)} : Set ℝ).Finite :=
        K.finite_toSet.union (Set.finite_singleton 1)
      have hae : ∀ᵐ t ∂volume, t ∉ (↑K ∪ {(1 : ℝ)} : Set ℝ) :=
        compl_mem_ae_iff.mpr (by simpa using hf.measure_zero volume)
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (hae.mono fun t htn htIoc ↦ ?_)
      change 0 ≤ σ * (ψ t * Q.eval t); rw [hQ_eval t, ← mul_assoc]
      exact hZ_nonneg t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 (htn ∘ Or.inr)⟩ (htn ∘ Or.inl)
    have hp_pos_int : 0 < ∫ t in p₁..p₂, σ * (ψ t * Q.eval t) := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ σ * (ψ t₀ * Q.eval t)) fun t ht ↦ by
        rw [Set.uIcc_of_le hp₁_lt_p₂.le] at ht
        change σ * (ψ t * Q.eval t) = σ * (ψ t₀ * Q.eval t); rw [hψ_on_αβ t (hp_sub ht)]]
      refine intervalIntegral.integral_pos hp₁_lt_p₂ ((hQ_cont.const_mul _).const_mul _
        |>.continuousOn) (fun t ht ↦ ?_) ⟨w₀, Set.Ioo_subset_Icc_self hw₀_Ioo, ?_⟩
      · have htαβ := hp_sub (Set.Ioc_subset_Icc_self ht)
        have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨hα₀_ge.trans_lt htαβ.1, htαβ.2.trans_le hβ₀_le⟩
        rw [← hψ_on_αβ t htαβ, hQ_eval t, ← mul_assoc]
        exact hZ_nonneg t ht_Ioo (hIoo_disj_K t htαβ)
      · have hwαβ := hp_sub (Set.Ioo_subset_Icc_self hw₀_Ioo)
        have hσ0 : σ ≠ 0 := by rcases hσ_cases with rfl | rfl <;> norm_num
        refine lt_of_le_of_ne (by
          rw [← hψ_on_αβ w₀ hwαβ, hQ_eval w₀, ← mul_assoc]
          exact hZ_nonneg w₀ ⟨hα₀_ge.trans_lt hwαβ.1, hwαβ.2.trans_le hβ₀_le⟩
            (hIoo_disj_K w₀ hwαβ)) (Ne.symm <| mul_ne_zero hσ0 (mul_ne_zero hψt₀ ?_))
        rw [hQ_eval]; exact Finset.prod_ne_zero_iff.mpr fun z hz ↦
          sub_ne_zero.mpr fun heq ↦ hw₀Z (heq ▸ hz)
    have hp_le_full := intervalIntegral.integral_mono_interval
      (hα₀_ge.trans (hp_sub ⟨le_rfl, hp₁_lt_p₂.le⟩).1.le) hp₁_lt_p₂.le
      ((hp_sub ⟨hp₁_lt_p₂.le, le_rfl⟩).2.le.trans hβ₀_le) hae_nonneg hint_fn
    linarith
  · have hs_sq : (signedStepBoundarySign u * signedStepBoundarySign v) ^ 2 = 1 := by
      rw [mul_pow, signedStepBoundarySign_sq, signedStepBoundarySign_sq, mul_one]
    exact ⟨_, fun h0 ↦ by simp [h0] at hs_sq, signedStepMoment_eq_boundarySign_smul hS⟩

/-- Two tuples `u, v : Fin m → ℝ` satisfy `signedStepMoment u = ± signedStepMoment v` iff
their interior mod-2 cycles on `(-1, 1)` coincide. -/
theorem signedStepMoment_eq_or_neg_iff_filter_modTwoTupleCycle_eq {m : ℕ} (u v : Fin m → ℝ) :
    (signedStepMoment u = signedStepMoment v ∨ signedStepMoment u = -signedStepMoment v) ↔
      (modTwoTupleCycle u).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) =
        (modTwoTupleCycle v).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) := by
  refine ⟨fun h ↦ (signedStepMoment_collinear_iff_filter_modTwoTupleCycle_eq u v).mp ?_,
    fun h ↦ ?_⟩
  · rcases h with h | h
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨-1, by norm_num, by simp [h]⟩
  · have hsmul := signedStepMoment_eq_boundarySign_smul
      ((interiorOddSupport_eq_iff_filter_eq u v).mpr h)
    rcases sq_eq_one_iff.mp (by
      rw [mul_pow, signedStepBoundarySign_sq, signedStepBoundarySign_sq, mul_one] :
        (signedStepBoundarySign u * signedStepBoundarySign v) ^ 2 = 1) with hs | hs
    · left; simpa [hs] using hsmul
    · right; simpa [hs] using hsmul

/-- Normalized signed-step moment vectors `‖signedStepMoment u‖⁻¹ • signedStepMoment u` and
`‖signedStepMoment v‖⁻¹ • signedStepMoment v` agree up to sign iff the interior mod-2 cycles
of `u` and `v` on `(-1, 1)` coincide. -/
theorem signedStepMoment_unit_eq_or_neg_iff_filter_modTwoTupleCycle_eq {m : ℕ}
    (u v : Fin m → ℝ) :
    (‖signedStepMoment u‖⁻¹ • signedStepMoment u =
        ‖signedStepMoment v‖⁻¹ • signedStepMoment v ∨
      ‖signedStepMoment u‖⁻¹ • signedStepMoment u =
        -(‖signedStepMoment v‖⁻¹ • signedStepMoment v)) ↔
      (modTwoTupleCycle u).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) =
        (modTwoTupleCycle v).filter (fun t ↦ t ∈ Set.Ioo (-1 : ℝ) 1) := by
  have hu0 : ‖signedStepMoment u‖ ≠ 0 := norm_ne_zero_iff.mpr (signedStepMoment_ne_zero u)
  have hv0 : ‖signedStepMoment v‖ ≠ 0 := norm_ne_zero_iff.mpr (signedStepMoment_ne_zero v)
  refine ⟨fun h ↦ (signedStepMoment_collinear_iff_filter_modTwoTupleCycle_eq u v).mp ?_,
    fun h ↦ ?_⟩
  · rcases h with h | h
    · refine ⟨‖signedStepMoment u‖ * ‖signedStepMoment v‖⁻¹,
        mul_ne_zero hu0 (inv_ne_zero hv0), ?_⟩
      rw [← smul_smul, ← h, smul_smul, mul_inv_cancel₀ hu0, one_smul]
    · refine ⟨-(‖signedStepMoment u‖ * ‖signedStepMoment v‖⁻¹),
        neg_ne_zero.mpr (mul_ne_zero hu0 (inv_ne_zero hv0)), ?_⟩
      rw [neg_smul, ← smul_smul, ← smul_neg, ← h, smul_smul, mul_inv_cancel₀ hu0, one_smul]
  · rcases (signedStepMoment_eq_or_neg_iff_filter_modTwoTupleCycle_eq u v).mpr h with heq | hneg
    · left; rw [heq]
    · right; rw [hneg, norm_neg, smul_neg]
end SignedStepMoments

end PaperLib
