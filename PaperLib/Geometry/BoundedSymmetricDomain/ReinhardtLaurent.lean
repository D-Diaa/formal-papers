module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt

import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.TorusIntegral
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Punctured Reinhardt Domains, Laurent Monomials, and Global Laurent Expansions

Punctured coordinate loci `Complex.puncturedReinhardt` (removing coordinate hyperplanes from an
open connected Reinhardt domain preserves connectedness and logarithmic-profile connectedness),
multivariate Laurent monomials `Complex.laurentMonomial`, and multivariate Cauchy–Laurent
coefficients `Complex.cauchyLaurentCoeff` / `Complex.reinhardtLaurentCoeff` with radius invariance
and global unconditionally convergent Laurent expansions on punctured connected open Reinhardt
domains.

## Main declarations

* `Complex.puncturedReinhardt`, `Complex.isOpen_puncturedReinhardt`,
  `Complex.isReinhardt_puncturedReinhardt`, `Complex.isPreconnected_puncturedReinhardt`,
  `Complex.nonempty_puncturedReinhardt_of_isOpen`, `Complex.isConnected_puncturedReinhardt`,
  `Complex.subset_closure_puncturedReinhardt_of_isOpen`,
  `Complex.isPreconnected_logProfile_of_isReinhardt`,
  `Complex.isConnected_logProfile_of_isReinhardt`: punctured Reinhardt loci, connectedness across
  coordinate hyperplanes, density, and logarithmic-profile connectedness.
* `Complex.laurentMonomial`, `Complex.laurentMonomial_zero`, `Complex.laurentMonomial_add`,
  `Complex.laurentMonomial_mul_conj`, `Complex.norm_laurentMonomial`,
  `Complex.differentiableAt_laurentMonomial`, `Complex.differentiableOn_laurentMonomial`:
  multivariate Laurent monomials and complex differentiability.
* `Complex.cauchyLaurentCoeff`, `Complex.cauchyLaurentCoeff_natCast`,
  `Complex.norm_cauchyLaurentCoeff_le`, `Complex.cauchyLaurentCoeff_laurentMonomial`,
  `Complex.cauchyLaurentCoeff_eq_of_hasSum_torus`, `Complex.cauchyLaurentCoeff_eq_of_isReinhardt`,
  `Complex.hasSum_cauchyLaurentCoeff_of_isReinhardt`,
  `Complex.summable_norm_cauchyLaurentCoeff_of_isReinhardt`: multivariate Cauchy–Laurent
  coefficients on `Fin n → ℂ`.
* `Complex.reinhardtLaurentCoeff`, `Complex.reinhardtLaurentCoeff_eq_of_isReinhardt`,
  `Complex.hasSum_reinhardtLaurentCoeff_of_isReinhardt`,
  `Complex.summable_norm_reinhardtLaurentCoeff_of_isReinhardt`,
  `Complex.reinhardtLaurentCoeff_eq_of_hasSum_torus`: radius-invariant multivariate
  Cauchy–Laurent coefficients and global unconditional Laurent expansion on punctured connected
  open Reinhardt domains in `ι → ℂ`.
* `Complex.exists_mem_and_not_mem_puncturedReinhardt_ball`,
  `Complex.cauchyLaurentCoeff_neg_one_witness`: non-vacuity and Laurent coefficient separation
  witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### Punctured Reinhardt Loci and Connectedness Across Coordinate Hyperplanes -/

section PuncturedReinhardt

variable {ι : Type*}

/-- The punctured locus `Ω* = {z ∈ U | ∀ i, z i ≠ 0}` obtained by removing all coordinate
hyperplanes `{z | z i = 0}` from `U ⊆ ι → ℂ`. -/
def puncturedReinhardt (U : Set (ι → ℂ)) : Set (ι → ℂ) := {z ∈ U | ∀ i, z i ≠ 0}

/-- Definitional unfolding of `Complex.puncturedReinhardt`. -/
theorem puncturedReinhardt_def (U : Set (ι → ℂ)) :
    puncturedReinhardt U = {z ∈ U | ∀ i, z i ≠ 0} := rfl

/-- Membership characterization of `Complex.puncturedReinhardt`. -/
@[simp, grind =] theorem mem_puncturedReinhardt_iff {U : Set (ι → ℂ)} {z : ι → ℂ} :
    z ∈ puncturedReinhardt U ↔ z ∈ U ∧ ∀ i, z i ≠ 0 := Iff.rfl

/-- `puncturedReinhardt U` is a subset of `U`. -/
theorem puncturedReinhardt_subset (U : Set (ι → ℂ)) : puncturedReinhardt U ⊆ U := fun _ h ↦ h.1

/-- `puncturedReinhardt ∅ = ∅`. -/
@[simp] theorem puncturedReinhardt_empty : puncturedReinhardt (∅ : Set (ι → ℂ)) = ∅ := by ext; simp

/-- `puncturedReinhardt` of `Set.univ` is `{z | ∀ i, z i ≠ 0}`. -/
@[simp] theorem puncturedReinhardt_univ :
    puncturedReinhardt (univ : Set (ι → ℂ)) = {z | ∀ i, z i ≠ 0} := by ext; simp

/-- `puncturedReinhardt U` preserves openness when `ι` is finite. -/
theorem isOpen_puncturedReinhardt [Finite ι] {U : Set (ι → ℂ)} (hU : IsOpen U) :
    IsOpen (puncturedReinhardt U) := by
  have heq : puncturedReinhardt U = U ∩ ⋂ i : ι, (fun z : ι → ℂ ↦ z i) ⁻¹' {0}ᶜ := by ext; simp
  exact heq ▸ hU.inter (isOpen_iInter_of_finite fun i ↦
    isClosed_singleton.isOpen_compl.preimage (continuous_apply i))

/-- `puncturedReinhardt U` preserves the Reinhardt property. -/
theorem isReinhardt_puncturedReinhardt {U : Set (ι → ℂ)} (hU : IsReinhardt U) :
    IsReinhardt (puncturedReinhardt U) := by
  rw [isReinhardt_iff] at hU ⊢
  refine fun z w hz hw ↦ ⟨hU hz.1 hw, fun i hwi ↦ hz.2 i ?_⟩
  rw [← norm_eq_zero, ← hw i, hwi, norm_zero]

private lemma isPreconnected_ball_sdiff_zero (c : ℂ) (r : ℝ) :
    IsPreconnected (ball c r \ {0}) := by
  by_cases h0 : (0 : ℂ) ∈ ball c r
  · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball 0 h0
    have hcore : IsPreconnected (ball (0 : ℂ) δ \ {0}) := by
      simpa using TauCeti.Complex.isPreconnected_ball_diff_closedBall le_rfl δ
    let p₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hp₀ : p₀ ∈ ball (0 : ℂ) δ \ {0} := ⟨mem_ball_zero_iff.mpr <| by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ,
      Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'⟩
    have heq : ball c r \ {0} =
        ⋃ z : ↥(ball c r \ {0}),
          (ball (0 : ℂ) δ \ {0}) ∪ ((fun t : ℝ ↦ t • (z : ℂ)) '' Ioc 0 1) := by
      ext w; refine ⟨fun hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, Or.inr ⟨1, ⟨zero_lt_one, le_rfl⟩,
        one_smul ℝ w⟩⟩, fun hw ↦ ?_⟩
      rcases mem_iUnion.mp hw with ⟨⟨z, hz⟩, hw | ⟨t, ht, rfl⟩⟩
      · exact sdiff_subset_sdiff_left hδ_sub hw
      · have hsc := (convex_ball c r).starConvex h0 hz.1 (sub_nonneg.mpr ht.2) ht.1.le
          (sub_add_cancel 1 t)
        rw [smul_zero, zero_add] at hsc; exact ⟨hsc, smul_ne_zero ht.1.ne' hz.2⟩
    rw [heq]; refine isPreconnected_iUnion ⟨p₀, mem_iInter.mpr fun _ ↦ Or.inl hp₀⟩ fun z ↦ ?_
    have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2.2
    let t₀ : ℝ := min 1 (δ / (2 * ‖(z : ℂ)‖))
    have ht₀ : t₀ ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min zero_lt_one (div_pos hδ (by positivity)), min_le_left _ _⟩
    have hmeet : ((ball (0 : ℂ) δ \ {0}) ∩ ((fun t : ℝ ↦ t • (z : ℂ)) '' Ioc 0 1)).Nonempty := by
      refine ⟨t₀ • (z : ℂ), ⟨mem_ball_zero_iff.mpr ?_, smul_ne_zero ht₀.1.ne' z.2.2⟩,
        t₀, ht₀, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg ht₀.1.le]
      calc t₀ * ‖(z : ℂ)‖ ≤ (δ / (2 * ‖(z : ℂ)‖)) * ‖(z : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp [hz_pos.ne']
        _ < δ := half_lt_self hδ
    exact hcore.union' hmeet
      (isPreconnected_Ioc.image _ (continuous_id.smul continuous_const).continuousOn)
  · rw [Set.sdiff_singleton_eq_self h0]; exact (convex_ball c r).isPreconnected

private lemma isPreconnected_ball_sdiff_hyperplane [Fintype ι] (z₀ : ι → ℂ) {r : ℝ} (hr : 0 < r)
    (i : ι) : IsPreconnected (ball z₀ r \ {z : ι → ℂ | z i = 0}) := by
  classical
  rw [ball_pi z₀ hr]
  have heq : (univ.pi fun j ↦ ball (z₀ j) r) \ {z : ι → ℂ | z i = 0} =
      univ.pi (Function.update (fun j ↦ ball (z₀ j) r) i (ball (z₀ i) r \ {0})) := by
    ext z; simp only [Set.mem_sdiff, mem_univ_pi, mem_ofPred_eq]; refine ⟨fun ⟨hz, hzi⟩ j ↦ ?_,
      fun hz ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · by_cases hji : j = i
      · subst hji; simpa using ⟨hz j, hzi⟩
      · simpa [hji] using hz j
    · by_cases hji : j = i
      · subst hji; have hzj := hz j; rw [Function.update_self] at hzj; exact hzj.1
      · simpa [hji] using hz j
    · have hzi := hz i; rw [Function.update_self] at hzi; exact hzi.2
  rw [heq]; refine isPreconnected_univ_pi fun j ↦ ?_
  by_cases hji : j = i <;>
    simp [hji, isPreconnected_ball_sdiff_zero, (convex_ball _ r).isPreconnected]

private lemma nonempty_ball_sdiff_hyperplane [Fintype ι] (z₀ : ι → ℂ) {r : ℝ} (hr : 0 < r)
    (i : ι) : (ball z₀ r \ {z : ι → ℂ | z i = 0}).Nonempty := by
  classical
  let w : ι → ℂ := Function.update z₀ i (if z₀ i = 0 then ((r / 2 : ℝ) : ℂ) else z₀ i)
  refine ⟨w, ?_, ?_⟩
  · rw [ball_pi z₀ hr]; intro j _; dsimp [w]; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; split_ifs with h0
      · rw [h0, mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr).le]; exact half_lt_self hr
      · simpa using hr
    · simp [hji, hr]
  · simp only [w, mem_ofPred_eq, Function.update_self]
    split_ifs with h0 <;> [exact Complex.ofReal_ne_zero.mpr (half_pos hr).ne'; exact h0]

private lemma isPreconnected_sdiff_hyperplane [Finite ι] {U : Set (ι → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (i : ι) : IsPreconnected {z ∈ U | z i ≠ 0} := by
  cases nonempty_fintype ι; rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hAo hBo hsub hAB
  let F (S : Set (ι → ℂ)) := {z ∈ U | ∃ r > 0, ball z r ⊆ U ∧ ball z r \ {w | w i = 0} ⊆ S}
  have hopen (S : Set (ι → ℂ)) : IsOpen (F S) := Metric.isOpen_iff.mpr fun z ⟨_, r, hr, hrU, hrS⟩ ↦
    ⟨r / 2, half_pos hr, fun w hw ↦ ⟨hrU (ball_subset_ball (by linarith) hw), r / 2, half_pos hr,
      (ball_subset_ball' (by linarith [mem_ball.mp hw])).trans hrU,
      (sdiff_subset_sdiff_left (ball_subset_ball' (by linarith [mem_ball.mp hw]))).trans hrS⟩⟩
  have hUsub : U ⊆ F A ∪ F B := fun z hzU ↦ by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo z hzU
    have hbd : (ball z r \ {w | w i = 0}) ∩ (A ∩ B) = ∅ := by
      ext w; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro hw hA hB; have hm : w ∈ {w ∈ U | w i ≠ 0} ∩ (A ∩ B) := ⟨⟨hrU hw.1, hw.2⟩, hA, hB⟩
      rw [hAB] at hm; exact hm
    rcases (isPreconnected_iff_subset_of_disjoint.mp
        (isPreconnected_ball_sdiff_hyperplane z hr i)) A B hAo hBo
        (fun w hw ↦ hsub ⟨hrU hw.1, hw.2⟩) hbd with h | h
    · exact Or.inl ⟨hzU, r, hr, hrU, h⟩
    · exact Or.inr ⟨hzU, r, hr, hrU, h⟩
  have hdisj : U ∩ (F A ∩ F B) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, r₁, hr₁, hr₁U, hr₁A⟩ ⟨_, r₂, hr₂, _, hr₂B⟩
    obtain ⟨w, hw⟩ := nonempty_ball_sdiff_hyperplane z (lt_min hr₁ hr₂) i
    have hm : w ∈ {w ∈ U | w i ≠ 0} ∩ (A ∩ B) :=
      ⟨⟨hr₁U (ball_subset_ball (min_le_left _ _) hw.1), hw.2⟩,
        hr₁A ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩,
        hr₂B ⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩⟩
    rw [hAB] at hm; exact hm
  have hsubF {S : Set (ι → ℂ)} (hSo : IsOpen S) : {z ∈ U | z i ≠ 0} ∩ S ⊆ F S := by
    rintro z ⟨⟨hzU, _⟩, hzS⟩; obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hUo z hzU
    obtain ⟨r₂, hr₂, hr₂S⟩ := Metric.isOpen_iff.mp hSo z hzS
    exact ⟨hzU, min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hr₁U,
      fun w hw ↦ hr₂S (ball_subset_ball (min_le_right _ _) hw.1)⟩
  rcases (isPreconnected_iff_subset_of_disjoint.mp hUc) (F A) (F B) (hopen A) (hopen B)
      hUsub hdisj with h | h <;> [left; right] <;> intro z hz <;> rcases hsub hz with hzA | hzB
  · exact hzA
  · exact absurd (hdisj.subset ⟨hz.1, h hz.1, hsubF hBo ⟨hz, hzB⟩⟩) id
  · exact absurd (hdisj.subset ⟨hz.1, hsubF hAo ⟨hz, hzA⟩, h hz.1⟩) id
  · exact hzB

/-- If `U ⊆ ι → ℂ` (`ι` finite) is open and preconnected, then `puncturedReinhardt U` is also
preconnected. -/
theorem isPreconnected_puncturedReinhardt [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) : IsPreconnected (puncturedReinhardt U) := by
  classical
  cases nonempty_fintype ι
  have hind : ∀ s : Finset ι, IsOpen {z ∈ U | ∀ i ∈ s, z i ≠ 0} ∧
      IsPreconnected {z ∈ U | ∀ i ∈ s, z i ≠ 0} := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨hUo, hUc⟩
    | @insert a s _ ih =>
      have heq : {z ∈ U | ∀ i ∈ insert a s, z i ≠ 0} =
          {z ∈ {z ∈ U | ∀ i ∈ s, z i ≠ 0} | z a ≠ 0} := by ext z; simp [and_comm, and_left_comm]
      exact heq ▸ ⟨ih.1.inter (isClosed_singleton.isOpen_compl.preimage (continuous_apply a)),
        isPreconnected_sdiff_hyperplane ih.1 ih.2 a⟩
  have htop : puncturedReinhardt U = {z ∈ U | ∀ i ∈ (Finset.univ : Finset ι), z i ≠ 0} := by
    ext; simp
  exact htop ▸ (hind Finset.univ).2

/-- If `U ⊆ ι → ℂ` (`ι` finite) is open and nonempty, then `puncturedReinhardt U` is nonempty. -/
theorem nonempty_puncturedReinhardt_of_isOpen [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hne : U.Nonempty) : (puncturedReinhardt U).Nonempty := by
  classical
  cases nonempty_fintype ι
  obtain ⟨z₀, hz₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  let w : ι → ℂ := fun i ↦ if z₀ i = 0 then ((r / 2 : ℝ) : ℂ) else z₀ i
  refine ⟨w, hball ?_, fun i ↦ ?_⟩
  · rw [ball_pi z₀ hr]; intro i _; dsimp [w]; split_ifs with h0
    · rw [h0, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · simpa using hr
  · dsimp [w]; split_ifs with h0 <;> [exact Complex.ofReal_ne_zero.mpr (half_pos hr).ne'; exact h0]

/-- If `U ⊆ ι → ℂ` (`ι` finite) is open and connected, then `puncturedReinhardt U` is connected. -/
theorem isConnected_puncturedReinhardt [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsConnected U) : IsConnected (puncturedReinhardt U) :=
  ⟨nonempty_puncturedReinhardt_of_isOpen hUo hUc.nonempty,
    isPreconnected_puncturedReinhardt hUo hUc.isPreconnected⟩

/-- When `ι` is finite and `U ⊆ ι → ℂ` is open, `puncturedReinhardt U` is dense in `U`. -/
theorem subset_closure_puncturedReinhardt_of_isOpen [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U) :
    U ⊆ closure (puncturedReinhardt U) := by
  cases nonempty_fintype ι; intro z hzU; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
  obtain ⟨w, hw⟩ :=
    nonempty_puncturedReinhardt_of_isOpen isOpen_ball ⟨z, mem_ball_self (lt_min hr hε)⟩
  exact ⟨w, ⟨hball (ball_subset_ball (min_le_left _ _) hw.1), hw.2⟩,
    by simpa [dist_comm] using mem_ball.mp (ball_subset_ball (min_le_right _ _) hw.1)⟩

/-- If `U ⊆ ι → ℂ` (`ι` finite) is open, Reinhardt, and preconnected, then `logProfile U` is
preconnected. -/
theorem isPreconnected_logProfile_of_isReinhardt [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUr : IsReinhardt U) (hUc : IsPreconnected U) : IsPreconnected (logProfile U) := by
  rw [isReinhardt_iff] at hUr
  let logAbs : (ι → ℂ) → (ι → ℝ) := fun z i ↦ Real.log ‖z i‖
  have hcont : ContinuousOn logAbs (puncturedReinhardt U) := continuousOn_pi.mpr fun i z hz ↦
    ((continuous_norm.comp (continuous_apply i : Continuous fun w : ι → ℂ ↦ w i)).continuousAt.log
      (norm_ne_zero_iff.mpr (hz.2 i))).continuousWithinAt
  have himg : logAbs '' puncturedReinhardt U = logProfile U := by
    ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hzx; rw [mem_logProfile_iff]
      exact hUr hz.1 fun i ↦ by simp [logAbs, Real.exp_log (norm_pos_iff.mpr (hz.2 i))]
    · rw [mem_logProfile_iff] at hx; exact ⟨fun i ↦ (Real.exp (x i) : ℂ),
        ⟨hx, fun i ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'⟩,
        funext fun i ↦ by simp [logAbs]⟩
  exact himg ▸ (isPreconnected_puncturedReinhardt hUo hUc).image logAbs hcont

/-- If `U ⊆ ι → ℂ` (`ι` finite) is open, Reinhardt, and connected, then `logProfile U` is
connected. -/
theorem isConnected_logProfile_of_isReinhardt [Finite ι] {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUr : IsReinhardt U) (hUc : IsConnected U) : IsConnected (logProfile U) := by
  refine ⟨?_, isPreconnected_logProfile_of_isReinhardt hUo hUr hUc.isPreconnected⟩
  obtain ⟨z, hz⟩ := nonempty_puncturedReinhardt_of_isOpen hUo hUc.nonempty
  exact ⟨fun i ↦ Real.log ‖z i‖, mem_logProfile_iff.mpr <| (isReinhardt_iff.mp hUr) hz.1 fun i ↦
    by simp [Real.exp_log (norm_pos_iff.mpr (hz.2 i))]⟩

end PuncturedReinhardt

/-! ### Multivariate Laurent Monomials -/

section LaurentMonomial

variable {ι : Type*} [Fintype ι]

/-- The multivariate Laurent monomial `e_α(z) = ∏ i, z i ^ α i` for `α : ι → ℤ` and
`z : ι → ℂ`. -/
noncomputable def laurentMonomial (α : ι → ℤ) (z : ι → ℂ) : ℂ := ∏ i : ι, z i ^ α i

/-- Definitional unfolding of `Complex.laurentMonomial`. -/
theorem laurentMonomial_def (α : ι → ℤ) (z : ι → ℂ) :
    laurentMonomial α z = ∏ i : ι, z i ^ α i := rfl

/-- Evaluation lemma for `Complex.laurentMonomial`. -/
@[simp, grind =] theorem laurentMonomial_apply (α : ι → ℤ) (z : ι → ℂ) :
    laurentMonomial α z = ∏ i : ι, z i ^ α i := rfl

/-- The zero multi-index yields the constant monomial `1`. -/
theorem laurentMonomial_zero (z : ι → ℂ) : laurentMonomial (0 : ι → ℤ) z = 1 := by
  simp [laurentMonomial]

/-- Multiplicativity of `laurentMonomial` on `α + β` when all coordinates of `z` are nonzero. -/
theorem laurentMonomial_add {α β : ι → ℤ} {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) :
    laurentMonomial (α + β) z = laurentMonomial α z * laurentMonomial β z := by
  simp only [laurentMonomial_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hz i) (α i) (β i)

/-- Conjugate product identity `e_α(z) * conj (e_α(w)) = ∏ i, (z i * conj (w i)) ^ α i`. -/
theorem laurentMonomial_mul_conj (α : ι → ℤ) (z w : ι → ℂ) :
    laurentMonomial α z * conj (laurentMonomial α w) = ∏ i : ι, (z i * conj (w i)) ^ α i := by
  simp only [laurentMonomial_apply, map_prod, map_zpow₀, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_zpow (z i) (conj (w i)) (α i)).symm

/-- Norm formula `‖laurentMonomial α z‖ = ∏ i, ‖z i‖ ^ α i`. -/
theorem norm_laurentMonomial (α : ι → ℤ) (z : ι → ℂ) :
    ‖laurentMonomial α z‖ = ∏ i : ι, ‖z i‖ ^ α i := by simp [laurentMonomial_apply]

/-- Complex differentiability of `laurentMonomial α` on `ι → ℂ` at any point `z` with
`z i ≠ 0` whenever `α i < 0`. -/
theorem differentiableAt_laurentMonomial (α : ι → ℤ) {z : ι → ℂ}
    (hz : ∀ i, α i < 0 → z i ≠ 0) : DifferentiableAt ℂ (laurentMonomial α) z := by
  classical
  have hfac (i : ι) : DifferentiableAt ℂ (fun w : ι → ℂ ↦ w i ^ α i) z :=
    (differentiableAt_apply i z).zpow <| by
      by_cases hi : 0 ≤ α i <;> [exact Or.inr hi; exact Or.inl (hz i (not_le.mp hi))]
  exact (HasFDerivAt.finsetProd fun i _ ↦ (hfac i).hasFDerivAt).differentiableAt

/-- Complex differentiability of `laurentMonomial α` on `U ⊆ ι → ℂ` whenever negative exponents
avoid the coordinate axes on `U`. -/
theorem differentiableOn_laurentMonomial (α : ι → ℤ) {U : Set (ι → ℂ)}
    (hU : ∀ i, α i < 0 → ∀ z ∈ U, z i ≠ 0) : DifferentiableOn ℂ (laurentMonomial α) U :=
  fun z hz ↦ (differentiableAt_laurentMonomial α fun i hi ↦ hU i hi z hz).differentiableWithinAt

end LaurentMonomial

/-! ### Multivariate Cauchy–Laurent Coefficients and Global Laurent Expansion -/

section CauchyLaurent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multivariate Cauchy–Laurent torus integral coefficient of `f : (Fin n → ℂ) → E` at
polyradius `r : Fin n → ℝ` and integer multi-index `α : Fin n → ℤ`:
`(2πi)⁻¹ⁿ • ∯ ζ in T(0, r), (∏ j, ζ j ^ (-α j - 1)) • f ζ`. -/
noncomputable def cauchyLaurentCoeff {n : ℕ} (f : (Fin n → ℂ) → E) (r : Fin n → ℝ)
    (α : Fin n → ℤ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
    ∯ ζ in T(0, r), (∏ j, ζ j ^ (-α j - 1)) • f ζ

/-- Definitional unfolding of `Complex.cauchyLaurentCoeff`. -/
theorem cauchyLaurentCoeff_def {n : ℕ} (f : (Fin n → ℂ) → E) (r : Fin n → ℝ)
    (α : Fin n → ℤ) :
    cauchyLaurentCoeff f r α = (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
      ∯ ζ in T(0, r), (∏ j, ζ j ^ (-α j - 1)) • f ζ := by rw [cauchyLaurentCoeff]

/-- On nonnegative multi-indices `α : Fin n → ℕ`, `cauchyLaurentCoeff` agrees with
`cauchyPowerCoeff f 0 r α`. -/
theorem cauchyLaurentCoeff_natCast {n : ℕ} (f : (Fin n → ℂ) → E) (r : Fin n → ℝ)
    (α : Fin n → ℕ) :
    cauchyLaurentCoeff f r (fun j ↦ (α j : ℤ)) = cauchyPowerCoeff f 0 r α := by
  rw [cauchyLaurentCoeff_def, cauchyPowerCoeff_def]
  congr 2; funext ζ; congr 1
  rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : -(α j : ℤ) - 1 = -((α j + 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, Pi.zero_apply, sub_zero]

/-- Cauchy estimate for `cauchyLaurentCoeff`: if `‖f ζ‖ ≤ M` on the torus `∏ j, sphere 0 (r j)`
with `r j > 0`, then `‖cauchyLaurentCoeff f r α‖ ≤ M * ∏ j, r j ^ (-α j)`. -/
theorem norm_cauchyLaurentCoeff_le {n : ℕ} {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} {M : ℝ}
    (hr : ∀ j, 0 < r j) (hf : ∀ ζ ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r j), ‖f ζ‖ ≤ M)
    (α : Fin n → ℤ) : ‖cauchyLaurentCoeff f r α‖ ≤ M * ∏ j, r j ^ (-α j) := by
  have hk (θ : Fin n → ℝ) :
      ‖(∏ j, torusMap 0 r θ j ^ (-α j - 1)) • f (torusMap 0 r θ)‖ ≤
        (∏ j, r j ^ (-α j - 1)) * M := by
    have hnorm (j : Fin n) : ‖torusMap 0 r θ j‖ = r j := by
      simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hr j).le
    rw [norm_smul, norm_prod]; simp_rw [norm_zpow, hnorm]
    exact mul_le_mul_of_nonneg_left
      (hf _ (TauCeti.torusMap_mem_pi_sphere (fun j ↦ (hr j).le) θ))
      (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (hr j).le _)
  have hb := norm_torusIntegral_le_of_norm_le_const
    (f := fun ζ ↦ (∏ j, ζ j ^ (-α j - 1)) • f ζ) (c := 0) (R := r) hk
  rw [cauchyLaurentCoeff_def]
  calc ‖(2 * Real.pi * I : ℂ)⁻¹ ^ n • ∯ ζ in T(0, r), (∏ j, ζ j ^ (-α j - 1)) • f ζ‖
      ≤ ‖(2 * Real.pi * I : ℂ)⁻¹ ^ n‖ *
          (((2 * Real.pi) ^ n * ∏ j, |r j|) * ((∏ j, r j ^ (-α j - 1)) * M)) :=
        (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ = M * ((∏ j, r j) * ∏ j, r j ^ (-α j - 1)) := by
        simp only [norm_pow, norm_inv, norm_mul, norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (hr _), Complex.norm_ofNat]
        rw [inv_pow]; field_simp
    _ = M * ∏ j, r j ^ (-α j) := by
        rw [← Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        calc r j * r j ^ (-α j - 1) = r j ^ (1 : ℤ) * r j ^ (-α j - 1) := by rw [zpow_one]
          _ = r j ^ (1 + (-α j - 1)) := (zpow_add₀ (hr j).ne' _ _).symm
          _ = r j ^ (-α j) := by congr 1; ring

private lemma continuous_torusMap_zpow {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (γ : Fin n → ℤ) : Continuous fun θ : Fin n → ℝ ↦ ∏ j, torusMap 0 r θ j ^ γ j := by
  have hne (θ : Fin n → ℝ) (j : Fin n) : torusMap 0 r θ j ≠ 0 := by
    have hn : ‖torusMap 0 r θ j‖ = r j := by
      simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hr j).le
    exact norm_ne_zero_iff.mp (by rw [hn]; exact (hr j).ne')
  exact continuous_finsetProd Finset.univ fun j _ ↦
    ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 r)).zpow₀ _ fun θ ↦ Or.inl (hne θ j)

private lemma torusIntegrable_laurentMonomial_kernel {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (γ : Fin n → ℤ) {f : (Fin n → ℂ) → E}
    (hf : ContinuousOn f (univ.pi fun j ↦ sphere (0 : ℂ) (r j))) :
    TorusIntegrable (fun ζ ↦ (∏ j, ζ j ^ γ j) • f ζ) 0 r :=
  Continuous.integrableOn_Icc ((continuous_torusMap_zpow hr γ).smul
    (hf.comp_continuous (TauCeti.continuous_torusMap 0 r)
      (TauCeti.torusMap_mem_pi_sphere fun j ↦ (hr j).le)))

section CompleteLaurent

variable [CompleteSpace E]

/-- Orthogonality of `cauchyLaurentCoeff` on Laurent monomials `laurentMonomial α z • v`. -/
theorem cauchyLaurentCoeff_laurentMonomial {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (α β : Fin n → ℤ) (v : E) :
    cauchyLaurentCoeff (fun z ↦ laurentMonomial α z • v) r β = if α = β then v else 0 := by
  induction n with
  | zero => rw [cauchyLaurentCoeff_def, torusIntegral_dim0, Subsingleton.elim α β]; simp
  | succ n ih =>
    have hcont : ContinuousOn (fun z : Fin (n + 1) → ℂ ↦ laurentMonomial α z • v)
        (univ.pi fun j ↦ sphere (0 : ℂ) (r j)) :=
      (differentiableOn_laurentMonomial (U := univ.pi fun j ↦ sphere (0 : ℂ) (r j)) α
        fun j _ z hz ↦ ne_of_mem_sphere (hz j trivial) (hr j).ne').continuousOn.smul
        continuousOn_const
    rw [cauchyLaurentCoeff_def, torusIntegral_succ
      (torusIntegrable_laurentMonomial_kernel hr (fun j ↦ -β j - 1) hcont)]
    have hcongr : (∮ x in C((0 : Fin (n + 1) → ℂ) 0, r 0),
        ∯ y in T((0 : Fin (n + 1) → ℂ) ∘ Fin.succ, r ∘ Fin.succ),
          (∏ j, (Fin.cons x y : Fin (n + 1) → ℂ) j ^ (-β j - 1)) •
            (laurentMonomial α (Fin.cons x y) • v)) =
        ∮ x in C((0 : Fin (n + 1) → ℂ) 0, r 0), x ^ (α 0 - β 0 - 1) •
          ((2 * Real.pi * I : ℂ) ^ n • if Fin.tail α = Fin.tail β then v else 0) := by
      refine circleIntegral.integral_congr (hr 0).le fun x hx ↦ ?_
      have hx0 : x ≠ 0 := ne_of_mem_sphere (by simpa using hx) (hr 0).ne'
      have hinner : (∯ y in T((0 : Fin (n + 1) → ℂ) ∘ Fin.succ, r ∘ Fin.succ),
          (∏ j, (Fin.cons x y : Fin (n + 1) → ℂ) j ^ (-β j - 1)) •
            (laurentMonomial α (Fin.cons x y) • v)) =
          x ^ (α 0 - β 0 - 1) • ∯ y in T(0, Fin.tail r),
            (∏ j, y j ^ (-(Fin.tail β) j - 1)) • (laurentMonomial (Fin.tail α) y • v) := by
        rw [← torusIntegral_smul]; change (∯ y in T(0, Fin.tail r), _) = _
        congr 1; funext y; rw [Fin.prod_univ_succ, laurentMonomial_apply, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, smul_smul]; congr 1
        have hexp : x ^ (-β 0 - 1) * x ^ α 0 = x ^ (α 0 - β 0 - 1) := by
          rw [← zpow_add₀ hx0]; congr 1; ring
        calc (x ^ (-β 0 - 1) * ∏ j, y j ^ (-β j.succ - 1)) * (x ^ α 0 * ∏ j, y j ^ α j.succ)
            = (x ^ (-β 0 - 1) * x ^ α 0) *
                ((∏ j, y j ^ (-β j.succ - 1)) * ∏ j, y j ^ α j.succ) := by ring
          _ = x ^ (α 0 - β 0 - 1) *
                ((∏ j, y j ^ (-β j.succ - 1)) * ∏ j, y j ^ α j.succ) := by rw [hexp]
      rw [hinner]; have hih := ih (fun j ↦ hr j.succ) (Fin.tail α) (Fin.tail β)
      rw [cauchyLaurentCoeff_def] at hih; rw [← hih, inv_pow, smul_smul, smul_comm, smul_smul]
      congr 1; have hne : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero; field_simp [hne]
    rw [hcongr, circleIntegral.integral_smul_const, Pi.zero_apply]
    by_cases htail : Fin.tail α = Fin.tail β
    · by_cases h0 : α 0 = β 0
      · have hab : α = β := funext fun j ↦ Fin.cases h0 (fun k ↦ congrFun htail k) j
        have hsub0 : ∀ x : ℂ, x ^ (-1 : ℤ) = (x - 0)⁻¹ := fun x ↦ by rw [sub_zero, zpow_neg_one]
        simp only [hab, ↓reduceIte, show β 0 - β 0 - 1 = (-1 : ℤ) by ring, hsub0,
          circleIntegral.integral_sub_center_inv 0 (hr 0).ne', smul_smul]
        have hinv : (2 * Real.pi * I : ℂ)⁻¹ ^ (n + 1) *
            ((2 * Real.pi * I) * (2 * Real.pi * I) ^ n) = 1 := by
          have hne : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
          rw [inv_pow, pow_succ]; field_simp [hne]
        rw [hinv, one_smul]
      · have hne : α 0 - β 0 - 1 ≠ -1 := fun h ↦ h0 (by omega)
        have hzero : (∮ x in C(0, r 0), x ^ (α 0 - β 0 - 1)) = 0 := by
          simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hne 0 0 (r 0)
        rw [hzero, zero_smul, smul_zero]; split_ifs with hab
        · exact (h0 (congrFun hab 0)).elim
        · rfl
    · simp only [htail, ↓reduceIte, smul_zero]; split_ifs with hab
      · exact (htail (congrArg Fin.tail hab)).elim
      · rfl

/-- Coefficient uniqueness on a torus: if `∑_{α} laurentMonomial α z • c α = f z` on
`∏ j, sphere 0 (r j)` (`r j > 0`) with `Summable (fun α ↦ (∏ j, r j ^ α j) * ‖c α‖)`, then
`cauchyLaurentCoeff f r β = c β` for every `β : Fin n → ℤ`. -/
theorem cauchyLaurentCoeff_eq_of_hasSum_torus {n : ℕ} {f : (Fin n → ℂ) → E}
    {c : (Fin n → ℤ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hs : ∀ z ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r j),
      HasSum (fun α ↦ laurentMonomial α z • c α) (f z))
    (hnorm : Summable fun α : Fin n → ℤ ↦ (∏ j, r j ^ α j) * ‖c α‖) (β : Fin n → ℤ) :
    cauchyLaurentCoeff f r β = c β := by
  classical
  have hnorm_t (θ : Fin n → ℝ) (j : Fin n) : ‖torusMap 0 r θ j‖ = r j := by
    simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hr j).le
  let C₀ : ℝ := ∏ j, r j ^ (-β j); let u : (Fin n → ℤ) → ℝ := fun α ↦ (∏ j, r j ^ α j) * ‖c α‖
  have hsum_int : HasSum
      (fun α : Fin n → ℤ ↦ ∯ ζ in T(0, r), (∏ j, ζ j ^ (-β j - 1)) • (laurentMonomial α ζ • c α))
      (∯ ζ in T(0, r), (∏ j, ζ j ^ (-β j - 1)) • f ζ) := by
    dsimp only [torusIntegral]
    refine hasSum_integral_of_dominated_convergence (fun α _ ↦ C₀ * u α) ?_ ?_ ?_ ?_ ?_
    · intro α
      have hjac : Continuous fun θ : Fin n → ℝ ↦ ∏ i, (r i : ℂ) * cexp (θ i * I) * I :=
        continuous_finsetProd Finset.univ fun i _ ↦
          (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_ofReal.comp (continuous_apply i)).mul continuous_const))).mul
            continuous_const
      exact (hjac.smul ((continuous_torusMap_zpow hr _).smul
        ((continuous_torusMap_zpow hr α).smul continuous_const))).aestronglyMeasurable
    · refine fun α ↦ ae_of_all _ fun θ ↦ ?_
      simp only [norm_smul, norm_prod, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr _), norm_exp_ofReal_mul_I, norm_zpow, hnorm_t,
        laurentMonomial_apply]
      have hrad : (∏ j, r j) * (∏ j, r j ^ (-β j - 1)) = C₀ := by
        dsimp [C₀]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        calc r j * r j ^ (-β j - 1) = r j ^ (1 : ℤ) * r j ^ (-β j - 1) := by rw [zpow_one]
          _ = r j ^ (1 + (-β j - 1)) := (zpow_add₀ (hr j).ne' _ _).symm
          _ = r j ^ (-β j) := by congr 1; ring
      rw [← hrad]; exact le_of_eq (by ring)
    · exact ae_of_all _ fun _ ↦ hnorm.mul_left C₀
    · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    · exact ae_of_all _ fun θ ↦
        ((hs (torusMap 0 r θ) (TauCeti.torusMap_mem_pi_sphere (fun j ↦ (hr j).le) θ)).const_smul
          _).const_smul _
  have hsum_coeff : HasSum
      (fun α : Fin n → ℤ ↦ cauchyLaurentCoeff (fun z ↦ laurentMonomial α z • c α) r β)
      (cauchyLaurentCoeff f r β) := by
    simp_rw [cauchyLaurentCoeff_def]; exact hsum_int.const_smul ((2 * Real.pi * I : ℂ)⁻¹ ^ n)
  have hsingle : HasSum
      (fun α : Fin n → ℤ ↦ cauchyLaurentCoeff (fun z ↦ laurentMonomial α z • c α) r β) (c β) := by
    refine (hasSum_ite_eq β (c β)).congr_fun fun α ↦ ?_
    rw [cauchyLaurentCoeff_laurentMonomial hr α β (c α)]
    by_cases hαβ : α = β <;> simp [hαβ]
  exact hsum_coeff.unique hsingle

private lemma analyticAt_zpow_of_ne_zero (k : ℤ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ z ^ k) w :=
  ((DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun _ hz ↦
    ((differentiableAt_zpow (m := k)).mpr (Or.inl hz)).differentiableWithinAt)
    isOpen_compl_singleton) w hw)

private lemma analyticOnNhd_slice_and_circleLaurentCoeff {m : ℕ} {U : Set (Fin (m + 1) → ℂ)}
    (hUo : IsOpen U) {f : (Fin (m + 1) → ℂ) → E} (hf : DifferentiableOn ℂ f U)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 0 < r j) (i : Fin (m + 1)) (α : Fin (m + 1) → ℤ)
    {S : Set ℂ}
    (hSU : ∀ ζ ∈ S, ∀ y ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r (i.succAbove j)),
      Fin.insertNth (α := fun _ ↦ ℂ) i ζ y ∈ U)
    (htorus : univ.pi (fun j ↦ sphere (0 : ℂ) (r j)) ⊆ U) :
    AnalyticOnNhd ℂ (fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ m •
        ∯ y in T(0, r ∘ i.succAbove), (∏ j, y j ^ (-α (i.succAbove j) - 1)) •
          f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y)) S ∧
      cauchyLaurentCoeff f r α =
        TauCeti.circleLaurentCoeff (fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ m •
          ∯ y in T(0, r ∘ i.succAbove), (∏ j, y j ^ (-α (i.succAbove j) - 1)) •
            f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y)) 0 (r i) (α i) := by
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd_of_finiteDimensional hUo
  constructor
  · refine AnalyticOnNhd.smul analyticOnNhd_const (TauCeti.analyticOnNhd_torusIntegral (V := ℂ)
      (f := fun q : ℂ × (Fin m → ℂ) ↦
        (∏ j, q.2 j ^ (-α (i.succAbove j) - 1)) • f (Fin.insertNth (α := fun _ ↦ ℂ) i q.1 q.2))
      (S := S) (c := 0) (R := r ∘ i.succAbove) fun q hq ↦ ?_)
    have hq_sp : q.2 ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r (i.succAbove j)) := fun j _ ↦ by
      simpa [abs_of_pos (hr (i.succAbove j))] using hq.2 j trivial
    have hsnd : AnalyticAt ℂ (fun p : ℂ × (Fin m → ℂ) ↦ p.2) q := analyticAt_snd
    have hker : AnalyticAt ℂ (fun p : ℂ × (Fin m → ℂ) ↦ ∏ j, p.2 j ^ (-α (i.succAbove j) - 1))
        q := Finset.analyticAt_fun_prod _ fun j _ ↦ (analyticAt_zpow_of_ne_zero _
      (ne_of_mem_sphere (hq_sp j trivial) (hr (i.succAbove j)).ne')).comp_of_eq
      (analyticAt_pi_iff.1 hsnd j) rfl
    have hins : AnalyticAt ℂ (fun p : ℂ × (Fin m → ℂ) ↦
        Fin.insertNth (α := fun _ ↦ ℂ) i p.1 p.2) q := by
      rw [analyticAt_pi_iff]; intro k; by_cases hk : k = i
      · subst hk; simpa using analyticAt_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simpa using analyticAt_pi_iff.1 hsnd j
    exact hker.smul ((hf_an _ (hSU q.1 hq.1 q.2 hq_sp)).comp_of_eq hins rfl)
  · have hti := torusIntegrable_laurentMonomial_kernel hr (fun j ↦ -α j - 1)
      (hf.mono htorus).continuousOn
    rw [cauchyLaurentCoeff_def, torusIntegral_succAbove hti i, TauCeti.circleLaurentCoeff_def]
    have hpull : (∮ ζ in C((0 : Fin (m + 1) → ℂ) i, r i),
        ∯ y in T((0 : Fin (m + 1) → ℂ) ∘ i.succAbove, r ∘ i.succAbove),
          (∏ j, Fin.insertNth (α := fun _ ↦ ℂ) i ζ y j ^ (-α j - 1)) •
            f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y)) =
        (2 * Real.pi * I : ℂ) ^ m • ∮ ζ in C(0, r i), ζ ^ (-α i - 1) •
          ((2 * Real.pi * I : ℂ)⁻¹ ^ m • ∯ y in T(0, r ∘ i.succAbove),
            (∏ j, y j ^ (-α (i.succAbove j) - 1)) •
              f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y)) := by
      rw [Pi.zero_apply, ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr (hr i).le fun ζ _ ↦ ?_
      rw [smul_comm (ζ ^ (-α i - 1)), smul_smul, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_smul, ← torusIntegral_smul]
      change (∯ y in T(0, r ∘ i.succAbove), _) = _
      congr 1; funext y; rw [i.prod_univ_succAbove, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove, smul_smul]
    rw [hpull, smul_smul]; simp only [sub_zero]; congr 1
    rw [pow_succ', inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), mul_one]

private lemma cauchyLaurentCoeff_step_coord {n : ℕ} {U : Set (Fin n → ℂ)}
    (hUo : IsOpen U) (hUr : IsReinhardt U) {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f (puncturedReinhardt U)) (α : Fin n → ℤ)
    {x₀ : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (hball : ball x₀ ε ⊆ logProfile U)
    {x x' : Fin n → ℝ} (hx : x ∈ ball x₀ ε) (hx' : x' ∈ ball x₀ ε)
    (i : Fin n) (hcoord : ∀ j, j ≠ i → x' j = x j) :
    cauchyLaurentCoeff f (fun j ↦ Real.exp (x j)) α =
      cauchyLaurentCoeff f (fun j ↦ Real.exp (x' j)) α := by
  cases n with
  | zero => exact (Fin.elim0 i)
  | succ m =>
    let r : Fin (m + 1) → ℝ := fun j ↦ Real.exp (x j)
    let r' : Fin (m + 1) → ℝ := fun j ↦ Real.exp (x' j)
    have hr_pos (j : Fin (m + 1)) : 0 < r j := Real.exp_pos _
    have hr'_pos (j : Fin (m + 1)) : 0 < r' j := Real.exp_pos _
    have hr_succ : r' ∘ i.succAbove = r ∘ i.succAbove :=
      funext fun j ↦ congrArg Real.exp (hcoord (i.succAbove j) (i.succAbove_ne j))
    let A_i : Set ℂ := eball (0 : ℂ) (ENNReal.ofReal (Real.exp (x₀ i + ε))) \
      closedBall (0 : ℂ) (Real.exp (x₀ i - ε))
    have hA_mem (ζ : ℂ) (hζ : ζ ∈ A_i) (y : Fin m → ℂ)
        (hy : y ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r (i.succAbove j))) :
        Fin.insertNth (α := fun _ ↦ ℂ) i ζ y ∈ puncturedReinhardt U := by
      have hζ_lo : Real.exp (x₀ i - ε) < ‖ζ‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hζ.2)
      have hζ_hi : ‖ζ‖ < Real.exp (x₀ i + ε) := by simpa [Metric.eball_ofReal] using hζ.1
      have hζ_pos : 0 < ‖ζ‖ := (Real.exp_pos _).trans hζ_lo
      let logw : Fin (m + 1) → ℝ :=
        fun k ↦ Real.log ‖(Fin.insertNth (α := fun _ ↦ ℂ) i ζ y) k‖
      have hlogw : logw ∈ ball x₀ ε := by
        rw [ball_pi x₀ hε]; intro k _; dsimp [logw]; by_cases hk : k = i
        · subst hk; rw [Fin.insertNth_apply_same, mem_ball, Real.dist_eq, abs_lt]
          have h1 : x₀ k - ε < Real.log ‖ζ‖ := Real.exp_lt_exp.mp
            (by simpa [Real.exp_log hζ_pos] using hζ_lo)
          have h2 : Real.log ‖ζ‖ < x₀ k + ε := Real.exp_lt_exp.mp
            (by simpa [Real.exp_log hζ_pos] using hζ_hi)
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          rw [Fin.insertNth_apply_succAbove, mem_sphere_zero_iff_norm.mp (hy j trivial),
            show r (i.succAbove j) = Real.exp (x (i.succAbove j)) by rfl, Real.log_exp]
          rw [ball_pi x₀ hε] at hx; exact hx (i.succAbove j) trivial
      have hne_all (k : Fin (m + 1)) : Fin.insertNth (α := fun _ ↦ ℂ) i ζ y k ≠ 0 := by
        by_cases hk : k = i
        · subst hk; simpa using norm_pos_iff.mp hζ_pos
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rw [Fin.insertNth_apply_succAbove]
          exact ne_of_mem_sphere (hy j trivial) (hr_pos (i.succAbove j)).ne'
      exact ⟨(isReinhardt_iff.mp hUr) (mem_logProfile_iff.mp (hball hlogw)) fun k ↦
        by simp [logw, Real.exp_log (norm_pos_iff.mpr (hne_all k))], hne_all⟩
    have htorus (y : Fin (m + 1) → ℝ) (hy : y ∈ ball x₀ ε) :
        univ.pi (fun j ↦ sphere (0 : ℂ) (Real.exp (y j))) ⊆ puncturedReinhardt U := fun z hz ↦
      ⟨(isReinhardt_iff.mp hUr) (mem_logProfile_iff.mp (hball hy)) fun j ↦ by
        rw [mem_sphere_zero_iff_norm.mp (hz j trivial), Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le],
        fun j ↦ ne_of_mem_sphere (hz j trivial) (Real.exp_pos _).ne'⟩
    obtain ⟨hH_an, hcoeff_r⟩ := analyticOnNhd_slice_and_circleLaurentCoeff
      (isOpen_puncturedReinhardt hUo) hf hr_pos i α hA_mem (htorus x hx)
    have hA_mem' : ∀ ζ ∈ A_i, ∀ y ∈ univ.pi fun j ↦ sphere (0 : ℂ) (r' (i.succAbove j)),
        Fin.insertNth (α := fun _ ↦ ℂ) i ζ y ∈ puncturedReinhardt U := fun ζ hζ y hy ↦
      hA_mem ζ hζ y fun j _ ↦ by
        simpa [show r' (i.succAbove j) = r (i.succAbove j) from congrFun hr_succ j] using
          hy j trivial
    obtain ⟨_, hcoeff_r'⟩ := analyticOnNhd_slice_and_circleLaurentCoeff
      (isOpen_puncturedReinhardt hUo) hf hr'_pos i α hA_mem' (htorus x' hx')
    have hr'_eq : (fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ m •
        ∯ y in T(0, r' ∘ i.succAbove), (∏ j, y j ^ (-α (i.succAbove j) - 1)) •
          f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y)) =
        fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ m • ∯ y in T(0, r ∘ i.succAbove),
          (∏ j, y j ^ (-α (i.succAbove j) - 1)) •
            f (Fin.insertNth (α := fun _ ↦ ℂ) i ζ y) := by simp [hr_succ]
    rw [hcoeff_r, hcoeff_r', hr'_eq]
    have hbounds (y : Fin (m + 1) → ℝ) (hy : y ∈ ball x₀ ε) :
        Real.exp (x₀ i - ε) < Real.exp (y i) ∧
          ENNReal.ofReal (Real.exp (y i)) < ENNReal.ofReal (Real.exp (x₀ i + ε)) := by
      rw [ball_pi x₀ hε] at hy
      have hdist := hy i trivial; rw [mem_ball, Real.dist_eq, abs_lt] at hdist
      exact ⟨Real.exp_lt_exp.mpr (by linarith),
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith))⟩
    have hx_i := hbounds x hx; have hx'_i := hbounds x' hx'
    exact ((hH_an.differentiableOn.hasLaurentSeriesOnAnnulus (Real.exp_pos _).le hx_i.1
      hx_i.2).circleLaurentCoeff_eq hx'_i.1 hx'_i.2 (α i)).symm

/-- Radius invariance of `cauchyLaurentCoeff` on connected open Reinhardt domains in
`Fin n → ℂ`: for any two polyradii `r₁, r₂` with `0 < r₁ i`, `0 < r₂ i`, and
`(fun i ↦ (r₁ i : ℂ)) ∈ U`, `(fun i ↦ (r₂ i : ℂ)) ∈ U`, the coefficients coincide. -/
theorem cauchyLaurentCoeff_eq_of_isReinhardt {n : ℕ} {U : Set (Fin n → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r₁ r₂ : Fin n → ℝ} (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hU₁ : (fun i ↦ (r₁ i : ℂ)) ∈ U) (hU₂ : (fun i ↦ (r₂ i : ℂ)) ∈ U)
    (α : Fin n → ℤ) : cauchyLaurentCoeff f r₁ α = cauchyLaurentCoeff f r₂ α := by
  let g : (Fin n → ℝ) → E := fun x ↦ cauchyLaurentCoeff f (fun i ↦ Real.exp (x i)) α
  have hg_loc : ∀ x₀ ∈ logProfile U, ∃ ε > 0, ball x₀ ε ⊆ logProfile U ∧
      ∀ x ∈ ball x₀ ε, g x = g x₀ := fun x₀ hx₀ ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_logProfile hUo) x₀ hx₀
    refine ⟨ε, hε, hball, fun x hx ↦ ?_⟩; classical
    let y : ℕ → (Fin n → ℝ) := fun k i ↦ if (i : ℕ) < k then x i else x₀ i
    have hy_ball (k : ℕ) : y k ∈ ball x₀ ε := by
      rw [ball_pi x₀ hε]; intro i _; dsimp [y]; split_ifs
      · rw [ball_pi x₀ hε] at hx; exact hx i trivial
      · simpa using hε
    have hy_eq : ∀ k ≤ n, g (y 0) = g (y k) := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        refine (ih (Nat.le_of_succ_le hk)).trans
          (cauchyLaurentCoeff_step_coord hUo hUr hf α hε hball (hy_ball k) (hy_ball (k + 1))
            ⟨k, hk⟩ fun j hj ↦ ?_)
        dsimp [y]; have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        split_ifs <;> first | rfl | exact absurd (by omega) hne
    have hy0 : y 0 = x₀ := by ext i; simp [y]
    have hyn : y n = x := by ext i; simp [y, i.isLt]
    rw [← hyn, ← hy0]; exact (hy_eq n le_rfl).symm
  let x₁ : Fin n → ℝ := fun i ↦ Real.log (r₁ i); let x₂ : Fin n → ℝ := fun i ↦ Real.log (r₂ i)
  have hx₁ : x₁ ∈ logProfile U := mem_logProfile_iff.mpr
    (by simpa [x₁, fun i ↦ Real.exp_log (hr₁ i)] using hU₁)
  have hx₂ : x₂ ∈ logProfile U := mem_logProfile_iff.mpr
    (by simpa [x₂, fun i ↦ Real.exp_log (hr₂ i)] using hU₂)
  let S : Set (Fin n → ℝ) := {x ∈ logProfile U | g x = g x₁}
  let T : Set (Fin n → ℝ) := {x ∈ logProfile U | g x ≠ g x₁}
  have hSo : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hx, hgx⟩ ↦ by
    obtain ⟨ε, hε, hball, hconst⟩ := hg_loc x hx
    exact ⟨ε, hε, fun y hy ↦ ⟨hball hy, (hconst y hy).trans hgx⟩⟩
  have hTo : IsOpen T := Metric.isOpen_iff.mpr fun x ⟨hx, hgx⟩ ↦ by
    obtain ⟨ε, hε, hball, hconst⟩ := hg_loc x hx
    exact ⟨ε, hε, fun y hy ↦ ⟨hball hy, fun h ↦ hgx ((hconst y hy).symm.trans h)⟩⟩
  have hdisj : logProfile U ∩ (S ∩ T) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
  rcases (isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_logProfile_of_isReinhardt
      hUo hUr hUc)) S T hSo hTo
      (fun x hx ↦ by by_cases h : g x = g x₁ <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩])
      hdisj with h | h
  · have hg2 := (h hx₂).2; dsimp [g] at hg2
    simpa [x₁, x₂, fun i ↦ Real.exp_log (hr₁ i), fun i ↦ Real.exp_log (hr₂ i)] using hg2.symm
  · exact absurd rfl (h hx₁).2

private lemma exists_polyannulus_open_subset {n : ℕ} {V : Set (Fin n → ℂ)} (hVo : IsOpen V)
    {r_lo r_hi : Fin n → ℝ} (hlo : ∀ i, 0 < r_lo i) (hlh : ∀ i, r_lo i < r_hi i)
    (hsub : (univ.pi fun i ↦ closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) ⊆ V) :
    ∃ δ > 0, (∀ i, δ < r_lo i) ∧
      (univ.pi fun i ↦ ball (0 : ℂ) (r_hi i + δ) \ closedBall (0 : ℂ) (r_lo i - δ)) ⊆ V := by
  cases n with
  | zero => exact ⟨1, one_pos, fun i ↦ Fin.elim0 i, fun _ _ ↦ hsub fun i _ ↦ Fin.elim0 i⟩
  | succ m =>
    have hAc : IsCompact (univ.pi fun i : Fin (m + 1) ↦
        closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) :=
      isCompact_univ_pi fun i ↦ (isCompact_closedBall (0 : ℂ) (r_hi i)).diff isOpen_ball
    obtain ⟨ε, hε, hthick⟩ := hAc.exists_thickening_subset_open hVo hsub
    let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r_lo
    have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlo i
    let δ : ℝ := min (ε / 2) (rmin / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hrmin)
    have hδ_lt_rlo (i : Fin (m + 1)) : δ < r_lo i := by
      have := min_le_right (ε / 2) (rmin / 2); have := Finset.inf'_le r_lo (Finset.mem_univ i)
      linarith
    refine ⟨δ, hδ_pos, hδ_lt_rlo, fun w hw ↦ hthick (Metric.mem_thickening_iff.mpr ?_)⟩
    let x : Fin (m + 1) → ℂ := fun i ↦
      if ‖w i‖ < r_lo i then ((r_lo i / ‖w i‖ : ℝ) : ℂ) * w i
      else if r_hi i < ‖w i‖ then ((r_hi i / ‖w i‖ : ℝ) : ℂ) * w i else w i
    have hw_pos (i : Fin (m + 1)) : 0 < ‖w i‖ := by
      have := not_le.mp (mt mem_closedBall_zero_iff.mpr (hw i trivial).2)
      linarith [hδ_lt_rlo i]
    refine ⟨x, fun i _ ↦ ?_, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
    · dsimp [x]; split_ifs with h1 h2
      · have hnorm : ‖((r_lo i / ‖w i‖ : ℝ) : ℂ) * w i‖ = r_lo i := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (hlo i) (hw_pos i)).le,
            div_mul_cancel₀ _ (hw_pos i).ne']
        exact ⟨mem_closedBall_zero_iff.mpr (hnorm.le.trans (hlh i).le),
          fun h ↦ (mem_ball_zero_iff.mp h).ne hnorm⟩
      · have hnorm : ‖((r_hi i / ‖w i‖ : ℝ) : ℂ) * w i‖ = r_hi i := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_pos ((hlo i).trans (hlh i)) (hw_pos i)).le,
            div_mul_cancel₀ _ (hw_pos i).ne']
        exact ⟨mem_closedBall_zero_iff.mpr hnorm.le,
          fun h ↦ not_lt_of_ge (hlh i).le (hnorm ▸ mem_ball_zero_iff.mp h)⟩
      · exact ⟨mem_closedBall_zero_iff.mpr (not_lt.mp h2),
          fun h ↦ not_le_of_gt (mem_ball_zero_iff.mp h) (not_lt.mp h1)⟩
    · dsimp [x]; have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      split_ifs with h1 h2
      · have hw_lo := not_le.mp (mt mem_closedBall_zero_iff.mpr (hw i trivial).2)
        have hsub_eq : w i - ((r_lo i / ‖w i‖ : ℝ) : ℂ) * w i =
            ((1 - r_lo i / ‖w i‖ : ℝ) : ℂ) * w i := by push_cast; ring
        rw [dist_eq_norm, hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_div (hw_pos i)).mpr h1.le)), neg_sub,
          sub_mul, div_mul_cancel₀ _ (hw_pos i).ne', one_mul]
        linarith
      · have hw_hi := mem_ball_zero_iff.mp (hw i trivial).1
        have hsub_eq : w i - ((r_hi i / ‖w i‖ : ℝ) : ℂ) * w i =
            ((1 - r_hi i / ‖w i‖ : ℝ) : ℂ) * w i := by push_cast; ring
        rw [dist_eq_norm, hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ((div_le_one (hw_pos i)).mpr h2.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ (hw_pos i).ne']
        linarith
      · simpa [dist_self] using hε

omit [CompleteSpace E] in
private lemma summable_norm_polyannulus {n : ℕ} {V : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f V) {r_lo r_hi r : Fin n → ℝ}
    (hlo : ∀ i, 0 < r_lo i) (hlh : ∀ i, r_lo i < r_hi i)
    (hsub : (univ.pi fun i ↦ closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) ⊆ V)
    {z : Fin n → ℂ} (hz : ∀ i, r_lo i < ‖z i‖ ∧ ‖z i‖ < r_hi i)
    (hcoeff_eq : ∀ ρ : Fin n → ℝ, (∀ i, r_lo i ≤ ρ i ∧ ρ i ≤ r_hi i) →
      ∀ α, cauchyLaurentCoeff f r α = cauchyLaurentCoeff f ρ α) :
    Summable (fun α : Fin n → ℤ ↦ ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖) := by
  have hAc : IsCompact (univ.pi fun i ↦ closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) :=
    isCompact_univ_pi fun i ↦ (isCompact_closedBall (0 : ℂ) (r_hi i)).diff isOpen_ball
  obtain ⟨M, hM_mem⟩ := hAc.exists_bound_of_continuousOn (hf.mono hsub).continuousOn
  let M₀ : ℝ := max M 0; let q : Fin n → ℝ := fun i ↦ max (‖z i‖ / r_hi i) (r_lo i / ‖z i‖)
  have hq_nonneg (i : Fin n) : 0 ≤ q i :=
    le_max_of_le_left (div_nonneg (norm_nonneg _) ((hlo i).trans (hlh i)).le)
  have hq_lt_one (i : Fin n) : q i < 1 :=
    max_lt ((div_lt_one ((hlo i).trans (hlh i))).mpr (hz i).2)
      ((div_lt_one ((hlo i).trans (hz i).1)).mpr (hz i).1)
  have hterm_le (α : Fin n → ℤ) :
      ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖ ≤ M₀ * ∏ i, q i ^ (α i).natAbs := by
    classical
    let ρ : Fin n → ℝ := fun i ↦ if 0 ≤ α i then r_hi i else r_lo i
    have hρ_bounds (i : Fin n) : r_lo i ≤ ρ i ∧ ρ i ≤ r_hi i := by
      dsimp [ρ]; split_ifs <;> [exact ⟨(hlh i).le, le_rfl⟩; exact ⟨le_rfl, (hlh i).le⟩]
    have hρ_pos (i : Fin n) : 0 < ρ i := (hlo i).trans_le (hρ_bounds i).1
    have hcb : ‖cauchyLaurentCoeff f ρ α‖ ≤ M₀ * ∏ j, ρ j ^ (-α j) :=
      norm_cauchyLaurentCoeff_le (M := M₀) hρ_pos (fun w hw ↦ (hM_mem w fun i _ ↦ by
        have hwn := mem_sphere_zero_iff_norm.mp (hw i trivial)
        exact ⟨mem_closedBall_zero_iff.mpr (hwn.symm ▸ (hρ_bounds i).2),
          fun h ↦ not_lt_of_ge (hρ_bounds i).1 (hwn ▸ mem_ball_zero_iff.mp h)⟩).trans
        (le_max_left M 0)) α
    rw [← hcoeff_eq ρ hρ_bounds α] at hcb
    calc ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖
        = ‖laurentMonomial α z‖ * ‖cauchyLaurentCoeff f r α‖ := norm_smul _ _
      _ ≤ (∏ i, ‖z i‖ ^ α i) * (M₀ * ∏ i, ρ i ^ (-α i)) := by
          rw [norm_laurentMonomial]
          exact mul_le_mul_of_nonneg_left hcb (Finset.prod_nonneg fun i _ ↦ zpow_nonneg
            (norm_nonneg _) _)
      _ = M₀ * ∏ i, (‖z i‖ ^ α i * ρ i ^ (-α i)) := by
          rw [← mul_assoc, mul_comm (∏ i, ‖z i‖ ^ α i) M₀, mul_assoc, ← Finset.prod_mul_distrib]
      _ ≤ M₀ * ∏ i, q i ^ (α i).natAbs := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg (hρ_pos i).le _))
            fun i _ ↦ ?_) (le_max_right M 0)
          let k : ℕ := (α i).natAbs; dsimp [ρ]; split_ifs with h0
          · have hk : α i = (k : ℤ) := by omega
            rw [hk, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
            exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) ((hlo i).trans (hlh i)).le)
              (le_max_left _ _) k
          · have hk : α i = -(k : ℤ) := by omega
            rw [hk, neg_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_div, ← div_pow,
              Int.natAbs_neg, Int.natAbs_natCast]
            exact pow_le_pow_left₀ (div_nonneg (hlo i).le ((hlo i).trans (hz i).1).le)
              (le_max_right _ _) k
  have hq_sum (i : Fin n) : Summable fun k : ℤ ↦ ‖q i ^ k.natAbs‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [Real.norm_of_nonneg (pow_nonneg (hq_nonneg i) _), Int.natAbs_natCast, Int.natAbs_neg]
    exact ⟨summable_geometric_of_lt_one (hq_nonneg i) (hq_lt_one i),
      summable_geometric_of_lt_one (hq_nonneg i) (hq_lt_one i)⟩
  exact ((TauCeti.summable_norm_prod_of_summable_norm hq_sum).of_nonneg_of_le
    (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hq_nonneg i) _)
    (fun α ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (hq_nonneg i) _)).ge)).mul_left M₀ |>.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hterm_le

private lemma hasSum_and_summable_polyannulus :
    ∀ (n : ℕ) {V : Set (Fin n → ℂ)}, IsOpen V → ∀ {f : (Fin n → ℂ) → E},
      DifferentiableOn ℂ f V → ∀ {r_lo r_hi r : Fin n → ℝ},
      (∀ i, 0 < r_lo i) → (∀ i, r_lo i < r_hi i) →
      ((univ.pi fun i ↦ closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) ⊆ V) →
      (∀ i, r_lo i ≤ r i ∧ r i ≤ r_hi i) →
      ∀ {z : Fin n → ℂ}, (∀ i, r_lo i < ‖z i‖ ∧ ‖z i‖ < r_hi i) →
      Summable (fun α : Fin n → ℤ ↦ ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖) ∧
        HasSum (fun α : Fin n → ℤ ↦ laurentMonomial α z • cauchyLaurentCoeff f r α) (f z) := by
  intro n; induction n with
  | zero =>
    intro _ _ f _ _ _ r _ _ _ _ z _
    have hcoeff : cauchyLaurentCoeff f r 0 = f z := by
      rw [cauchyLaurentCoeff_def, torusIntegral_dim0, Subsingleton.elim (0 : Fin 0 → ℂ) z]; simp
    have hsum_eq : (∑ α : Fin 0 → ℤ, laurentMonomial α z • cauchyLaurentCoeff f r α) = f z := by
      rw [Finset.sum_eq_single (0 : Fin 0 → ℤ)
        (fun α _ hα ↦ (hα (Subsingleton.elim α 0)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim),
        hcoeff, laurentMonomial_zero, one_smul]
    exact ⟨Summable.of_finite, hsum_eq ▸ hasSum_fintype _⟩
  | succ n ih =>
    intro V hVo f hf r_lo r_hi r hlo hlh hsub hr z hz
    obtain ⟨δ, hδ_pos, hδ_lt, hopen_sub⟩ := exists_polyannulus_open_subset hVo hlo hlh hsub
    let A_open : Set (Fin (n + 1) → ℂ) :=
      univ.pi fun i ↦ ball (0 : ℂ) (r_hi i + δ) \ closedBall (0 : ℂ) (r_lo i - δ)
    have hAo_open : IsOpen A_open :=
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball.sdiff isClosed_closedBall
    have hAo_conn : IsPreconnected A_open := isPreconnected_univ_pi fun i ↦
      TauCeti.Complex.isPreconnected_ball_diff_closedBall (sub_nonneg.mpr (hδ_lt i).le) _
    have hAo_reinh : IsReinhardt A_open := isReinhardt_iff.mpr fun w₁ w₂ hw₁ hw i _ ↦
      by simpa [mem_ball_zero_iff, mem_closedBall_zero_iff, hw i] using hw₁ i trivial
    have hcoeff_eq : ∀ ρ : Fin (n + 1) → ℝ, (∀ i, r_lo i ≤ ρ i ∧ ρ i ≤ r_hi i) →
        ∀ α, cauchyLaurentCoeff f r α = cauchyLaurentCoeff f ρ α := fun ρ hρ α ↦ by
      have hmem (σ : Fin (n + 1) → ℝ) (hσ : ∀ i, r_lo i ≤ σ i ∧ σ i ≤ r_hi i) :
          (fun i ↦ (σ i : ℂ)) ∈ A_open := fun i _ ↦ by
        have hσ_pos := (hlo i).trans_le (hσ i).1
        rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg hσ_pos.le, not_le]
        exact ⟨by linarith [(hσ i).2], by linarith [(hσ i).1]⟩
      exact cauchyLaurentCoeff_eq_of_isReinhardt hAo_open hAo_conn hAo_reinh
        (hf.mono ((puncturedReinhardt_subset _).trans hopen_sub))
        (fun i ↦ (hlo i).trans_le (hr i).1) (fun i ↦ (hlo i).trans_le (hρ i).1)
        (hmem r hr) (hmem ρ hρ) α
    have habs_sum := summable_norm_polyannulus hf hlo hlh hsub hz hcoeff_eq
    refine ⟨habs_sum, ?_⟩
    let g : (Fin n → ℤ) → ℂ → E := fun β ζ ↦
      cauchyLaurentCoeff (fun y ↦ f (Fin.cons ζ y)) (Fin.tail r) β
    have hfiber (β : Fin n → ℤ) :
        HasSum (fun k : ℤ ↦ laurentMonomial (Fin.cons k β) z •
          cauchyLaurentCoeff f r (Fin.cons k β))
          (laurentMonomial β (Fin.tail z) • g β (z 0)) := by
      let S₀ : Set ℂ := ball (0 : ℂ) (r_hi 0 + δ) \ closedBall (0 : ℂ) (r_lo 0 - δ)
      have hS₀ : ∀ ζ ∈ S₀,
          ∀ y ∈ univ.pi fun j : Fin n ↦ sphere (0 : ℂ) (r ((0 : Fin (n + 1)).succAbove j)),
          Fin.insertNth (α := fun _ ↦ ℂ) 0 ζ y ∈ V := fun ζ hζ y hy ↦ hopen_sub fun i _ ↦ by
        rw [Fin.insertNth_zero']; refine Fin.cases hζ (fun j ↦ ?_) i
        have hn := mem_sphere_zero_iff_norm.mp (hy j trivial)
        simp only [Fin.succAbove_zero] at hn
        rw [Fin.cons_succ, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hn, not_le]
        exact ⟨by linarith [(hr j.succ).2], by linarith [(hr j.succ).1, hδ_lt j.succ]⟩
      have htorus : univ.pi (fun i ↦ sphere (0 : ℂ) (r i)) ⊆ V := fun w hw ↦ hsub fun i _ ↦ by
        have hn := mem_sphere_zero_iff_norm.mp (hw i trivial)
        exact ⟨mem_closedBall_zero_iff.mpr (hn ▸ (hr i).2),
          fun h ↦ not_lt_of_ge (hr i).1 (hn ▸ mem_ball_zero_iff.mp h)⟩
      let G (k : ℤ) : ℂ → E := fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ n •
        ∯ y in T(0, r ∘ (0 : Fin (n + 1)).succAbove),
          (∏ j, y j ^ (-((Fin.cons k β : Fin (n + 1) → ℤ) ((0 : Fin (n + 1)).succAbove j)) - 1)) •
            f (Fin.insertNth (α := fun _ ↦ ℂ) 0 ζ y)
      have hG_eq (k : ℤ) : G k = g β := by
        funext ζ; dsimp [G, g, cauchyLaurentCoeff]; congr 2; funext y
        rw [Fin.insertNth_zero']; rfl
      have hslice (k : ℤ) := analyticOnNhd_slice_and_circleLaurentCoeff hVo hf
        (fun i ↦ (hlo i).trans_le (hr i).1) 0 (Fin.cons k β : Fin (n + 1) → ℤ) hS₀ htorus
      have hg_an : AnalyticOnNhd ℂ (g β) S₀ := hG_eq 0 ▸ (hslice 0).1
      have hcoeff_split (k : ℤ) :
          TauCeti.circleLaurentCoeff (g β) 0 (r 0) k = cauchyLaurentCoeff f r (Fin.cons k β) :=
        hG_eq k ▸ (hslice k).2.symm
      have hsub_cl : closedBall (0 : ℂ) (r_hi 0) \ ball (0 : ℂ) (r_lo 0) ⊆ S₀ := fun ζ hζ ↦
        ⟨mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hζ.1]),
          fun h ↦ not_lt.mpr (mem_closedBall_zero_iff.mp h)
            (by linarith [not_lt.mp (mt mem_ball_zero_iff.mpr hζ.2)])⟩
      have hsub_op : ball (0 : ℂ) (r_hi 0) \ closedBall (0 : ℂ) (r_lo 0) ⊆ S₀ := fun ζ hζ ↦
        ⟨ball_subset_ball (by linarith) hζ.1,
          fun h ↦ hζ.2 (closedBall_subset_closedBall (by linarith) h)⟩
      have hz0 : z 0 ∈ ball (0 : ℂ) (r_hi 0) \ closedBall (0 : ℂ) (r_lo 0) :=
        ⟨mem_ball_zero_iff.mpr (hz 0).2,
          fun h ↦ not_le_of_gt (hz 0).1 (mem_closedBall_zero_iff.mp h)⟩
      have h1d := TauCeti.hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
        (hlo 0) (hr 0).1 (hr 0).2 countable_empty hz0 (hg_an.continuousOn.mono hsub_cl)
        (fun ζ hζ ↦ (hg_an ζ (hsub_op hζ.1)).differentiableAt)
      refine (h1d.const_smul (laurentMonomial β (Fin.tail z))).congr_fun fun k ↦ ?_
      rw [sub_zero, hcoeff_split k, smul_smul, laurentMonomial_apply, Fin.prod_univ_succ,
        Fin.cons_zero]
      simp_rw [Fin.cons_succ]; rw [mul_comm, laurentMonomial_apply]; rfl
    have hmap : Differentiable ℂ (fun y : Fin n → ℂ ↦ (Fin.cons (z 0) y : Fin (n + 1) → ℂ)) :=
      differentiable_pi.mpr fun i ↦ by
        cases i using Fin.cases with
        | zero => exact differentiable_const _
        | succ j => exact differentiable_apply j
    have hsub_tail :
        (univ.pi fun j ↦ closedBall (0 : ℂ) (r_hi j.succ) \ ball (0 : ℂ) (r_lo j.succ)) ⊆
          {y | Fin.cons (z 0) y ∈ V} := fun y hy ↦ hsub fun i _ ↦
      Fin.cases ⟨mem_closedBall_zero_iff.mpr (hz 0).2.le,
        fun h ↦ not_le_of_gt (hz 0).1 (mem_ball_zero_iff.mp h).le⟩ (fun j ↦ hy j trivial) i
    have hih := (ih (hVo.preimage hmap.continuous) (hf.comp hmap.differentiableOn fun _ hy ↦ hy)
      (fun j ↦ hlo j.succ) (fun j ↦ hlh j.succ) hsub_tail
      (fun j ↦ hr j.succ) (z := Fin.tail z) (fun j ↦ hz j.succ)).2
    dsimp only [Function.comp_def] at hih
    have hfull_sum : Summable (fun α : Fin (n + 1) → ℤ ↦
        laurentMonomial α z • cauchyLaurentCoeff f r α) := habs_sum.of_norm
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.consEquiv fun _ ↦ ℤ)
    have hprod_sum : HasSum (fun p : (Fin n → ℤ) × ℤ ↦
        laurentMonomial (Fin.cons p.2 p.1) z • cauchyLaurentCoeff f r (Fin.cons p.2 p.1))
        (∑' α, laurentMonomial α z • cauchyLaurentCoeff f r α) :=
      (e.hasSum_iff (f := fun α ↦ laurentMonomial α z • cauchyLaurentCoeff f r α)).mpr
        hfull_sum.hasSum
    have hfz : (∑' α, laurentMonomial α z • cauchyLaurentCoeff f r α) = f z := by
      simpa only [Fin.cons_self_tail] using (hprod_sum.prod_fiberwise fun β ↦ hfiber β).unique hih
    exact hfz ▸ hfull_sum.hasSum

private lemma hasSum_and_summable_cauchyLaurentCoeff_of_isReinhardt {n : ℕ}
    {U : Set (Fin n → ℂ)} (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : Fin n → ℂ} (hz : z ∈ puncturedReinhardt U) :
    Summable (fun α : Fin n → ℤ ↦ ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖) ∧
      HasSum (fun α : Fin n → ℤ ↦ laurentMonomial α z • cauchyLaurentCoeff f r α) (f z) := by
  let x₀ : Fin n → ℝ := fun i ↦ Real.log ‖z i‖
  have hx₀ : x₀ ∈ logProfile U := mem_logProfile_iff.mpr ((isReinhardt_iff.mp hUr) hz.1 fun i ↦
    by simp [x₀, Real.exp_log (norm_pos_iff.mpr (hz.2 i))])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_logProfile hUo) x₀ hx₀
  let r_lo : Fin n → ℝ := fun i ↦ Real.exp (x₀ i - ε / 2)
  let r_hi : Fin n → ℝ := fun i ↦ Real.exp (x₀ i + ε / 2)
  let r_z : Fin n → ℝ := fun i ↦ ‖z i‖
  have hlo (i : Fin n) : 0 < r_lo i := Real.exp_pos _
  have hsub : (univ.pi fun i ↦ closedBall (0 : ℂ) (r_hi i) \ ball (0 : ℂ) (r_lo i)) ⊆
      puncturedReinhardt U := fun w hw ↦ by
    have hw_pos (i : Fin n) : 0 < ‖w i‖ :=
      (hlo i).trans_le (le_of_not_gt (mt mem_ball_zero_iff.mpr (hw i trivial).2))
    let xw : Fin n → ℝ := fun i ↦ Real.log ‖w i‖
    have hxw : xw ∈ ball x₀ ε := by
      rw [ball_pi x₀ hε]; intro i _
      have h1 : x₀ i - ε / 2 ≤ Real.log ‖w i‖ := Real.exp_le_exp.mp (by
        simpa [Real.exp_log (hw_pos i)] using
          le_of_not_gt (mt mem_ball_zero_iff.mpr (hw i trivial).2))
      have h2 : Real.log ‖w i‖ ≤ x₀ i + ε / 2 := Real.exp_le_exp.mp (by
        simpa [Real.exp_log (hw_pos i)] using mem_closedBall_zero_iff.mp (hw i trivial).1)
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact ⟨(isReinhardt_iff.mp hUr) (mem_logProfile_iff.mp (hball hxw))
      fun i ↦ by simp [xw, Real.exp_log (hw_pos i)], fun i ↦ norm_pos_iff.mp (hw_pos i)⟩
  have hzin (i : Fin n) : r_lo i < ‖z i‖ ∧ ‖z i‖ < r_hi i := by
    have hz_pos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz.2 i)
    exact ⟨calc Real.exp (x₀ i - ε / 2) < Real.exp (x₀ i) := Real.exp_lt_exp.mpr (by linarith)
        _ = ‖z i‖ := Real.exp_log hz_pos,
      calc ‖z i‖ = Real.exp (x₀ i) := (Real.exp_log hz_pos).symm
        _ < Real.exp (x₀ i + ε / 2) := Real.exp_lt_exp.mpr (by linarith)⟩
  have hpoly := hasSum_and_summable_polyannulus n (isOpen_puncturedReinhardt hUo) hf hlo
    (fun i ↦ Real.exp_lt_exp.mpr (by linarith)) hsub
    (fun i ↦ ⟨(hzin i).1.le, (hzin i).2.le⟩) hzin
  have hz_mem_U : (fun i ↦ (r_z i : ℂ)) ∈ U := (isReinhardt_iff.mp hUr) hz.1 fun i ↦ by simp [r_z]
  have hcoeff (α : Fin n → ℤ) : cauchyLaurentCoeff f r_z α = cauchyLaurentCoeff f r α :=
    cauchyLaurentCoeff_eq_of_isReinhardt hUo hUc hUr hf (fun i ↦ norm_pos_iff.mpr (hz.2 i)) hr
      hz_mem_U hUr_mem α
  exact ⟨hpoly.1.congr fun α ↦ by rw [hcoeff α], hpoly.2.congr_fun fun α ↦ by rw [hcoeff α]⟩

/-- **Global unconditional Laurent expansion on punctured connected open Reinhardt domains.**
If `U ⊆ Fin n → ℂ` is open, preconnected, and Reinhardt, `f` is complex differentiable on
`puncturedReinhardt U`, and `r : Fin n → ℝ` has positive entries with `(fun i ↦ (r i : ℂ)) ∈ U`,
then `∑' α, laurentMonomial α z • cauchyLaurentCoeff f r α = f z` for every
`z ∈ puncturedReinhardt U`. -/
theorem hasSum_cauchyLaurentCoeff_of_isReinhardt {n : ℕ} {U : Set (Fin n → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : Fin n → ℂ} (hz : z ∈ puncturedReinhardt U) :
    HasSum (fun α : Fin n → ℤ ↦ laurentMonomial α z • cauchyLaurentCoeff f r α) (f z) :=
  (hasSum_and_summable_cauchyLaurentCoeff_of_isReinhardt hUo hUc hUr hf hr hUr_mem hz).2

/-- Absolute convergence of the global Laurent expansion on punctured connected open Reinhardt
domains in `Fin n → ℂ`. -/
theorem summable_norm_cauchyLaurentCoeff_of_isReinhardt {n : ℕ} {U : Set (Fin n → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : Fin n → ℂ} (hz : z ∈ puncturedReinhardt U) :
    Summable fun α : Fin n → ℤ ↦ ‖laurentMonomial α z • cauchyLaurentCoeff f r α‖ :=
  (hasSum_and_summable_cauchyLaurentCoeff_of_isReinhardt hUo hUc hUr hf hr hUr_mem hz).1

end CompleteLaurent

section GeneralReinhardtLaurent

variable {ι : Type*} [Fintype ι]

/-- Multivariate Cauchy–Laurent coefficient on an arbitrary finite coordinate type `ι`, defined
by transporting `cauchyLaurentCoeff` along `Fintype.equivFin ι`. -/
noncomputable def reinhardtLaurentCoeff (f : (ι → ℂ) → E) (r : ι → ℝ) (α : ι → ℤ) : E :=
  cauchyLaurentCoeff (fun y : Fin (Fintype.card ι) → ℂ ↦ f (y ∘ Fintype.equivFin ι))
    (r ∘ (Fintype.equivFin ι).symm) (α ∘ (Fintype.equivFin ι).symm)

/-- Definitional unfolding of `Complex.reinhardtLaurentCoeff`. -/
theorem reinhardtLaurentCoeff_def (f : (ι → ℂ) → E) (r : ι → ℝ) (α : ι → ℤ) :
    reinhardtLaurentCoeff f r α =
      cauchyLaurentCoeff (fun y : Fin (Fintype.card ι) → ℂ ↦ f (y ∘ Fintype.equivFin ι))
        (r ∘ (Fintype.equivFin ι).symm) (α ∘ (Fintype.equivFin ι).symm) := by
  rw [reinhardtLaurentCoeff]

private lemma reinhardt_transport_props {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hUr : IsReinhardt U) {f : (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f (puncturedReinhardt U)) :
    let h_pi := Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) (Fintype.equivFin ι)
    IsOpen (h_pi '' U) ∧ IsPreconnected (h_pi '' U) ∧ IsReinhardt (h_pi '' U) ∧
      DifferentiableOn ℂ (fun y ↦ f (y ∘ Fintype.equivFin ι)) (puncturedReinhardt (h_pi '' U)) := by
  let eqv := Fintype.equivFin ι
  let h_pi : (ι → ℂ) ≃ₜ (Fin (Fintype.card ι) → ℂ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) eqv
  refine ⟨h_pi.isOpen_image.mpr hUo, hUc.image h_pi h_pi.continuous.continuousOn, ?_, ?_⟩
  · rw [isReinhardt_iff] at hUr ⊢
    rintro y₁ y₂ ⟨z₁, hz₁, rfl⟩ hy
    refine ⟨h_pi.symm y₂, hUr hz₁ fun i ↦ ?_, h_pi.apply_symm_apply y₂⟩
    exact (hy (eqv i)).trans (by rw [Homeomorph.piCongrLeft_apply_apply])
  · let L : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (ι → ℂ) :=
      (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) eqv).symm
    change DifferentiableOn ℂ (fun y ↦ f (L y)) (puncturedReinhardt (h_pi '' U))
    refine hf.comp L.differentiable.differentiableOn fun y ⟨⟨z, hz, hzy⟩, hyne⟩ ↦ ⟨?_, fun i ↦ ?_⟩
    · have hzy' : L y = z := by
        rw [← hzy]; ext i; exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ ℂ) eqv z i
      simpa [hzy'] using hz
    · exact hyne (eqv i)

variable [CompleteSpace E]

/-- Radius invariance of `reinhardtLaurentCoeff` on connected open Reinhardt domains in
`ι → ℂ`. -/
theorem reinhardtLaurentCoeff_eq_of_isReinhardt {U : Set (ι → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r₁ r₂ : ι → ℝ} (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hU₁ : (fun i ↦ (r₁ i : ℂ)) ∈ U) (hU₂ : (fun i ↦ (r₂ i : ℂ)) ∈ U) (α : ι → ℤ) :
    reinhardtLaurentCoeff f r₁ α = reinhardtLaurentCoeff f r₂ α := by
  let eqv := Fintype.equivFin ι
  let h_pi : (ι → ℂ) ≃ₜ (Fin (Fintype.card ι) → ℂ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) eqv
  have h_apply (x : ι → ℂ) (j) : h_pi x j = x (eqv.symm j) := by
    conv_lhs => rw [← eqv.apply_symm_apply j]
    exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ ℂ) eqv x (eqv.symm j)
  obtain ⟨hU'o, hU'c, hU'r, hf'⟩ := reinhardt_transport_props hUo hUc hUr hf
  rw [reinhardtLaurentCoeff_def, reinhardtLaurentCoeff_def]
  exact cauchyLaurentCoeff_eq_of_isReinhardt hU'o hU'c hU'r hf' (fun j ↦ hr₁ _) (fun j ↦ hr₂ _)
    ⟨fun i ↦ (r₁ i : ℂ), hU₁, funext fun j ↦ h_apply _ j⟩
    ⟨fun i ↦ (r₂ i : ℂ), hU₂, funext fun j ↦ h_apply _ j⟩ _

private lemma hasSum_and_summable_reinhardtLaurentCoeff_of_isReinhardt {U : Set (ι → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : ι → ℂ} (hz : z ∈ puncturedReinhardt U) :
    Summable (fun α : ι → ℤ ↦ ‖laurentMonomial α z • reinhardtLaurentCoeff f r α‖) ∧
      HasSum (fun α : ι → ℤ ↦ laurentMonomial α z • reinhardtLaurentCoeff f r α) (f z) := by
  let eqv := Fintype.equivFin ι
  let h_pi : (ι → ℂ) ≃ₜ (Fin (Fintype.card ι) → ℂ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) eqv
  have h_apply (x : ι → ℂ) (j) : h_pi x j = x (eqv.symm j) := by
    conv_lhs => rw [← eqv.apply_symm_apply j]
    exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ ℂ) eqv x (eqv.symm j)
  obtain ⟨hU'o, hU'c, hU'r, hf'⟩ := reinhardt_transport_props hUo hUc hUr hf
  have hz' : h_pi z ∈ puncturedReinhardt (h_pi '' U) :=
    ⟨⟨z, hz.1, rfl⟩, fun j ↦ by rw [h_apply]; exact hz.2 (eqv.symm j)⟩
  have hpoly := hasSum_and_summable_cauchyLaurentCoeff_of_isReinhardt hU'o hU'c hU'r hf'
    (fun j ↦ hr _) ⟨fun i ↦ (r i : ℂ), hUr_mem, funext fun j ↦ h_apply _ j⟩ hz'
  have heq_z : (h_pi z) ∘ eqv = z := funext fun i ↦ by
    change h_pi z (eqv i) = z i; rw [Homeomorph.piCongrLeft_apply_apply]
  rw [heq_z] at hpoly
  let e_idx : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) := Equiv.piCongrLeft' (fun _ ↦ ℤ) eqv
  have hterm (α : ι → ℤ) :
      laurentMonomial (e_idx α) (h_pi z) •
          cauchyLaurentCoeff (fun y ↦ f (y ∘ eqv)) (r ∘ eqv.symm) (e_idx α) =
        laurentMonomial α z • reinhardtLaurentCoeff f r α := by
    rw [reinhardtLaurentCoeff_def, laurentMonomial_apply, laurentMonomial_apply]
    congr 1; refine (Fintype.prod_equiv eqv (fun i ↦ z i ^ α i)
      (fun j ↦ h_pi z j ^ e_idx α j) fun i ↦ ?_).symm
    change z i ^ α i = (h_pi z (eqv i)) ^ (e_idx α (eqv i))
    rw [Homeomorph.piCongrLeft_apply_apply, show e_idx α (eqv i) = α (eqv.symm (eqv i)) from rfl,
      eqv.symm_apply_apply]
  refine ⟨((e_idx.summable_iff (f := fun γ ↦ ‖laurentMonomial γ (h_pi z) •
      cauchyLaurentCoeff (fun y ↦ f (y ∘ eqv)) (r ∘ eqv.symm) γ‖)).mpr
      hpoly.1).congr fun α ↦ congrArg norm (hterm α),
    ((e_idx.hasSum_iff (f := fun γ ↦ laurentMonomial γ (h_pi z) •
      cauchyLaurentCoeff (fun y ↦ f (y ∘ eqv)) (r ∘ eqv.symm) γ)).mpr
      hpoly.2).congr_fun (fun α ↦ (hterm α).symm)⟩

/-- Global unconditional Laurent expansion on punctured connected open Reinhardt domains in
`ι → ℂ`. -/
theorem hasSum_reinhardtLaurentCoeff_of_isReinhardt {U : Set (ι → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : ι → ℂ} (hz : z ∈ puncturedReinhardt U) :
    HasSum (fun α : ι → ℤ ↦ laurentMonomial α z • reinhardtLaurentCoeff f r α) (f z) :=
  (hasSum_and_summable_reinhardtLaurentCoeff_of_isReinhardt hUo hUc hUr hf hr hUr_mem hz).2

/-- Absolute convergence of the global Laurent expansion on punctured connected open Reinhardt
domains in `ι → ℂ`. -/
theorem summable_norm_reinhardtLaurentCoeff_of_isReinhardt {U : Set (ι → ℂ)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUr : IsReinhardt U)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedReinhardt U))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hUr_mem : (fun i ↦ (r i : ℂ)) ∈ U)
    {z : ι → ℂ} (hz : z ∈ puncturedReinhardt U) :
    Summable fun α : ι → ℤ ↦ ‖laurentMonomial α z • reinhardtLaurentCoeff f r α‖ :=
  (hasSum_and_summable_reinhardtLaurentCoeff_of_isReinhardt hUo hUc hUr hf hr hUr_mem hz).1

/-- Coefficient uniqueness on a torus in `ι → ℂ`: if `∑_{α} laurentMonomial α z • c α = f z` on
`∏ i, sphere 0 (r i)` (`r i > 0`) with `Summable (fun α ↦ (∏ i, r i ^ α i) * ‖c α‖)`, then
`reinhardtLaurentCoeff f r β = c β`. -/
theorem reinhardtLaurentCoeff_eq_of_hasSum_torus {f : (ι → ℂ) → E}
    {c : (ι → ℤ) → E} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hs : ∀ z ∈ univ.pi fun i ↦ sphere (0 : ℂ) (r i),
      HasSum (fun α ↦ laurentMonomial α z • c α) (f z))
    (hnorm : Summable fun α : ι → ℤ ↦ (∏ i, r i ^ α i) * ‖c α‖) (β : ι → ℤ) :
    reinhardtLaurentCoeff f r β = c β := by
  let eqv := Fintype.equivFin ι
  let e_idx : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) := Equiv.piCongrLeft' (fun _ ↦ ℤ) eqv
  rw [reinhardtLaurentCoeff_def]
  have h := cauchyLaurentCoeff_eq_of_hasSum_torus
    (f := fun y ↦ f (y ∘ eqv)) (c := c ∘ e_idx.symm) (r := r ∘ eqv.symm)
    (fun j ↦ hr _) (fun y hy ↦ ?_) ?_ (e_idx β)
  · have h_inv : e_idx.symm (e_idx β) = β := e_idx.symm_apply_apply β
    have h_app : e_idx β = β ∘ eqv.symm := rfl
    rw [Function.comp_apply, h_inv, h_app] at h; exact h
  · have hy' : (y ∘ eqv) ∈ univ.pi fun i ↦ sphere (0 : ℂ) (r i) := fun i _ ↦ by
      simpa using hy (eqv i) trivial
    refine (e_idx.hasSum_iff (f := fun γ ↦ laurentMonomial γ y •
        (c ∘ e_idx.symm) γ)).mp ((hs (y ∘ eqv) hy').congr_fun fun α ↦ ?_)
    dsimp only [Function.comp_apply]; rw [e_idx.symm_apply_apply, laurentMonomial_apply,
      laurentMonomial_apply]
    congr 1; refine (Fintype.prod_equiv eqv (fun i ↦ (y ∘ eqv) i ^ α i)
      (fun j ↦ y j ^ e_idx α j) fun i ↦ ?_).symm
    change y (eqv i) ^ α i = y (eqv i) ^ (e_idx α (eqv i))
    rw [show e_idx α (eqv i) = α (eqv.symm (eqv i)) from rfl, eqv.symm_apply_apply]
  · refine (e_idx.summable_iff (f := fun γ ↦ (∏ j, (r ∘ eqv.symm) j ^ γ j) *
        ‖(c ∘ e_idx.symm) γ‖)).mp (hnorm.congr fun α ↦ ?_)
    dsimp only [Function.comp_apply]; rw [e_idx.symm_apply_apply]
    congr 1; refine Fintype.prod_equiv eqv (fun i ↦ r i ^ α i)
      (fun j ↦ (r ∘ eqv.symm) j ^ e_idx α j) fun i ↦ ?_
    change r i ^ α i = r (eqv.symm (eqv i)) ^ (e_idx α (eqv i))
    rw [show e_idx α (eqv i) = α (eqv.symm (eqv i)) from rfl, eqv.symm_apply_apply]

end GeneralReinhardtLaurent

end CauchyLaurent

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive and negative witness for `puncturedReinhardt`: on any nonempty finite product
`ι → ℂ`, `puncturedReinhardt (ball 0 1)` is nonempty while `0` lies in `ball 0 1` yet outside
`puncturedReinhardt (ball 0 1)`. -/
theorem exists_mem_and_not_mem_puncturedReinhardt_ball {ι : Type*} [Fintype ι] [Nonempty ι] :
    (puncturedReinhardt (ball (0 : ι → ℂ) 1)).Nonempty ∧
      (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) 1 ∧ (0 : ι → ℂ) ∉ puncturedReinhardt (ball (0 : ι → ℂ) 1) := by
  refine ⟨⟨fun _ ↦ (1 / 2 : ℂ), ⟨?_, fun _ ↦ by norm_num⟩⟩, mem_ball_self zero_lt_one, fun h ↦ ?_⟩
  · rw [ball_pi 0 zero_lt_one]
    intro _ _
    simp only [Pi.zero_apply, mem_ball_zero_iff, norm_div, norm_one, norm_ofNat]
    norm_num
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact h.2 i rfl

/-- Laurent separation witness on `Fin (n + 1) → ℂ`: `cauchyLaurentCoeff` recovers `1` at the
negative multi-index `fun _ ↦ -1` and `0` at multi-index `0` on the polycircle of radius `1 / 2`. -/
theorem cauchyLaurentCoeff_neg_one_witness (n : ℕ) :
    cauchyLaurentCoeff (fun z : Fin (n + 1) → ℂ ↦ laurentMonomial (fun _ ↦ (-1 : ℤ)) z)
        (fun _ ↦ 1 / 2) (fun _ ↦ -1) = (1 : ℂ) ∧
      cauchyLaurentCoeff (fun z : Fin (n + 1) → ℂ ↦ laurentMonomial (fun _ ↦ (-1 : ℤ)) z)
        (fun _ ↦ 1 / 2) 0 = (0 : ℂ) := by
  have hr : ∀ j : Fin (n + 1), (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have h1 := cauchyLaurentCoeff_laurentMonomial hr (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (-1 : ℤ)) (1 : ℂ)
  have h0 := cauchyLaurentCoeff_laurentMonomial hr (fun _ ↦ (-1 : ℤ)) (0 : Fin (n + 1) → ℤ) (1 : ℂ)
  have hne : (fun _ : Fin (n + 1) ↦ (-1 : ℤ)) ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp at this
  exact ⟨by simpa using h1, by simpa [hne] using h0⟩

end Witnesses

end Complex
