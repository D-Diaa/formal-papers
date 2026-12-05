module

public import PaperLib.Analysis.Fourier.GelfandShilov.WeylShift

import PaperLib.Analysis.Fourier.GelfandShilov.Basic
import PaperLib.Analysis.Fourier.GelfandShilov.TrigSublevel
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.AtkinsonRecurrence
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Collinear Phase-Space Independence and the Three-Point HRT Theorem on $L^2(\mathbb{R})$

This module proves two unconditional linear independence theorems for symmetric Heisenberg–Weyl
shifts $(\rho(x, \omega) f)(t) = e^{2\pi i \omega (t - x / 2)} f(t - x)$ of an arbitrary nonzero
window $f \in L^2(\mathbb{R}, \mathbb{C})$:

1. **Collinear phase-space linear independence**: for any injective family $z : \iota \to
   \mathbb{R} \times \mathbb{R}$ (finite or infinite) lying on a single affine line in
   $\mathbb{R}^2$ and any nonzero $f \in L^2(\mathbb{R}, \mathbb{C})$, the family
   $\{\rho(z_i) f\}_{i \in \iota}$ is linearly independent over $\mathbb{C}$.
2. **Heil–Ramanathan–Topiwala three-point theorem**: for any finite index type $\iota$ with
   $|\iota| \le 3$, any injective map $z : \iota \to \mathbb{R} \times \mathbb{R}$, and any nonzero
   $f \in L^2(\mathbb{R}, \mathbb{C})$, the family $\{\rho(z_i) f\}_{i \in \iota}$ is linearly
   independent over $\mathbb{C}$.

When three phase-space points are non-collinear, metaplectic normalization reduces a hypothetical
three-term linear relation to a shift-modulation cocycle $g(t - 1) = (a + b e^{2\pi i \delta t})
g(t)$ with $\delta \ne 0$ and $a, b \in \mathbb{C}^\times$. Rational $\delta$ is ruled out by
periodic block iteration, while irrational $\delta$ is ruled out on the unit additive circle
$\mathbb{R} / \mathbb{Z}$ by combining Birkhoff's pointwise ergodic theorem (when the logarithmic
cocycle mean $\mu_0$ satisfies $\mu_0 > 0$ or $\mu_0 < 0$) with Atkinson's zero-mean cocycle
recurrence theorem (when $\mu_0 = 0$).

## Main declarations

- Affine collinearity (`PaperLib.Gabor`): `IsCollinearFamily`, `isCollinearFamily_def`,
  `isCollinearFamily_iff`, `IsCollinearFamily.comp`, `isCollinearFamily_equiv_iff`,
  `isCollinearFamily_add_const_iff`, `isCollinearFamily_of_fst_eq`, `isCollinearFamily_of_snd_eq`,
  `isCollinearFamily_of_card_le_two`, `isCollinearFamily_fin_three_iff`.
- Collinear Gabor linear independence (`PaperLib.Gabor`): `linearIndependent_weylShiftLp_collinear`,
  `linearIndependent_timeFreqShiftLp_collinear`, `linearIndependent_weylShiftLp_finset_collinear`,
  `linearIndependent_weylShiftFun_collinear`, `linearIndependent_timeFreqShiftFun_collinear`.
- Heil–Ramanathan–Topiwala three-point theorem (`PaperLib.Gabor`):
  `linearIndependent_weylShiftLp_of_card_le_three`,
  `linearIndependent_timeFreqShiftLp_of_card_le_three`,
  `linearIndependent_weylShiftLp_finset_of_card_le_three`,
  `linearIndependent_timeFreqShiftLp_finset_of_card_le_three`,
  `linearIndependent_weylShiftLp_triple`, `linearIndependent_weylShiftFun_of_card_le_three`,
  `linearIndependent_timeFreqShiftFun_of_card_le_three`,
  `linearIndependent_weylShiftFun_finset_of_card_le_three`.
- Benchmarks & sharpness witnesses (`PaperLib.Gabor`):
  `not_isCollinearFamily_sqrt_two_triple`,
  `linearIndependent_weylShiftFun_exp_neg_sq_sqrt_two_triple`,
  `linearIndependent_weylShiftLp_indicator_Ico_sqrt_two_triple`,
  `linearIndependent_weylShiftFun_exp_neg_sq_nat_ray`,
  `not_linearIndependent_weylShiftLp_sqrt_two_triple_zero`,
  `not_linearIndependent_timeFreqShiftLp_zero`,
  `not_linearIndependent_timeFreqShiftLp_of_not_injective`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal

namespace PaperLib.Gabor

/-! ### Collinear phase-space families and symplectic triangle determinant -/

/-- An indexed family of phase-space points `z : ι → ℝ × ℝ` is collinear if every `z i` lies on a
single affine line `z₀ + ℝ • v` in `ℝ × ℝ`. -/
def IsCollinearFamily {ι : Type*} (z : ι → ℝ × ℝ) : Prop :=
  ∃ z₀ v : ℝ × ℝ, ∀ i, ∃ t : ℝ, z i = z₀ + t • v

theorem isCollinearFamily_def {ι : Type*} (z : ι → ℝ × ℝ) :
    IsCollinearFamily z = (∃ z₀ v : ℝ × ℝ, ∀ i, ∃ t : ℝ, z i = z₀ + t • v) := by rfl

@[grind =]
theorem isCollinearFamily_iff {ι : Type*} {z : ι → ℝ × ℝ} :
    IsCollinearFamily z ↔ ∃ z₀ v : ℝ × ℝ, ∀ i, ∃ t : ℝ, z i = z₀ + t • v := by rfl

/-- Precomposing a collinear family with any map of indices preserves collinearity. -/
theorem IsCollinearFamily.comp {ι κ : Type*} {z : ι → ℝ × ℝ} (h : IsCollinearFamily z)
    (e : κ → ι) : IsCollinearFamily (fun k ↦ z (e k)) := by
  obtain ⟨z₀, v, hz⟩ := h; exact ⟨z₀, v, fun k ↦ hz (e k)⟩

/-- Reindexing along an equivalence preserves `IsCollinearFamily`. -/
theorem isCollinearFamily_equiv_iff {ι κ : Type*} (e : κ ≃ ι) (z : ι → ℝ × ℝ) :
    IsCollinearFamily (fun k ↦ z (e k)) ↔ IsCollinearFamily z :=
  ⟨fun h ↦ by simpa using h.comp e.symm, fun h ↦ h.comp e⟩

/-- Phase-space translation invariance of `IsCollinearFamily`. -/
theorem isCollinearFamily_add_const_iff {ι : Type*} (w : ℝ × ℝ) (z : ι → ℝ × ℝ) :
    IsCollinearFamily (fun i ↦ w + z i) ↔ IsCollinearFamily z := by
  refine ⟨fun ⟨z₀, v, hz⟩ ↦ ⟨z₀ - w, v, fun i ↦ ?_⟩, fun ⟨z₀, v, hz⟩ ↦ ⟨w + z₀, v, fun i ↦ ?_⟩⟩
  · obtain ⟨t, ht⟩ := hz i
    refine ⟨t, Prod.ext ?_ ?_⟩
    · have h1 := congrArg Prod.fst ht
      simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢; linarith
    · have h2 := congrArg Prod.snd ht
      simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢; linarith
  · obtain ⟨t, ht⟩ := hz i
    exact ⟨t, by dsimp only; rw [ht, add_assoc]⟩

/-- Any family of phase-space points sharing a common time coordinate `x₀` is collinear. -/
theorem isCollinearFamily_of_fst_eq {ι : Type*} {z : ι → ℝ × ℝ} {x₀ : ℝ}
    (hx : ∀ i, (z i).1 = x₀) : IsCollinearFamily z :=
  ⟨(x₀, 0), (0, 1), fun i ↦ ⟨(z i).2, Prod.ext (by simp [hx i]) (by simp)⟩⟩

/-- Any family of phase-space points sharing a common frequency coordinate `ω₀` is collinear. -/
theorem isCollinearFamily_of_snd_eq {ι : Type*} {z : ι → ℝ × ℝ} {ω₀ : ℝ}
    (hω : ∀ i, (z i).2 = ω₀) : IsCollinearFamily z :=
  ⟨(0, ω₀), (1, 0), fun i ↦ ⟨(z i).1, Prod.ext (by simp) (by simp [hω i])⟩⟩

/-- Any family of at most two phase-space points is collinear. -/
theorem isCollinearFamily_of_card_le_two {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 2)
    (z : ι → ℝ × ℝ) : IsCollinearFamily z := by
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · exact ⟨0, 0, fun i ↦ False.elim (isEmptyElim i)⟩
  · obtain ⟨i₀⟩ := hne
    rcases le_or_gt (Fintype.card ι) 1 with hle1 | hgt1
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact ⟨z i₀, 0, fun i ↦ ⟨0, by rw [Subsingleton.elim i i₀]; simp⟩⟩
    · have hcard2 : Fintype.card ι = 2 := by omega
      let e : Fin 2 ≃ ι := (Fintype.equivOfCardEq (by simp [hcard2])).symm
      rw [← isCollinearFamily_equiv_iff e]
      refine ⟨z (e 0), z (e 1) - z (e 0), fun k ↦ ?_⟩
      fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- Three phase-space points `z : Fin 3 → ℝ × ℝ` are collinear if and only if their symplectic
triangle determinant `symplecticForm (z 1 - z 0) (z 2 - z 0)` vanishes. -/
theorem isCollinearFamily_fin_three_iff (z : Fin 3 → ℝ × ℝ) :
    IsCollinearFamily z ↔ symplecticForm (z 1 - z 0) (z 2 - z 0) = 0 := by
  constructor
  · rintro ⟨z₀, v, hz⟩
    obtain ⟨t₀, ht₀⟩ := hz 0; obtain ⟨t₁, ht₁⟩ := hz 1; obtain ⟨t₂, ht₂⟩ := hz 2
    have h10 : z 1 - z 0 = (t₁ - t₀) • v := by rw [ht₁, ht₀, add_sub_add_left_eq_sub, ← sub_smul]
    have h20 : z 2 - z 0 = (t₂ - t₀) • v := by rw [ht₂, ht₀, add_sub_add_left_eq_sub, ← sub_smul]
    rw [h10, h20, symplecticForm_smul_left, symplecticForm_smul_right, symplecticForm_self,
      mul_zero, mul_zero]
  · intro hsymp
    by_cases h10 : z 1 - z 0 = 0
    · refine ⟨z 0, z 2 - z 0, fun i ↦ ?_⟩
      fin_cases i
      exacts [⟨0, by simp⟩, ⟨0, by simp [sub_eq_zero.mp h10]⟩, ⟨1, by simp⟩]
    · obtain ⟨t₂, ht₂⟩ := (symplecticForm_eq_zero_iff h10).mp hsymp
      refine ⟨z 0, z 1 - z 0, fun i ↦ ?_⟩
      fin_cases i
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨t₂, eq_add_of_sub_eq' ht₂⟩]

/-! ### Collinear phase-space linear independence -/

private lemma coeFn_sum_smul_weylShiftLp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (z : ι → ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ i ∈ s, c i • weylShiftLp (z i) f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ∑ i ∈ s, c i * weylShiftFun (z i) f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • weylShiftLp (z a) f)
          (∑ i ∈ s, c i • weylShiftLp (z i) f),
        Lp.coeFn_smul (c a) (weylShiftLp (z a) f),
        coeFn_weylShiftLp (z a) f, ih] with t hadd hsmul hw hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
      rw [hadd, hsmul, hw, hs]

private lemma linearIndependent_linearIsometryEquiv_iff' {ι M N : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    (U : M ≃ₗᵢ[ℂ] N) (v : ι → M) :
    LinearIndependent ℂ (fun i ↦ U (v i)) ↔ LinearIndependent ℂ v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine ⟨fun h s g hsum i hi ↦ h s g ?_ i hi, fun h s g hsum i hi ↦ h s g ?_ i hi⟩
  · rw [← map_zero U, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_smul U (g j) (v j)).symm
  · apply U.injective; rw [map_zero, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul U (g j) (v j)

private lemma linearIndependent_weylShiftLp_pure_mod {m : ℕ} {ω : Fin m → ℝ}
    (hω : Function.Injective ω) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (fun j : Fin m ↦ weylShiftLp (0, ω j) g) := by
  rw [Fintype.linearIndependent_iff]; intro d hsum; by_contra! hd_ne
  have hae_sum : ∀ᵐ t ∂volume, trigPoly d ω t * (g : ℝ → ℂ) t = 0 := by
    have hcoe := coeFn_sum_smul_weylShiftLp Finset.univ d (fun j ↦ (0, ω j)) g
    rw [hsum] at hcoe
    filter_upwards [hcoe.symm.trans (Lp.coeFn_zero ℂ 2 volume)] with t ht
    have hmul : (∑ j : Fin m, d j * weylShiftFun (0, ω j) g t) =
        trigPoly d ω t * (g : ℝ → ℂ) t := by
      rw [trigPoly_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [weylShiftFun_apply]; simp only [Complex.ofReal_zero, zero_div, sub_zero, mul_assoc]
    exact hmul.symm.trans ht
  have hae_nz : ∀ᵐ t ∂volume, trigPoly d ω t ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using measure_trigPoly_eq_zero hω hd_ne
  have hg_zero : (⇑g : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hae_sum, hae_nz] with t hmul hnz
    exact (mul_eq_zero.mp hmul).resolve_left hnz
  exact hg (Lp.ext (hg_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-- **Collinear Phase-Space Linear Independence.** For every nonzero window `f ∈ L²(ℝ, ℂ)` and
every injective family `z : ι → ℝ × ℝ` (without any finiteness restriction on `ι`) lying on a
single affine line in `ℝ × ℝ`, the symmetric Weyl shifts `weylShiftLp (z i) f` are linearly
independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_collinear {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) (hcol : IsCollinearFamily z)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) := by
  obtain ⟨z₀, v, hz⟩ := hcol
  choose t ht using hz
  by_cases hv : v = 0
  · have : Subsingleton ι := ⟨fun i j ↦ hinj (by rw [ht i, ht j, hv, smul_zero, smul_zero])⟩
    exact linearIndependent_weylShiftLp_of_subsingleton z hf
  · have ht_inj : Function.Injective t := fun i j hij ↦
      hinj (by rw [ht i, ht j, hij])
    have heq : z = fun i ↦ z₀ + t i • v := funext ht
    rw [heq, linearIndependent_weylShiftLp_add_const_iff]
    obtain ⟨U, hU⟩ := exists_unitary_weylShiftLp_collinear hv
    rw [← linearIndependent_linearIsometryEquiv_iff' U]
    simp only [hU]
    have hUf : U f ≠ 0 := fun h0 ↦ hf (U.injective (h0.trans (map_zero U).symm))
    rw [linearIndependent_iff']
    intro s c hsum i₀ hi₀
    classical
    let e := (Fintype.equivFin s).symm
    have hlin := linearIndependent_weylShiftLp_pure_mod
      (ω := fun j ↦ t (e j).1) (ht_inj.comp (Subtype.val_injective.comp e.injective)) hUf
    have hsum_fin : ∑ j, c (e j).1 • weylShiftLp (0, t (e j).1) (U f) = 0 := by
      have h1 : ∑ j, c (e j).1 • weylShiftLp (0, t (e j).1) (U f) =
          ∑ x : s, c x.1 • weylShiftLp (0, t x.1) (U f) :=
        Equiv.sum_comp e (fun x : s ↦ c x.1 • weylShiftLp (0, t x.1) (U f))
      rw [h1, Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ c i • weylShiftLp (0, t i) (U f))]
      exact hsum
    simpa using Fintype.linearIndependent_iff.mp hlin (fun j ↦ c (e j).1) hsum_fin
      (e.symm ⟨i₀, hi₀⟩)

/-- Asymmetric time-frequency shift version of `linearIndependent_weylShiftLp_collinear`. -/
theorem linearIndependent_timeFreqShiftLp_collinear {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) (hcol : IsCollinearFamily z)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f) :=
  (linearIndependent_weylShiftLp_iff_timeFreqShiftLp z f).mp
    (linearIndependent_weylShiftLp_collinear hinj hcol hf)

/-- `Finset` version of `linearIndependent_weylShiftLp_collinear` for a finite collinear subset
`Λ ⊆ ℝ × ℝ`. -/
theorem linearIndependent_weylShiftLp_finset_collinear {Λ : Finset (ℝ × ℝ)}
    (hcol : IsCollinearFamily (fun z : Λ ↦ (z : ℝ × ℝ)))
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun z : Λ ↦ weylShiftLp (z : ℝ × ℝ) f) :=
  linearIndependent_weylShiftLp_collinear Subtype.val_injective hcol hf

/-- Pointwise collinear linear independence for any nonzero continuous square-integrable window
`g : ℝ → ℂ`. -/
theorem linearIndependent_weylShiftFun_collinear {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) (hcol : IsCollinearFamily z)
    {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume) (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) :=
  (linearIndependent_weylShiftLp_toLp_iff z hcont hg).mp
    (linearIndependent_weylShiftLp_collinear hinj hcol
      ((toLp_ne_zero_iff_ne_zero hcont hg).mpr hg0))

/-- Pointwise collinear linear independence for asymmetric `timeFreqShiftFun` shifts of any nonzero
continuous square-integrable window `g : ℝ → ℂ`. -/
theorem linearIndependent_timeFreqShiftFun_collinear {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) (hcol : IsCollinearFamily z)
    {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume) (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 g) :=
  (linearIndependent_weylShiftFun_iff_timeFreqShiftFun z g).mp
    (linearIndependent_weylShiftFun_collinear hinj hcol hcont hg hg0)

/-! ### Shift-modulation cocycles, `ℓ²(ℤ)` fiber decay, and ergodic analysis on `ℝ / ℤ` -/

private lemma iUnion_Ico_int_univ : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int_univ :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma ae_summable_norm_shift_sq {G : ℝ → ℂ} (hG_meas : Measurable G)
    (hG_lp : MemLp G 2 volume) :
    ∀ᵐ t : ℝ ∂volume, Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2) := by
  let f : ℝ → NNReal := fun x ↦ ‖G x‖₊ ^ 2
  let F : ℝ → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞)
  have hF_eq : ∀ x : ℝ, F x = ENNReal.ofReal (‖G x‖ ^ 2) := fun x ↦ by
    simp only [F, f, ENNReal.coe_pow, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      eNorm_eq_nnNorm]
  have hF_meas : Measurable F := by
    rw [show F = fun x ↦ ENNReal.ofReal (‖G x‖ ^ 2) from funext hF_eq]
    exact ENNReal.measurable_ofReal.comp ((hG_meas.norm).pow_const 2)
  have hF_int : ∫⁻ x : ℝ, F x ∂volume < ⊤ := by
    have hint : Integrable (fun x : ℝ ↦ ‖G x‖ ^ 2) volume := hG_lp.norm.integrable_sq
    simp_rw [hF_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  let S : ℝ → ℝ≥0∞ := fun t ↦ ∑' k : ℤ, F (t + (k : ℝ))
  have hS_meas : Measurable S :=
    Measurable.tsum fun k ↦ hF_meas.comp (measurable_id.add_const (k : ℝ))
  have hS_Ico : ∀ m : ℤ, ∫⁻ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), S t ∂volume < ⊤ := fun m ↦ by
    have htsum : ∫⁻ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), S t ∂volume =
        ∑' k : ℤ, ∫⁻ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), F (t + (k : ℝ)) ∂volume :=
      lintegral_tsum fun k ↦ (hF_meas.comp (measurable_id.add_const (k : ℝ))).aemeasurable
    have hterm : ∀ k : ℤ, ∫⁻ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), F (t + (k : ℝ)) ∂volume =
        ∫⁻ x in Set.Ico ((Equiv.addLeft m k : ℤ) : ℝ) (((Equiv.addLeft m k : ℤ) : ℝ) + 1),
          F x ∂volume := fun k ↦ by
      have hpre : (fun t : ℝ ↦ t + (k : ℝ)) ⁻¹'
          Set.Ico ((m + k : ℤ) : ℝ) (((m + k : ℤ) : ℝ) + 1) = Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
        ext t; simp only [mem_preimage, mem_Ico, Int.cast_add]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
      dsimp only [Equiv.coe_addLeft]
      rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) F]
    rw [htsum]; simp_rw [hterm]
    rw [(Equiv.addLeft m).tsum_eq
      (fun j : ℤ ↦ ∫⁻ x in Set.Ico (j : ℝ) ((j : ℝ) + 1), F x ∂volume),
      ← lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int_univ,
      iUnion_Ico_int_univ, setLIntegral_univ]
    exact hF_int
  have hae_fin : ∀ᵐ t : ℝ ∂volume, S t ≠ ⊤ := by
    rw [ae_iff]
    have hcov : {t : ℝ | ¬ S t ≠ ⊤} =
        ⋃ m : ℤ, {t : ℝ | S t = ⊤} ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
      ext t; simp only [mem_ofPred_eq, Classical.not_not, mem_iUnion, mem_inter_iff]
      exact ⟨fun ht ↦ ⟨⌊t⌋, ht, Int.floor_le t, Int.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcov]; refine measure_iUnion_null fun m ↦ ?_
    have hlt := ae_lt_top hS_meas (hS_Ico m).ne
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hlt
    simpa only [not_lt_top_iff] using hlt
  filter_upwards [hae_fin] with t ht
  simpa only [f, NNReal.coe_pow, coe_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht

private lemma norm_cocycle_sub_nat {G m : ℝ → ℂ} {t : ℝ}
    (hstep : ∀ k : ℤ, G (t - (k : ℝ) - 1) = m (t - (k : ℝ)) * G (t - (k : ℝ))) (n : ℕ) :
    ‖G (t - (n : ℝ))‖ = (∏ j ∈ Finset.range n, ‖m (t - (j : ℝ))‖) * ‖G t‖ := by
  have hval : G (t - (n : ℝ)) = (∏ j ∈ Finset.range n, m (t - (j : ℝ))) * G t := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show t - ((n + 1 : ℕ) : ℝ) = t - ((n : ℤ) : ℝ) - 1 by push_cast; ring,
          hstep (n : ℤ), Int.cast_natCast, ih, Finset.prod_range_succ]; ring
  rw [hval, norm_mul, norm_prod]

private lemma norm_cocycle_add_nat {G m : ℝ → ℂ} {t : ℝ}
    (hstep : ∀ k : ℤ, G (t - (k : ℝ) - 1) = m (t - (k : ℝ)) * G (t - (k : ℝ)))
    (hne : ∀ k : ℤ, m (t - (k : ℝ)) ≠ 0) (n : ℕ) :
    ‖G (t + (n : ℝ))‖ = (∏ j ∈ Finset.range n, (‖m (t + (j : ℝ) + 1)‖)⁻¹) * ‖G t‖ := by
  have hval : G (t + (n : ℝ)) = (∏ j ∈ Finset.range n, (m (t + (j : ℝ) + 1))⁻¹) * G t := by
    induction n with
    | zero => simp
    | succ n ih =>
        let k : ℤ := -((n : ℤ) + 1)
        have hk1 : t - (k : ℝ) - 1 = t + (n : ℝ) := by dsimp [k]; push_cast; ring
        have hk2 : t - (k : ℝ) = t + (n : ℝ) + 1 := by dsimp [k]; push_cast; ring
        have hrel := hstep k; rw [hk1, hk2] at hrel
        have hmnz : m (t + (n : ℝ) + 1) ≠ 0 := by simpa only [hk2] using hne k
        have hinv : G (t + ((n + 1 : ℕ) : ℝ)) = (m (t + (n : ℝ) + 1))⁻¹ * G (t + (n : ℝ)) := by
          rw [show t + ((n + 1 : ℕ) : ℝ) = t + (n : ℝ) + 1 by push_cast; ring]
          exact mul_left_cancel₀ hmnz (by rw [← mul_assoc, mul_inv_cancel₀ hmnz, one_mul, ← hrel])
        rw [hinv, ih, Finset.prod_range_succ]; ring
  rw [hval, norm_mul, norm_prod]; simp only [norm_inv]

private lemma not_strictMono_lower_bound_of_summable_sub {G : ℝ → ℂ} {t η : ℝ} (hη : 0 < η)
    (hsum : Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hge : ∀ k : ℕ, η ≤ ‖G (t - ((ψ k : ℕ) : ℝ))‖) : False := by
  have hsub : Summable (fun n : ℕ ↦ ‖G (t - (n : ℝ))‖ ^ 2) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
      fun _ _ h ↦ Nat.cast_injective (neg_injective h)
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] using
      hsum.comp_injective hinj
  have htend := hsub.tendsto_atTop_zero.comp hψ.tendsto_atTop
  linarith [sq_pos_of_pos hη, ge_of_tendsto' htend fun k ↦ pow_le_pow_left₀ hη.le (hge k) 2]

private lemma not_strictMono_lower_bound_of_summable_add {G : ℝ → ℂ} {t η : ℝ} (hη : 0 < η)
    (hsum : Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hge : ∀ k : ℕ, η ≤ ‖G (t + ((ψ k : ℕ) : ℝ))‖) : False := by
  have hadd : Summable (fun n : ℕ ↦ ‖G (t + (n : ℝ))‖ ^ 2) := by
    simpa only [Function.comp_def, Int.cast_natCast] using hsum.comp_injective Nat.cast_injective
  have htend := hadd.tendsto_atTop_zero.comp hψ.tendsto_atTop
  linarith [sq_pos_of_pos hη, ge_of_tendsto' htend fun k ↦ pow_le_pow_left₀ hη.le (hge k) 2]

/-! ### Rational and irrational frequency cases for the three-term normal form -/

private def cocycleMult (a b : ℂ) (δ t : ℝ) : ℂ :=
  a + b * Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ) * (t : ℂ))

private lemma contradiction_of_rational_cocycle {δ : ℝ} (hnot_irr : ¬ Irrational δ) {a b : ℂ}
    {G : ℝ → ℂ} {t : ℝ} (hGt : G t ≠ 0)
    (hstep : ∀ k : ℤ, G (t - (k : ℝ) - 1) = cocycleMult a b δ (t - (k : ℝ)) * G (t - (k : ℝ)))
    (hne : ∀ k : ℤ, cocycleMult a b δ (t - (k : ℝ)) ≠ 0)
    (hsum : Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2)) : False := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot_irr
  let N : ℕ := q.den; have hN_pos : 0 < N := q.pos
  have hδN : δ * (N : ℝ) = (q.num : ℝ) := by
    rw [hq, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
  have hm_per : ∀ (s : ℝ) (k : ℤ), cocycleMult a b δ (s + (k : ℝ) * (N : ℝ)) =
      cocycleMult a b δ s := fun s k ↦ by
    dsimp only [cocycleMult]; congr 2
    have hC : (δ : ℂ) * (N : ℂ) = (q.num : ℂ) := by exact_mod_cast hδN
    rw [show (2 * Real.pi * Complex.I * (δ : ℂ) * ((s + (k : ℝ) * (N : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * (δ : ℂ) * (s : ℂ) +
          ((k * q.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; linear_combination 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * hC,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let P : ℝ := ∏ j ∈ Finset.range N, ‖cocycleMult a b δ (t - (j : ℝ))‖
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (by simpa using hne j)
  have hprod_sub : ∀ k : ℕ,
      (∏ l ∈ Finset.range (k * N), ‖cocycleMult a b δ (t - (l : ℝ))‖) = P ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]; congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        let mk : ℤ := -(k : ℤ)
        rw [show t - ((k * N + j : ℕ) : ℝ) = (t - (j : ℝ)) + (mk : ℝ) * (N : ℝ) by
          dsimp [mk]; push_cast; ring, hm_per]
  have hblock_add : (∏ j ∈ Finset.range N, ‖cocycleMult a b δ (t + (j : ℝ) + 1)‖) = P := by
    dsimp only [P]
    rw [← Finset.prod_range_reflect (fun j ↦ ‖cocycleMult a b δ (t - (j : ℝ))‖) N]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hcast : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)), Nat.cast_sub hN_pos,
        Nat.cast_one]
    rw [show t + (j : ℝ) + 1 = (t - ((N - 1 - j : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) * (N : ℝ) by
      rw [hcast]; push_cast; ring, hm_per]
  have hprod_add : ∀ k : ℕ,
      (∏ l ∈ Finset.range (k * N), (‖cocycleMult a b δ (t + (l : ℝ) + 1)‖)⁻¹) = P⁻¹ ^ k :=
    fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
        have hblk_inv : (∏ j ∈ Finset.range N,
            (‖cocycleMult a b δ (t + ((k * N + j : ℕ) : ℝ) + 1)‖)⁻¹) = P⁻¹ := by
          rw [Finset.prod_inv_distrib, ← hblock_add]; congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show t + ((k * N + j : ℕ) : ℝ) + 1 = (t + (j : ℝ) + 1) + ((k : ℤ) : ℝ) * (N : ℝ) by
            push_cast; ring, hm_per]
        rw [hblk_inv]
  have hψ : StrictMono (fun k : ℕ ↦ k * N) := fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right hij hN_pos
  have hGt_pos : 0 < ‖G t‖ := norm_pos_iff.mpr hGt
  rcases le_or_gt 1 P with hP_ge | hP_lt
  · refine not_strictMono_lower_bound_of_summable_sub hGt_pos hsum hψ fun k ↦ ?_
    rw [norm_cocycle_sub_nat hstep (k * N), hprod_sub k]
    exact le_mul_of_one_le_left hGt_pos.le (one_le_pow₀ hP_ge)
  · refine not_strictMono_lower_bound_of_summable_add hGt_pos hsum hψ fun k ↦ ?_
    rw [norm_cocycle_add_nat hstep hne (k * N), hprod_add k]
    exact le_mul_of_one_le_left hGt_pos.le (one_le_pow₀ (one_le_inv₀ hP_pos |>.mpr hP_lt.le))

private def logModCocycleObs (a b : ℂ) (y : UnitAddCircle) : ℝ :=
  Real.log ‖a + b * ((AddCircle.toCircle y : Circle) : ℂ)‖

private lemma logModCocycleObs_coe (a b : ℂ) (x : ℝ) :
    logModCocycleObs a b (x : UnitAddCircle) = Real.log ‖cocycleMult a b 1 x‖ := by
  simp only [logModCocycleObs, cocycleMult, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.ofReal_one, mul_one]
  rw [show (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring]

private lemma logModCocycleObs_coe_mul (a b : ℂ) (δ t : ℝ) :
    logModCocycleObs a b (((δ * t : ℝ) : UnitAddCircle)) = Real.log ‖cocycleMult a b δ t‖ := by
  rw [logModCocycleObs_coe]; simp only [cocycleMult, Complex.ofReal_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 * (((δ * t : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ) * (t : ℂ) by push_cast; ring]

private lemma measurable_logModCocycleObs (a b : ℂ) : Measurable (logModCocycleObs a b) :=
  Real.measurable_log.comp (continuous_norm.comp
    (continuous_const.add
      (continuous_const.mul AddCircle.continuous_toCircle.subtype_val))).measurable

private lemma integrable_logModCocycleObs (a b : ℂ) :
    Integrable (logModCocycleObs a b) (volume : Measure UnitAddCircle) := by
  have hmp := UnitAddCircle.measurePreserving_mk 0
  rw [← hmp.integrable_comp (measurable_logModCocycleObs a b).aestronglyMeasurable]
  have heq : (logModCocycleObs a b ∘ ((↑) : ℝ → UnitAddCircle)) =
      fun x : ℝ ↦ Real.log ‖trigPoly ![a, b] ![0, 1] x‖ := by
    funext x; rw [Function.comp_apply, logModCocycleObs_coe, trigPoly_apply, Fin.sum_univ_two]
    simp only [cocycleMult, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_one]
  rw [heq]
  have hmero : MeromorphicOn (trigPoly ![a, b] ![0, 1]) (Set.uIcc 0 (0 + 1)) :=
    ((analyticOnNhd_trigPoly ![a, b] ![0, 1]).mono (Set.subset_univ _)).meromorphicOn
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 0 + 1)).mp
    hmero.intervalIntegrable_log_norm

private lemma ergodic_unitAddCircle_add_right {r : ℝ} (hr : Irrational r) :
    Ergodic (fun y : UnitAddCircle ↦ y + (r : UnitAddCircle)) volume :=
  AddCircle.ergodic_add_right.mpr
    (AddCircle.denseRange_zsmul_iff.mp (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)))

private lemma ae_real_of_ae_unitAddCircle {P : UnitAddCircle → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure UnitAddCircle), P y) :
    ∀ᵐ x : ℝ ∂volume, P (x : UnitAddCircle) := by
  rw [ae_iff]
  have hcov : {x : ℝ | ¬ P (x : UnitAddCircle)} =
      ⋃ k : ℤ, {x : ℝ | ¬ P (x : UnitAddCircle)} ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ioc]
    refine ⟨fun hx ↦ ⟨⌈x⌉ - 1, hx, ?_, ?_⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    · push_cast; linarith [Int.ceil_lt_add_one x]
    · push_cast; linarith [Int.le_ceil x]
  rw [hcov]; refine measure_iUnion_null fun k ↦ ?_
  have hk := (UnitAddCircle.measurePreserving_mk (k : ℝ)).quasiMeasurePreserving.ae hP
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hk

private lemma ae_mul_coe_unitAddCircle {δ : ℝ} (hδ : δ ≠ 0) {P : UnitAddCircle → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure UnitAddCircle), P y) :
    ∀ᵐ t : ℝ ∂volume, P (((δ * t : ℝ) : UnitAddCircle)) := by
  have hreal := ae_real_of_ae_unitAddCircle hP; rw [ae_iff] at hreal ⊢
  change volume ((fun t : ℝ ↦ δ * t) ⁻¹' {x : ℝ | ¬ P (x : UnitAddCircle)}) = 0
  rw [Real.volume_preimage_mul_left hδ, hreal, mul_zero]

private lemma iterate_add_right_coe (r x : ℝ) (j : ℕ) :
    (fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[j] (x : UnitAddCircle) =
      ((x + (j : ℝ) * r : ℝ) : UnitAddCircle) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, ← QuotientAddGroup.mk_add]; congr 1; push_cast; ring

private lemma exp_birkhoffSum_neg_eq_prod_norm {δ : ℝ} {a b : ℂ} {t : ℝ}
    (hne : ∀ k : ℤ, cocycleMult a b δ (t - (k : ℝ)) ≠ 0) (n : ℕ) :
    Real.exp (birkhoffSum (fun y : UnitAddCircle ↦ y + ((-δ : ℝ) : UnitAddCircle))
        (logModCocycleObs a b) n (((δ * t : ℝ) : UnitAddCircle))) =
      ∏ j ∈ Finset.range n, ‖cocycleMult a b δ (t - (j : ℝ))‖ := by
  rw [birkhoffSum, Real.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [iterate_add_right_coe (-δ) (δ * t) j, show δ * t + (j : ℝ) * (-δ) = δ * (t - (j : ℝ)) by ring,
    logModCocycleObs_coe_mul, Real.exp_log (norm_pos_iff.mpr (by simpa using hne j))]

private lemma exp_birkhoffSum_pos_neg_eq_prod_inv_norm {δ : ℝ} {a b : ℂ} {t : ℝ}
    (hne : ∀ k : ℤ, cocycleMult a b δ (t - (k : ℝ)) ≠ 0) (n : ℕ) :
    Real.exp (birkhoffSum (fun y : UnitAddCircle ↦ y + ((δ : ℝ) : UnitAddCircle))
        (fun y ↦ -logModCocycleObs a b y) n (((δ * (t + 1) : ℝ) : UnitAddCircle))) =
      ∏ j ∈ Finset.range n, (‖cocycleMult a b δ (t + (j : ℝ) + 1)‖)⁻¹ := by
  rw [birkhoffSum, Real.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpos : 0 < ‖cocycleMult a b δ (t + (j : ℝ) + 1)‖ := by
    have hk := hne (-((j : ℤ) + 1))
    rw [show t - ((-((j : ℤ) + 1) : ℤ) : ℝ) = t + (j : ℝ) + 1 by push_cast; ring] at hk
    exact norm_pos_iff.mpr hk
  rw [iterate_add_right_coe δ (δ * (t + 1)) j,
    show δ * (t + 1) + (j : ℝ) * δ = δ * (t + (j : ℝ) + 1) by ring,
    logModCocycleObs_coe_mul, Real.exp_neg, Real.exp_log hpos]

private lemma exists_nonzero_and_ae {G : ℝ → ℂ} (hnot_zero : ¬ (∀ᵐ t : ℝ ∂volume, G t = 0))
    {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ ∂volume, P t) : ∃ t : ℝ, G t ≠ 0 ∧ P t := by
  by_contra! hall
  exact hnot_zero (hP.mono fun t ht ↦ by by_contra hGt; exact hall t hGt ht)

private lemma pos_birkhoffSum_of_pos_birkhoffAverage {X : Type*} {T : X → X} {f : X → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {y : X} (havg : 0 < birkhoffAverage ℝ T f n y) :
    0 < birkhoffSum T f n y := by
  rw [birkhoffAverage, smul_eq_mul] at havg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_pos hn_pos havg
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul

private lemma contradiction_of_irrational_cocycle {δ : ℝ} (hδ : δ ≠ 0) (hδ_irr : Irrational δ)
    {a b : ℂ} {G : ℝ → ℂ} (hnot_ae_zero : ¬ (∀ᵐ t : ℝ ∂volume, G t = 0))
    (hae_good : ∀ᵐ t : ℝ ∂volume,
      (∀ k : ℤ, G (t - (k : ℝ) - 1) = cocycleMult a b δ (t - (k : ℝ)) * G (t - (k : ℝ))) ∧
      (∀ k : ℤ, cocycleMult a b δ (t - (k : ℝ)) ≠ 0) ∧
      Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2)) : False := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let φ : UnitAddCircle → ℝ := logModCocycleObs a b
  have hφ_int : Integrable φ volume := integrable_logModCocycleObs a b
  let T_neg : UnitAddCircle → UnitAddCircle := fun y ↦ y + ((-δ : ℝ) : UnitAddCircle)
  let T_pos : UnitAddCircle → UnitAddCircle := fun y ↦ y + ((δ : ℝ) : UnitAddCircle)
  have hErg_neg : Ergodic T_neg volume :=
    ergodic_unitAddCircle_add_right (irrational_neg_iff.mpr hδ_irr)
  have hErg_pos : Ergodic T_pos volume := ergodic_unitAddCircle_add_right hδ_irr
  let μ₀ : ℝ := ∫ y : UnitAddCircle, φ y ∂volume
  rcases lt_trichotomy μ₀ 0 with hμ_neg | hμ_zero | hμ_pos
  · have hmean_pos : 0 < ∫ y : UnitAddCircle, (-φ y) ∂volume := by rw [integral_neg]; linarith
    have hae_birk : ∀ᵐ t : ℝ ∂volume,
        Tendsto (fun n ↦ birkhoffAverage ℝ T_pos (fun y ↦ -φ y) n
          (((δ * (t + 1) : ℝ) : UnitAddCircle))) atTop
          (𝓝 (∫ y : UnitAddCircle, (-φ y) ∂volume)) :=
      (measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving.ae
        (ae_mul_coe_unitAddCircle hδ (hErg_pos.ae_tendsto_birkhoffAverage_integral hφ_int.neg))
    obtain ⟨t, hGt, ⟨hstep, hmnz, hsum⟩, hbirk⟩ :=
      exists_nonzero_and_ae hnot_ae_zero (hae_good.and hae_birk)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbirk.eventually (lt_mem_nhds hmean_pos))
    let N₁ : ℕ := max N₀ 1
    have hGt_pos : 0 < ‖G t‖ := norm_pos_iff.mpr hGt
    refine not_strictMono_lower_bound_of_summable_add hGt_pos hsum
      (fun i j hij ↦ Nat.add_lt_add_right hij N₁) fun k ↦ ?_
    let n : ℕ := k + N₁
    have hsum_pos := pos_birkhoffSum_of_pos_birkhoffAverage
      (le_trans (le_max_right N₀ 1) (Nat.le_add_left N₁ k))
      (hN₀ n (le_trans (le_max_left N₀ 1) (Nat.le_add_left N₁ k)))
    rw [norm_cocycle_add_nat hstep hmnz n, ← exp_birkhoffSum_pos_neg_eq_prod_inv_norm hmnz n]
    exact le_mul_of_one_le_left hGt_pos.le (Real.one_le_exp hsum_pos.le)
  · have hae_atk := ae_mul_coe_unitAddCircle hδ
      (hErg_neg.ae_exists_strictMono_neg_one_le_birkhoffSum hφ_int hμ_zero)
    obtain ⟨t, hGt, ⟨hstep, hmnz, hsum⟩, ⟨ψ, hψ_mono, hψ⟩⟩ :=
      exists_nonzero_and_ae hnot_ae_zero (hae_good.and hae_atk)
    have hGt_pos : 0 < ‖G t‖ := norm_pos_iff.mpr hGt
    refine not_strictMono_lower_bound_of_summable_sub
      (mul_pos (Real.exp_pos (-1)) hGt_pos) hsum hψ_mono fun k ↦ ?_
    rw [norm_cocycle_sub_nat hstep (ψ k), ← exp_birkhoffSum_neg_eq_prod_norm hmnz (ψ k)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hψ k).2) hGt_pos.le
  · have hae_birk := ae_mul_coe_unitAddCircle hδ
      (hErg_neg.ae_tendsto_birkhoffAverage_integral hφ_int)
    obtain ⟨t, hGt, ⟨hstep, hmnz, hsum⟩, hbirk⟩ :=
      exists_nonzero_and_ae hnot_ae_zero (hae_good.and hae_birk)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbirk.eventually (lt_mem_nhds hμ_pos))
    let N₁ : ℕ := max N₀ 1
    have hGt_pos : 0 < ‖G t‖ := norm_pos_iff.mpr hGt
    refine not_strictMono_lower_bound_of_summable_sub hGt_pos hsum
      (fun i j hij ↦ Nat.add_lt_add_right hij N₁) fun k ↦ ?_
    let n : ℕ := k + N₁
    have hsum_pos := pos_birkhoffSum_of_pos_birkhoffAverage
      (le_trans (le_max_right N₀ 1) (Nat.le_add_left N₁ k))
      (hN₀ n (le_trans (le_max_left N₀ 1) (Nat.le_add_left N₁ k)))
    rw [norm_cocycle_sub_nat hstep n, ← exp_birkhoffSum_neg_eq_prod_norm hmnz n]
    exact le_mul_of_one_le_left hGt_pos.le (Real.one_le_exp hsum_pos.le)

private lemma not_exists_three_term_relation_normal_form {δ : ℝ} (hδ : δ ≠ 0)
    {c₀ c₁ c₂ : ℂ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    c₀ • g + c₁ • weylShiftLp (1, 0) g + c₂ • weylShiftLp (0, δ) g ≠ 0 := by
  intro hrel
  let a : ℂ := -c₀ / c₁
  let b : ℂ := -c₂ / c₁
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc₀) hc₁
  let G : ℝ → ℂ := (Lp.memLp g).aestronglyMeasurable.mk g
  have hG_meas : Measurable G := (Lp.memLp g).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG_ae : (⇑g : ℝ → ℂ) =ᵐ[volume] G := (Lp.memLp g).aestronglyMeasurable.ae_eq_mk
  have hG_lp : MemLp G 2 volume := (Lp.memLp g).ae_eq hG_ae
  have hnot_ae_zero : ¬ (∀ᵐ t : ℝ ∂volume, G t = 0) := fun h0 ↦
    hg (Lp.ext ((hG_ae.trans h0).trans (Lp.coeFn_zero ℂ 2 volume).symm))
  have hae_base : ∀ᵐ t : ℝ ∂volume, G (t - 1) = cocycleMult a b δ t * G t := by
    have hzero_ae : (⇑(c₀ • g + c₁ • weylShiftLp (1, 0) g + c₂ • weylShiftLp (0, δ) g) : ℝ → ℂ)
        =ᵐ[volume] 0 := by
      rw [hrel]
      exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [hzero_ae,
      Lp.coeFn_add (c₀ • g + c₁ • weylShiftLp (1, 0) g) (c₂ • weylShiftLp (0, δ) g),
      Lp.coeFn_add (c₀ • g) (c₁ • weylShiftLp (1, 0) g),
      Lp.coeFn_smul c₀ g, Lp.coeFn_smul c₁ (weylShiftLp (1, 0) g),
      Lp.coeFn_smul c₂ (weylShiftLp (0, δ) g),
      coeFn_weylShiftLp (1, 0) g, coeFn_weylShiftLp (0, δ) g, hG_ae,
      (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.ae_eq_comp hG_ae]
      with t h0 ha1 ha2 hs0 hs1 hs2 hw1 hw2 hg0 hg1
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      at h0 ha1 ha2 hs0 hs1 hs2 hg1
    rw [ha1, ha2, hs0, hs1, hs2, hw1, hw2, weylShiftFun_apply, weylShiftFun_apply] at h0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_div,
      sub_zero] at h0
    rw [hg0, hg1] at h0
    dsimp only [cocycleMult, a, b]
    apply mul_left_cancel₀ hc₁
    calc
      c₁ * G (t - 1) =
          -(c₀ * G t + c₂ * (Complex.exp (2 * Real.pi * Complex.I * δ * t) * G t)) := by
        linear_combination h0
      _ = c₁ * ((-c₀ / c₁ + -c₂ / c₁ * Complex.exp (2 * Real.pi * Complex.I * δ * t)) * G t) := by
        field_simp [hc₁]; ring
  have hae_mnz_base : ∀ᵐ t : ℝ ∂volume, cocycleMult a b δ t ≠ 0 := by
    have hω_inj : Function.Injective ![0, δ] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        [rfl; exact absurd (by simpa using hij) hδ.symm; exact absurd (by simpa using hij) hδ; rfl]
    have htrig : cocycleMult a b δ = trigPoly ![a, b] ![0, δ] := by
      funext t; rw [trigPoly_apply, Fin.sum_univ_two]; simp [cocycleMult]
    rw [ae_iff, htrig]
    simpa only [Classical.not_not] using measure_trigPoly_eq_zero hω_inj ⟨0, ha⟩
  have hae_step : ∀ᵐ t : ℝ ∂volume,
      ∀ k : ℤ, G (t - (k : ℝ) - 1) = cocycleMult a b δ (t - (k : ℝ)) * G (t - (k : ℝ)) :=
    ae_all_iff.mpr fun k ↦
      (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving.ae hae_base
  have hae_mnz : ∀ᵐ t : ℝ ∂volume, ∀ k : ℤ, cocycleMult a b δ (t - (k : ℝ)) ≠ 0 :=
    ae_all_iff.mpr fun k ↦
      (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving.ae hae_mnz_base
  have hae_sum : ∀ᵐ t : ℝ ∂volume, Summable (fun k : ℤ ↦ ‖G (t + (k : ℝ))‖ ^ 2) :=
    ae_summable_norm_shift_sq hG_meas hG_lp
  have hae_good := hae_step.and (hae_mnz.and hae_sum)
  by_cases hδ_irr : Irrational δ
  · exact contradiction_of_irrational_cocycle hδ hδ_irr hnot_ae_zero hae_good
  · obtain ⟨t, hGt, hstep, hmnz, hsum⟩ := exists_nonzero_and_ae hnot_ae_zero hae_good
    exact contradiction_of_rational_cocycle hδ_irr hGt hstep hmnz hsum

/-! ### Heil–Ramanathan–Topiwala three-point theorem and corollaries -/

/-- **Heil–Ramanathan–Topiwala Three-Point Theorem.** For every nonzero window `f ∈ L²(ℝ, ℂ)` and
every injective family `z : ι → ℝ × ℝ` indexed by a finite type of cardinality at most `3`, the
symmetric Heisenberg–Weyl shifts `weylShiftLp (z i) f` are linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_of_card_le_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 3) {z : ι → ℝ × ℝ} (hinj : Function.Injective z)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) := by
  rcases le_or_gt (Fintype.card ι) 2 with hle2 | hgt2
  · exact linearIndependent_weylShiftLp_of_card_le_two hle2 hinj hf
  · have hcard3 : Fintype.card ι = 3 := by omega
    let e : Fin 3 ≃ ι := (Fintype.equivOfCardEq (by simp [hcard3])).symm
    rw [← linearIndependent_equiv e]
    let p : Fin 3 → ℝ × ℝ := fun i ↦ z (e i)
    have hp_inj : Function.Injective p := hinj.comp e.injective
    change LinearIndependent ℂ (fun i : Fin 3 ↦ weylShiftLp (p i) f)
    by_cases hcol : IsCollinearFamily p
    · exact linearIndependent_weylShiftLp_collinear hp_inj hcol hf
    · have huv : symplecticForm (p 1 - p 0) (p 2 - p 0) ≠ 0 :=
        fun h0 ↦ hcol ((isCollinearFamily_fin_three_iff p).mpr h0)
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      by_cases hcz : ∃ j : Fin 3, c j = 0
      · obtain ⟨j, hcj⟩ := hcz
        let S : Type := {i : Fin 3 // i ≠ j}
        have hS_card : Fintype.card S ≤ 2 := by
          have := Fintype.card_subtype_compl (fun i : Fin 3 ↦ i = j)
          simp only [Fintype.card_unique, Fintype.card_fin] at this
          exact le_of_eq this
        have hlin2 := linearIndependent_weylShiftLp_of_card_le_two hS_card
          (hp_inj.comp Subtype.val_injective) hf
        have hsum2 : ∑ x : S, c x.1 • weylShiftLp (p x.1) f = 0 := by
          rw [← Finset.sum_subtype (Finset.univ.erase j)
            (fun i ↦ Finset.mem_erase.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ i⟩⟩)
            (fun i ↦ c i • weylShiftLp (p i) f)]
          have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ c i • weylShiftLp (p i) f)
            (Finset.mem_univ j)
          rw [hcj, zero_smul, zero_add, hsum] at hadd
          exact hadd
        intro i
        by_cases hij : i = j
        · exact hij ▸ hcj
        · exact Fintype.linearIndependent_iff.mp hlin2 (fun x : S ↦ c x.1) hsum2 ⟨i, hij⟩
      · push Not at hcz
        let u : ℝ × ℝ := p 1 - p 0
        let v : ℝ × ℝ := p 2 - p 0
        let α : Fin 3 → ℂ := fun i ↦
          Complex.exp (-(Real.pi * Complex.I * symplecticForm (-p 0) (p i)))
        have hα_nz : ∀ i, α i ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
        have htrans : (c 0 * α 0) • f + (c 1 * α 1) • weylShiftLp u f +
            (c 2 * α 2) • weylShiftLp v f = 0 := by
          have h0 : weylShiftLp (-p 0) (∑ i : Fin 3, c i • weylShiftLp (p i) f) = 0 := by
            rw [hsum, map_zero]
          rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
            weylShiftLp_weylShiftLp, weylShiftLp_weylShiftLp, weylShiftLp_weylShiftLp,
            neg_add_cancel, weylShiftLp_zero, neg_add_eq_sub, neg_add_eq_sub,
            smul_smul, smul_smul, smul_smul] at h0
          exact h0
        obtain ⟨U, hU⟩ := exists_unitary_weylShiftLp_pair huv
        have hU_rel : (c 0 * α 0) • U f + (c 1 * α 1) • weylShiftLp (1, 0) (U f) +
            (c 2 * α 2) • weylShiftLp (0, symplecticForm u v) (U f) = 0 := by
          have h1 : U ((c 0 * α 0) • f + (c 1 * α 1) • weylShiftLp u f +
              (c 2 * α 2) • weylShiftLp v f) = 0 := by
            rw [htrans, map_zero]
          rw [map_add, map_add, map_smul, map_smul, map_smul, (hU f).1, (hU f).2] at h1
          exact h1
        have hUf : U f ≠ 0 := fun h0 ↦ hf (U.injective (h0.trans (map_zero U).symm))
        exact False.elim (not_exists_three_term_relation_normal_form huv
          (mul_ne_zero (hcz 0) (hα_nz 0)) (mul_ne_zero (hcz 1) (hα_nz 1)) hUf hU_rel)

/-- Asymmetric `timeFreqShiftLp` version of the Heil–Ramanathan–Topiwala three-point theorem. -/
theorem linearIndependent_timeFreqShiftLp_of_card_le_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 3) {z : ι → ℝ × ℝ} (hinj : Function.Injective z)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f) :=
  (linearIndependent_weylShiftLp_iff_timeFreqShiftLp z f).mp
    (linearIndependent_weylShiftLp_of_card_le_three hcard hinj hf)

/-- `Finset` formulation of the Heil–Ramanathan–Topiwala three-point theorem: for any finite subset
`Λ ⊆ ℝ × ℝ` with `Λ.card ≤ 3` and any nonzero `f ∈ L²(ℝ, ℂ)`, `{weylShiftLp z f}_{z ∈ Λ}` is
linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_finset_of_card_le_three {Λ : Finset (ℝ × ℝ)}
    (hcard : Λ.card ≤ 3) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun z : Λ ↦ weylShiftLp (z : ℝ × ℝ) f) :=
  linearIndependent_weylShiftLp_of_card_le_three (by simpa using hcard) Subtype.val_injective hf

/-- Asymmetric `timeFreqShiftLp` `Finset` formulation of the Heil–Ramanathan–Topiwala three-point
theorem. -/
theorem linearIndependent_timeFreqShiftLp_finset_of_card_le_three {Λ : Finset (ℝ × ℝ)}
    (hcard : Λ.card ≤ 3) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun z : Λ ↦ timeFreqShiftLp (z : ℝ × ℝ).1 (z : ℝ × ℝ).2 f) :=
  linearIndependent_timeFreqShiftLp_of_card_le_three (by simpa using hcard) Subtype.val_injective hf

/-- Explicit `Fin 3` tuple specialization of the Heil–Ramanathan–Topiwala three-point theorem for
any three pairwise distinct phase-space points `z₀, z₁, z₂ ∈ ℝ × ℝ`. -/
theorem linearIndependent_weylShiftLp_triple {z₀ z₁ z₂ : ℝ × ℝ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 3 ↦ weylShiftLp (![z₀, z₁, z₂] i) f) := by
  have hinj : Function.Injective ![z₀, z₁, z₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact linearIndependent_weylShiftLp_of_card_le_three (by simp) hinj hf

/-- Pointwise Heil–Ramanathan–Topiwala three-point theorem for any nonzero continuous
square-integrable window `g : ℝ → ℂ`. -/
theorem linearIndependent_weylShiftFun_of_card_le_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 3) {z : ι → ℝ × ℝ} (hinj : Function.Injective z)
    {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume) (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) :=
  (linearIndependent_weylShiftLp_toLp_iff z hcont hg).mp
    (linearIndependent_weylShiftLp_of_card_le_three hcard hinj
      ((toLp_ne_zero_iff_ne_zero hcont hg).mpr hg0))

/-- Pointwise asymmetric `timeFreqShiftFun` three-point theorem for any nonzero continuous
square-integrable window `g : ℝ → ℂ`. -/
theorem linearIndependent_timeFreqShiftFun_of_card_le_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 3) {z : ι → ℝ × ℝ} (hinj : Function.Injective z)
    {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume) (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 g) :=
  (linearIndependent_weylShiftFun_iff_timeFreqShiftFun z g).mp
    (linearIndependent_weylShiftFun_of_card_le_three hcard hinj hcont hg hg0)

/-- Pointwise `Finset` three-point theorem for any nonzero continuous square-integrable window
`g : ℝ → ℂ` and `Λ : Finset (ℝ × ℝ)` with `Λ.card ≤ 3`. -/
theorem linearIndependent_weylShiftFun_finset_of_card_le_three {Λ : Finset (ℝ × ℝ)}
    (hcard : Λ.card ≤ 3) {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume)
    (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun z : Λ ↦ weylShiftFun (z : ℝ × ℝ) g) :=
  linearIndependent_weylShiftFun_of_card_le_three (by simpa using hcard) Subtype.val_injective
    hcont hg hg0

/-! ### Concrete benchmarks and hypothesis-sharpness witnesses -/

private lemma injective_sqrt_two_triple :
    Function.Injective ![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] := by
  have hα : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff, eq_comm]

/-- The canonical three-point configuration `![(0, 0), (1, 0), (0, √2)]` is genuinely
non-collinear (its symplectic triangle determinant equals `√2 > 0`, which is irrational). -/
theorem not_isCollinearFamily_sqrt_two_triple :
    ¬ IsCollinearFamily ![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] := by
  rw [isCollinearFamily_fin_three_iff]
  have h1 : (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] 1) = (1, 0) := rfl
  have h2 : (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] 2) = (0, Real.sqrt 2) := rfl
  have h0 : (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] 0) = (0, 0) := rfl
  rw [h1, h2, h0, symplecticForm_apply]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, one_mul, zero_mul]
  exact (Real.sqrt_pos.mpr zero_lt_two).ne'

/-- Concrete smooth benchmark witness: for the Gaussian window `x ↦ exp (-x²)` at the non-collinear
irrational-covolume triple `![(0, 0), (1, 0), (0, √2)]`, the three pointwise Weyl shifts are
linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftFun_exp_neg_sq_sqrt_two_triple :
    LinearIndependent ℂ
      (fun i : Fin 3 ↦ weylShiftFun (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] i)
        (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2))) := by
  have hR := GelfandShilov.memRoumieu_exp_neg_sq
  have hg0 : (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  exact linearIndependent_weylShiftFun_of_card_le_three (by simp) injective_sqrt_two_triple
    hR.continuous hR.memLp_two hg0

/-- Concrete discontinuous `L²(ℝ)` benchmark witness: for the box indicator `1_{[0, 1)}` at the
non-collinear triple `![(0, 0), (1, 0), (0, √2)]`, the three `L²(ℝ)` Weyl shifts are linearly
independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_indicator_Ico_sqrt_two_triple :
    LinearIndependent ℂ
      (fun i : Fin 3 ↦ weylShiftLp (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] i)
        (indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Ico (0 : ℝ) 1)
          measurableSet_Ico (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ))) := by
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Ico (0 : ℝ) 1)
      measurableSet_Ico (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hnorm : ‖f‖ = 1 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real, Real.volume_Ico]
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  exact linearIndependent_weylShiftLp_of_card_le_three (by simp) injective_sqrt_two_triple hf_ne

/-- Concrete infinite-family collinear benchmark witness: the `ℕ`-indexed ray
`n ↦ (n, n * √2)` of Weyl shifts of `x ↦ exp (-x²)` is linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftFun_exp_neg_sq_nat_ray :
    LinearIndependent ℂ
      (fun n : ℕ ↦ weylShiftFun ((n : ℝ), (n : ℝ) * Real.sqrt 2)
        (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2))) := by
  have hR := GelfandShilov.memRoumieu_exp_neg_sq
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℝ), (n : ℝ) * Real.sqrt 2)) :=
    fun m n h ↦ Nat.cast_injective (R := ℝ) (congrArg Prod.fst h)
  have hcol : IsCollinearFamily (fun n : ℕ ↦ ((n : ℝ), (n : ℝ) * Real.sqrt 2)) :=
    ⟨0, (1, Real.sqrt 2), fun n ↦ ⟨(n : ℝ), Prod.ext (by simp) (by simp [smul_eq_mul])⟩⟩
  have hg0 : (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  exact linearIndependent_weylShiftFun_collinear hinj hcol hR.continuous hR.memLp_two hg0

/-- Sharpness witness (`f = 0`) at the canonical three-point configuration
`![(0, 0), (1, 0), (0, √2)]`. -/
theorem not_linearIndependent_weylShiftLp_sqrt_two_triple_zero :
    ¬ LinearIndependent ℂ
      (fun i : Fin 3 ↦ weylShiftLp (![(0 : ℝ × ℝ), (1, 0), (0, Real.sqrt 2)] i) 0) :=
  not_linearIndependent_weylShiftLp_zero _

/-- Sharpness witness (`f = 0`, asymmetric shifts): for any nonempty index type `ι`,
`fun i ↦ timeFreqShiftLp (z i).1 (z i).2 0` fails to be linearly independent. -/
theorem not_linearIndependent_timeFreqShiftLp_zero {ι : Type*} [Nonempty ι] (z : ι → ℝ × ℝ) :
    ¬ LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 0) :=
  fun h ↦ not_linearIndependent_weylShiftLp_zero z
    ((linearIndependent_weylShiftLp_iff_timeFreqShiftLp z 0).mpr h)

/-- Sharpness witness (non-injective phase-space points, asymmetric shifts): if `z : ι → ℝ × ℝ` is
not injective, then `fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f` is linearly dependent for every
`f ∈ L²(ℝ, ℂ)`. -/
theorem not_linearIndependent_timeFreqShiftLp_of_not_injective {ι : Type*} {z : ι → ℝ × ℝ}
    (hz : ¬ Function.Injective z) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ¬ LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f) :=
  fun h ↦ not_linearIndependent_weylShiftLp_of_not_injective hz f
    ((linearIndependent_weylShiftLp_iff_timeFreqShiftLp z f).mpr h)

end PaperLib.Gabor
