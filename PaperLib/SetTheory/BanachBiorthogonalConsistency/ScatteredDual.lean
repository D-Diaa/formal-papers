module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.UrysohnsLemma

/-!
# Norm-Dense Dirac Span in the Dual of `C(K, ℝ)` for Scattered Compacta

This module proves Rudin's atomic dual theorem for compact Hausdorff scattered spaces without
requiring measure-theoretic Riesz–Markov–Kakutani machinery: for every compact Hausdorff scattered
space `K : Type u`, the real linear span of the Dirac point-evaluation functionals
`ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ)` (`x : K`) is norm-dense in
`StrongDual ℝ C(K, ℝ)`.

The proof proceeds in three elementary functional-analytic steps:
1. **Jordan decomposition**: every `φ : StrongDual ℝ C(K, ℝ)` decomposes as `φ = φ₊ - φ₋` where
   `φ₊, φ₋ : StrongDual ℝ C(K, ℝ)` are positive continuous linear functionals.
2. **Atomic extraction**: for every positive `ψ : StrongDual ℝ C(K, ℝ)`, the point masses
   `m(x) = inf { ψ f | 0 ≤ f ∧ f x = 1 }` are summable with `∑' x, m x ≤ ψ 1`, the norm-convergent
   atomic series `ψ_at = ∑' x, m x • evalCLM ℝ x` lies in the norm-closure of the Dirac span, and
   the remainder `ν = ψ - ψ_at` is positive and atomless
   (`∀ x, ∀ ε > 0, ∃ f ≥ 0, f x = 1 ∧ ν f < ε`).
3. **Vanishing of atomless positive functionals on scattered compacta**: the support `Z` of `ν`
   (the complement of the union of all `ν`-null open sets) is closed; if `Z` were nonempty,
   scatteredness would isolate a point `x₀ ∈ Z` in an open set `W`, and compactness plus
   atomlessness at `x₀` would force `W` to be `ν`-null, contradicting `x₀ ∈ Z`. Hence `Z = ∅`,
   so `ν 1 = 0` and `ν = 0`.

## Main declarations

- `ContinuousMap.topologicalClosure_span_range_evalCLM_of_isScatteredSpace`
-/

@[expose] public section

open Filter Set Topology

universe u

namespace ContinuousMap

section ScatteredDual

section PosBasic

variable {K : Type u} [TopologicalSpace K]

private def IsPositiveFunctional (ψ : StrongDual ℝ C(K, ℝ)) : Prop :=
  ∀ f : C(K, ℝ), (∀ x : K, 0 ≤ f x) → 0 ≤ ψ f

private lemma isPositiveFunctional_mono {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) {f g : C(K, ℝ)} (hfg : ∀ x : K, f x ≤ g x) :
    ψ f ≤ ψ g := by
  have hsub : 0 ≤ ψ (g - f) := hψ (g - f) fun x ↦ sub_nonneg.mpr (hfg x)
  rw [map_sub] at hsub
  linarith

private def posPartC (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩

private def negPartC (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩

private lemma posPartC_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ posPartC f x :=
  le_max_right _ _

private lemma negPartC_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ negPartC f x :=
  le_max_right _ _

private lemma posPartC_sub_negPartC (f : C(K, ℝ)) : posPartC f - negPartC f = f := by
  ext x
  change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

private noncomputable def jordanVal (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r }

private lemma jordanVal_nonempty (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) :
    { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r }.Nonempty :=
  ⟨0, 0, fun x ↦ ⟨le_rfl, hf x⟩, map_zero φ⟩

private noncomputable def atomicMass (ψ : StrongDual ℝ C(K, ℝ)) (x : K) : ℝ :=
  sInf { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r }

private lemma atomicMass_bddBelow {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (x : K) :
    BddBelow { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, hf, -, rfl⟩
  exact hψ f hf

private lemma atomicMass_nonempty (ψ : StrongDual ℝ C(K, ℝ)) (x : K) :
    { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r }.Nonempty :=
  ⟨ψ (ContinuousMap.const K (1 : ℝ)), ContinuousMap.const K (1 : ℝ),
    fun _ ↦ zero_le_one, rfl, rfl⟩

private lemma atomicMass_nonneg {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (x : K) : 0 ≤ atomicMass ψ x :=
  le_csInf (atomicMass_nonempty ψ x) fun _ ⟨f, hf, _, hr⟩ ↦ hr ▸ hψ f hf

private lemma atomicMass_le_apply {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) {x : K} {f : C(K, ℝ)}
    (hf : ∀ y, 0 ≤ f y) (hfx : f x = 1) : atomicMass ψ x ≤ ψ f :=
  csInf_le (atomicMass_bddBelow hψ x) ⟨f, hf, hfx, rfl⟩

end PosBasic

section JordanDecomp

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]

private lemma isPositiveFunctional_eq_zero_of_apply_one {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (h1 : ψ (ContinuousMap.const K (1 : ℝ)) = 0) : ψ = 0 := by
  ext f
  have hle : ψ f ≤ ψ (‖f‖ • ContinuousMap.const K (1 : ℝ)) :=
    isPositiveFunctional_mono hψ fun x ↦ by
      simp only [coe_smul, Pi.smul_apply, const_apply, smul_eq_mul, mul_one]
      exact (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hge : ψ ((-‖f‖) • ContinuousMap.const K (1 : ℝ)) ≤ ψ f :=
    isPositiveFunctional_mono hψ fun x ↦ by
      simp only [coe_smul, Pi.smul_apply, const_apply, smul_eq_mul, mul_one]
      have habs : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      exact (abs_le.mp habs).1
  rw [map_smul, h1, smul_zero] at hle hge
  exact le_antisymm hle hge

private lemma norm_posPartC_add_negPartC (f : C(K, ℝ)) :
    ‖posPartC f + negPartC f‖ ≤ ‖f‖ := by
  refine ((posPartC f + negPartC f).norm_le (norm_nonneg f)).mpr fun x ↦ ?_
  have hval : (posPartC f + negPartC f) x = |f x| := by
    change max (f x) 0 + max (-f x) 0 = |f x|
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  rw [hval, Real.norm_eq_abs, abs_abs]
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x

private lemma jordanVal_bddAbove (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    BddAbove { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r } := by
  refine ⟨‖φ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := (g.norm_le (norm_nonneg f)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (hg x).2.trans
      ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  calc
    φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private lemma jordanVal_nonneg (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ jordanVal φ f :=
  le_csSup (jordanVal_bddAbove φ f) ⟨0, fun x ↦ ⟨le_rfl, hf x⟩, map_zero φ⟩

private lemma jordanVal_le_norm (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : jordanVal φ f ≤ ‖φ‖ * ‖f‖ := by
  refine csSup_le (jordanVal_nonempty φ hf) ?_
  rintro r ⟨g, hg, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := (g.norm_le (norm_nonneg f)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (hg x).2.trans
      ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  calc
    φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private lemma le_jordanVal (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : φ f ≤ jordanVal φ f :=
  le_csSup (jordanVal_bddAbove φ f) ⟨f, fun x ↦ ⟨hf x, le_rfl⟩, rfl⟩

private lemma jordanVal_add (φ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) :
    jordanVal φ (f₁ + f₂) = jordanVal φ f₁ + jordanVal φ f₂ := by
  have hf12 : ∀ x, 0 ≤ (f₁ + f₂) x := fun x ↦ add_nonneg (hf₁ x) (hf₂ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le (jordanVal_nonempty φ hf12) ?_
    rintro r ⟨h, hh, rfl⟩
    let g₁ : C(K, ℝ) := ⟨fun x ↦ min (h x) (f₁ x), h.continuous.min f₁.continuous⟩
    let g₂ : C(K, ℝ) := h - g₁
    have hg₁ : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ f₁ x := fun x ↦
      ⟨le_min (hh x).1 (hf₁ x), min_le_right _ _⟩
    have hg₂ : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ f₂ x := fun x ↦ by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      change h x - min (h x) (f₁ x) ≤ f₂ x
      rcases le_total (h x) (f₁ x) with hle | hge
      · rw [min_eq_left hle, sub_self]; exact hf₂ x
      · rw [min_eq_right hge]
        have hle2 : h x ≤ f₁ x + f₂ x := (hh x).2
        linarith
    have hsum : g₁ + g₂ = h := add_sub_cancel g₁ h
    calc
      φ h = φ (g₁ + g₂) := by rw [hsum]
      _ = φ g₁ + φ g₂ := map_add φ g₁ g₂
      _ ≤ jordanVal φ f₁ + jordanVal φ f₂ :=
        add_le_add (le_csSup (jordanVal_bddAbove φ f₁) ⟨g₁, hg₁, rfl⟩)
          (le_csSup (jordanVal_bddAbove φ f₂) ⟨g₂, hg₂, rfl⟩)
  · have hstep : ∀ g₂ : C(K, ℝ), (∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ f₂ x) →
        jordanVal φ f₁ + φ g₂ ≤ jordanVal φ (f₁ + f₂) := by
      intro g₂ hg₂
      suffices hle : jordanVal φ f₁ ≤ jordanVal φ (f₁ + f₂) - φ g₂ by linarith
      refine csSup_le (jordanVal_nonempty φ hf₁) ?_
      rintro r ⟨g₁, hg₁, rfl⟩
      have hmem : φ (g₁ + g₂) ≤ jordanVal φ (f₁ + f₂) :=
        le_csSup (jordanVal_bddAbove φ (f₁ + f₂))
          ⟨g₁ + g₂, fun x ↦ ⟨add_nonneg (hg₁ x).1 (hg₂ x).1, add_le_add (hg₁ x).2 (hg₂ x).2⟩, rfl⟩
      rw [map_add] at hmem
      linarith
    suffices hle : jordanVal φ f₂ ≤ jordanVal φ (f₁ + f₂) - jordanVal φ f₁ by linarith
    refine csSup_le (jordanVal_nonempty φ hf₂) ?_
    rintro r ⟨g₂, hg₂, rfl⟩
    linarith [hstep g₂ hg₂]

private lemma jordanVal_smul (φ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    jordanVal φ (c • f) = c * jordanVal φ f := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_smul, zero_mul]
    refine le_antisymm ?_ (jordanVal_nonneg φ fun _ ↦ le_rfl)
    refine csSup_le (jordanVal_nonempty φ fun _ ↦ le_rfl) ?_
    rintro r ⟨g, hg, rfl⟩
    have hg0 : g = 0 := by ext x; exact le_antisymm (hg x).2 (hg x).1
    rw [hg0, map_zero]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (jordanVal_nonempty φ fun x ↦ mul_nonneg hpos.le (hf x)) ?_
      rintro r ⟨g, hg, rfl⟩
      have hmem : φ (c⁻¹ • g) ≤ jordanVal φ f :=
        le_csSup (jordanVal_bddAbove φ f)
          ⟨c⁻¹ • g, fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hg x).1, by
            change c⁻¹ * g x ≤ f x
            rw [inv_mul_le_iff₀ hpos]
            exact (hg x).2⟩, rfl⟩
      rw [map_smul, smul_eq_mul] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (jordanVal_nonempty φ hf) ?_
      rintro r ⟨g, hg, rfl⟩
      rw [le_div_iff₀' hpos]
      have hmem : φ (c • g) ≤ jordanVal φ (c • f) :=
        le_csSup (jordanVal_bddAbove φ (c • f))
          ⟨c • g, fun x ↦ ⟨mul_nonneg hpos.le (hg x).1,
            mul_le_mul_of_nonneg_left (hg x).2 hpos.le⟩, rfl⟩
      rwa [map_smul, smul_eq_mul] at hmem

private lemma exists_jordan_decomp (φ : StrongDual ℝ C(K, ℝ)) :
    ∃ ψ₁ ψ₂ : StrongDual ℝ C(K, ℝ),
      IsPositiveFunctional ψ₁ ∧ IsPositiveFunctional ψ₂ ∧ φ = ψ₁ - ψ₂ := by
  let F : C(K, ℝ) → ℝ := fun f ↦ jordanVal φ (posPartC f) - jordanVal φ (negPartC f)
  have hF_sub : ∀ a b : C(K, ℝ), (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      F (a - b) = jordanVal φ a - jordanVal φ b := by
    intro a b ha hb
    have heq : posPartC (a - b) + b = a + negPartC (a - b) := by
      have h1 := posPartC_sub_negPartC (a - b)
      ext x
      have hx := congrArg (fun u : C(K, ℝ) ↦ u x) h1
      change posPartC (a - b) x - negPartC (a - b) x = a x - b x at hx
      change posPartC (a - b) x + b x = a x + negPartC (a - b) x
      linarith
    have hval := congrArg (jordanVal φ) heq
    rw [jordanVal_add φ (posPartC_nonneg _) hb, jordanVal_add φ ha (negPartC_nonneg _)] at hval
    change jordanVal φ (posPartC (a - b)) - jordanVal φ (negPartC (a - b)) =
      jordanVal φ a - jordanVal φ b
    linarith
  have hF_add : ∀ f g : C(K, ℝ), F (f + g) = F f + F g := by
    intro f g
    have heq : f + g = (posPartC f + posPartC g) - (negPartC f + negPartC g) := by
      calc
        f + g = (posPartC f - negPartC f) + (posPartC g - negPartC g) := by
          rw [posPartC_sub_negPartC, posPartC_sub_negPartC]
        _ = (posPartC f + posPartC g) - (negPartC f + negPartC g) := by abel
    rw [heq, hF_sub _ _ (fun x ↦ add_nonneg (posPartC_nonneg f x) (posPartC_nonneg g x))
      (fun x ↦ add_nonneg (negPartC_nonneg f x) (negPartC_nonneg g x)),
      jordanVal_add φ (posPartC_nonneg f) (posPartC_nonneg g),
      jordanVal_add φ (negPartC_nonneg f) (negPartC_nonneg g)]
    dsimp only [F]
    ring
  have hF_smul : ∀ (c : ℝ) (f : C(K, ℝ)), F (c • f) = c * F f := by
    intro c f
    rcases le_total 0 c with hc | hc
    · have heq : c • f = c • posPartC f - c • negPartC f := by
        rw [← smul_sub, posPartC_sub_negPartC]
      rw [heq, hF_sub _ _ (fun x ↦ mul_nonneg hc (posPartC_nonneg f x))
        (fun x ↦ mul_nonneg hc (negPartC_nonneg f x)),
        jordanVal_smul φ hc (posPartC_nonneg f), jordanVal_smul φ hc (negPartC_nonneg f)]
      dsimp only [F]
      ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have heq : c • f = (-c) • negPartC f - (-c) • posPartC f := by
        rw [← smul_sub, neg_smul, ← smul_neg, neg_sub, posPartC_sub_negPartC]
      rw [heq, hF_sub _ _ (fun x ↦ mul_nonneg hnc (negPartC_nonneg f x))
        (fun x ↦ mul_nonneg hnc (posPartC_nonneg f x)),
        jordanVal_smul φ hnc (negPartC_nonneg f), jordanVal_smul φ hnc (posPartC_nonneg f)]
      dsimp only [F]
      ring
  have hF_bdd : ∀ f : C(K, ℝ), ‖F f‖ ≤ ‖φ‖ * ‖f‖ := by
    intro f
    have hp := jordanVal_nonneg φ (posPartC_nonneg f)
    have hn := jordanVal_nonneg φ (negPartC_nonneg f)
    have hsum : jordanVal φ (posPartC f) + jordanVal φ (negPartC f) ≤ ‖φ‖ * ‖f‖ := by
      rw [← jordanVal_add φ (posPartC_nonneg f) (negPartC_nonneg f)]
      exact (jordanVal_le_norm φ fun x ↦
          add_nonneg (posPartC_nonneg f x) (negPartC_nonneg f x)).trans
        (mul_le_mul_of_nonneg_left (norm_posPartC_add_negPartC f) (norm_nonneg φ))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [F]; linarith, by dsimp only [F]; linarith⟩
  let ψ₁ : StrongDual ℝ C(K, ℝ) :=
    LinearMap.mkContinuous
      { toFun := F
        map_add' := hF_add
        map_smul' := hF_smul }
      ‖φ‖ hF_bdd
  have hψ₁_nonneg : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ψ₁ f = jordanVal φ f := fun f hf ↦ by
    have h0 : jordanVal φ (0 : C(K, ℝ)) = 0 := by
      simpa using jordanVal_smul φ (c := 0) le_rfl (f := (0 : C(K, ℝ))) (fun _ ↦ le_rfl)
    calc
      ψ₁ f = F (f - 0) := by change F f = F (f - 0); rw [sub_zero]
      _ = jordanVal φ f - jordanVal φ 0 := hF_sub f 0 hf (fun _ ↦ le_rfl)
      _ = jordanVal φ f := by rw [h0, sub_zero]
  refine ⟨ψ₁, ψ₁ - φ, fun f hf ↦ ?_, fun f hf ↦ ?_, by abel⟩
  · rw [hψ₁_nonneg f hf]; exact jordanVal_nonneg φ hf
  · change ψ₁ f - φ f ≥ 0
    rw [hψ₁_nonneg f hf]
    linarith [le_jordanVal φ hf]

end JordanDecomp

section AtomicAndScattered

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [CompactSpace K] in
private lemma exists_pairwise_disjoint_open_nhds (F : Finset K) :
    ∃ V : K → Set K, (∀ x ∈ F, IsOpen (V x) ∧ x ∈ V x) ∧
      (F : Set K).Pairwise fun x y ↦ Disjoint (V x) (V y) := by
  classical
  have hsep : ∀ p : { q : K × K // q.1 ≠ q.2 },
      ∃ UV : Set K × Set K, IsOpen UV.1 ∧ IsOpen UV.2 ∧
        p.1.1 ∈ UV.1 ∧ p.1.2 ∈ UV.2 ∧ Disjoint UV.1 UV.2 := fun p ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation p.2
    exact ⟨(U, V), hU, hV, hxU, hyV, hdisj⟩
  choose sep hsep_spec using hsep
  let V : K → Set K := fun x ↦
    (⋂ (y ∈ F) (hxy : x ≠ y), (sep ⟨(x, y), hxy⟩).1) ∩
    (⋂ (y ∈ F) (hyx : y ≠ x), (sep ⟨(y, x), hyx⟩).2)
  refine ⟨V, fun x _ ↦ ⟨?_, ?_⟩, fun x hx y hy hxy ↦ ?_⟩
  · refine IsOpen.inter ?_ ?_
    · refine isOpen_biInter_finset fun y _ ↦ ?_
      by_cases h : x ≠ y
      · simpa [h] using (hsep_spec ⟨(x, y), h⟩).1
      · simp [h]
    · refine isOpen_biInter_finset fun y _ ↦ ?_
      by_cases h : y ≠ x
      · simpa [h] using (hsep_spec ⟨(y, x), h⟩).2.1
      · simp [h]
  · refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter]
      intro y _ hxy
      exact (hsep_spec ⟨(x, y), hxy⟩).2.2.1
    · simp only [Set.mem_iInter]
      intro y _ hyx
      exact (hsep_spec ⟨(y, x), hyx⟩).2.2.2.1
  · dsimp only
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 : z ∈ (sep ⟨(x, y), hxy⟩).1 := by
      have := hzx.1
      simp only [Set.mem_iInter] at this
      exact this y hy hxy
    have h2 : z ∈ (sep ⟨(x, y), hxy⟩).2 := by
      have := hzy.2
      simp only [Set.mem_iInter] at this
      exact this x hx hxy
    exact Set.disjoint_left.mp (hsep_spec ⟨(x, y), hxy⟩).2.2.2.2 h1 h2

private lemma sum_atomicMass_mul_le {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (F : Finset K) {h : C(K, ℝ)} (hh : ∀ y, 0 ≤ h y) :
    ∑ x ∈ F, atomicMass ψ x * h x ≤ ψ h := by
  classical
  let F' : Finset K := F.filter fun x ↦ 0 < h x
  have hsum_eq : ∑ x ∈ F, atomicMass ψ x * h x = ∑ x ∈ F', atomicMass ψ x * h x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpos : 0 < h x
    · simp [hpos]
    · have h0 : h x = 0 := le_antisymm (not_lt.mp hpos) (hh x)
      simp [h0]
  rw [hsum_eq]
  obtain ⟨V, hV_open, hV_disj⟩ := exists_pairwise_disjoint_open_nhds F'
  have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * ∑ x ∈ F', atomicMass ψ x * h x ≤ ψ h := by
    intro θ hθ0 hθ1
    have hu_ex : ∀ x ∈ F', ∃ u : C(K, ℝ),
        (∀ y, u y ∈ Set.Icc (0 : ℝ) 1) ∧ u x = 1 ∧
          ∀ y, y ∉ V x ∩ { z : K | θ * h x < h z } → u y = 0 := by
      intro x hxF
      let W : Set K := V x ∩ { z : K | θ * h x < h z }
      have hW_open : IsOpen W :=
        (hV_open x hxF).1.inter (isOpen_lt continuous_const h.continuous)
      have hx_pos : 0 < h x := (Finset.mem_filter.mp hxF).2
      have hxW : x ∈ W := ⟨(hV_open x hxF).2, show θ * h x < h x by nlinarith⟩
      obtain ⟨u, hu0, hu1, huIcc⟩ := exists_continuous_zero_one_of_isClosed
        hW_open.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hxW))
      exact ⟨u, huIcc, hu1 (Set.mem_singleton x), fun y hy ↦ hu0 hy⟩
    choose u hu_spec using fun x : F' ↦ hu_ex x.1 x.2
    let Sfun : C(K, ℝ) := ∑ x ∈ F'.attach, (θ * h x.1) • u x
    have hSfun_le : ∀ y : K, Sfun y ≤ h y := by
      intro y
      have hSval : Sfun y = ∑ x ∈ F'.attach, (θ * h x.1) * u x y := by
        simp [Sfun, ContinuousMap.coe_sum, Finset.sum_apply]
      rw [hSval]
      by_cases hex : ∃ x ∈ F'.attach, y ∈ V x.1 ∩ { z : K | θ * h x.1 < h z }
      · obtain ⟨x₀, hx₀, hyW₀⟩ := hex
        have hsingle : ∑ x ∈ F'.attach, (θ * h x.1) * u x y =
            (θ * h x₀.1) * u x₀ y := by
          refine Finset.sum_eq_single x₀ (fun x _ hne ↦ ?_) (fun h ↦ absurd hx₀ h)
          have hnotV : y ∉ V x.1 := fun hyVx ↦
            Set.disjoint_left.mp (hV_disj x.2 x₀.2 (Subtype.coe_ne_coe.mpr hne)) hyVx hyW₀.1
          rw [(hu_spec x).2.2 y fun hyW ↦ hnotV hyW.1, mul_zero]
        rw [hsingle]
        have hx₀_pos : 0 < h x₀.1 := (Finset.mem_filter.mp x₀.2).2
        calc
          θ * h x₀.1 * u x₀ y ≤ θ * h x₀.1 * 1 :=
            mul_le_mul_of_nonneg_left ((hu_spec x₀).1 y).2 (mul_nonneg hθ0.le hx₀_pos.le)
          _ = θ * h x₀.1 := mul_one _
          _ ≤ h y := hyW₀.2.le
      · push Not at hex
        have hzero : ∑ x ∈ F'.attach, (θ * h x.1) * u x y = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [(hu_spec x).2.2 y (hex x hx), mul_zero]
        rw [hzero]
        exact hh y
    have hψS : ψ Sfun ≤ ψ h := isPositiveFunctional_mono hψ hSfun_le
    have hψS_ge : θ * ∑ x ∈ F', atomicMass ψ x * h x ≤ ψ Sfun := by
      have h1 : ψ Sfun = ∑ x ∈ F'.attach, (θ * h x.1) * ψ (u x) := by
        simp [Sfun, map_sum, map_smul, smul_eq_mul]
      rw [h1, Finset.mul_sum, ← Finset.sum_attach F']
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx_pos : 0 < h x.1 := (Finset.mem_filter.mp x.2).2
      have hmass : atomicMass ψ x.1 ≤ ψ (u x) :=
        atomicMass_le_apply hψ (fun y ↦ ((hu_spec x).1 y).1) (hu_spec x).2.1
      calc
        θ * (atomicMass ψ x.1 * h x.1) = (θ * h x.1) * atomicMass ψ x.1 := by ring
        _ ≤ (θ * h x.1) * ψ (u x) :=
          mul_le_mul_of_nonneg_left hmass (mul_nonneg hθ0.le hx_pos.le)
    exact hψS_ge.trans hψS
  by_contra hgt
  push Not at hgt
  let S : ℝ := ∑ x ∈ F', atomicMass ψ x * h x
  have hS_pos : 0 < S := lt_of_le_of_lt (hψ h hh) hgt
  have hθ_lt : ψ h / S < 1 := (div_lt_one hS_pos).mpr hgt
  let θ : ℝ := max (1 / 2) ((1 + ψ h / S) / 2)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθ_gt : ψ h / S < θ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hmul : ψ h < θ * S := (div_lt_iff₀ hS_pos).mp hθ_gt
  linarith [htheta θ hθ0 hθ1]

private lemma exists_atomless_decomp {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) :
    ∃ (ψ_at ν : StrongDual ℝ C(K, ℝ)),
      ψ = ψ_at + ν ∧
      ψ_at ∈ (Submodule.span ℝ
        (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure ∧
      IsPositiveFunctional ν ∧
      ∀ (x : K) (ε : ℝ), 0 < ε → ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε := by
  have hm_sum : Summable (atomicMass ψ) :=
    summable_of_sum_le (fun x ↦ atomicMass_nonneg hψ x) fun F ↦ by
      simpa using sum_atomicMass_mul_le hψ F
        (h := ContinuousMap.const K (1 : ℝ)) fun _ ↦ zero_le_one
  have hterm_sum : Summable (fun x : K ↦
      atomicMass ψ x • (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))) := by
    refine Summable.of_norm_bounded hm_sum fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (atomicMass_nonneg hψ x)]
    have hev : ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        rw [one_mul]; exact f.norm_coe_le_norm x
    calc
      atomicMass ψ x * ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))‖
        ≤ atomicMass ψ x * 1 := mul_le_mul_of_nonneg_left hev (atomicMass_nonneg hψ x)
      _ = atomicMass ψ x := mul_one _
  let ψ_at : StrongDual ℝ C(K, ℝ) :=
    ∑' x : K, atomicMass ψ x • (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))
  let ν : StrongDual ℝ C(K, ℝ) := ψ - ψ_at
  have hmem_cl : ψ_at ∈ (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hterm_sum.hasSum (Eventually.of_forall fun F ↦ ?_)
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  have hψ_at_apply : ∀ f : C(K, ℝ),
      HasSum (fun x : K ↦ atomicMass ψ x * f x) (ψ_at f) := fun f ↦ by
    let ev : StrongDual ℝ C(K, ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ f
    have hmap := hterm_sum.hasSum.map ev ev.continuous
    simpa [ev, ψ_at, Function.comp_def, smul_eq_mul] using hmap
  have hν_pos : IsPositiveFunctional ν := fun f hf ↦ by
    have hle : ψ_at f ≤ ψ f :=
      le_of_tendsto (hψ_at_apply f) (Eventually.of_forall fun F ↦ sum_atomicMass_mul_le hψ F hf)
    change 0 ≤ ψ f - ψ_at f
    linarith
  have hν_atomless : ∀ (x : K) (ε : ℝ), 0 < ε →
      ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε := by
    intro x ε hε
    obtain ⟨r, ⟨f, hf, hfx, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (atomicMass_nonempty ψ x) (lt_add_of_pos_right (atomicMass ψ x) hε)
    have hge : atomicMass ψ x ≤ ψ_at f := by
      have hterm := (hψ_at_apply f).summable.le_tsum x fun y _ ↦
        mul_nonneg (atomicMass_nonneg hψ y) (hf y)
      rw [(hψ_at_apply f).tsum_eq, hfx, mul_one] at hterm
      exact hterm
    refine ⟨f, hf, hfx, ?_⟩
    change ψ f - ψ_at f < ε
    linarith
  exact ⟨ψ_at, ν, by dsimp only [ν]; abel, hmem_cl, hν_pos, hν_atomless⟩

private lemma eq_zero_of_atomless_of_isScatteredSpace
    (hK : TopologicalSpace.IsScatteredSpace K) {ν : StrongDual ℝ C(K, ℝ)}
    (hν_pos : IsPositiveFunctional ν)
    (hν_atomless : ∀ (x : K) (ε : ℝ), 0 < ε →
      ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε) : ν = 0 := by
  let IsNullOpen : Set K → Prop := fun U ↦
    IsOpen U ∧ ∀ f : C(K, ℝ), (∀ y, 0 ≤ f y) → (∀ y, y ∉ U → f y = 0) → ν f = 0
  let U₀ : Set K := ⋃ (U : Set K) (_ : IsNullOpen U), U
  have hU₀_open : IsOpen U₀ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1
  let Z : Set K := U₀ᶜ
  have hcompact_dom : ∀ E : Set K, IsCompact E → E ⊆ U₀ →
      ∃ g : C(K, ℝ), (∀ y, 0 ≤ g y) ∧ ν g = 0 ∧ ∀ y ∈ E, 1 ≤ g y := by
    intro E hE_cpt hEU₀
    have hloc : ∀ y : E, ∃ g : C(K, ℝ),
        (∀ z, 0 ≤ g z) ∧ ν g = 0 ∧ 1 / 2 < g y.1 := fun y ↦ by
      have hyU₀ : y.1 ∈ U₀ := hEU₀ y.2
      simp only [U₀, Set.mem_iUnion, exists_prop] at hyU₀
      obtain ⟨U, hU_null, hyU⟩ := hyU₀
      obtain ⟨u, hu0, hu1, huIcc⟩ := exists_continuous_zero_one_of_isClosed
        hU_null.1.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hyU))
      refine ⟨u, fun z ↦ (huIcc z).1, hU_null.2 u (fun z ↦ (huIcc z).1) (fun z hz ↦ hu0 hz), ?_⟩
      rw [hu1 (Set.mem_singleton y.1)]; norm_num
    choose gy hgy_nonneg hgy_zero hgy_gt using hloc
    let V : E → Set K := fun y ↦ { z : K | 1 / 2 < gy y z }
    have hV_open : ∀ y : E, IsOpen (V y) := fun y ↦
      isOpen_lt continuous_const (gy y).continuous
    have hcover : E ⊆ ⋃ y : E, V y := fun z hz ↦
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hgy_gt ⟨z, hz⟩⟩
    obtain ⟨s, hs⟩ := hE_cpt.elim_finite_subcover V hV_open hcover
    let g : C(K, ℝ) := (2 : ℝ) • ∑ y ∈ s, gy y
    refine ⟨g, fun z ↦ ?_, ?_, fun z hzE ↦ ?_⟩
    · simp only [g, coe_smul, Pi.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ hgy_nonneg y z)
    · simp only [g, map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_eq_zero fun y _ ↦ hgy_zero y, mul_zero]
    · have hzU := hs hzE
      simp only [Set.mem_iUnion, exists_prop] at hzU
      obtain ⟨y₀, hy₀s, hy₀V⟩ := hzU
      have hle_sum : gy y₀ z ≤ ∑ y ∈ s, gy y z :=
        Finset.single_le_sum (f := fun y ↦ gy y z) (fun y _ ↦ hgy_nonneg y z) hy₀s
      simp only [g, coe_smul, Pi.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply]
      linarith [show (1 / 2 : ℝ) < gy y₀ z from hy₀V]
  have hZ_empty : Z = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀Z, W, hW_open, hWZ⟩ := hK Z (Set.nonempty_iff_ne_empty.mpr hne)
    have hW_null : IsNullOpen W := by
      refine ⟨hW_open, fun f hf_nonneg hf_supp ↦ ?_⟩
      refine le_antisymm ?_ (hν_pos f hf_nonneg)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let M : ℝ := ‖f‖ + 1
      have hM_pos : 0 < M := by positivity
      have hν1_nonneg : 0 ≤ ν (ContinuousMap.const K (1 : ℝ)) := hν_pos _ fun _ ↦ zero_le_one
      let η : ℝ := ε / (2 * (ν (ContinuousMap.const K (1 : ℝ)) + 1))
      have hη_pos : 0 < η := by positivity
      obtain ⟨u, hu_nonneg, hux₀, hu_lt⟩ := hν_atomless x₀ (ε / (4 * M)) (by positivity)
      let E : Set K := { y : K | η ≤ f y } ∩ { y : K | u y ≤ 1 / 2 }
      have hE_closed : IsClosed E :=
        (isClosed_le continuous_const f.continuous).inter
          (isClosed_le u.continuous continuous_const)
      have hEU₀ : E ⊆ U₀ := by
        intro y hyE
        by_contra hyZ
        have hy_memZ : y ∈ Z := hyZ
        have hyW : y ∈ W := by
          by_contra hnotW
          have h0 : f y = 0 := hf_supp y hnotW
          have hy1 : η ≤ f y := hyE.1
          linarith
        have hy_eq : y = x₀ := by
          have : y ∈ W ∩ Z := ⟨hyW, hy_memZ⟩
          rwa [hWZ, Set.mem_singleton_iff] at this
        subst hy_eq
        have hy2 : u y ≤ 1 / 2 := hyE.2
        linarith
      obtain ⟨g, hg_nonneg, hg_zero, hg_ge⟩ := hcompact_dom E hE_closed.isCompact hEU₀
      let H : C(K, ℝ) := η • ContinuousMap.const K (1 : ℝ) + (2 * M) • u + M • g
      have hfH : ∀ y : K, f y ≤ H y := fun y ↦ by
        have hfy_le : f y ≤ ‖f‖ :=
          (le_abs_self (f y)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
        change f y ≤ η * 1 + (2 * M) * u y + M * g y
        by_cases h1 : f y < η
        · have ht2 : 0 ≤ (2 * M) * u y := mul_nonneg (by positivity) (hu_nonneg y)
          have ht3 : 0 ≤ M * g y := mul_nonneg hM_pos.le (hg_nonneg y)
          linarith
        · push Not at h1
          by_cases h2 : u y ≤ 1 / 2
          · have hyE : y ∈ E := ⟨h1, h2⟩
            have ht2 : 0 ≤ (2 * M) * u y := mul_nonneg (by positivity) (hu_nonneg y)
            have ht3 : M ≤ M * g y := by nlinarith [hg_ge y hyE]
            linarith
          · push Not at h2
            have ht3 : 0 ≤ M * g y := mul_nonneg hM_pos.le (hg_nonneg y)
            nlinarith
      have hνf_le : ν f ≤ ν H := isPositiveFunctional_mono hν_pos hfH
      have hνH : ν H = η * ν (ContinuousMap.const K (1 : ℝ)) + (2 * M) * ν u + M * ν g := by
        simp [H, map_add, map_smul, smul_eq_mul]
      rw [hνH, hg_zero, mul_zero, add_zero] at hνf_le
      have hterm1 : η * ν (ContinuousMap.const K (1 : ℝ)) ≤ ε / 2 := by
        dsimp only [η]
        have hden : 0 < 2 * (ν (ContinuousMap.const K (1 : ℝ)) + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
      have hterm2 : (2 * M) * ν u < ε / 2 := by
        calc
          (2 * M) * ν u < (2 * M) * (ε / (4 * M)) := mul_lt_mul_of_pos_left hu_lt (by positivity)
          _ = ε / 2 := by field_simp; ring
      linarith
    have hx₀U₀ : x₀ ∈ U₀ := by
      simp only [U₀, Set.mem_iUnion, exists_prop]
      exact ⟨W, hW_null, (hWZ.symm ▸ Set.mem_singleton x₀).1⟩
    exact hx₀Z hx₀U₀
  have huniv_sub : (Set.univ : Set K) ⊆ U₀ := fun x _ ↦ by
    by_contra hxZ
    have : x ∈ Z := hxZ
    rw [hZ_empty] at this
    exact this
  obtain ⟨g, -, hg_zero, hg_ge⟩ := hcompact_dom Set.univ isCompact_univ huniv_sub
  have h1_le : ν (ContinuousMap.const K (1 : ℝ)) ≤ ν g :=
    isPositiveFunctional_mono hν_pos fun x ↦ hg_ge x (Set.mem_univ x)
  rw [hg_zero] at h1_le
  exact isPositiveFunctional_eq_zero_of_apply_one hν_pos
    (le_antisymm h1_le (hν_pos _ fun _ ↦ zero_le_one))

/-- **Rudin's Atomic Dual Theorem for Scattered Compacta**: for every compact Hausdorff scattered
space `K : Type u`, the real linear span of the Dirac evaluation functionals `evalCLM ℝ x`
(`x : K`) is norm-dense in `StrongDual ℝ C(K, ℝ)`. -/
theorem topologicalClosure_span_range_evalCLM_of_isScatteredSpace
    (hK : TopologicalSpace.IsScatteredSpace K) :
    (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure = ⊤ := by
  let S := (Submodule.span ℝ
    (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure
  refine eq_top_iff.mpr fun φ _ ↦ ?_
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩ := exists_jordan_decomp φ
  obtain ⟨ψ₁_at, ν₁, h₁_eq, h₁_mem, hν₁_pos, hν₁_atom⟩ := exists_atomless_decomp hψ₁
  obtain ⟨ψ₂_at, ν₂, h₂_eq, h₂_mem, hν₂_pos, hν₂_atom⟩ := exists_atomless_decomp hψ₂
  have hν₁_zero : ν₁ = 0 := eq_zero_of_atomless_of_isScatteredSpace hK hν₁_pos hν₁_atom
  have hν₂_zero : ν₂ = 0 := eq_zero_of_atomless_of_isScatteredSpace hK hν₂_pos hν₂_atom
  rw [h₁_eq, h₂_eq, hν₁_zero, hν₂_zero, add_zero, add_zero]
  exact S.sub_mem h₁_mem h₂_mem

end AtomicAndScattered

end ScatteredDual

end ContinuousMap

end
