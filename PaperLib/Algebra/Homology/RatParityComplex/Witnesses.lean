module

public import PaperLib.Algebra.Homology.RatParityComplex.ShiftedColumn
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Rational-Parity Shifted-Column Witnesses

Constructs concrete `[Nontrivial]` positive and hypothesis-sharpness shifted-column complexes over
$\mathbb{Q}$ in ambient dimension $n = 2$:
- `sphereShiftedComplex`: zero-differential shifted-column complex modeling $H_*(S^2; \mathbb{Q})$
  (`baseEuler = 2 ≠ 0`), witnessing the minimum and maximum support degrees, unbounded positive and
  negative tails, infinite-dimensional homology at $R = 0$, and parameter recovery distinguishing
  $R = 1$ from $R = -1$ (`witness_sphere_pos_neg_zero`).
- `torusShiftedComplex`: shifted-column complex modeling $H_*(T^2; \mathbb{Q})$ (`baseEuler = 0`) at
  $R = 1 > 0$ with an explicit strictly filtration-lowering differential that contracts all degrees
  $k > 2$, witnessing sharpness of the `baseEuler ≠ 0` hypothesis in
  `RatParityComplex.ShiftedColumnComplex.not_bddAbove_support_of_pos`
  (`witness_torus_bounded_tail`).

## Main declarations

- `RatParityComplex.sphereBase`, `RatParityComplex.sphereShiftedComplex`,
  `RatParityComplex.baseEuler_sphereShiftedComplex`,
  `RatParityComplex.witness_sphere_pos_neg_zero`.
- `RatParityComplex.torusBase`, `RatParityComplex.torusShiftedComplex`,
  `RatParityComplex.baseEuler_torusShiftedComplex`,
  `RatParityComplex.witness_torus_bounded_tail`.
-/

public section

open scoped DirectSum

namespace RatParityComplex

section Witnesses

/-- Base graded vector space modeling `H_*(S²; ℚ)` (`base 0 = ℚ`, `base 2 = ℚ`, trivial
elsewhere), with `n = 2` and `baseEuler = 2 ≠ 0`. -/
@[expose] def sphereBase : ℕ → Type
  | 0 => ℚ
  | 2 => ℚ
  | _ => PUnit

instance instAddCommGroupSphereBase : ∀ j, AddCommGroup (sphereBase j)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | 2 => inferInstanceAs (AddCommGroup ℚ)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit)

instance instModuleSphereBase : ∀ j, Module ℚ (sphereBase j)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | 2 => inferInstanceAs (Module ℚ ℚ)
  | 1 => inferInstanceAs (Module ℚ PUnit)
  | _ + 3 => inferInstanceAs (Module ℚ PUnit)

/-- Zero-differential shifted-column complex with `n = 2` and `sphereBase` at parameter `R`. -/
@[expose] def sphereShiftedComplex (R : ℚ) : ShiftedColumnComplex ℚ 2 R where
  base := sphereBase
  addCommGroup := instAddCommGroupSphereBase
  module := instModuleSphereBase
  finite j _ := match j with
    | 0 | 2 => inferInstanceAs (Module.Finite ℚ ℚ)
    | 1 | _ + 3 => inferInstanceAs (Module.Finite ℚ PUnit)
  vanish j hj := match j with
    | 0 | 1 | 2 => by omega
    | _ + 3 => inferInstanceAs (Subsingleton PUnit)
  d _ _ := 0
  d_comp_d _ _ _ := rfl
  d_strictlyLowering _ _ _ _ _ _ := rfl

/-- The Euler characteristic of `sphereShiftedComplex R` is `2 ≠ 0`. -/
theorem baseEuler_sphereShiftedComplex (R : ℚ) : (sphereShiftedComplex R).baseEuler = 2 := by
  rw [ShiftedColumnComplex.baseEuler_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : Module.finrank ℚ ((sphereShiftedComplex R).base 0) = 1 := Module.finrank_self ℚ
  have : Subsingleton ((sphereShiftedComplex R).base 1) := inferInstanceAs (Subsingleton PUnit)
  have h1 : Module.finrank ℚ ((sphereShiftedComplex R).base 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h2 : Module.finrank ℚ ((sphereShiftedComplex R).base 2) = 1 := Module.finrank_self ℚ
  rw [h0, h1, h2]; norm_num

/-- Positive `[Nontrivial]` witnesses over `ℚ` for `n = 2`, `sphereBase`, and `R = 1, -1, 0`:
minimum/maximum support degrees, unbounded tails, infinite homology at `R = 0`, and parameter
recovery distinguishing `R = 1` from `R = -1`. -/
theorem witness_sphere_pos_neg_zero :
    ((1 : ℚ) ∈ (sphereShiftedComplex 1).toRatParityComplex.support ∧
      ¬ BddAbove (sphereShiftedComplex 1).toRatParityComplex.support) ∧
    ((-1 : ℚ) ∈ (sphereShiftedComplex (-1)).toRatParityComplex.support ∧
      ¬ BddBelow (sphereShiftedComplex (-1)).toRatParityComplex.support) ∧
    (¬ Module.Finite ℚ ((sphereShiftedComplex 0).toRatParityComplex.homology (-1) 1)) ∧
    ¬ IsGradedEquiv (sphereShiftedComplex 1).toRatParityComplex
        (sphereShiftedComplex (-1)).toRatParityComplex := by
  have hχ : ∀ R : ℚ, (sphereShiftedComplex R).baseEuler ≠ 0 := fun R ↦ by
    rw [baseEuler_sphereShiftedComplex]; norm_num
  have : Nontrivial ((sphereShiftedComplex 1).base 0) := inferInstanceAs (Nontrivial ℚ)
  have : Nontrivial ((sphereShiftedComplex (-1)).base 2) := inferInstanceAs (Nontrivial ℚ)
  have : Nontrivial ((sphereShiftedComplex 0).base 0) := inferInstanceAs (Nontrivial ℚ)
  have : Subsingleton ((sphereShiftedComplex 0).base 1) := inferInstanceAs (Subsingleton PUnit)
  have hpos :=
    ShiftedColumnComplex.support_min_of_pos (sphereShiftedComplex 1) (by omega) (by norm_num)
  have hneg :=
    ShiftedColumnComplex.support_max_of_neg (sphereShiftedComplex (-1)) (by omega) (by norm_num)
  have hzero :=
    ShiftedColumnComplex.support_and_infinite_of_zero (sphereShiftedComplex 0) (by omega)
  refine ⟨⟨by convert hpos.1 using 1; norm_num,
      ShiftedColumnComplex.not_bddAbove_support_of_pos _ (by omega) (by norm_num) (hχ 1)⟩,
    ⟨by convert hneg.1 using 1; norm_num,
      ShiftedColumnComplex.not_bddBelow_support_of_neg _ (by omega) (by norm_num) (hχ (-1))⟩,
    ?_, fun heq ↦ ?_⟩
  · intro hfin
    have hnorm' : -(((2 : ℕ) : ℚ) - 1) = -1 := by norm_num
    have hpar : ((2 - 1 : ℕ) : ZMod 2) = 1 := by decide
    have hfin' : Module.Finite ℚ
        ((sphereShiftedComplex 0).toRatParityComplex.homology (-(((2 : ℕ) : ℚ) - 1))
          ((2 - 1 : ℕ) : ZMod 2)) := by
      have htransport : ∀ {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2} (hk : k₁ = k₂) (hε : ε₁ = ε₂),
          Module.Finite ℚ ((sphereShiftedComplex 0).toRatParityComplex.homology k₂ ε₂) →
          Module.Finite ℚ ((sphereShiftedComplex 0).toRatParityComplex.homology k₁ ε₁) := by
        intro _ _ _ _ hk hε h; subst hk; subst hε; exact h
      exact htransport hnorm' hpar hfin
    exact hzero.2 hfin'
  · have : Nontrivial ((sphereShiftedComplex 1).base 2) := inferInstanceAs (Nontrivial ℚ)
    have : Subsingleton ((sphereShiftedComplex 1).base 1) := inferInstanceAs (Subsingleton PUnit)
    have : Nontrivial ((sphereShiftedComplex (-1)).base 0) := inferInstanceAs (Nontrivial ℚ)
    have : Subsingleton ((sphereShiftedComplex (-1)).base 1) := inferInstanceAs (Subsingleton PUnit)
    have h1eq := ShiftedColumnComplex.eq_param_of_gradedEquiv
      (sphereShiftedComplex 1) (sphereShiftedComplex (-1)) (by omega) (hχ (-1)) heq
    norm_num at h1eq

/-- Sharpness base graded vector space modeling `H_*(T²; ℚ)` (`base 0 = ℚ`, `base 1 = ℚ × ℚ`,
`base 2 = ℚ`, trivial elsewhere), with `n = 2` and `baseEuler = 0`. -/
@[expose] def torusBase : ℕ → Type
  | 0 => ℚ
  | 1 => ℚ × ℚ
  | 2 => ℚ
  | _ => PUnit

instance instAddCommGroupTorusBase : ∀ j, AddCommGroup (torusBase j)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | 1 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | 2 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit)

instance instModuleTorusBase : ∀ j, Module ℚ (torusBase j)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | 1 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | 2 => inferInstanceAs (Module ℚ ℚ)
  | _ + 3 => inferInstanceAs (Module ℚ PUnit)

private def torusMap : ∀ j, torusBase j →ₗ[ℚ] torusBase (j + 1)
  | 0 => LinearMap.inl ℚ ℚ ℚ
  | 1 => LinearMap.snd ℚ ℚ ℚ
  | _ + 2 => 0

private lemma torusMap_comp_torusMap : ∀ j (x : torusBase j), torusMap (j + 1) (torusMap j x) = 0
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

private def torusBackMap : ∀ j, torusBase (j + 1) →ₗ[ℚ] torusBase j
  | 0 => LinearMap.fst ℚ ℚ ℚ
  | 1 => LinearMap.inr ℚ ℚ ℚ
  | _ + 2 => 0

private def torusStepIdx {k : ℚ} {ε : ZMod 2} (idx : ShiftedIdx 2 1 k ε)
    (hp : 2 ≤ (idx.1.1 : ℕ)) (hj : idx.1.2.1 < 2) : ShiftedIdx 2 1 (k - 1) (ε + 1) :=
  ⟨(⟨(idx.1.1 : ℕ) - 1, by omega⟩, ⟨idx.1.2.1 + 1, by omega⟩), by
      have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg ⊢
      have hsub : (((idx.1.1 : ℕ) - 1 : ℕ) : ℚ) = (idx.1.1 : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      change 2 * (((idx.1.1 : ℕ) - 1 : ℕ) : ℚ) * 1 - ((2 : ℕ) - 1) +
        ((idx.1.2.1 + 1 : ℕ) : ℚ) = k - 1
      rw [hsub, Nat.cast_add, Nat.cast_one]; linarith, by
      have hpar := idx.2.2; rw [shiftedParity_def] at hpar ⊢
      change ((idx.1.2.1 + 1 + (2 - 1) : ℕ) : ZMod 2) = ε + 1
      rw [show idx.1.2.1 + 1 + (2 - 1) = idx.1.2.1 + (2 - 1) + 1 by omega, Nat.cast_add,
        Nat.cast_one, hpar]⟩

private def torusBackIdx {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2} (hk : k₁ + 1 = k₂) (hε : ε₁ + 1 = ε₂)
    (idx : ShiftedIdx 2 1 k₁ ε₁) (hj : 1 ≤ idx.1.2.1) : ShiftedIdx 2 1 k₂ ε₂ :=
  ⟨(⟨(idx.1.1 : ℕ) + 1, by omega⟩, ⟨idx.1.2.1 - 1, by omega⟩), by
      have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg ⊢
      have hsub : ((idx.1.2.1 - 1 : ℕ) : ℚ) = (idx.1.2.1 : ℚ) - 1 := by
        rw [Nat.cast_sub hj]; norm_num
      change 2 * (((idx.1.1 : ℕ) + 1 : ℕ) : ℚ) * 1 - ((2 : ℕ) - 1) +
        ((idx.1.2.1 - 1 : ℕ) : ℚ) = k₂
      rw [Nat.cast_add, Nat.cast_one, hsub]; linarith, by
      have hpar : ((idx.1.2.1 + 1 : ℕ) : ZMod 2) = ε₁ := idx.2.2
      change ((idx.1.2.1 - 1 + 1 : ℕ) : ZMod 2) = ε₂
      have h1 : ((idx.1.2.1 - 1 + 1 : ℕ) : ZMod 2) + 1 = ε₁ := by
        have : ((idx.1.2.1 - 1 + 1 + 1 : ℕ) : ZMod 2) = ε₁ :=
          (show idx.1.2.1 - 1 + 1 + 1 = idx.1.2.1 + 1 by omega) ▸ hpar
        simpa [Nat.cast_add] using this
      exact (zmod2_add_one_add_one _).symm.trans ((congrArg (· + 1) h1).trans hε)⟩

private noncomputable def torusDiffComp (k : ℚ) (ε : ZMod 2) (idx : ShiftedIdx 2 1 k ε) :
    torusBase idx.1.2.1 →ₗ[ℚ] (⨁ a : ShiftedIdx 2 1 (k - 1) (ε + 1), torusBase a.1.2.1) := by
  classical
  exact if h : 2 ≤ (idx.1.1 : ℕ) ∧ idx.1.2.1 < 2 then
    DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 (k - 1) (ε + 1) ↦ torusBase a.1.2.1)
      (torusStepIdx idx h.1 h.2) ∘ₗ
      (torusMap idx.1.2.1 : torusBase idx.1.2.1 →ₗ[ℚ] torusBase (torusStepIdx idx h.1 h.2).1.2.1)
  else 0

private noncomputable def torusDiff (k : ℚ) (ε : ZMod 2) :
    (⨁ a : ShiftedIdx 2 1 k ε, torusBase a.1.2.1) →ₗ[ℚ]
      (⨁ a : ShiftedIdx 2 1 (k - 1) (ε + 1), torusBase a.1.2.1) := by
  classical
  exact DirectSum.toModule ℚ _ _ (torusDiffComp k ε)

private lemma torusDiff_lof_pos {k : ℚ} {ε : ZMod 2} (idx : ShiftedIdx 2 1 k ε)
    (hp : 2 ≤ (idx.1.1 : ℕ)) (hj : idx.1.2.1 < 2) (x : torusBase idx.1.2.1) :
    torusDiff k ε (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k ε ↦ torusBase a.1.2.1) idx x) =
      DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 (k - 1) (ε + 1) ↦ torusBase a.1.2.1)
        (torusStepIdx idx hp hj)
        ((torusMap idx.1.2.1 :
          torusBase idx.1.2.1 →ₗ[ℚ] torusBase (torusStepIdx idx hp hj).1.2.1) x) := by
  classical
  have hcond : 2 ≤ (idx.1.1 : ℕ) ∧ idx.1.2.1 < 2 := ⟨hp, hj⟩
  simp only [torusDiff, DirectSum.toModule_lof, torusDiffComp, hcond]; rfl

private lemma torusDiff_lof_neg {k : ℚ} {ε : ZMod 2} (idx : ShiftedIdx 2 1 k ε)
    (h : ¬ (2 ≤ (idx.1.1 : ℕ) ∧ idx.1.2.1 < 2)) (x : torusBase idx.1.2.1) :
    torusDiff k ε (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k ε ↦ torusBase a.1.2.1) idx x) =
      0 := by
  classical
  simp only [torusDiff, DirectSum.toModule_lof, torusDiffComp, h, ↓reduceDIte]; rfl

private lemma torusDiff_comp_torusDiff (k : ℚ) (ε : ZMod 2) :
    torusDiff (k - 1) (ε + 1) ∘ₗ torusDiff k ε = 0 := by
  classical
  refine DirectSum.linearMap_ext ℚ fun idx ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases h1 : 2 ≤ (idx.1.1 : ℕ) ∧ idx.1.2.1 < 2
  · rw [torusDiff_lof_pos idx h1.1 h1.2 x]
    let idx1 := torusStepIdx idx h1.1 h1.2
    let y : torusBase idx1.1.2.1 :=
      (torusMap idx.1.2.1 : torusBase idx.1.2.1 →ₗ[ℚ] torusBase idx1.1.2.1) x
    change torusDiff (k - 1) (ε + 1) (DirectSum.lof ℚ _ _ idx1 y) = 0
    by_cases h2 : 2 ≤ (idx1.1.1 : ℕ) ∧ idx1.1.2.1 < 2
    · rw [torusDiff_lof_pos idx1 h2.1 h2.2 y]
      have hz : (torusMap idx1.1.2.1 :
          torusBase idx1.1.2.1 →ₗ[ℚ] torusBase (torusStepIdx idx1 h2.1 h2.2).1.2.1) y = 0 :=
        torusMap_comp_torusMap idx.1.2.1 x
      exact (congrArg (DirectSum.lof ℚ _ _ (torusStepIdx idx1 h2.1 h2.2)) hz).trans (map_zero _)
    · exact torusDiff_lof_neg idx1 h2 y
  · rw [torusDiff_lof_neg idx h1 x, map_zero]

/-- Sharpness witness for `not_bddAbove_support_of_pos`: a shifted-column complex with `n = 2`,
`R = 1 > 0`, and `torusBase` (`baseEuler = 0`), whose strictly-lowering differential cancels all
degrees `k > 2` so that its homology support is bounded above by `2`. -/
noncomputable def torusShiftedComplex : ShiftedColumnComplex ℚ 2 1 where
  base := torusBase
  addCommGroup := instAddCommGroupTorusBase
  module := instModuleTorusBase
  finite j _ := match j with
    | 0 | 2 => inferInstanceAs (Module.Finite ℚ ℚ)
    | 1 => inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
    | _ + 3 => inferInstanceAs (Module.Finite ℚ PUnit)
  vanish j hj := match j with
    | 0 | 1 | 2 => by omega
    | _ + 3 => inferInstanceAs (Subsingleton PUnit)
  d := torusDiff
  d_comp_d k ε x := LinearMap.congr_fun (torusDiff_comp_torusDiff k ε) x
  d_strictlyLowering k ε idx idx' x hle := by
    classical
    change DirectSum.component ℚ _ _ idx' (torusDiff k ε (DirectSum.lof ℚ _ _ idx x)) = 0
    by_cases h : 2 ≤ (idx.1.1 : ℕ) ∧ idx.1.2.1 < 2
    · rw [torusDiff_lof_pos idx h.1 h.2 x]
      let idx1 := torusStepIdx idx h.1 h.2
      let y : torusBase idx1.1.2.1 :=
        (torusMap idx.1.2.1 : torusBase idx.1.2.1 →ₗ[ℚ] torusBase idx1.1.2.1) x
      change DirectSum.component ℚ _ (fun a : ShiftedIdx 2 1 (k - 1) (ε + 1) ↦ torusBase a.1.2.1)
        idx' (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 (k - 1) (ε + 1) ↦ torusBase a.1.2.1)
          idx1 y) = 0
      have hne : idx1 ≠ idx' := fun heq ↦ by
        have hval : (idx.1.1 : ℕ) - 1 = (idx'.1.1 : ℕ) := congrArg (fun a ↦ (a.1.1 : ℕ)) heq
        have hle' : (idx.1.1 : ℕ) ≤ (idx'.1.1 : ℕ) := hle; omega
      rw [DirectSum.component.of]; simp [hne]
    · rw [torusDiff_lof_neg idx h x, map_zero]

/-- The Euler characteristic of `torusShiftedComplex` is `0`. -/
@[simp]
theorem baseEuler_torusShiftedComplex : torusShiftedComplex.baseEuler = 0 := by
  rw [ShiftedColumnComplex.baseEuler_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : Module.finrank ℚ (torusShiftedComplex.base 0) = 1 := Module.finrank_self ℚ
  have h1 : Module.finrank ℚ (torusShiftedComplex.base 1) = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2; rw [Module.finrank_prod, Module.finrank_self]
  have h2 : Module.finrank ℚ (torusShiftedComplex.base 2) = 1 := Module.finrank_self ℚ
  rw [h0, h1, h2]; norm_num

private noncomputable def torusBackDiff {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2}
    (hk : k₁ + 1 = k₂) (hε : ε₁ + 1 = ε₂) :
    (⨁ a : ShiftedIdx 2 1 k₁ ε₁, torusBase a.1.2.1) →ₗ[ℚ]
      (⨁ a : ShiftedIdx 2 1 k₂ ε₂, torusBase a.1.2.1) := by
  classical
  refine DirectSum.toModule ℚ _ _ fun idx ↦ ?_
  exact if hj : 1 ≤ idx.1.2.1 then
    have hback : (torusBackIdx hk hε idx hj).1.2.1 + 1 = idx.1.2.1 := by
      change idx.1.2.1 - 1 + 1 = idx.1.2.1; omega
    DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k₂ ε₂ ↦ torusBase a.1.2.1)
      (torusBackIdx hk hε idx hj) ∘ₗ
      torusBackMap (torusBackIdx hk hε idx hj).1.2.1 ∘ₗ
      (LinearEquiv.cast (R := ℚ) (M := torusBase) hback).symm.toLinearMap
  else 0

private lemma torusBackDiff_lof_pos {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2}
    (hk : k₁ + 1 = k₂) (hε : ε₁ + 1 = ε₂) (idx : ShiftedIdx 2 1 k₁ ε₁)
    (hj : 1 ≤ idx.1.2.1) (x : torusBase idx.1.2.1) :
    torusBackDiff hk hε
        (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k₁ ε₁ ↦ torusBase a.1.2.1) idx x) =
      DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k₂ ε₂ ↦ torusBase a.1.2.1)
        (torusBackIdx hk hε idx hj)
        (torusBackMap (torusBackIdx hk hε idx hj).1.2.1
          ((LinearEquiv.cast (R := ℚ) (M := torusBase)
            (show (torusBackIdx hk hε idx hj).1.2.1 + 1 = idx.1.2.1 by
              change idx.1.2.1 - 1 + 1 = idx.1.2.1; omega)).symm x)) := by
  classical
  simp only [torusBackDiff, DirectSum.toModule_lof, hj, ↓reduceDIte]; rfl

private lemma torusBackDiff_lof_neg {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2}
    (hk : k₁ + 1 = k₂) (hε : ε₁ + 1 = ε₂) (idx : ShiftedIdx 2 1 k₁ ε₁)
    (hj : ¬ 1 ≤ idx.1.2.1) (x : torusBase idx.1.2.1) :
    torusBackDiff hk hε
        (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 k₁ ε₁ ↦ torusBase a.1.2.1) idx x) = 0 := by
  classical
  simp only [torusBackDiff, DirectSum.toModule_lof, hj, ↓reduceDIte]; rfl

private lemma spaceCast_lof_torus {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2} (hk' : k₁ = k₂) (hε' : ε₁ = ε₂)
    (a : ShiftedIdx 2 1 k₁ ε₁) (v : torusBase a.1.2.1) :
    (torusShiftedComplex.toRatParityComplex.spaceCast hk' hε')
        (DirectSum.lof ℚ _ (fun x : ShiftedIdx 2 1 k₁ ε₁ ↦ torusBase x.1.2.1) a v) =
      DirectSum.lof ℚ _ (fun x : ShiftedIdx 2 1 k₂ ε₂ ↦ torusBase x.1.2.1)
        ⟨a.1, a.2.1.trans hk', a.2.2.trans hε'⟩ v := by
  subst hk'; subst hε'; rfl

private lemma lof_torus_eq_of_eq {k : ℚ} {ε : ZMod 2} {a b : ShiftedIdx 2 1 k ε}
    (hab : a = b) {u : torusBase a.1.2.1} {v : torusBase b.1.2.1} (huv : HEq u v) :
    DirectSum.lof ℚ _ (fun x : ShiftedIdx 2 1 k ε ↦ torusBase x.1.2.1) a u =
      DirectSum.lof ℚ _ (fun x : ShiftedIdx 2 1 k ε ↦ torusBase x.1.2.1) b v := by
  subst hab; cases huv; rfl

private lemma torus_homotopy_of_gt_two {k : ℚ} (hgt : 2 < k) (ε : ZMod 2)
    (z : torusShiftedComplex.toRatParityComplex.space k ε)
    (hz : torusDiff k ε z = 0) :
    torusShiftedComplex.toRatParityComplex.dIn k ε
      (torusBackDiff (k₁ := k) (k₂ := k + 1) (ε₁ := ε) (ε₂ := ε + 1) rfl rfl z) = z := by
  classical
  let dInL : (⨁ a : ShiftedIdx 2 1 (k + 1) (ε + 1), torusBase a.1.2.1) →ₗ[ℚ]
      (⨁ a : ShiftedIdx 2 1 k ε, torusBase a.1.2.1) :=
    torusShiftedComplex.toRatParityComplex.dIn k ε
  let sIn : (⨁ a : ShiftedIdx 2 1 k ε, torusBase a.1.2.1) →ₗ[ℚ]
      (⨁ a : ShiftedIdx 2 1 (k + 1) (ε + 1), torusBase a.1.2.1) :=
    torusBackDiff rfl rfl
  let sOut : (⨁ a : ShiftedIdx 2 1 (k - 1) (ε + 1), torusBase a.1.2.1) →ₗ[ℚ]
      (⨁ a : ShiftedIdx 2 1 k ε, torusBase a.1.2.1) :=
    torusBackDiff (by ring) (zmod2_add_one_add_one ε)
  suffices h : dInL ∘ₗ sIn + sOut ∘ₗ torusDiff k ε = LinearMap.id by
    let z' : ⨁ a : ShiftedIdx 2 1 k ε, torusBase a.1.2.1 := z
    have happ : dInL (sIn z') + sOut (torusDiff k ε z') = z' := LinearMap.congr_fun h z'
    have hz' : torusDiff k ε z' = 0 := hz
    rw [hz', map_zero, add_zero] at happ
    exact happ
  refine DirectSum.linearMap_ext ℚ fun idx ↦ LinearMap.ext fun x ↦ ?_
  have hlt := idx.1.2.2
  have hj_cases : idx.1.2.1 = 0 ∨ idx.1.2.1 = 1 ∨ idx.1.2.1 = 2 := by omega
  have hdeg : 2 * (idx.1.1 : ℚ) * 1 - ((2 : ℚ) - 1) + (idx.1.2.1 : ℚ) = k := by
    simpa [shiftedDeg_def] using idx.2.1
  have hp_ge2 : idx.1.2.1 < 2 → 2 ≤ (idx.1.1 : ℕ) := fun hj2 ↦ by
    have hq : (1 : ℚ) < (idx.1.1 : ℚ) := by
      have : (idx.1.2.1 : ℚ) ≤ 1 := by exact_mod_cast (show idx.1.2.1 ≤ 1 by omega)
      linarith
    have : 1 < (idx.1.1 : ℕ) := by exact_mod_cast hq
    omega
  cases idx with | mk val prop =>
    cases val with | mk p jj =>
      cases jj with | mk jv jlt =>
        dsimp at hj_cases hp_ge2 ⊢
        rcases hj_cases with rfl | rfl | rfl
        · -- `j = 0`: `sIn = 0`, `sOut ∘ d = id`
          have hp2 := hp_ge2 (by omega)
          let idx' : ShiftedIdx 2 1 k ε := ⟨(p, ⟨0, jlt⟩), prop⟩
          have hs0 : sIn (DirectSum.lof ℚ _ _ idx' x) = 0 :=
            torusBackDiff_lof_neg rfl rfl idx' (by change ¬ 1 ≤ 0; omega) x
          have hd0 : sOut (torusDiff k ε (DirectSum.lof ℚ _ _ idx' x)) =
              DirectSum.lof ℚ _ _ idx' x := by
            rw [torusDiff_lof_pos idx' hp2 (by change 0 < 2; omega) x]
            let idx1 := torusStepIdx idx' hp2 (by change 0 < 2; omega)
            let y : torusBase idx1.1.2.1 :=
              (torusMap idx'.1.2.1 : torusBase idx'.1.2.1 →ₗ[ℚ] torusBase idx1.1.2.1) x
            change sOut (DirectSum.lof ℚ _ _ idx1 y) = DirectSum.lof ℚ _ _ idx' x
            rw [torusBackDiff_lof_pos (by ring) (zmod2_add_one_add_one ε) idx1
              (by change 1 ≤ 1; omega) y]
            refine lof_torus_eq_of_eq ?_ HEq.rfl
            exact Subtype.ext (Prod.ext (Subtype.ext (by change (p : ℕ) - 1 + 1 = p; omega)) rfl)
          change dInL (sIn (DirectSum.lof ℚ _ _ idx' x)) +
            sOut (torusDiff k ε (DirectSum.lof ℚ _ _ idx' x)) = DirectSum.lof ℚ _ _ idx' x
          rw [hs0, map_zero, zero_add, hd0]
        · -- `j = 1`: `dIn ∘ sIn + sOut ∘ d = (x.1, 0) + (0, x.2) = x`
          have hp2 := hp_ge2 (by omega)
          let idx' : ShiftedIdx 2 1 k ε := ⟨(p, ⟨1, jlt⟩), prop⟩
          let x1 : torusBase idx'.1.2.1 := ((x : ℚ × ℚ).1, (0 : ℚ))
          let x2 : torusBase idx'.1.2.1 := ((0 : ℚ), (x : ℚ × ℚ).2)
          have h1 : dInL (sIn (DirectSum.lof ℚ _ _ idx' x)) = DirectSum.lof ℚ _ _ idx' x1 := by
            rw [torusBackDiff_lof_pos rfl rfl idx' (by change 1 ≤ 1; omega) x]
            let idxB := torusBackIdx (k₁ := k) (k₂ := k + 1) (ε₁ := ε) (ε₂ := ε + 1)
              rfl rfl idx' (by change 1 ≤ 1; omega)
            let y : torusBase idxB.1.2.1 := (x : ℚ × ℚ).1
            change torusShiftedComplex.toRatParityComplex.spaceCast _ _
              (torusDiff (k + 1) (ε + 1) (DirectSum.lof ℚ _ _ idxB y)) = _
            have hpB : 2 ≤ (idxB.1.1 : ℕ) := by change 2 ≤ (p : ℕ) + 1; omega
            rw [torusDiff_lof_pos idxB hpB (by change 0 < 2; omega) y]
            let idx2 := torusStepIdx idxB hpB (by change 0 < 2; omega)
            let w : torusBase idx2.1.2.1 :=
              (torusMap idxB.1.2.1 : torusBase idxB.1.2.1 →ₗ[ℚ] torusBase idx2.1.2.1) y
            change torusShiftedComplex.toRatParityComplex.spaceCast _ _
              (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 (k + 1 - 1) (ε + 1 + 1) ↦
                torusBase a.1.2.1) idx2 w) = _
            rw [spaceCast_lof_torus]
            refine lof_torus_eq_of_eq ?_ HEq.rfl
            exact Subtype.ext (Prod.ext (Subtype.ext (by change (p : ℕ) + 1 - 1 = p; omega)) rfl)
          have h2 : sOut (torusDiff k ε (DirectSum.lof ℚ _ _ idx' x)) =
              DirectSum.lof ℚ _ _ idx' x2 := by
            rw [torusDiff_lof_pos idx' hp2 (by change 1 < 2; omega) x]
            let idx1 := torusStepIdx idx' hp2 (by change 1 < 2; omega)
            let y : torusBase idx1.1.2.1 :=
              (torusMap idx'.1.2.1 : torusBase idx'.1.2.1 →ₗ[ℚ] torusBase idx1.1.2.1) x
            change sOut (DirectSum.lof ℚ _ _ idx1 y) = DirectSum.lof ℚ _ _ idx' x2
            rw [torusBackDiff_lof_pos (by ring) (zmod2_add_one_add_one ε) idx1
              (by change 1 ≤ 2; omega) y]
            refine lof_torus_eq_of_eq ?_ HEq.rfl
            exact Subtype.ext (Prod.ext (Subtype.ext (by change (p : ℕ) - 1 + 1 = p; omega)) rfl)
          change dInL (sIn (DirectSum.lof ℚ _ _ idx' x)) +
            sOut (torusDiff k ε (DirectSum.lof ℚ _ _ idx' x)) = DirectSum.lof ℚ _ _ idx' x
          rw [h1, h2, ← map_add]; congr 1
          exact Prod.ext (add_zero (x : ℚ × ℚ).1) (zero_add (x : ℚ × ℚ).2)
        · -- `j = 2`: `d = 0`, `dIn ∘ sIn = id`
          let idx' : ShiftedIdx 2 1 k ε := ⟨(p, ⟨2, jlt⟩), prop⟩
          have hd2 : torusDiff k ε (DirectSum.lof ℚ _ _ idx' x) = 0 :=
            torusDiff_lof_neg idx' (by intro ⟨_, h⟩; change 2 < 2 at h; omega) x
          have h1 : dInL (sIn (DirectSum.lof ℚ _ _ idx' x)) = DirectSum.lof ℚ _ _ idx' x := by
            rw [torusBackDiff_lof_pos rfl rfl idx' (by change 1 ≤ 2; omega) x]
            let idxB := torusBackIdx (k₁ := k) (k₂ := k + 1) (ε₁ := ε) (ε₂ := ε + 1)
              rfl rfl idx' (by change 1 ≤ 2; omega)
            let y : torusBase idxB.1.2.1 := ((0 : ℚ), (x : ℚ))
            change torusShiftedComplex.toRatParityComplex.spaceCast _ _
              (torusDiff (k + 1) (ε + 1) (DirectSum.lof ℚ _ _ idxB y)) = _
            have hpB : 2 ≤ (idxB.1.1 : ℕ) := by change 2 ≤ (p : ℕ) + 1; have := p.pos; omega
            rw [torusDiff_lof_pos idxB hpB (by change 1 < 2; omega) y]
            let idx2 := torusStepIdx idxB hpB (by change 1 < 2; omega)
            let w : torusBase idx2.1.2.1 :=
              (torusMap idxB.1.2.1 : torusBase idxB.1.2.1 →ₗ[ℚ] torusBase idx2.1.2.1) y
            change torusShiftedComplex.toRatParityComplex.spaceCast _ _
              (DirectSum.lof ℚ _ (fun a : ShiftedIdx 2 1 (k + 1 - 1) (ε + 1 + 1) ↦
                torusBase a.1.2.1) idx2 w) = _
            rw [spaceCast_lof_torus]
            refine lof_torus_eq_of_eq ?_ HEq.rfl
            exact Subtype.ext (Prod.ext (Subtype.ext (by change (p : ℕ) + 1 - 1 = p; omega)) rfl)
          change dInL (sIn (DirectSum.lof ℚ _ _ idx' x)) +
            sOut (torusDiff k ε (DirectSum.lof ℚ _ _ idx' x)) = DirectSum.lof ℚ _ _ idx' x
          rw [hd2, map_zero, add_zero, h1]

/-- Sharpness witness for `not_bddAbove_support_of_pos`: for `torusShiftedComplex` (`n = 2`,
`R = 1 > 0`, `baseEuler = 0`), the homology support is bounded above by `2` (every homology
space in degree `k > 2` vanishes via an explicit contracting homotopy). -/
theorem witness_torus_bounded_tail :
    torusShiftedComplex.baseEuler = 0 ∧
      BddAbove torusShiftedComplex.toRatParityComplex.support := by
  refine ⟨baseEuler_torusShiftedComplex, ⟨2, fun k hk ↦ ?_⟩⟩
  by_contra hgt; push Not at hgt
  obtain ⟨ε, hnt⟩ := (mem_support_iff _ _).mp hk
  have hsub : Subsingleton (torusShiftedComplex.toRatParityComplex.homology k ε) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨za, hza⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨⟨zb, hzb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    have hmem : ∀ z : LinearMap.ker (torusShiftedComplex.toRatParityComplex.d k ε),
        z ∈ torusShiftedComplex.toRatParityComplex.boundaries k ε := fun ⟨z, hz⟩ ↦
      ⟨torusBackDiff (k₁ := k) (k₂ := k + 1) (ε₁ := ε) (ε₂ := ε + 1) rfl rfl z,
        torus_homotopy_of_gt_two hgt ε z (LinearMap.mem_ker.mp hz)⟩
    exact Submodule.sub_mem _ (hmem ⟨za, hza⟩) (hmem ⟨zb, hzb⟩)
  exact not_subsingleton (torusShiftedComplex.toRatParityComplex.homology k ε) hsub

end Witnesses

end RatParityComplex
