/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.Singularities

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import PaperLib.Meta.Megatheorem

/-!
# Effective Cartier Combinations, Log Canonical Threshold Sets, and Complements

Log canonical threshold sets $\mathrm{LCT}_d(I, J)$ for effective Cartier combinations,
terminal and canonical Fano specializations of Birkar's BAB theorem (Birkar 2021), and
base cases under standard Lean axioms together with DCC-sharpness counterexamples.

## Main declarations

Inside `namespace PaperLib.AlgebraicGeometry.MinimalModelProgram`:

- `SchemeRealWeilDivisor.IsEffectiveCartierCombination`: nonzero combinations $\sum c_i [C_i]$ of
  effective Cartier divisors with coefficients in $J \subseteq \mathbb{R}$, with
  `isEffectiveCartierCombination_iff`, `not_isEffectiveCartierCombination_zero`, `.ne_zero`,
  `.mono`, `.isRCartier`, `.nonneg`, and `.of_isEffective`.
- `lctThresholdSet`: the log canonical threshold set $\mathrm{LCT}_d(I, J)$ over a field $k$, with
  `mem_lctThresholdSet_iff`, `lctThresholdSet_mono`, and `nonneg_of_mem_lctThresholdSet`.
- `birkar_bab_bounded_terminal_and_canonicalFano`: `@[megatheorem_corollary]` specialization of
  `birkar_bab_bounded_epsLcFanoType` to $d$- and $\le d$-dimensional terminal and canonical Fano
  varieties.
- Base cases and sharpness counterexamples (under standard Lean axioms):
  `one_mem_lctThresholdSet_projectiveLine`,
  `hmx_global_acc_empty`, `birkar_complements_baseCase_projectiveLine`, and
  `hmx_acc_sharpness_not_dcc_projectiveLine`.

## References

- C. Birkar, *Anti-pluricanonical systems on Fano varieties*, Ann. of Math. (2) **190** (2019),
  no. 2, 345–463, `doi:10.4007/annals.2019.190.2.1`.
- C. Birkar, *Singularities of linear systems and boundedness of Fano varieties*, Ann. of Math.
  (2) **193** (2021), no. 2, 347–405, `doi:10.4007/annals.2021.193.2.1`.
- C. D. Hacon, J. McKernan, and C. Xu, *ACC for log canonical thresholds*, Ann. of Math. (2)
  **180** (2014), no. 2, 523–571, `doi:10.4007/annals.2014.180.2.3`.
- J. Kollár, *Singularities of the Minimal Model Program*, Cambridge Tracts in Math. **200**,
  Cambridge Univ. Press, Cambridge, 2013, `doi:10.1017/cbo9781139547895`.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in Math.
  **134**, Cambridge Univ. Press, Cambridge, 1998, `doi:10.1017/cbo9780511662560`.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace PaperLib.AlgebraicGeometry.MinimalModelProgram

noncomputable section

/-! ### Part 1: Effective Cartier Combinations and Log Canonical Threshold Sets (in Lean with
standard axioms) -/

namespace SchemeRealWeilDivisor

section EffectiveCartierCombination

open TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- A nonzero $\mathbb{R}$-Weil divisor $M$ on $X$ is an **effective Cartier combination with
coefficients in $J \subseteq \mathbb{R}$** if $M = \sum_{i=1}^n c_i [C_i] \ne 0$ for effective
Cartier divisors $C_i$ and coefficients $c_i \in J$. -/
@[expose]
def IsEffectiveCartierCombination (J : Set ℝ) (M : SchemeRealWeilDivisor X) : Prop :=
  M ≠ 0 ∧ ∃ (n : ℕ) (c : Fin n → ℝ) (C : Fin n → Scheme.CartierDivisor X),
    (∀ i, c i ∈ J) ∧ (∀ i, (C i).IsEffective) ∧
    M = ∑ i, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor

/-- Characterization of `SchemeRealWeilDivisor.IsEffectiveCartierCombination` as a nonzero
$J$-linear combination of effective Cartier divisors. -/
@[grind =]
theorem isEffectiveCartierCombination_iff {J : Set ℝ} {M : SchemeRealWeilDivisor X} :
    IsEffectiveCartierCombination J M ↔
      M ≠ 0 ∧ ∃ (n : ℕ) (c : Fin n → ℝ) (C : Fin n → Scheme.CartierDivisor X),
        (∀ i, c i ∈ J) ∧ (∀ i, (C i).IsEffective) ∧
        M = ∑ i, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor := Iff.rfl

/-- The zero divisor is never an effective Cartier combination. -/
@[simp]
theorem not_isEffectiveCartierCombination_zero (J : Set ℝ) :
    ¬ IsEffectiveCartierCombination J (0 : SchemeRealWeilDivisor X) :=
  fun h ↦ h.1 rfl

/-- Every effective Cartier combination is nonzero. -/
theorem IsEffectiveCartierCombination.ne_zero {J : Set ℝ} {M : SchemeRealWeilDivisor X}
    (hM : IsEffectiveCartierCombination J M) : M ≠ 0 := hM.1

/-- Monotonicity of `IsEffectiveCartierCombination` in the coefficient set $J$. -/
theorem IsEffectiveCartierCombination.mono {J₁ J₂ : Set ℝ} (hsub : J₁ ⊆ J₂)
    {M : SchemeRealWeilDivisor X} (hM : IsEffectiveCartierCombination J₁ M) :
    IsEffectiveCartierCombination J₂ M := by
  obtain ⟨hne, n, c, C, hc, hC, hEq⟩ := hM
  exact ⟨hne, n, c, C, fun i ↦ hsub (hc i), hC, hEq⟩

/-- Every effective Cartier combination is $\mathbb{R}$-Cartier. -/
theorem IsEffectiveCartierCombination.isRCartier {J : Set ℝ} {M : SchemeRealWeilDivisor X}
    (hM : IsEffectiveCartierCombination J M) : IsRCartier M := by
  obtain ⟨_, n, c, C, _, _, rfl⟩ := hM
  have hsum : ∀ s : Finset (Fin n),
      IsRCartier (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using isRCartier_zero (X := X)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((isRCartier_toRealWeilDivisor_toWeilDivisor (C a)).smul (c a)).add ih
  exact hsum Finset.univ

/-- On a normal scheme, an effective Cartier combination with nonnegative coefficients is
effective ($0 \le M$). -/
theorem IsEffectiveCartierCombination.nonneg [IsNormalScheme X] {J : Set ℝ}
    (hJ : ∀ r ∈ J, 0 ≤ r) {M : SchemeRealWeilDivisor X}
    (hM : IsEffectiveCartierCombination J M) : 0 ≤ M := by
  obtain ⟨_, n, c, C, hc, hC, rfl⟩ := hM
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hCi : (0 : SchemeWeilDivisor X) ≤ (C i).toWeilDivisor :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme (C i)).mp (hC i)
  exact smul_nonneg (hJ _ (hc i)) (fun x ↦ by
    change (0 : ℝ) ≤ WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor x
    rw [WeilDivisor.toRealWeilDivisor_apply]
    exact_mod_cast hCi x)

/-- A nonzero effective Cartier divisor defines an effective Cartier combination with coefficients
in any set $J$ containing $1$. -/
theorem IsEffectiveCartierCombination.of_isEffective {J : Set ℝ} (h1 : (1 : ℝ) ∈ J)
    {C : Scheme.CartierDivisor X} (hC : C.IsEffective) (hC_ne : C.toWeilDivisor ≠ 0) :
    IsEffectiveCartierCombination J (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) := by
  refine ⟨fun h0 ↦ hC_ne ?_, 1, fun _ ↦ 1, fun _ ↦ C, fun _ ↦ h1, fun _ ↦ hC, by simp⟩
  ext x
  have hx := congrArg (fun D : SchemeRealWeilDivisor X ↦ D x) h0
  rw [WeilDivisor.toRealWeilDivisor_apply, Finsupp.zero_apply, Int.cast_eq_zero] at hx
  exact hx

end EffectiveCartierCombination

end SchemeRealWeilDivisor

section LctThresholdSet

/-- The **log canonical threshold set** $\mathrm{LCT}_d(I, J)$ over a field $k$: all real numbers
$t = \mathrm{lct}(X, \Delta; M)$ realized by a $d$-dimensional normal integral Noetherian
$k$-scheme $X$ locally of finite type over $k$, a log canonical pair $(X, \Delta)$ whose nonzero
boundary coefficients lie in $I$, and an effective Cartier combination $M$ with coefficients in
$J$. -/
@[expose]
def lctThresholdSet (k : Type u) [Field k] (d : ℕ) (I J : Set ℝ) : Set ℝ :=
  { t : ℝ |
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X) (_ : IsNormalScheme X)
      (_ : IsNoetherian X) (_ : LocallyOfFiniteType (X ↘ Spec (.of k)))
      (K_X : SchemeWeilDivisor X) (Δ M : SchemeRealWeilDivisor X),
      topologicalKrullDim X = (d : WithBot ℕ∞) ∧
      SchemeWeilDivisor.IsLogCanonical k K_X Δ ∧
      (∀ x ∈ Δ.support, Δ x ∈ I) ∧
      SchemeRealWeilDivisor.IsEffectiveCartierCombination J M ∧
      t = SchemeWeilDivisor.logCanonicalThreshold k K_X Δ M }

/-- Membership characterization for `lctThresholdSet`. -/
@[grind =]
theorem mem_lctThresholdSet_iff {k : Type u} [Field k] {d : ℕ} {I J : Set ℝ} {t : ℝ} :
    t ∈ lctThresholdSet k d I J ↔
      ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X) (_ : IsNormalScheme X)
        (_ : IsNoetherian X) (_ : LocallyOfFiniteType (X ↘ Spec (.of k)))
        (K_X : SchemeWeilDivisor X) (Δ M : SchemeRealWeilDivisor X),
        topologicalKrullDim X = (d : WithBot ℕ∞) ∧
        SchemeWeilDivisor.IsLogCanonical k K_X Δ ∧
        (∀ x ∈ Δ.support, Δ x ∈ I) ∧
        SchemeRealWeilDivisor.IsEffectiveCartierCombination J M ∧
        t = SchemeWeilDivisor.logCanonicalThreshold k K_X Δ M := Iff.rfl

/-- Monotonicity of `lctThresholdSet` in both coefficient sets $I$ and $J$. -/
theorem lctThresholdSet_mono {k : Type u} [Field k] {d : ℕ} {I₁ I₂ J₁ J₂ : Set ℝ}
    (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂) :
    lctThresholdSet k d I₁ J₁ ⊆ lctThresholdSet k d I₂ J₂ := by
  rintro t ⟨X, hOver, hInt, hNorm, hNoeth, hLft, K_X, Δ, M, hdim, hlc, hΔ, hM, rfl⟩
  exact ⟨X, hOver, hInt, hNorm, hNoeth, hLft, K_X, Δ, M, hdim, hlc, fun x hx ↦ hI (hΔ x hx),
    hM.mono hJ, rfl⟩

/-- Every threshold in $\mathrm{LCT}_d(I, J)$ is nonnegative when $J \subseteq [0, \infty)$. -/
theorem nonneg_of_mem_lctThresholdSet {k : Type u} [Field k] {d : ℕ} {I J : Set ℝ}
    (hJ : ∀ r ∈ J, 0 ≤ r) {t : ℝ} (ht : t ∈ lctThresholdSet k d I J) : 0 ≤ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlc, _, hM, rfl⟩ := ht
  exact SchemeWeilDivisor.logCanonicalThreshold_nonneg k hlc (hM.nonneg hJ) hM.ne_zero

end LctThresholdSet

/-! ### Part 2: Terminal and Canonical Fano Boundedness (`@[megatheorem_corollary]`) -/

section Corollaries

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- **Boundedness of Terminal and Canonical Fano Varieties** (combining Birkar's BAB theorem with
the singularity hierarchy `IsTerminalFano.isEpsLcFanoType_one` and
`IsCanonicalFano.isEpsLcFanoType_one`): both $d$-dimensional and $\le d$-dimensional terminal Fano
and canonical Fano varieties over $k$ form bounded families. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_terminal_and_canonicalFano (d : ℕ) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsTerminalFano k d X) ∧
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsCanonicalFano k d X) ∧
    Scheme.IsBoundedFamily k (fun X _ ↦ ∃ n ≤ d, Scheme.IsTerminalFano k n X) ∧
    Scheme.IsBoundedFamily k (fun X _ ↦ ∃ n ≤ d, Scheme.IsCanonicalFano k n X) :=
  ⟨(PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType k d zero_lt_one).mono
      fun _ _ h ↦ h.isEpsLcFanoType_one,
    (PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType k d zero_lt_one).mono
      fun _ _ h ↦ h.isEpsLcFanoType_one,
    (PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType_le_dim k d
      zero_lt_one).mono fun _ _ ⟨n, hn, h⟩ ↦ ⟨n, hn, h.isEpsLcFanoType_one⟩,
    (PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType_le_dim k d
      zero_lt_one).mono fun _ _ ⟨n, hn, h⟩ ↦ ⟨n, hn, h.isEpsLcFanoType_one⟩⟩

end Corollaries

/-! ### Part 3: Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

private lemma isEffectiveCartierCombination_projectiveLine_inf (k : Type u) [Field k]
    {J : Set ℝ} (h1 : (1 : ℝ) ∈ J) :
    SchemeRealWeilDivisor.IsEffectiveCartierCombination J
      (Finsupp.single (projectiveLineInfinityCodimOne k) (1 : ℝ)) := by
  let p := projectiveLineInfinityCodimOne k
  let D : SchemeWeilDivisor (projectiveLine k) := WeilDivisor.ofPoint p
  have : IsRegular (projectiveLine k) := IsRegular.of_smooth (projectiveLine k ↘ Spec (.of k))
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_isRegular D
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = D := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  have hEff : C.IsEffective :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme C).mpr (by
      rw [hC]; intro x; change (0 : ℤ) ≤ WeilDivisor.coeff (WeilDivisor.ofPoint p) x
      by_cases hxp : x = p
      · subst hxp; rw [WeilDivisor.coeff_ofPoint_self]; norm_num
      · rw [WeilDivisor.coeff_ofPoint_of_ne hxp])
  have hNe : C.toWeilDivisor ≠ 0 := fun h0 ↦ by
    have h1' := congrArg (fun W : SchemeWeilDivisor (projectiveLine k) ↦ WeilDivisor.coeff W p)
      (hC.symm.trans h0)
    rw [WeilDivisor.coeff_ofPoint_self] at h1'
    exact one_ne_zero h1'
  have hReal : WeilDivisor.toRealWeilDivisor C.toWeilDivisor = Finsupp.single p (1 : ℝ) := by
    rw [hC, WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
      WeilDivisor.toRatWeilDivisor_ofPoint]
    exact (RatWeilDivisor.toRealWeilDivisor_single p 1).trans (by simp)
  rw [← hReal]
  exact SchemeRealWeilDivisor.IsEffectiveCartierCombination.of_isEffective h1 hEff hNe

/-- **Under standard Lean axioms, non-vacuity and base-case witness for $\mathrm{LCT}_1(\{0\},
\{1\})$**: over any field $k$, $1 \in \mathrm{LCT}_1(\{0\}, \{1\})$, realized by
$(\mathbb{P}^1_k, 0; [\infty])$. -/
theorem one_mem_lctThresholdSet_projectiveLine (k : Type u) [Field k] :
    (1 : ℝ) ∈ lctThresholdSet k 1 {0} {1} := by
  have hlc : SchemeWeilDivisor.IsLogCanonical k (projectiveLineCanonicalDivisor k) 0 :=
    (isTerminal_projectiveLine k).isCanonical k |>.isLogCanonical k
  have hdim : topologicalKrullDim (projectiveLine k) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k)]; rfl
  exact ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, projectiveLineCanonicalDivisor k, 0,
    Finsupp.single (projectiveLineInfinityCodimOne k) 1, hdim, hlc, fun _ hx ↦ by simp at hx,
    isEffectiveCartierCombination_projectiveLine_inf k (Set.mem_singleton 1),
    (logCanonicalThreshold_projectiveLine_inf_eq_one k).symm⟩

/-- **Base case (under standard Lean axioms) for Global ACC**: when $I = \emptyset$, Global ACC
holds unconditionally over any field $k$ and in any dimension $d$ with $I_0 = \emptyset$. -/
theorem hmx_global_acc_empty (k : Type u) [Field k] (d : ℕ) :
    ∃ I₀ : Set ℝ, I₀ ⊆ (∅ : Set ℝ) ∧ I₀.Finite ∧
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X]
        [IsNoetherian X] [X.IsProjectiveOver k] (K_X : SchemeWeilDivisor X)
        (Δ : SchemeRealWeilDivisor X),
        topologicalKrullDim X = (d : WithBot ℕ∞) →
        SchemeWeilDivisor.IsLogCanonical k K_X Δ →
        (∀ x ∈ Δ.support, Δ x ∈ (∅ : Set ℝ)) →
        SchemeRealWeilDivisor.IsRNumericallyTrivial (WeilDivisor.toRealWeilDivisor K_X + Δ) →
        ∀ x ∈ Δ.support, Δ x ∈ I₀ :=
  ⟨∅, Set.Subset.rfl, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ _ hΔ _ x hx ↦ hΔ x hx⟩

/-- **Base case (under standard Lean axioms) for Birkar's Boundedness of Complements**: over any
field $k$, $(\mathbb{P}^1_k, 0)$ unconditionally admits the monotonic $2$-complement
$[0] + [\infty]$. -/
theorem birkar_complements_baseCase_projectiveLine (k : Type u) [Field k] :
    ∃ BPlus : SchemeRealWeilDivisor (projectiveLine k),
      SchemeWeilDivisor.IsMonotonicComplement k 2 (projectiveLineCanonicalDivisor k) 0 BPlus :=
  ⟨_, isMonotonicComplement_two_projectiveLine k⟩

private lemma wellFoundedGT_of_subset {S T : Set ℝ} (h : S ⊆ T) (hT : WellFoundedGT T) :
    WellFoundedGT S :=
  InvImage.wf (fun x : S ↦ (⟨x.1, h x.2⟩ : T)) hT

/-- **Sharpness (under standard Lean axioms) of the DCC Hypothesis in HMX ACC**: for the non-DCC
subset $I = \{ 1 / n \mid n \ge 1 \} \subseteq [0, 1]$ and $J = \{1\}$, the pairs
$(\mathbb{P}^1_k, \frac{1}{n}[\infty]; [\infty])$ realize every value $1 - 1/n$ in
$\mathrm{LCT}_1(I, \{1\})$, so $\mathrm{LCT}_1(I, \{1\})$ fails ACC (`¬ WellFoundedGT`). -/
theorem hmx_acc_sharpness_not_dcc_projectiveLine (k : Type u) [Field k] :
    let I : Set ℝ := { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) }
    I ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ I.IsWF ∧ ¬ WellFoundedGT (lctThresholdSet k 1 I {1}) := by
  intro I
  have hI_sub : I ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨div_nonneg zero_le_one hn_pos.le, (div_le_one hn_pos).mpr h1⟩
  have hsub : { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 - 1 / (n : ℝ) } ⊆ lctThresholdSet k 1 I {1} := by
    rintro t ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ha0 : (0 : ℝ) ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
    have ha1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h1
    let p := projectiveLineInfinityCodimOne k
    have hlc : SchemeWeilDivisor.IsLogCanonical k (projectiveLineCanonicalDivisor k)
        (Finsupp.single p (1 / (n : ℝ))) :=
      isEpsLogCanonical_projectiveLine_of_forall_le k (Finsupp.single_nonneg.mpr ha0) fun x ↦ by
        by_cases hx : x = p
        · subst hx; simpa using ha1
        · change Finsupp.single p (1 / (n : ℝ)) x ≤ 1 - 0
          rw [Finsupp.single_eq_of_ne hx]; norm_num
    have hdim : topologicalKrullDim (projectiveLine k) = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k)]; rfl
    refine ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, projectiveLineCanonicalDivisor k, Finsupp.single p (1 / (n : ℝ)),
      Finsupp.single p 1, hdim, hlc, fun x hx ↦ ?_,
      isEffectiveCartierCombination_projectiveLine_inf k (Set.mem_singleton 1),
      (logCanonicalThreshold_projectiveLine_inf_eq_sub k ha0 ha1).symm⟩
    have hxp : x = p := by
      by_contra hne; exact Finsupp.mem_support_iff.mp hx (Finsupp.single_eq_of_ne hne)
    subst hxp; rw [Finsupp.single_eq_same]; exact ⟨n, hn, rfl⟩
  exact ⟨hI_sub, not_isWF_inv_nat, fun hacc ↦
    not_wellFoundedGT_one_sub_inv_nat (wellFoundedGT_of_subset hsub hacc)⟩

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.MinimalModelProgram
