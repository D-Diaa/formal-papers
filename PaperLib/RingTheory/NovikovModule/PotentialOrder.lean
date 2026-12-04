/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Topology

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.RingTheory.NovikovSeries.LeadingTerm

/-!
# Supremal Potential Levels, Leading Parts, Graded Fibres, and Uniform Completion

This module develops supremal potential levels $\Phi_F(a)$, finitely supported top-stratum leading
parts $\mathrm{lead}_F(a)$, $R$-submodule potential filtrations $U_C^R(F)$ and $U_C^{R,<}(F)$,
ultrametric sum and remainder laws, torsor coordinate duality with `TauCeti.NovikovSeries.order`,
top-stratum symbol formulas for `TauCeti.NovikovModule.kernelMap`, shift bounds for
`TauCeti.NovikovModule.kernelProduct`, the associated graded fibre isomorphism
$\mathrm{gr}_C\,\widehat{M}_R(F) \simeq_R R^{(S_C)}$, the universal abstract uniform and
$R$-linear completion properties of `ofFinsupp F : (S →₀ R) → NovikovModule R F`, and the
three-way `List.TFAE` criterion for absence of infinite tails, proved under standard Lean axioms.

## Main declarations

* `PaperLib.NovikovModule.support`, `PaperLib.NovikovModule.supPotential`,
  `PaperLib.NovikovModule.leadingPart`: generator support, supremal potential level $\Phi_F(a)$,
  and finitely supported top-stratum leading part $\mathrm{lead}_F(a)$.
* `PaperLib.NovikovModule.potentialSubmodule`, `PaperLib.NovikovModule.strictPotentialSubmodule`,
  `PaperLib.NovikovModule.AssociatedGraded`, `PaperLib.NovikovModule.associatedGradedLinearEquiv`:
  $R$-submodule filtrations and the level-$C$ associated graded fibre isomorphism.
* `PaperLib.NovikovModule.supPotential_add_le_max`,
  `PaperLib.NovikovModule.supPotential_add_eq_left`,
  `PaperLib.NovikovModule.leadingPart_add_eq_left`,
  `PaperLib.NovikovModule.supPotential_const_smul_le`,
  `PaperLib.NovikovModule.supPotential_const_smul_eq_of_isUnit`,
  `PaperLib.NovikovModule.sub_ofFinsupp_leadingPart_mem_strictPotentialSubmodule`: ultrametric sum,
  scalar action, strict domination, and leading-part remainder laws.
* `PaperLib.NovikovModule.supPotential_eq_sub_order_coordinates`,
  `PaperLib.NovikovModule.supPotential_eq_sSup_sub_order_coordinates`,
  `PaperLib.NovikovModule.supPotential_smul_le`,
  `PaperLib.NovikovModule.smul_ne_zero_of_noZeroDivisors`,
  `PaperLib.NovikovModule.supPotential_smul_eq`,
  `PaperLib.NovikovModule.kernelMap_apply_val_eq_leadingPart_of_potential_eq`,
  `PaperLib.NovikovModule.supPotential_kernelMap_eq_of_leadingPart_sum_ne_zero`,
  `PaperLib.NovikovModule.supPotential_kernelProduct_le`: torsor coordinate duality, scalar
  valuation laws, and top-stratum kernel and product symbol bounds.
* `PaperLib.NovikovModule.finitePotentialUniformSpace`, `PaperLib.NovikovModule.completionPkg`,
  `PaperLib.NovikovModule.existsUnique_uniformContinuous_comp_ofFinsupp`,
  `PaperLib.NovikovModule.extendLinearMap`,
  `PaperLib.NovikovModule.existsUnique_continuous_linearMap_comp_ofFinsupp`,
  `PaperLib.NovikovModule.ofFinsupp_surjective_tfae`: abstract uniform completion and three-way
  finiteness criterion (with witnesses `posNatPotential`, `negNatPotential`, `natTailCombination`).

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, The Floer Memorial Volume,
  Progr. Math. 133, Birkhäuser, 1995, DOI:10.1007/978-3-0348-9217-9_20.
* M. Usher, *Spectral numbers in Floer theories*, Compositio Math. 144 (2008), 1581–1592,
  DOI:10.1112/s0010437x08003564.
* M. Usher, *Duality in filtered Floer–Novikov complexes*, J. Topol. Anal. 2 (2010), 233–258,
  DOI:10.1142/s1793525310000331.
* K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, *Lagrangian Intersection Floer Theory*, AMS/IP Stud.
  Adv. Math. 46, AMS, 2010, DOI:10.1090/amsip/046.1.
* N. Bourbaki, *Commutative Algebra, Chapters 1–7*, Springer, 1989, ISBN:3-540-19371-5.
-/

public section

noncomputable section

open Filter Function Set Topology Uniformity

namespace PaperLib.NovikovModule

open TauCeti (NovikovModule NovikovSeries)
open TauCeti.NovikovModule

/-! ### Support, supremal potential level, and leading part -/

section SupportAndLeadingPart

variable {R S : Type*} [Semiring R] {F : S → ℝ}

/-- Embedding a single-point finitely supported function into `NovikovModule R F` agrees with
`NovikovModule.single`. -/
@[simp, grind =]
theorem ofFinsupp_single [DecidableEq S] (s : S) (r : R) :
    ofFinsupp F (Finsupp.single s r) = single s r := by
  refine Subtype.ext (funext fun t ↦ ?_)
  simp [Finsupp.single_eq_pi_single]

/-- A Novikov module over a nontrivial semiring with a nonempty generator set is nontrivial. -/
scoped instance instNontrivial [Nontrivial R] [Nonempty S] :
    Nontrivial (NovikovModule R F) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  refine ⟨⟨ofFinsupp F (Finsupp.single s r), 0, fun h ↦ hr ?_⟩⟩
  simpa using congrArg (fun a : NovikovModule R F ↦ a.val s) h

/-- The generator support $\mathrm{supp}(a) = \{s \in S \mid a(s) \neq 0\}$ of a completed
combination $a \in \widehat{M}_R(F)$. -/
@[expose]
def support (a : NovikovModule R F) : Set S :=
  Function.support a.val

/-- Unfolding characterization of `support a` as `Function.support a.val`. -/
theorem support_def (a : NovikovModule R F) : support a = Function.support a.val :=
  rfl

/-- Membership in `support a` holds if and only if `a.val s ≠ 0`. -/
@[simp, grind =]
theorem mem_support {a : NovikovModule R F} {s : S} : s ∈ support a ↔ a.val s ≠ 0 :=
  Iff.rfl

/-- The support of the zero completed combination is empty. -/
@[simp, grind =]
theorem support_zero : support (0 : NovikovModule R F) = ∅ :=
  Function.support_zero

/-- A completed combination has empty support if and only if it is zero. -/
@[simp, grind =]
theorem support_eq_empty {a : NovikovModule R F} : support a = ∅ ↔ a = 0 := by
  rw [support_def, Function.support_eq_empty_iff]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by simp [h]⟩

/-- The support of a completed combination is nonempty if and only if it is nonzero. -/
theorem support_nonempty_iff {a : NovikovModule R F} : (support a).Nonempty ↔ a ≠ 0 := by
  rw [nonempty_iff_ne_empty, Ne, support_eq_empty]

/-- The support of a nonzero point mass `single s r` is the singleton `{s}`. -/
@[simp]
theorem support_single_of_ne [DecidableEq S] {s : S} {r : R} (hr : r ≠ 0) :
    support (single s r : NovikovModule R F) = {s} := by
  rw [support_def, single_val, Pi.support_single_of_ne hr]

/-- The support of `ofFinsupp F x` coincides with the finite support `(x.support : Set S)`. -/
@[simp]
theorem support_ofFinsupp (x : S →₀ R) :
    support (ofFinsupp F x) = (x.support : Set S) := by
  ext s
  simp [mem_support]

/-- Every completed combination with nonempty support attains a greatest potential value on its
support. -/
theorem exists_isGreatest_image_support {a : NovikovModule R F} (ha : (support a).Nonempty) :
    ∃ s ∈ support a, IsGreatest (F '' support a) (F s) := by
  obtain ⟨s₀, hs₀⟩ := ha
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ F (finite_ge a (F s₀)) ⟨s₀, hs₀, le_rfl⟩
  refine ⟨s, hs.1, ⟨s, hs.1, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total (F s₀) (F t) with hst | hst
  · exact hmax t ⟨ht, hst⟩
  · exact hst.trans hs.2

/-- The supremal potential level $\Phi_F(a) := \sup F(\mathrm{supp}(a)) \in \mathbb{R}$ of a
completed combination $a \in \widehat{M}_R(F)$, taking value $0$ at $a = 0$. -/
@[expose]
def supPotential (a : NovikovModule R F) : ℝ :=
  sSup (F '' support a)

/-- Unfolding characterization of `supPotential a` as `sSup (F '' support a)`. -/
theorem supPotential_def (a : NovikovModule R F) :
    supPotential a = sSup (F '' support a) :=
  rfl

/-- The supremal potential level of `0` is `0`. -/
@[simp, grind =]
theorem supPotential_zero : supPotential (0 : NovikovModule R F) = 0 := by
  simp [supPotential_def]

/-- For every nonzero completed combination $a \in \widehat{M}_R(F)$, $\Phi_F(a)$ is the greatest
element of $F(\mathrm{supp}(a))$. -/
theorem isGreatest_supPotential {a : NovikovModule R F} (ha : a ≠ 0) :
    IsGreatest (F '' support a) (supPotential a) := by
  obtain ⟨s, -, hs⟩ := exists_isGreatest_image_support (support_nonempty_iff.2 ha)
  rwa [supPotential_def, hs.csSup_eq]

/-- If $C$ is the greatest element of $F(\mathrm{supp}(a))$, then $\Phi_F(a) = C$. -/
theorem supPotential_eq_of_isGreatest {a : NovikovModule R F} {C : ℝ}
    (hC : IsGreatest (F '' support a) C) : supPotential a = C :=
  hC.csSup_eq

/-- Every generator with nonzero coefficient in $a$ has potential at most $\Phi_F(a)$. -/
theorem le_supPotential_of_val_ne_zero {a : NovikovModule R F} {s : S} (hs : a.val s ≠ 0) :
    F s ≤ supPotential a :=
  le_csSup (bddAbove_image_support a) ⟨s, hs, rfl⟩

/-- Every completed combination vanishes strictly above its supremal potential level. -/
theorem val_eq_zero_of_supPotential_lt {a : NovikovModule R F} {s : S}
    (hs : supPotential a < F s) : a.val s = 0 := by
  by_contra ha
  exact (le_supPotential_of_val_ne_zero ha).not_gt hs

/-- Every nonzero completed combination has a generator in its support at which the potential
equals $\Phi_F(a)$. -/
theorem exists_val_ne_zero_and_potential_eq_supPotential {a : NovikovModule R F} (ha : a ≠ 0) :
    ∃ s, a.val s ≠ 0 ∧ F s = supPotential a := by
  obtain ⟨s, hs, hF⟩ := (isGreatest_supPotential ha).1
  exact ⟨s, mem_support.1 hs, hF⟩

/-- For a nonzero completed combination $a$, $\Phi_F(a) \le C$ holds if and only if $a$ vanishes
at all generators of potential strictly above $C$. -/
theorem supPotential_le_iff {a : NovikovModule R F} {C : ℝ} (ha : a ≠ 0) :
    supPotential a ≤ C ↔ ∀ s, C < F s → a.val s = 0 := by
  refine ⟨fun hC s hs ↦ val_eq_zero_of_supPotential_lt (hC.trans_lt hs), fun hC ↦ ?_⟩
  obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential ha
  rw [← hF]
  by_contra hlt
  exact hs (hC s (not_le.1 hlt))

/-- For a nonzero completed combination $a$, $\Phi_F(a) < C$ holds if and only if $a$ vanishes
at all generators of potential at least $C$. -/
theorem supPotential_lt_iff {a : NovikovModule R F} {C : ℝ} (ha : a ≠ 0) :
    supPotential a < C ↔ ∀ s, C ≤ F s → a.val s = 0 := by
  refine ⟨fun hC s hs ↦ val_eq_zero_of_supPotential_lt (hC.trans_le hs), fun hC ↦ ?_⟩
  obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential ha
  rw [← hF]
  by_contra hge
  exact hs (hC s (not_lt.1 hge))

/-- The supremal potential level of a nonzero point mass $r e_s$ is $F(s)$. -/
@[simp]
theorem supPotential_single [DecidableEq S] {s : S} {r : R} (hr : r ≠ 0) :
    supPotential (single s r : NovikovModule R F) = F s :=
  supPotential_eq_of_isGreatest <| by simp [support_single_of_ne hr]

/-- The supremal potential level of $\iota_F(r e_s)$ for $r \neq 0$ is $F(s)$. -/
@[simp]
theorem supPotential_ofFinsupp_single {s : S} {r : R} (hr : r ≠ 0) :
    supPotential (ofFinsupp F (Finsupp.single s r)) = F s := by
  classical rw [ofFinsupp_single, supPotential_single hr]

/-- The finitely supported leading part $\mathrm{lead}_F(a) \in R^{(S)}$ of a completed combination
$a \in \widehat{M}_R(F)$, retaining the coefficients of $a$ on the top-potential stratum
$\{s \in S \mid F(s) = \Phi_F(a)\}$ and vanishing elsewhere. -/
@[expose]
def leadingPart (a : NovikovModule R F) : S →₀ R :=
  Finsupp.ofSupportFinite ({s | F s = supPotential a}.indicator a.val) <| by
    rw [Set.support_indicator]
    exact (finite_ge a (supPotential a)).subset fun _ hs ↦ ⟨hs.2, hs.1.ge⟩

/-- Unfolding characterization of `leadingPart a`. -/
theorem leadingPart_def (a : NovikovModule R F) :
    leadingPart a = Finsupp.ofSupportFinite ({s | F s = supPotential a}.indicator a.val)
      (by
        rw [Set.support_indicator]
        exact (finite_ge a (supPotential a)).subset fun _ hs ↦ ⟨hs.2, hs.1.ge⟩) :=
  rfl

/-- Evaluation of `leadingPart a` at a generator `s`: returns `a.val s` when `F s = supPotential a`
and `0` otherwise. -/
@[simp, grind =]
theorem leadingPart_apply (a : NovikovModule R F) (s : S) :
    leadingPart a s = if F s = supPotential a then a.val s else 0 := by
  simp [leadingPart_def, Finsupp.ofSupportFinite_coe, Set.indicator_apply]

/-- Every generator in the support of $\mathrm{lead}_F(a)$ has potential equal to $\Phi_F(a)$. -/
theorem potential_eq_supPotential_of_leadingPart_ne_zero {a : NovikovModule R F} {s : S}
    (hs : leadingPart a s ≠ 0) : F s = supPotential a := by
  by_contra hF
  exact hs (by simp [hF])

/-- Nonvanishing of $\mathrm{lead}_F(a)$ at $s$ implies nonvanishing of $a$ at $s$. -/
theorem val_ne_zero_of_leadingPart_ne_zero {a : NovikovModule R F} {s : S}
    (hs : leadingPart a s ≠ 0) : a.val s ≠ 0 := by
  have hF := potential_eq_supPotential_of_leadingPart_ne_zero hs
  rwa [leadingPart_apply, ite_eq_left hF] at hs

/-- The leading part of a completed combination vanishes if and only if the combination itself
vanishes. -/
@[simp, grind =]
theorem leadingPart_eq_zero_iff {a : NovikovModule R F} : leadingPart a = 0 ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · by_contra ha0
    obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential ha0
    have hval := congrArg (fun x : S →₀ R ↦ x s) ha
    simp only [leadingPart_apply, ite_eq_left hF, Finsupp.zero_apply] at hval
    exact hs hval
  · subst ha
    ext s
    simp

/-- The leading part of `0` is `0`. -/
@[simp]
theorem leadingPart_zero : leadingPart (0 : NovikovModule R F) = 0 :=
  leadingPart_eq_zero_iff.2 rfl

/-- For $r \neq 0$, the leading part of the point mass $r e_s$ is the finitely supported point mass
$r e_s$. -/
@[simp]
theorem leadingPart_single [DecidableEq S] {s : S} {r : R} (hr : r ≠ 0) :
    leadingPart (single s r : NovikovModule R F) = Finsupp.single s r := by
  ext t
  rw [leadingPart_apply, supPotential_single hr, single_val, Finsupp.single_eq_pi_single]
  by_cases hts : t = s
  · subst hts
    simp
  · simp [Pi.single_eq_of_ne hts]

/-- For $r \neq 0$, the leading part of $\iota_F(r e_s)$ is $r e_s$. -/
@[simp]
theorem leadingPart_ofFinsupp_single {s : S} {r : R} (hr : r ≠ 0) :
    leadingPart (ofFinsupp F (Finsupp.single s r)) = Finsupp.single s r := by
  classical rw [ofFinsupp_single, leadingPart_single hr]

/-- Scalar multiplication by `r : R` does not increase `supPotential` whenever `r • a ≠ 0`. -/
theorem supPotential_const_smul_le {r : R} {a : NovikovModule R F} (hra : r • a ≠ 0) :
    supPotential (r • a) ≤ supPotential a := by
  obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential hra
  rw [← hF]
  exact le_supPotential_of_val_ne_zero (right_ne_zero_of_mul hs)

/-- If `r : R` annihilates no nonzero coefficient of `a`, then `Φ_F(r • a) = Φ_F(a)`. -/
theorem supPotential_const_smul_eq_of_forall {r : R} {a : NovikovModule R F}
    (hr : ∀ s, a.val s ≠ 0 → r * a.val s ≠ 0) :
    supPotential (r • a) = supPotential a := by
  have hsupp : support (r • a) = support a :=
    Set.ext fun s ↦ ⟨right_ne_zero_of_mul, hr s⟩
  rw [supPotential_def, supPotential_def, hsupp]

/-- Scalar multiplication by a unit `r : R` preserves `supPotential` unconditionally. -/
theorem supPotential_const_smul_eq_of_isUnit {r : R} (hr : IsUnit r) (a : NovikovModule R F) :
    supPotential (r • a) = supPotential a :=
  supPotential_const_smul_eq_of_forall fun _ hs hmul ↦ hs (hr.mul_right_eq_zero.1 hmul)

/-- Over a semiring without zero divisors, every nonzero scalar preserves `supPotential`. -/
theorem supPotential_const_smul_eq_of_nonZeroDivisor [NoZeroDivisors R] {r : R} (hr : r ≠ 0)
    (a : NovikovModule R F) : supPotential (r • a) = supPotential a :=
  supPotential_const_smul_eq_of_forall fun _ hs ↦ mul_ne_zero hr hs

end SupportAndLeadingPart

/-! ### Submodule potential filtrations -/

section SubmoduleFiltration

variable (R : Type*) [Semiring R] {S : Type*} (F : S → ℝ)

/-- The level-$C$ potential filtration $R$-submodule
$U_C^R(F) := \{a \in \widehat{M}_R(F) \mid \forall s \in S,\; C < F(s) \implies a(s) = 0\}$. -/
@[expose]
def potentialSubmodule (C : ℝ) : Submodule R (NovikovModule R F) where
  carrier := {a | ∀ s, C < F s → a.val s = 0}
  add_mem' ha hb s hs := by simp [ha s hs, hb s hs]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha s hs := by simp [ha s hs]

/-- The strict level-$C$ potential filtration $R$-submodule
$U_C^{R,<}(F) := \{a \in \widehat{M}_R(F) \mid \forall s \in S,\; C \le F(s) \implies a(s) = 0\}$.
-/
@[expose]
def strictPotentialSubmodule (C : ℝ) : Submodule R (NovikovModule R F) where
  carrier := {a | ∀ s, C ≤ F s → a.val s = 0}
  add_mem' ha hb s hs := by simp [ha s hs, hb s hs]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha s hs := by simp [ha s hs]

variable {R F}

/-- Carrier description of `potentialSubmodule R F C`. -/
theorem potentialSubmodule_def (C : ℝ) :
    (potentialSubmodule R F C : Set (NovikovModule R F)) = {a | ∀ s, C < F s → a.val s = 0} :=
  rfl

/-- Carrier description of `strictPotentialSubmodule R F C`. -/
theorem strictPotentialSubmodule_def (C : ℝ) :
    (strictPotentialSubmodule R F C : Set (NovikovModule R F)) =
      {a | ∀ s, C ≤ F s → a.val s = 0} :=
  rfl

/-- Membership characterization for `potentialSubmodule R F C`. -/
@[simp, grind =]
theorem mem_potentialSubmodule {C : ℝ} {a : NovikovModule R F} :
    a ∈ potentialSubmodule R F C ↔ ∀ s, C < F s → a.val s = 0 :=
  Iff.rfl

/-- Membership characterization for `strictPotentialSubmodule R F C`. -/
@[simp, grind =]
theorem mem_strictPotentialSubmodule {C : ℝ} {a : NovikovModule R F} :
    a ∈ strictPotentialSubmodule R F C ↔ ∀ s, C ≤ F s → a.val s = 0 :=
  Iff.rfl

/-- Monotonicity of `potentialSubmodule R F` in the cutoff `C`. -/
theorem monotone_potentialSubmodule : Monotone (potentialSubmodule R F) :=
  fun _ _ hCD _ ha s hs ↦ ha s (hCD.trans_lt hs)

/-- Monotonicity of `strictPotentialSubmodule R F` in the cutoff `C`. -/
theorem monotone_strictPotentialSubmodule : Monotone (strictPotentialSubmodule R F) :=
  fun _ _ hCD _ ha s hs ↦ ha s (hCD.trans hs)

/-- The strict submodule $U_C^{R,<}(F)$ is contained in $U_C^R(F)$. -/
theorem strictPotentialSubmodule_le_potentialSubmodule (C : ℝ) :
    strictPotentialSubmodule R F C ≤ potentialSubmodule R F C :=
  fun _ ha s hs ↦ ha s hs.le

/-- For $C < D$, $U_C^R(F)$ is contained in $U_D^{R,<}(F)$. -/
theorem potentialSubmodule_le_strictPotentialSubmodule_of_lt {C D : ℝ} (hCD : C < D) :
    potentialSubmodule R F C ≤ strictPotentialSubmodule R F D :=
  fun _ ha s hs ↦ ha s (hCD.trans_le hs)

/-- Every completed combination $a \in \widehat{M}_R(F)$ belongs to $U_{\Phi_F(a)}^R(F)$. -/
theorem mem_potentialSubmodule_supPotential (a : NovikovModule R F) :
    a ∈ potentialSubmodule R F (supPotential a) :=
  fun _ hs ↦ val_eq_zero_of_supPotential_lt hs

/-- Cutoff characterization of $U_C^R(F)$: a nonzero completed combination $a$ lies in $U_C^R(F)$
if and only if $\Phi_F(a) \le C$. -/
theorem mem_potentialSubmodule_iff_supPotential_le {C : ℝ} {a : NovikovModule R F} (ha : a ≠ 0) :
    a ∈ potentialSubmodule R F C ↔ supPotential a ≤ C :=
  mem_potentialSubmodule.trans (supPotential_le_iff ha).symm

/-- Cutoff characterization of $U_C^{R,<}(F)$: a nonzero completed combination $a$ lies in
$U_C^{R,<}(F)$ if and only if $\Phi_F(a) < C$. -/
theorem mem_strictPotentialSubmodule_iff_supPotential_lt {C : ℝ} {a : NovikovModule R F}
    (ha : a ≠ 0) :
    a ∈ strictPotentialSubmodule R F C ↔ supPotential a < C :=
  mem_strictPotentialSubmodule.trans (supPotential_lt_iff ha).symm

end SubmoduleFiltration

/-! ### Ultrametric sum, remainder, torsor-order, and kernel laws -/

section RingCalculus

variable {R S : Type*} [Ring R] {F : S → ℝ}

/-- The underlying additive subgroup of `potentialSubmodule R F C` equals
`potentialFiltration R F C`. -/
@[simp]
theorem toAddSubgroup_potentialSubmodule (C : ℝ) :
    (potentialSubmodule R F C).toAddSubgroup = potentialFiltration R F C := by
  ext a
  simp

/-- Membership in `potentialSubmodule R F C` coincides with membership in
`potentialFiltration R F C`. -/
theorem mem_potentialSubmodule_iff_mem_potentialFiltration {C : ℝ} {a : NovikovModule R F} :
    a ∈ potentialSubmodule R F C ↔ a ∈ potentialFiltration R F C := by
  rw [mem_potentialSubmodule, mem_potentialFiltration]

/-- Negating a completed combination preserves its support. -/
@[simp]
theorem support_neg (a : NovikovModule R F) : support (-a) = support a :=
  Function.support_neg a.val

/-- Negating a completed combination preserves its supremal potential level. -/
@[simp]
theorem supPotential_neg (a : NovikovModule R F) : supPotential (-a) = supPotential a := by
  simp [supPotential_def]

/-- Negating a completed combination negates its leading part. -/
@[simp]
theorem leadingPart_neg (a : NovikovModule R F) : leadingPart (-a) = -leadingPart a := by
  ext s
  rw [Finsupp.neg_apply, leadingPart_apply, leadingPart_apply, supPotential_neg]
  split_ifs <;> simp

/-- If $a, b \in U_C^R(F)$ and $a + b \neq 0$, then $\Phi_F(a + b) \le C$. -/
theorem supPotential_add_le_of_mem_potentialSubmodule {C : ℝ} {a b : NovikovModule R F}
    (ha : a ∈ potentialSubmodule R F C) (hb : b ∈ potentialSubmodule R F C) (hab : a + b ≠ 0) :
    supPotential (a + b) ≤ C :=
  (mem_potentialSubmodule_iff_supPotential_le hab).1 (add_mem ha hb)

/-- Ultrametric inequality for `supPotential`: if $a \neq 0$, $b \neq 0$, and $a + b \neq 0$, then
$\Phi_F(a + b) \le \max(\Phi_F(a), \Phi_F(b))$. -/
theorem supPotential_add_le_max {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    supPotential (a + b) ≤ max (supPotential a) (supPotential b) :=
  supPotential_add_le_of_mem_potentialSubmodule
    (monotone_potentialSubmodule (le_max_left _ _)
      ((mem_potentialSubmodule_iff_supPotential_le ha).2 le_rfl))
    (monotone_potentialSubmodule (le_max_right _ _)
      ((mem_potentialSubmodule_iff_supPotential_le hb).2 le_rfl))
    hab

/-- Strict domination: adding an element of $U_{\Phi_F(a)}^{R,<}(F)$ to a nonzero $a$ cannot cancel
$a$. -/
theorem add_ne_zero_of_mem_strictPotentialSubmodule {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb : b ∈ strictPotentialSubmodule R F (supPotential a)) : a + b ≠ 0 := by
  obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential ha
  intro hab
  have hval := congrArg (fun x : NovikovModule R F ↦ x.val s) hab
  simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply,
    hb s hF.ge, add_zero] at hval
  exact hs hval

/-- Strict domination for `supPotential`: if $a \neq 0$ and $b \in U_{\Phi_F(a)}^{R,<}(F)$, then
$\Phi_F(a + b) = \Phi_F(a)$. -/
theorem supPotential_add_eq_left {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb : b ∈ strictPotentialSubmodule R F (supPotential a)) :
    supPotential (a + b) = supPotential a := by
  have hab := add_ne_zero_of_mem_strictPotentialSubmodule ha hb
  apply le_antisymm
  · exact supPotential_add_le_of_mem_potentialSubmodule
      (mem_potentialSubmodule_supPotential a)
      (strictPotentialSubmodule_le_potentialSubmodule _ hb) hab
  · obtain ⟨s, hs, hF⟩ := exists_val_ne_zero_and_potential_eq_supPotential ha
    rw [← hF]
    refine le_supPotential_of_val_ne_zero ?_
    simp [hb s hF.ge, hs]

/-- Strict domination for `leadingPart`: if $a \neq 0$ and $b \in U_{\Phi_F(a)}^{R,<}(F)$, then
$\mathrm{lead}_F(a + b) = \mathrm{lead}_F(a)$. -/
theorem leadingPart_add_eq_left {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb : b ∈ strictPotentialSubmodule R F (supPotential a)) :
    leadingPart (a + b) = leadingPart a := by
  ext s
  rw [leadingPart_apply, leadingPart_apply, supPotential_add_eq_left ha hb]
  split_ifs with hF
  · simp [hb s hF.ge]
  · rfl

/-- Specialization of strict domination when $b \neq 0$ and $\Phi_F(b) < \Phi_F(a)$. -/
theorem supPotential_add_eq_left_of_lt {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : supPotential b < supPotential a) :
    supPotential (a + b) = supPotential a :=
  supPotential_add_eq_left ha ((mem_strictPotentialSubmodule_iff_supPotential_lt hb0).2 hb)

/-- Specialization of leading-part invariance when $b \neq 0$ and $\Phi_F(b) < \Phi_F(a)$. -/
theorem leadingPart_add_eq_left_of_lt {a b : NovikovModule R F}
    (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : supPotential b < supPotential a) :
    leadingPart (a + b) = leadingPart a :=
  leadingPart_add_eq_left ha ((mem_strictPotentialSubmodule_iff_supPotential_lt hb0).2 hb)

/-- Leading-part remainder law: for every $a \in \widehat{M}_R(F)$, the remainder
$a - \iota_F(\mathrm{lead}_F(a))$ belongs to $U_{\Phi_F(a)}^{R,<}(F)$. -/
theorem sub_ofFinsupp_leadingPart_mem_strictPotentialSubmodule (a : NovikovModule R F) :
    a - ofFinsupp F (leadingPart a) ∈ strictPotentialSubmodule R F (supPotential a) := by
  intro s hs
  simp only [Submodule.coe_sub, Pi.sub_apply, ofFinsupp_apply_val, leadingPart_apply]
  rcases hs.eq_or_lt with hEq | hLt
  · simp [hEq.symm]
  · simp [hLt.ne', val_eq_zero_of_supPotential_lt hLt]

/-- Dichotomy for the leading-part remainder of a completed combination: either
$a = \iota_F(\mathrm{lead}_F(a))$ or $r_a := a - \iota_F(\mathrm{lead}_F(a))$ is nonzero with
$\Phi_F(r_a) < \Phi_F(a)$. -/
theorem eq_ofFinsupp_leadingPart_or_supPotential_sub_lt (a : NovikovModule R F) :
    a = ofFinsupp F (leadingPart a) ∨
      (a - ofFinsupp F (leadingPart a) ≠ 0 ∧
        supPotential (a - ofFinsupp F (leadingPart a)) < supPotential a) := by
  by_cases hr : a - ofFinsupp F (leadingPart a) = 0
  · exact Or.inl (sub_eq_zero.1 hr)
  · exact Or.inr ⟨hr, (mem_strictPotentialSubmodule_iff_supPotential_lt hr).1
      (sub_ofFinsupp_leadingPart_mem_strictPotentialSubmodule a)⟩

end RingCalculus

/-! ### Torsor coordinate order duality and Novikov scalar action bound -/

section TorsorSemiring

variable {R H ι : Type*} [Semiring R] [AddGroup H] {P : ι → Type*}
  [∀ i, AddTorsor H (P i)] {N : H →+ ℝ} {F : (Σ i, P i) → ℝ}
  (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

include hF

/-- On a finite disjoint union of $H$-torsors with $H$-equivariant potential $F$, for every nonzero
$a \in \widehat{M}_R(F)$, $\Phi_F(a)$ is the greatest element of
$\{F(i, r_i) - \mathrm{ord}_N(\Xi_r(a)_i) \mid i \in I,\; \Xi_r(a)_i \neq 0\}$. -/
theorem isGreatest_sub_order_coordinates [Finite ι] (r : ∀ i, P i)
    {a : NovikovModule R F} (ha : a ≠ 0) :
    IsGreatest
      ((fun i ↦ F ⟨i, r i⟩ - (coordinates hF r a i).order) ''
        {i | coordinates hF r a i ≠ 0})
      (supPotential a) := by
  have hne : {i | coordinates hF r a i ≠ 0}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply ha
    apply (coordinates hF r).injective
    ext i h'
    have hi : coordinates hF r a i = 0 := by
      by_contra hci
      exact Set.eq_empty_iff_forall_notMem.1 h i hci
    simp [hi]
  have hfin : {i | coordinates hF r a i ≠ 0}.Finite := Set.toFinite _
  obtain ⟨i₀, hi₀, hmax⟩ := Set.exists_max_image _
    (fun i ↦ F ⟨i, r i⟩ - (coordinates hF r a i).order) hfin hne
  obtain ⟨h₀, hh₀, hN₀⟩ := NovikovSeries.exists_coeff_ne_zero_and_period_eq_order hi₀
  have hs₀ : (⟨i₀, h₀ +ᵥ r i₀⟩ : Σ i, P i) ∈ support a := by
    rwa [mem_support, ← coordinates_coeff hF r a i₀ h₀]
  have hFs₀ : F ⟨i₀, h₀ +ᵥ r i₀⟩ = F ⟨i₀, r i₀⟩ - (coordinates hF r a i₀).order := by
    rw [hF, hN₀]
  have hsup : supPotential a = F ⟨i₀, r i₀⟩ - (coordinates hF r a i₀).order := by
    refine supPotential_eq_of_isGreatest ⟨⟨⟨i₀, h₀ +ᵥ r i₀⟩, hs₀, hFs₀⟩, ?_⟩
    rintro _ ⟨⟨i, p⟩, hp, rfl⟩
    have hci : coordinates hF r a i ≠ 0 := by
      intro hzero
      apply mem_support.1 hp
      have hcoeff := congrArg (fun x ↦ x.coeff (p -ᵥ r i)) hzero
      simpa [coordinates_coeff] using hcoeff
    have hord : (coordinates hF r a i).order ≤ N (p -ᵥ r i) :=
      NovikovSeries.order_le_of_coeff_ne_zero
        (by simpa [coordinates_coeff] using mem_support.1 hp)
    calc F ⟨i, p⟩ = F ⟨i, r i⟩ - N (p -ᵥ r i) := potential_eq_sub_vsub hF r i p
      _ ≤ F ⟨i, r i⟩ - (coordinates hF r a i).order := sub_le_sub_left hord _
      _ ≤ F ⟨i₀, r i₀⟩ - (coordinates hF r a i₀).order := hmax i hci
  rw [hsup]
  exact ⟨⟨i₀, hi₀, rfl⟩, by rintro _ ⟨i, hi, rfl⟩; exact hmax i hi⟩

/-- Multi-orbit torsor duality formula: for every nonzero $a \in \widehat{M}_R(F)$,
$\Phi_F(a) = \sup \{F(i, r_i) - \mathrm{ord}_N(\Xi_r(a)_i) \mid i \in I,\; \Xi_r(a)_i \neq 0\}$. -/
theorem supPotential_eq_sSup_sub_order_coordinates [Finite ι] (r : ∀ i, P i)
    {a : NovikovModule R F} (ha : a ≠ 0) :
    supPotential a =
      sSup ((fun i ↦ F ⟨i, r i⟩ - (coordinates hF r a i).order) ''
        {i | coordinates hF r a i ≠ 0}) :=
  (isGreatest_sub_order_coordinates hF r ha).csSup_eq.symm

/-- On a single-orbit $H$-torsor (`[Unique ι]`), the coordinate Novikov series of any nonzero
completed combination is nonzero. -/
theorem coordinates_default_ne_zero [Unique ι] (r : ∀ i, P i)
    {a : NovikovModule R F} (ha : a ≠ 0) :
    coordinates hF r a default ≠ 0 := by
  intro h0
  apply ha
  apply (coordinates hF r).injective
  ext i h
  rw [Unique.eq_default i, h0]
  simp

/-- Single-orbit torsor duality formula: for every nonzero $a \in \widehat{M}_R(F)$ on a
single-orbit $H$-torsor, $\Phi_F(a) = F(*, r_*) - \mathrm{ord}_N(\Xi_r(a)_*)$. -/
theorem supPotential_eq_sub_order_coordinates [Unique ι] (r : ∀ i, P i)
    {a : NovikovModule R F} (ha : a ≠ 0) :
    supPotential a = F ⟨default, r default⟩ - (coordinates hF r a default).order := by
  have hset : {i : ι | coordinates hF r a i ≠ 0} = {default} := by
    ext i
    rw [Unique.eq_default i, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ coordinates_default_ne_zero hF r ha⟩
  rw [supPotential_eq_sSup_sub_order_coordinates hF r ha, hset, Set.image_singleton,
    csSup_singleton]

/-- If the group semiring `AddMonoidAlgebra R H` has no zero divisors, then Novikov scalar
multiplication by a nonzero series `β` preserves nonvanishing on `NovikovModule R F`. -/
theorem smul_ne_zero_of_noZeroDivisors [Finite ι] [NoZeroDivisors (AddMonoidAlgebra R H)]
    {β : NovikovSeries R H N} {a : NovikovModule R F} (hβ : β ≠ 0) (ha : a ≠ 0) :
    (let _ := module (R := R) hF; β • a) ≠ 0 := by
  let _ := module (R := R) hF
  let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  obtain ⟨i, hi, _⟩ := (isGreatest_sub_order_coordinates hF r ha).1
  intro h0
  have hci : coordinates hF r (β • a) i = 0 := by rw [h0, map_zero, Pi.zero_apply]
  rw [coordinates_smul hF r, Pi.smul_apply, smul_eq_mul] at hci
  exact mul_ne_zero hβ hi hci

/-- Exact Novikov scalar valuation law: if `AddMonoidAlgebra R H` has no zero divisors, then for
all nonzero `β : NovikovSeries R H N` and `a : NovikovModule R F`,
`Φ_F(β • a) = Φ_F(a) - ord_N(β)`. -/
theorem supPotential_smul_eq [Finite ι] [NoZeroDivisors (AddMonoidAlgebra R H)]
    {β : NovikovSeries R H N} {a : NovikovModule R F} (hβ : β ≠ 0) (ha : a ≠ 0) :
    let _ := module (R := R) hF
    supPotential (β • a) = supPotential a - β.order := by
  let _ := module (R := R) hF
  let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  have hβa := smul_ne_zero_of_noZeroDivisors hF hβ ha
  have hset :
      ((fun i ↦ F ⟨i, r i⟩ - (coordinates hF r (β • a) i).order) ''
        {i | coordinates hF r (β • a) i ≠ 0}) =
      (fun x ↦ x - β.order) ''
        ((fun i ↦ F ⟨i, r i⟩ - (coordinates hF r a i).order) ''
          {i | coordinates hF r a i ≠ 0}) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, coordinates_smul, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hai : coordinates hF r a i ≠ 0 := fun h0 ↦ hi (by simp [h0])
      refine ⟨F ⟨i, r i⟩ - (coordinates hF r a i).order, ⟨i, hai, rfl⟩, ?_⟩
      rw [NovikovSeries.order_mul hβ hai]
      ring
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i, mul_ne_zero hβ hi, ?_⟩
      rw [NovikovSeries.order_mul hβ hi]
      ring
  have hmax : IsGreatest
      ((fun i ↦ F ⟨i, r i⟩ - (coordinates hF r (β • a) i).order) ''
        {i | coordinates hF r (β • a) i ≠ 0})
      (supPotential a - β.order) := by
    rw [hset]
    obtain ⟨hmem, hub⟩ := isGreatest_sub_order_coordinates hF r ha
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (hub hx) _
  exact (isGreatest_sub_order_coordinates hF r hβa).unique hmax

end TorsorSemiring

section TorsorRing

variable {R H ι : Type*} [Ring R] [AddGroup H] [Finite ι] {P : ι → Type*}
  [∀ i, AddTorsor H (P i)] {N : H →+ ℝ} {F : (Σ i, P i) → ℝ}
  (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

include hF

/-- Novikov scalar action bound: if $\beta \in \mathrm{Nov}(R, H, N)$ and $a \in \widehat{M}_R(F)$
satisfy $\beta \neq 0$, $a \neq 0$, and $\beta \cdot a \neq 0$, then
$\Phi_F(\beta \cdot a) \le \Phi_F(a) - \mathrm{ord}_N(\beta)$. -/
theorem supPotential_smul_le {β : NovikovSeries R H N} {a : NovikovModule R F}
    (hβ : β ≠ 0) (ha : a ≠ 0)
    (hβa : (let _ := module (R := R) hF; β • a) ≠ 0) :
    let _ := module (R := R) hF
    supPotential (β • a) ≤ supPotential a - β.order := by
  let _ := module (R := R) hF
  let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  rw [supPotential_le_iff hβa, ← mem_potentialFiltration,
    mem_potentialFiltration_iff_coordinates hF r]
  intro i
  rw [coordinates_smul hF r, Pi.smul_apply, smul_eq_mul]
  have hβmem : β ∈ NovikovSeries.periodFiltration R N β.order :=
    (NovikovSeries.mem_periodFiltration_iff_le_order hβ).2 le_rfl
  have hamem : a ∈ potentialFiltration R F (supPotential a) :=
    mem_potentialFiltration.2 ((supPotential_le_iff ha).1 le_rfl)
  have haimem : coordinates hF r a i ∈
      NovikovSeries.periodFiltration R N (F ⟨i, r i⟩ - supPotential a) :=
    (mem_potentialFiltration_iff_coordinates hF r).1 hamem i
  have hmul := NovikovSeries.mul_mem_periodFiltration hβmem haimem
  exact NovikovSeries.antitone_periodFiltration (by linarith) hmul

end TorsorRing

/-! ### Kernel shift bounds and top-stratum symbol formula -/

section KernelSymbol

variable {R S₁ S₀ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ} {C : ℝ} {m : S₁ → S₀ → R}
  (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
  (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)

include hm hmfin

/-- Kernel shift bound: for a supported kernel $m$ of shift $C$ and $a \neq 0$, if
$K_m(a) \neq 0$ then $\Phi_{F_0}(K_m(a)) \le \Phi_{F_1}(a) + C$. -/
theorem supPotential_kernelMap_le {a : NovikovModule R F₁}
    (ha : a ≠ 0) (hKa : kernelMap hm hmfin a ≠ 0) :
    supPotential (kernelMap hm hmfin a) ≤ supPotential a + C := by
  have hamem : a ∈ potentialFiltration R F₁ (supPotential a) :=
    mem_potentialFiltration.2 ((supPotential_le_iff ha).1 le_rfl)
  exact (supPotential_le_iff hKa).2
    (mem_potentialFiltration.1 (kernelMap_mem_potentialFiltration hm hmfin hamem))

/-- Top-stratum kernel invariance: at any output generator $p_0 \in S_0$ with
$F_0(p_0) = \Phi_{F_1}(a) + C$, only the leading part of $a$ contributes to $K_m(a)(p_0)$. -/
theorem kernelMap_apply_val_eq_leadingPart_of_potential_eq {a : NovikovModule R F₁}
    {p₀ : S₀} (hp₀ : F₀ p₀ = supPotential a + C) :
    (kernelMap hm hmfin a).val p₀ =
      (kernelMap hm hmfin (ofFinsupp F₁ (leadingPart a))).val p₀ := by
  let r := a - ofFinsupp F₁ (leadingPart a)
  have ha_eq : a = ofFinsupp F₁ (leadingPart a) + r := (add_sub_cancel _ _).symm
  have hr_strict : r ∈ strictPotentialSubmodule R F₁ (supPotential a) :=
    sub_ofFinsupp_leadingPart_mem_strictPotentialSubmodule a
  have hKr_zero : (kernelMap hm hmfin r).val p₀ = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hrlt : supPotential r < supPotential a :=
        (mem_strictPotentialSubmodule_iff_supPotential_lt hr0).1 hr_strict
      have hrmem : r ∈ potentialFiltration R F₁ (supPotential r) :=
        mem_potentialFiltration.2 ((supPotential_le_iff hr0).1 le_rfl)
      exact mem_potentialFiltration.1
        (kernelMap_mem_potentialFiltration hm hmfin hrmem) p₀ (by linarith)
  conv_lhs => rw [ha_eq]
  rw [map_add, Submodule.coe_add, Pi.add_apply, hKr_zero, add_zero]

/-- Explicit finite-sum top-stratum symbol formula: at any $p_0 \in S_0$ with
$F_0(p_0) = \Phi_{F_1}(a) + C$,
$K_m(a)(p_0) = \sum_{p_1 \in \mathrm{supp}(\mathrm{lead}_{F_1}(a))} \mathrm{lead}_{F_1}(a)(p_1)\,
m(p_1, p_0)$. -/
theorem kernelMap_apply_val_eq_sum_leadingPart_of_potential_eq {a : NovikovModule R F₁}
    {p₀ : S₀} (hp₀ : F₀ p₀ = supPotential a + C) :
    (kernelMap hm hmfin a).val p₀ =
      ∑ p₁ ∈ (leadingPart a).support, leadingPart a p₁ * m p₁ p₀ := by
  rw [kernelMap_apply_val_eq_leadingPart_of_potential_eq hm hmfin hp₀,
    kernelMap_apply_val_eq_sum hm hmfin (ofFinsupp F₁ (leadingPart a)) p₀
      (s := (leadingPart a).support) fun p₁ hp₁ _ ↦ by simpa using hp₁]
  exact Finset.sum_congr rfl fun p₁ _ ↦ by rw [ofFinsupp_apply_val]

/-- Exact attainment of the kernel potential shift: if $a \neq 0$ and there exists $p_0 \in S_0$
with $F_0(p_0) = \Phi_{F_1}(a) + C$ at which the top-stratum symbol sum is nonzero, then
$K_m(a) \neq 0$ and $\Phi_{F_0}(K_m(a)) = \Phi_{F_1}(a) + C$. -/
theorem supPotential_kernelMap_eq_of_leadingPart_sum_ne_zero {a : NovikovModule R F₁}
    (ha : a ≠ 0) {p₀ : S₀} (hp₀ : F₀ p₀ = supPotential a + C)
    (hsum : ∑ p₁ ∈ (leadingPart a).support, leadingPart a p₁ * m p₁ p₀ ≠ 0) :
    kernelMap hm hmfin a ≠ 0 ∧ supPotential (kernelMap hm hmfin a) = supPotential a + C := by
  have hval : (kernelMap hm hmfin a).val p₀ ≠ 0 := by
    rwa [kernelMap_apply_val_eq_sum_leadingPart_of_potential_eq hm hmfin hp₀]
  have hKa : kernelMap hm hmfin a ≠ 0 := by
    intro h0
    exact hval (by simp [h0])
  refine ⟨hKa, le_antisymm (supPotential_kernelMap_le hm hmfin ha hKa) ?_⟩
  rw [← hp₀]
  exact le_supPotential_of_val_ne_zero hval

end KernelSymbol

section KernelProductSymbol

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ} {C : ℝ}
  {n : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)

include hn hfin

/-- Bilinear product kernel shift bound: for a supported product kernel `n` of shift `C` and
nonzero `a`, `b`, if `kernelProduct hn hfin a b ≠ 0` then
`Φ_{F₀}(a ⋆_n b) ≤ Φ_{F₁}(a) + Φ_{F₂}(b) + C`. -/
theorem supPotential_kernelProduct_le {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ≠ 0) (hb : b ≠ 0) (hKab : kernelProduct hn hfin a b ≠ 0) :
    supPotential (kernelProduct hn hfin a b) ≤ supPotential a + supPotential b + C := by
  have hamem : a ∈ potentialFiltration R F₁ (supPotential a) :=
    mem_potentialFiltration.2 ((supPotential_le_iff ha).1 le_rfl)
  have hbmem : b ∈ potentialFiltration R F₂ (supPotential b) :=
    mem_potentialFiltration.2 ((supPotential_le_iff hb).1 le_rfl)
  exact (supPotential_le_iff hKab).2
    (mem_potentialFiltration.1 (kernelProduct_mem_potentialFiltration hn hfin hamem hbmem))

end KernelProductSymbol

/-! ### Level-$C$ associated graded fibre isomorphism -/

section AssociatedGraded

variable (R : Type*) [Ring R] {S : Type*} (F : S → ℝ) (C : ℝ)

/-- The level-$C$ associated graded $R$-module
$\mathrm{gr}_C\,\widehat{M}_R(F) := U_C^R(F) / U_C^{R,<}(F)$, realized as the quotient of
`potentialSubmodule R F C` by the preimage of `strictPotentialSubmodule R F C`. -/
abbrev AssociatedGraded : Type _ :=
  potentialSubmodule R F C ⧸
    (strictPotentialSubmodule R F C).comap (potentialSubmodule R F C).subtype

variable {R F C}

private def toFiberFinsupp :
    potentialSubmodule R F C →ₗ[R] ({s : S // F s = C} →₀ R) where
  toFun a := Finsupp.ofSupportFinite (fun s : {s : S // F s = C} ↦ a.val.val s.val) <|
    ((finite_ge a.val C).preimage Subtype.val_injective.injOn).subset fun s hs ↦
      ⟨hs, s.property.ge⟩
  map_add' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe]

private theorem toFiberFinsupp_apply (a : potentialSubmodule R F C)
    (s : {s : S // F s = C}) :
    toFiberFinsupp a s = a.val.val s.val := by
  simp [toFiberFinsupp, Finsupp.ofSupportFinite_coe]

private theorem ofFinsupp_mapDomain_mem_potentialSubmodule (x : {s : S // F s = C} →₀ R) :
    ((ofFinsupp F).comp (Finsupp.lmapDomain R R Subtype.val)) x ∈ potentialSubmodule R F C := by
  rw [mem_potentialSubmodule]
  intro s hs
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, ofFinsupp_apply_val]
  exact Finsupp.mapDomain_of_notMem_range x s (by rintro ⟨t, rfl⟩; exact hs.ne' t.property)

/-- Extension-by-zero $R$-linear lift $R^{(S_C)} \to U_C^R(F)$ sending a finitely supported
combination on the potential fibre $S_C = \{s \in S \mid F(s) = C\}$ into
`potentialSubmodule R F C`. -/
def liftFiberFinsupp :
    ({s : S // F s = C} →₀ R) →ₗ[R] potentialSubmodule R F C :=
  LinearMap.codRestrict (potentialSubmodule R F C)
    ((ofFinsupp F).comp (Finsupp.lmapDomain R R Subtype.val))
    ofFinsupp_mapDomain_mem_potentialSubmodule

/-- Coercion of `liftFiberFinsupp x` to `NovikovModule R F` equals `ofFinsupp F (x.mapDomain
Subtype.val)`. -/
theorem liftFiberFinsupp_coe (x : {s : S // F s = C} →₀ R) :
    ((liftFiberFinsupp x : potentialSubmodule R F C) : NovikovModule R F) =
      ofFinsupp F (x.mapDomain Subtype.val) := by
  simp [liftFiberFinsupp]

/-- Coefficientwise formula for `liftFiberFinsupp x` at any generator `s : S`. -/
@[simp, grind =]
theorem liftFiberFinsupp_apply_val (x : {s : S // F s = C} →₀ R) (s : S) :
    ((liftFiberFinsupp x : potentialSubmodule R F C) : NovikovModule R F).val s =
      (x.mapDomain Subtype.val) s := by
  rw [liftFiberFinsupp_coe, ofFinsupp_apply_val]

private theorem toFiberFinsupp_liftFiberFinsupp (x : {s : S // F s = C} →₀ R) :
    toFiberFinsupp (liftFiberFinsupp x) = x := by
  ext s
  rw [toFiberFinsupp_apply, liftFiberFinsupp_apply_val,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

private theorem comap_strictPotentialSubmodule_le_ker :
    (strictPotentialSubmodule R F C).comap (potentialSubmodule R F C).subtype ≤
      LinearMap.ker (toFiberFinsupp (R := R) (F := F) (C := C)) := by
  intro a ha
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_strictPotentialSubmodule] at ha
  rw [LinearMap.mem_ker]
  ext s
  rw [toFiberFinsupp_apply, Finsupp.zero_apply]
  exact ha s.val s.property.ge

/-- Canonical $R$-linear isomorphism
$\mathrm{gr}_C\,\widehat{M}_R(F) = U_C^R(F) / U_C^{R,<}(F) \simeq_R R^{(S_C)}$ induced by
restricting elements of $U_C^R(F)$ to the potential fibre $S_C = \{s \in S \mid F(s) = C\}$. -/
def associatedGradedLinearEquiv :
    AssociatedGraded R F C ≃ₗ[R] ({s : S // F s = C} →₀ R) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ toFiberFinsupp comap_strictPotentialSubmodule_le_ker)
    ((Submodule.mkQ _).comp liftFiberFinsupp)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        toFiberFinsupp_liftFiberFinsupp, LinearMap.id_apply])
    (LinearMap.ext fun q ↦ Quotient.inductionOn' q fun a ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Submodule.Quotient.mk''_eq_mk, Submodule.liftQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.coe_sub, mem_strictPotentialSubmodule]
      intro s hs
      simp only [Submodule.coe_sub, Pi.sub_apply, sub_eq_zero, liftFiberFinsupp_apply_val]
      rcases hs.eq_or_lt with hEq | hLt
      · have hst : s = (⟨s, hEq.symm⟩ : {t : S // F t = C}).val := rfl
        rw [hst, Finsupp.mapDomain_apply_of_injective Subtype.val_injective, toFiberFinsupp_apply]
      · rw [Finsupp.mapDomain_of_notMem_range _ s (by rintro ⟨t, rfl⟩; exact hLt.ne' t.property),
          a.property s hLt])

/-- Evaluation of `associatedGradedLinearEquiv` on a quotient class `Submodule.Quotient.mk a` at a
fibre generator `s`. -/
@[simp]
theorem associatedGradedLinearEquiv_mk (a : potentialSubmodule R F C)
    (s : {s : S // F s = C}) :
    associatedGradedLinearEquiv (R := R) (F := F) (C := C) (Submodule.Quotient.mk a) s =
      a.val.val s.val := by
  simp [associatedGradedLinearEquiv, toFiberFinsupp_apply]

/-- Evaluation of the inverse of `associatedGradedLinearEquiv` on a finitely supported fibre
combination `x`. -/
@[simp]
theorem associatedGradedLinearEquiv_symm_apply (x : {s : S // F s = C} →₀ R) :
    (associatedGradedLinearEquiv (R := R) (F := F) (C := C)).symm x =
      Submodule.Quotient.mk (liftFiberFinsupp x) := by
  apply (associatedGradedLinearEquiv (R := R) (F := F) (C := C)).injective
  rw [LinearEquiv.apply_symm_apply]
  ext s
  rw [associatedGradedLinearEquiv_mk, liftFiberFinsupp_apply_val,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

end AssociatedGraded

/-! ### Potential-cutoff uniformity on `S →₀ R` and universal abstract completion -/

section AbstractCompletion

variable {R S : Type*} [Ring R] {F : S → ℝ}

variable (R F) in
/-- The potential-cutoff uniformity on the finitely supported free module $R^{(S)}$, pulled back
from the potential-cutoff uniformity on $\widehat{M}_R(F)$ along `ofFinsupp F`. -/
@[instance_reducible]
def finitePotentialUniformSpace : UniformSpace (S →₀ R) :=
  UniformSpace.comap (ofFinsupp (R := R) F) inferInstance

/-- Fundamental entourages of `finitePotentialUniformSpace R F`: two finitely supported
combinations are $C$-close precisely when their coefficients agree on $\{s \in S \mid C < F(s)\}$.
-/
theorem hasBasis_finitePotentialUniformSpace :
    (@uniformity (S →₀ R) (finitePotentialUniformSpace R F)).HasBasis (fun _ : ℝ ↦ True)
      fun C ↦ {p | ∀ s, C < F s → p.1 s = p.2 s} := by
  refine (hasBasis_uniformity.comap (Prod.map (ofFinsupp F) (ofFinsupp F))).to_hasBasis ?_ ?_
  · refine fun C _ ↦ ⟨C, trivial, fun p hp ↦ ?_⟩
    rw [Set.mem_preimage, Prod.map_apply, Set.mem_ofPred_eq, mem_potentialFiltration]
    intro s hs
    simp [hp s hs]
  · refine fun C _ ↦ ⟨C, trivial, fun p hp s hs ↦ ?_⟩
    rw [Set.mem_preimage, Prod.map_apply, Set.mem_ofPred_eq, mem_potentialFiltration] at hp
    have hsub := hp s hs
    simp only [Submodule.coe_sub, Pi.sub_apply, ofFinsupp_apply_val, sub_eq_zero] at hsub
    exact hsub.symm

/-- The canonical inclusion `ofFinsupp F : (S →₀ R) → NovikovModule R F` is uniform-inducing for
`finitePotentialUniformSpace R F`. -/
theorem isUniformInducing_ofFinsupp :
    @IsUniformInducing _ _ (finitePotentialUniformSpace R F) _ (ofFinsupp (R := R) F) :=
  @IsUniformInducing.mk _ _ (finitePotentialUniformSpace R F) _ _ rfl

variable (R F) in
/-- `NovikovModule R F` packaged as an `AbstractCompletion` of `(S →₀ R)` equipped with
`finitePotentialUniformSpace R F`. -/
@[expose]
def completionPkg : @AbstractCompletion (S →₀ R) (finitePotentialUniformSpace R F) :=
  @AbstractCompletion.mk _ (finitePotentialUniformSpace R F) (NovikovModule R F) (ofFinsupp F)
    inferInstance inferInstance inferInstance
    isUniformInducing_ofFinsupp denseRange_ofFinsupp

/-- The canonical inclusion map of `completionPkg R F` coincides with `ofFinsupp F`. -/
@[simp]
theorem completionPkg_coe :
    @AbstractCompletion.coe _ (finitePotentialUniformSpace R F) (completionPkg R F) =
      ⇑(ofFinsupp (R := R) F) :=
  rfl

/-- Universal uniform-completion property of `(NovikovModule R F, ofFinsupp F)`: every uniformly
continuous map from `(S →₀ R)` (with `finitePotentialUniformSpace R F`) into a complete Hausdorff
uniform space $Y$ extends uniquely to a uniformly continuous map on `NovikovModule R F`. -/
theorem existsUnique_uniformContinuous_comp_ofFinsupp {Y : Type*} [UniformSpace Y]
    [CompleteSpace Y] [T2Space Y] {φ : (S →₀ R) → Y}
    (hφ : @UniformContinuous _ _ (finitePotentialUniformSpace R F) _ φ) :
    ∃! ψ : NovikovModule R F → Y, UniformContinuous ψ ∧ ψ ∘ ofFinsupp F = φ := by
  let pkg := completionPkg R F
  refine ⟨@AbstractCompletion.extend _ (finitePotentialUniformSpace R F) pkg _ _ φ, ?_, ?_⟩
  · refine ⟨@AbstractCompletion.uniformContinuous_extend _ (finitePotentialUniformSpace R F)
      pkg _ _ φ _, funext fun x ↦ ?_⟩
    exact @AbstractCompletion.extend_coe _ (finitePotentialUniformSpace R F) pkg _ _ φ
      inferInstance hφ x
  · rintro ψ ⟨hψ, hcomp⟩
    exact (@AbstractCompletion.extend_unique _ (finitePotentialUniformSpace R F) pkg _ _ φ
      inferInstance inferInstance hφ ψ hψ fun x ↦ (congrFun hcomp x).symm).symm

private theorem isUniformAddGroup_finitePotentialUniformSpace :
    @IsUniformAddGroup (S →₀ R) (finitePotentialUniformSpace R F) _ :=
  @IsUniformAddGroup.comap _ _ _ _ _ _ _ _ _ (ofFinsupp (R := R) F).toAddMonoidHom

private theorem continuous_of_continuousAt_zero_finitePotential {Y : Type*} [AddCommGroup Y]
    [Module R Y] [UniformSpace Y] [IsUniformAddGroup Y] (φ : (S →₀ R) →ₗ[R] Y)
    (hφ : @ContinuousAt _ _ (finitePotentialUniformSpace R F).toTopologicalSpace _ φ 0) :
    @Continuous _ _ (finitePotentialUniformSpace R F).toTopologicalSpace _ φ :=
  @UniformContinuous.continuous _ _ (finitePotentialUniformSpace R F) _ φ
    (@uniformContinuous_of_continuousAt_zero _ _ (finitePotentialUniformSpace R F) _
      isUniformAddGroup_finitePotentialUniformSpace _ _ _ _ _ _ φ hφ)

/-- Continuous $R$-linear extension $\widehat{\varphi} : \widehat{M}_R(F) \to_R Y$ of an $R$-linear
map $\varphi : R^{(S)} \to_R Y$ that is continuous at $0$ for the potential-cutoff topology on
$R^{(S)}$ into a complete Hausdorff uniform additive group and topological $R$-module $Y$. -/
def extendLinearMap {Y : Type*} [AddCommGroup Y] [Module R Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [CompleteSpace Y] [T2Space Y] [ContinuousConstSMul R Y]
    (φ : (S →₀ R) →ₗ[R] Y)
    (hφ : @ContinuousAt _ _ (finitePotentialUniformSpace R F).toTopologicalSpace _ φ 0) :
    NovikovModule R F →L[R] Y := by
  let u : UniformSpace (S →₀ R) := finitePotentialUniformSpace R F
  have hu : IsUniformAddGroup (S →₀ R) := isUniformAddGroup_finitePotentialUniformSpace
  let φL : (S →₀ R) →L[R] Y := ⟨φ, continuous_of_continuousAt_zero_finitePotential φ hφ⟩
  let eL : (S →₀ R) →L[R] NovikovModule R F :=
    ⟨ofFinsupp F, isUniformInducing_ofFinsupp.uniformContinuous.continuous⟩
  exact φL.extend eL

/-- The continuous $R$-linear extension `extendLinearMap φ hφ` restricts to `φ` along
`ofFinsupp F`. -/
@[simp]
theorem extendLinearMap_ofFinsupp {Y : Type*} [AddCommGroup Y] [Module R Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [CompleteSpace Y] [T2Space Y] [ContinuousConstSMul R Y]
    (φ : (S →₀ R) →ₗ[R] Y)
    (hφ : @ContinuousAt _ _ (finitePotentialUniformSpace R F).toTopologicalSpace _ φ 0)
    (x : S →₀ R) :
    extendLinearMap φ hφ (ofFinsupp F x) = φ x := by
  let u : UniformSpace (S →₀ R) := finitePotentialUniformSpace R F
  have hu : IsUniformAddGroup (S →₀ R) := isUniformAddGroup_finitePotentialUniformSpace
  let φL : (S →₀ R) →L[R] Y := ⟨φ, continuous_of_continuousAt_zero_finitePotential φ hφ⟩
  let eL : (S →₀ R) →L[R] NovikovModule R F :=
    ⟨ofFinsupp F, isUniformInducing_ofFinsupp.uniformContinuous.continuous⟩
  exact ContinuousLinearMap.extend_eq φL (e := eL) denseRange_ofFinsupp
    isUniformInducing_ofFinsupp x

/-- Universal $R$-linear completion property: for every complete Hausdorff uniform additive group
and topological $R$-module $Y$ and every $R$-linear map $\varphi : R^{(S)} \to_R Y$ continuous at
$0$ for the potential-cutoff topology on $R^{(S)}$, there exists a unique continuous $R$-linear map
$\psi : \widehat{M}_R(F) \to_R Y$ satisfying $\psi \circ \iota_F = \varphi$. -/
theorem existsUnique_continuous_linearMap_comp_ofFinsupp {Y : Type*} [AddCommGroup Y]
    [Module R Y] [UniformSpace Y] [IsUniformAddGroup Y] [CompleteSpace Y] [T2Space Y]
    [ContinuousConstSMul R Y] (φ : (S →₀ R) →ₗ[R] Y)
    (hφ : @ContinuousAt _ _ (finitePotentialUniformSpace R F).toTopologicalSpace _ φ 0) :
    ∃! ψ : NovikovModule R F →ₗ[R] Y,
      Continuous ψ ∧ ψ.comp (ofFinsupp F) = φ := by
  refine ⟨(extendLinearMap φ hφ).toLinearMap,
    ⟨(extendLinearMap φ hφ).continuous, LinearMap.ext (extendLinearMap_ofFinsupp φ hφ)⟩, ?_⟩
  rintro ψ ⟨hψ, hcomp⟩
  refine lhom_ext hψ (extendLinearMap φ hφ).continuous fun p ↦ ?_
  rw [← LinearMap.comp_apply, hcomp, ContinuousLinearMap.coe_coe, extendLinearMap_ofFinsupp]

end AbstractCompletion

/-! ### Three-way criterion for absence of infinite tails -/

section AbsenceOfInfiniteTails

variable {R S : Type*} [Semiring R] [Nontrivial R] {F : S → ℝ}

private def escapeList {T : Set S} (hTinf : T.Infinite)
    (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) : ℕ → List S
  | 0 => []
  | n + 1 =>
    let l := escapeList hTinf hT n
    l ++ [(hTinf.sdiff (l.finite_toSet.union (hT (-(n : ℝ))))).nonempty.some]

private def escapeVal {T : Set S} (hTinf : T.Infinite)
    (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) (n : ℕ) : S :=
  let l := escapeList hTinf hT n
  (hTinf.sdiff (l.finite_toSet.union (hT (-(n : ℝ))))).nonempty.some

private theorem escapeList_succ {T : Set S} (hTinf : T.Infinite)
    (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) (n : ℕ) :
    escapeList hTinf hT (n + 1) = escapeList hTinf hT n ++ [escapeVal hTinf hT n] :=
  rfl

private theorem escapeVal_mem_escapeList {T : Set S} (hTinf : T.Infinite)
    (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) {m n : ℕ} (hmn : m < n) :
    escapeVal hTinf hT m ∈ escapeList hTinf hT n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [escapeList_succ, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (List.mem_singleton.2 rfl)

private theorem exists_injective_le_neg_of_infinite {T : Set S} (hTinf : T.Infinite)
    (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) :
    ∃ s : ℕ → S, Function.Injective s ∧ ∀ n : ℕ, F (s n) ≤ -(n : ℝ) := by
  refine ⟨escapeVal hTinf hT, ?_, fun n ↦ ?_⟩
  · have hlt : ∀ {m n : ℕ}, m < n → escapeVal hTinf hT m ≠ escapeVal hTinf hT n := by
      intro m n hmn heq
      let l := escapeList hTinf hT n
      have hnot := (hTinf.sdiff (l.finite_toSet.union (hT (-(n : ℝ))))).nonempty.some_mem.2
      have hmeml : escapeVal hTinf hT n ∈ l := heq ▸ escapeVal_mem_escapeList hTinf hT hmn
      exact hnot (Or.inl hmeml)
    intro m n heq
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact absurd heq (hlt hmn)
    · rfl
    · exact absurd heq.symm (hlt hnm)
  · let l := escapeList hTinf hT n
    have hmem := (hTinf.sdiff (l.finite_toSet.union (hT (-(n : ℝ))))).nonempty.some_mem
    exact not_lt.1 fun hlt ↦ hmem.2 (Or.inr ⟨hmem.1, hlt⟩)

private theorem upperFinite_finite_of_surjective
    (hsurj : Function.Surjective (ofFinsupp (R := R) F))
    {T : Set S} (hT : ∀ C : ℝ, {s ∈ T | C < F s}.Finite) : T.Finite := by
  classical
  let a : NovikovModule R F := ⟨T.indicator 1, mem_iff.2 fun C ↦
    (hT C).subset fun s hs ↦ ⟨Set.mem_of_indicator_ne_zero hs.1, hs.2⟩⟩
  obtain ⟨x, hx⟩ := hsurj a
  refine x.hasFiniteSupport.subset fun s hs ↦ ?_
  have hval : (ofFinsupp F x).val s = a.val s := congrArg (fun b ↦ b.val s) hx
  rw [ofFinsupp_apply_val] at hval
  have h1 : x s = 1 := by simpa [a, hs] using hval
  rw [Function.mem_support, h1]
  exact one_ne_zero

private theorem not_exists_injective_le_neg_of_upperFinite
    (hfin : ∀ T : Set S, (∀ C : ℝ, {s ∈ T | C < F s}.Finite) → T.Finite) :
    ¬ ∃ s : ℕ → S, Function.Injective s ∧ ∀ n : ℕ, F (s n) ≤ -(n : ℝ) := by
  rintro ⟨s, hinj, hFs⟩
  refine Set.infinite_range_of_injective hinj (hfin (Set.range s) fun C ↦ ?_)
  refine ((Finset.range (Nat.ceil (-C))).finite_toSet.image s).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hC⟩
  refine ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_ceil.2 ?_)), rfl⟩
  linarith [hFs n]

/-- Three-way criterion for absence of infinite tails over a nontrivial semiring $R$:
1. `ofFinsupp F : (S →₀ R) → NovikovModule R F` is surjective;
2. every subset $T \subseteq S$ with finite upper-level sets $\{s \in T \mid C < F(s)\}$ is finite;
3. there exists no injective sequence $s : \mathbb{N} \to S$ with $F(s_n) \le -n$ for all $n$. -/
theorem ofFinsupp_surjective_tfae :
    [Function.Surjective (ofFinsupp (R := R) F),
      ∀ T : Set S, (∀ C : ℝ, {s ∈ T | C < F s}.Finite) → T.Finite,
      ¬ ∃ s : ℕ → S, Function.Injective s ∧ ∀ n : ℕ, F (s n) ≤ -(n : ℝ)].TFAE := by
  tfae_have 1 → 2 := fun h _ hT ↦ upperFinite_finite_of_surjective h hT
  tfae_have 2 → 3 := not_exists_injective_le_neg_of_upperFinite
  tfae_have 3 → 1 := by
    intro hno a
    rw [← LinearMap.mem_range, mem_range_ofFinsupp_iff]
    by_contra hainf
    exact hno (exists_injective_le_neg_of_infinite hainf fun C ↦ finite_gt a C)
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of the finiteness criterion for `ofFinsupp F`. -/
theorem ofFinsupp_surjective_iff_forall_finite_of_upperFinite :
    Function.Surjective (ofFinsupp (R := R) F) ↔
      ∀ T : Set S, (∀ C : ℝ, {s ∈ T | C < F s}.Finite) → T.Finite :=
  ofFinsupp_surjective_tfae.out 1 2

/-- Equivalence `(i) ↔ (iii)` of the finiteness criterion for `ofFinsupp F`. -/
theorem ofFinsupp_surjective_iff_not_exists_injective_le_neg :
    Function.Surjective (ofFinsupp (R := R) F) ↔
      ¬ ∃ s : ℕ → S, Function.Injective s ∧ ∀ n : ℕ, F (s n) ≤ -(n : ℝ) :=
  ofFinsupp_surjective_tfae.out 1 3

/-- Equivalence `(ii) ↔ (iii)` between upper-level finiteness and absence of escaping sequences
$F(s_n) \le -n$ (independent of the coefficient semiring). -/
theorem forall_finite_of_upperFinite_iff_not_exists_injective_le_neg {S : Type*} {F : S → ℝ} :
    (∀ T : Set S, (∀ C : ℝ, {s ∈ T | C < F s}.Finite) → T.Finite) ↔
      ¬ ∃ s : ℕ → S, Function.Injective s ∧ ∀ n : ℕ, F (s n) ≤ -(n : ℝ) :=
  (ofFinsupp_surjective_tfae (R := ℤ) (F := F)).out 2 3

end AbsenceOfInfiniteTails

/-! ### Concrete `[Nontrivial]` witnesses on `ℕ` over `ℤ` -/

section Witnesses

/-- Positive potential $F(n) = n$ on $\mathbb{N}$, bounded below and therefore admitting no
infinite completed tails. -/
@[expose]
def posNatPotential (n : ℕ) : ℝ :=
  (n : ℝ)

/-- Evaluation of `posNatPotential` at `n : ℕ`. -/
@[simp, grind =]
theorem posNatPotential_apply (n : ℕ) : posNatPotential n = (n : ℝ) :=
  rfl

/-- Positive witness for `ofFinsupp` surjectivity: for $F(n) = n$ on $\mathbb{N}$ over the
nontrivial ring $\mathbb{Z}$, every completed combination is finitely supported. -/
theorem surjective_ofFinsupp_posNatPotential :
    Function.Surjective (ofFinsupp (R := ℤ) posNatPotential) := by
  intro a
  rw [← LinearMap.mem_range, mem_range_ofFinsupp_iff]
  refine (finite_gt a (-1)).subset fun n hn ↦ ⟨hn, ?_⟩
  rw [posNatPotential_apply]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Negative potential $F(n) = -n$ on $\mathbb{N}$, escaping to $-\infty$ as $n \to \infty$. -/
@[expose]
def negNatPotential (n : ℕ) : ℝ :=
  -(n : ℝ)

/-- Evaluation of `negNatPotential` at `n : ℕ`. -/
@[simp, grind =]
theorem negNatPotential_apply (n : ℕ) : negNatPotential n = -(n : ℝ) :=
  rfl

/-- Explicit infinite-support completed combination
$\sum_{n=0}^\infty e_n \in \widehat{M}_{\mathbb{Z}}(-n)$ with constant coefficient $1$ at every
natural generator. -/
@[expose]
def natTailCombination : NovikovModule ℤ negNatPotential :=
  ⟨fun _ ↦ 1, mem_iff.2 fun C ↦ by
    refine (Finset.range (Nat.ceil (-C))).finite_toSet.subset ?_
    rintro n ⟨-, hC⟩
    rw [negNatPotential_apply] at hC
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_ceil.2 (by linarith)))⟩

/-- Every coefficient of `natTailCombination` is `1`. -/
@[simp, grind =]
theorem natTailCombination_val (n : ℕ) : natTailCombination.val n = 1 :=
  rfl

/-- `natTailCombination` has infinite support (`Set.univ` on `ℕ`). -/
theorem infinite_support_natTailCombination : (support natTailCombination).Infinite := by
  have hsupp : support natTailCombination = Set.univ := by
    ext n
    simp
  rw [hsupp]
  exact Set.infinite_univ

/-- Negative witness for `ofFinsupp` surjectivity: for $F(n) = -n$ on $\mathbb{N}$ over
$\mathbb{Z}$, `ofFinsupp` is not surjective because `natTailCombination` has infinite support. -/
theorem not_surjective_ofFinsupp_negNatPotential :
    ¬ Function.Surjective (ofFinsupp (R := ℤ) negNatPotential) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj natTailCombination
  refine infinite_support_natTailCombination ?_
  rw [← hx, support_ofFinsupp]
  exact x.support.finite_toSet

/-- `natTailCombination` is nonzero, attains supremal potential level `0` at generator `0`, and
has leading part `Finsupp.single 0 1`. -/
theorem supPotential_and_leadingPart_natTailCombination :
    natTailCombination ≠ 0 ∧
      supPotential natTailCombination = 0 ∧
      leadingPart natTailCombination = Finsupp.single 0 1 := by
  have hne : natTailCombination ≠ 0 :=
    support_nonempty_iff.1 infinite_support_natTailCombination.nonempty
  have hsup : supPotential natTailCombination = 0 := by
    refine supPotential_eq_of_isGreatest ⟨⟨0, by simp, by simp⟩, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    rw [negNatPotential_apply]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hne, hsup, ?_⟩
  ext n
  rw [leadingPart_apply, hsup, negNatPotential_apply, natTailCombination_val]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hne0 : -((n : ℝ)) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 hn)
    rw [ite_eq_right hne0, Finsupp.single_eq_of_ne hn]

end Witnesses

end PaperLib.NovikovModule
