/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.FuzzyOrder.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Forward-Cauchy Ideals, Yoneda Completeness, and Yoneda Continuity

This module develops the theory of forward-Cauchy nets, generated fuzzy lower sets,
forward-Cauchy ideals, Yoneda limits, Yoneda completeness, and Yoneda-continuous maps for
$T$-fuzzy ordered sets over a continuous triangular norm $T$. It establishes the bracket limit
formula and the representation theorem identifying forward-Cauchy ideals with canonical ideals
preserving scalar multiplication, binary suprema, and the bottom fuzzy lower set.

## Main definitions

- `PaperLib.Order.IsForwardCauchy`, `PaperLib.Order.generatedLowerSet`: forward-Cauchy nets in
  fuzzy ordered sets and the fuzzy lower sets they generate.
- `PaperLib.Order.IsCanonicalIdeal`, `PaperLib.Order.IsFuzzyIdeal`: canonical ideal laws and
  forward-Cauchy ideals.
- `PaperLib.Order.FuzzyIdeal`, `PaperLib.Order.FuzzyIdeal.instFuzzyRel`,
  `PaperLib.Order.FuzzyIdeal.principal`, `PaperLib.Order.FuzzyOrderHom.directImageIdeal`: the
  fuzzy ordered set of forward-Cauchy ideals $\mathcal{I} X$.
- `PaperLib.Order.IsYonedaLimit`, `PaperLib.Order.IsYonedaComplete`, `PaperLib.Order.idealSup`:
  Yoneda limits, Yoneda completeness, and canonical ideal suprema.
- `PaperLib.Order.IsYonedaContinuous`, `PaperLib.Order.FuzzyContHom`,
  `PaperLib.Order.instFuzzyRelFuzzyContHom`, `PaperLib.Order.instIsFuzzyOrderFuzzyContHom`,
  `PaperLib.Order.FuzzyContHom.evalAt`: Yoneda-continuous maps and the pointwise fuzzy ordered
  space $[X, Y]_{\mathcal{I}}$.

## Main results

- `PaperLib.Order.isForwardCauchy_iff_forall_lt`, `PaperLib.Order.IsForwardCauchy.nonempty`,
  `PaperLib.Order.isForwardCauchy_const`, `PaperLib.Order.IsForwardCauchy.comp`: basic
  properties of forward-Cauchy nets.
- `PaperLib.Order.isCanonicalIdeal_iff`, `PaperLib.Order.IsCanonicalIdeal.iSup_eq_one`,
  `PaperLib.Order.IsCanonicalIdeal.nonempty`, `PaperLib.Order.IsCanonicalIdeal.principal`,
  `PaperLib.Order.IsCanonicalIdeal.directImage`: properties and closure of canonical ideals.
- `PaperLib.Order.isFuzzyIdeal_iff`, `PaperLib.Order.tendsto_apply_of_isForwardCauchy`,
  `PaperLib.Order.iSup_iInf_eq_subdeg_of_isForwardCauchy`,
  `PaperLib.Order.iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy`,
  `PaperLib.Order.isCanonicalIdeal_generatedLowerSet`,
  `PaperLib.Order.exists_forwardCauchy_of_isCanonicalIdeal`,
  `PaperLib.Order.isFuzzyIdeal_iff_isCanonicalIdeal`,
  `PaperLib.Order.isFuzzyIdeal_generatedLowerSet`, `PaperLib.Order.isFuzzyIdeal_principal`,
  `PaperLib.Order.IsFuzzyIdeal.directImage`, `PaperLib.Order.IsFuzzyIdeal.iSup_eq_one`,
  `PaperLib.Order.FuzzyIdeal.isFuzzyOrder`: forward-Cauchy bracket limit lemma and representation
  equivalence between forward-Cauchy ideals and canonical ideals.
- `PaperLib.Order.isYonedaLimit_iff_isFuzzySup`, `PaperLib.Order.IsYonedaLimit.unique`,
  `PaperLib.Order.isYonedaComplete_iff`, `PaperLib.Order.isYonedaComplete_iff_isFuzzyIdeal`,
  `PaperLib.Order.isYonedaComplete_iff_isYonedaLimit`, `PaperLib.Order.isFuzzySup_idealSup`,
  `PaperLib.Order.idealSup_principal`, `PaperLib.Order.idealSup_subdeg_le`,
  `PaperLib.Order.idealSup_const`: characterizations and calculus of Yoneda limits and Yoneda
  completeness.
- `PaperLib.Order.isYonedaContinuous_iff_directImage`,
  `PaperLib.Order.isYonedaContinuous_iff_idealSup`,
  `PaperLib.Order.isYonedaContinuous_iff_isYonedaLimit`, `PaperLib.Order.isYonedaContinuous_id`,
  `PaperLib.Order.IsYonedaContinuous.comp`, `PaperLib.Order.isYonedaContinuous_const`:
  characterizations and closure properties of Yoneda-continuous maps.

## References

- K. R. Wagner, *Liminf convergence in Ω-categories*, Theoretical Computer Science (1997),
  doi:10.1016/s0304-3975(96)00223-x.
- M. M. Bonsangue, F. van Breugel, and J. J. M. M. Rutten, *Generalized metric spaces: Completion,
  topology, and powerdomains via the Yoneda embedding*, Theoretical Computer Science (1998),
  doi:10.1016/s0304-3975(97)00042-x.
- W. Li, H. Lai, and D. Zhang, *Yoneda completeness and flat completeness of ordered fuzzy sets*,
  Fuzzy Sets and Systems (2016), doi:10.1016/j.fss.2016.06.009.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin (1980), doi:10.1007/978-3-642-67678-9.
-/

public section

open unitInterval Filter
open scoped Topology

namespace PaperLib.Order

universe u v

section UnitIntervalAux

private lemma iSup_lt_one_eq_one : ⨆ r : {r : unitInterval // r < 1}, r.1 = 1 := by
  refine le_antisymm (iSup_le fun r ↦ le_one') ?_
  by_contra hnot
  set s : unitInterval := ⨆ r : {r : unitInterval // r < 1}, r.1
  have hs_lt : s < 1 := lt_of_le_of_ne le_one' fun h1 ↦ hnot h1.symm.le
  have hs_coe : (s : ℝ) < 1 := hs_lt
  let m : unitInterval := ⟨((s : ℝ) + 1) / 2,
    by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
  have hm_gt : s < m := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
  have hm_lt : m < 1 := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
  have hm_le : m ≤ s := le_iSup (fun r : {r : unitInterval // r < 1} ↦ r.1) ⟨m, hm_lt⟩
  exact absurd (hm_gt.trans_le hm_le) (lt_irrefl s)

private lemma iSup_nat_eq_one_of_tendsto {f : ℕ → unitInterval}
    (hf : Tendsto f atTop (𝓝 1)) : ⨆ n : ℕ, f n = 1 := by
  refine le_antisymm (iSup_le fun _ ↦ le_one') ?_
  by_contra hnot
  set s : unitInterval := ⨆ n : ℕ, f n
  have hs_lt : s < 1 := lt_of_le_of_ne le_one' fun h1 ↦ hnot h1.symm.le
  have hnhds : Set.Ioi s ∈ 𝓝 (1 : unitInterval) := isOpen_Ioi.mem_nhds hs_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually hnhds)
  exact absurd (lt_of_lt_of_le (hN N le_rfl) (le_iSup f N)) (lt_irrefl s)

private lemma seqThresh_lt_one (m : ℕ) : (1 : ℝ) - 1 / ((m : ℝ) + 2) < 1 := by
  have hpos : 0 < 1 / ((m : ℝ) + 2) :=
    div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith

private lemma seqThresh_nonneg (m : ℕ) : 0 ≤ (1 : ℝ) - 1 / ((m : ℝ) + 2) := by
  have : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

private noncomputable def threshUnit (m : ℕ) : unitInterval :=
  ⟨1 - 1 / ((m : ℝ) + 2), seqThresh_nonneg m, (seqThresh_lt_one m).le⟩

private lemma tendsto_threshUnit : Tendsto threshUnit atTop (𝓝 1) := by
  rw [tendsto_subtype_rng]
  have hlim : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa only [threshUnit, Set.Icc.coe_one, sub_zero] using hlim

private lemma iSup_threshUnit_eq_one : ⨆ m : ℕ, threshUnit m = 1 :=
  iSup_nat_eq_one_of_tendsto tendsto_threshUnit

end UnitIntervalAux

section ForwardCauchy

/-- A net $(x_i)_{i \in I}$ in a fuzzy relation $X$ is forward Cauchy if
$\bigvee_{i \in I} \bigwedge_{i \le j \le k} X(x_j, x_k) = 1$. -/
@[expose] def IsForwardCauchy {X ι : Type*} [FuzzyRel X] [Preorder ι] (x : ι → X) : Prop :=
  (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k)) = 1

/-- Definitional characterization of `IsForwardCauchy` via strict lower bounds below $1$. -/
theorem isForwardCauchy_iff_forall_lt {X ι : Type*} [FuzzyRel X] [Preorder ι] (x : ι → X) :
    IsForwardCauchy x ↔
      ∀ r : unitInterval, r < 1 →
        ∃ i : ι, ∀ j k : ι, i ≤ j → j ≤ k → r < FuzzyRel.hom (x j) (x k) := by
  constructor
  · intro hx r hr
    by_contra hnot
    push Not at hnot
    have hle : ∀ i : ι,
        ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k) ≤ r := by
      intro i
      obtain ⟨j, k, hij, hjk, hle⟩ := hnot i
      exact (iInf₂_le j hij).trans ((iInf₂_le k hjk).trans hle)
    have hsup : (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k),
        FuzzyRel.hom (x j) (x k)) ≤ r := iSup_le hle
    rw [hx] at hsup
    exact absurd (hsup.trans_lt hr) (lt_irrefl (1 : unitInterval))
  · intro h
    refine le_antisymm le_one' ?_
    by_contra hnot
    set s : unitInterval :=
      ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k)
    have hs_lt : s < 1 := lt_of_le_of_ne le_one' fun h1 ↦ hnot h1.symm.le
    have hs_coe : (s : ℝ) < 1 := hs_lt
    let r : unitInterval := ⟨((s : ℝ) + 1) / 2,
      by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
    have hsr : s < r := Subtype.coe_lt_coe.mp (by dsimp [r]; linarith)
    have hr1 : r < 1 := Subtype.coe_lt_coe.mp (by dsimp [r]; linarith)
    obtain ⟨i, hi⟩ := h r hr1
    have hle : r ≤ ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k) :=
      le_iInf fun j ↦ le_iInf fun hij ↦ le_iInf fun k ↦ le_iInf fun hjk ↦
        (hi j k hij hjk).le
    have hrs : r ≤ s := hle.trans
      (le_iSup (fun i : ι ↦
        ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k)) i)
    exact absurd (hsr.trans_le hrs) (lt_irrefl s)

/-- Every forward-Cauchy net has a nonempty index type. -/
lemma IsForwardCauchy.nonempty {X ι : Type*} [FuzzyRel X] [Preorder ι]
    {x : ι → X} (hx : IsForwardCauchy x) : Nonempty ι := by
  by_contra hne
  have hne' : IsEmpty ι := not_nonempty_iff.mp hne
  have h0 : (⨆ i : ι,
      ⨅ (j : ι) (_ : i ≤ j) (k : ι) (_ : j ≤ k), FuzzyRel.hom (x j) (x k)) = 0 :=
    le_antisymm (iSup_le fun i ↦ hne'.elim i) nonneg'
  rw [hx] at h0
  exact zero_ne_one h0.symm

/-- Every constant net over a nonempty preordered index type in a $T$-fuzzy ordered set is
forward Cauchy. -/
lemma isForwardCauchy_const (T : TNorm) {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    [Preorder ι] [Nonempty ι] (c : X) : IsForwardCauchy (fun _ : ι ↦ c) := by
  rw [IsForwardCauchy]
  refine le_antisymm le_one' ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_iSup_of_le i₀
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_)
  rw [IsFuzzyOrder.hom_self (T := T) c]

/-- Fuzzy-order-preserving maps preserve forward-Cauchy nets. -/
lemma IsForwardCauchy.comp {X Y ι : Type*} [FuzzyRel X] [FuzzyRel Y]
    [Preorder ι] {x : ι → X} (hx : IsForwardCauchy x) (f : FuzzyOrderHom X Y) :
    IsForwardCauchy (fun i ↦ f (x i)) := by
  rw [IsForwardCauchy] at hx ⊢
  refine le_antisymm le_one' ?_
  rw [← hx]
  exact iSup_mono fun i ↦ iInf_mono fun j ↦ iInf_mono fun _ ↦ iInf_mono fun k ↦
    iInf_mono fun _ ↦ f.hom_le_hom (x j) (x k)

/-- The fuzzy lower set generated by a net $(x_i)_{i \in I}$ in a $T$-fuzzy ordered set:
$\varphi(z) = \bigvee_{i \in I} \bigwedge_{j \ge i} X(z, x_j)$. -/
@[expose] noncomputable def generatedLowerSet (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
  {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] (x : ι → X) : FuzzyLowerSet T X where
  toFun z := ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom z (x j)
  mul_hom_le' z₁ z₂ := by
    rw [hT.mul_iSup]
    refine iSup_le fun i ↦ le_iSup_of_le i (le_iInf fun j ↦ le_iInf fun hij ↦ ?_)
    calc
      T (FuzzyRel.hom z₁ z₂) (⨅ (j' : ι) (_ : i ≤ j'), FuzzyRel.hom z₂ (x j'))
        ≤ T (FuzzyRel.hom z₁ z₂) (FuzzyRel.hom z₂ (x j)) := T.mono le_rfl (iInf₂_le j hij)
      _ ≤ FuzzyRel.hom z₁ (x j) := IsFuzzyOrder.mul_hom_le (T := T) z₁ z₂ (x j)

/-- Pointwise evaluation formula for `generatedLowerSet`. -/
@[simp, grind =]
lemma generatedLowerSet_apply (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] (x : ι → X) (z : X) :
    generatedLowerSet T hT x z = ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom z (x j) := rfl

/-- The fuzzy lower set generated by a constant net over a nonempty preordered index type is the
principal fuzzy lower set. -/
@[simp]
lemma generatedLowerSet_const (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [Nonempty ι] (c : X) :
    generatedLowerSet T hT (fun _ : ι ↦ c) = FuzzyLowerSet.principal T c := by
  refine FuzzyLowerSet.ext_coe fun z ↦ le_antisymm ?_ ?_
  · rw [generatedLowerSet_apply]
    refine iSup_le fun i ↦ (iInf₂_le i le_rfl).trans ?_
    rw [FuzzyLowerSet.principal_apply]
  · rw [generatedLowerSet_apply]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_iSup_of_le i₀ (le_iInf fun _ ↦ le_iInf fun _ ↦ le_rfl)

end ForwardCauchy

section CanonicalIdeals

/-- A fuzzy lower set $\varphi$ satisfies the canonical ideal laws if
$[\varphi, r \otimes \psi] = T(r, [\varphi, \psi])$,
$[\varphi, \psi \vee \chi] = \max([\varphi, \psi], [\varphi, \chi])$, and $[\varphi, \bot] = 0$. -/
@[expose] def IsCanonicalIdeal (T : TNorm) {X : Type*} [FuzzyRel X]
    (φ : FuzzyLowerSet T X) : Prop :=
  (∀ (r : unitInterval) (ψ : FuzzyLowerSet T X),
    FuzzyLowerSet.subdeg φ (FuzzyLowerSet.smul r ψ) = T r (FuzzyLowerSet.subdeg φ ψ)) ∧
  (∀ ψ χ : FuzzyLowerSet T X,
    FuzzyLowerSet.subdeg φ (ψ ⊔ χ) =
      max (FuzzyLowerSet.subdeg φ ψ) (FuzzyLowerSet.subdeg φ χ)) ∧
  FuzzyLowerSet.subdeg φ ⊥ = 0

/-- Definitional characterization of `IsCanonicalIdeal`. -/
@[grind =]
lemma isCanonicalIdeal_iff (T : TNorm) {X : Type*} [FuzzyRel X] (φ : FuzzyLowerSet T X) :
    IsCanonicalIdeal T φ ↔
      (∀ (r : unitInterval) (ψ : FuzzyLowerSet T X),
        FuzzyLowerSet.subdeg φ (FuzzyLowerSet.smul r ψ) = T r (FuzzyLowerSet.subdeg φ ψ)) ∧
      (∀ ψ χ : FuzzyLowerSet T X,
        FuzzyLowerSet.subdeg φ (ψ ⊔ χ) =
          max (FuzzyLowerSet.subdeg φ ψ) (FuzzyLowerSet.subdeg φ χ)) ∧
      FuzzyLowerSet.subdeg φ ⊥ = 0 := Iff.rfl

/-- Every canonical ideal has total supremum $\bigvee_{x \in X} \varphi(x) = 1$. -/
theorem IsCanonicalIdeal.iSup_eq_one {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X]
    {φ : FuzzyLowerSet T X} (hφ : IsCanonicalIdeal T φ) : (⨆ x : X, φ x) = 1 := by
  set r : unitInterval := ⨆ x : X, φ x
  have hle : φ ≤ FuzzyLowerSet.smul r (⊤ : FuzzyLowerSet T X) := fun x ↦ by
    rw [FuzzyLowerSet.smul_apply, FuzzyLowerSet.top_apply, T.one_right]
    exact le_iSup φ x
  have hsub : FuzzyLowerSet.subdeg φ (FuzzyLowerSet.smul r ⊤) = 1 :=
    (FuzzyLowerSet.subdeg_eq_one_iff hT).mpr hle
  rw [hφ.1 r ⊤] at hsub
  exact le_antisymm le_one' (hsub ▸ T.le_left r (FuzzyLowerSet.subdeg φ ⊤))

/-- Every canonical ideal forces its underlying carrier type $X$ to be nonempty. -/
lemma IsCanonicalIdeal.nonempty {T : TNorm} {X : Type*} [FuzzyRel X]
    {φ : FuzzyLowerSet T X} (hφ : IsCanonicalIdeal T φ) : Nonempty X := by
  by_contra hne
  have hne' : IsEmpty X := not_nonempty_iff.mp hne
  have h1 : FuzzyLowerSet.subdeg φ ⊥ = 1 := by
    rw [FuzzyLowerSet.subdeg_def]
    exact le_antisymm le_one' (le_iInf fun x ↦ hne'.elim x)
  rw [hφ.2.2] at h1
  exact zero_ne_one h1

/-- Every principal fuzzy lower set $\downarrow_X x$ satisfies the canonical ideal laws. -/
theorem IsCanonicalIdeal.principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    IsCanonicalIdeal T (FuzzyLowerSet.principal T x) := by
  refine ⟨fun r ψ ↦ ?_, fun ψ χ ↦ ?_, ?_⟩
  · simp only [FuzzyLowerSet.subdeg_principal hT, FuzzyLowerSet.smul_apply]
  · simp only [FuzzyLowerSet.subdeg_principal hT, FuzzyLowerSet.sup_apply]
  · simp only [FuzzyLowerSet.subdeg_principal hT, FuzzyLowerSet.bot_apply]

/-- Direct images along fuzzy-order-preserving maps preserve canonical ideals. -/
theorem IsCanonicalIdeal.directImage {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y)
    {φ : FuzzyLowerSet T X} (hφ : IsCanonicalIdeal T φ) :
    IsCanonicalIdeal T (f.directImage T hT φ) := by
  refine ⟨fun r ψ ↦ ?_, fun ψ χ ↦ ?_, ?_⟩
  · rw [FuzzyOrderHom.subdeg_directImage T hT, FuzzyOrderHom.subdeg_directImage T hT]
    exact hφ.1 r (f.inverseImage T ψ)
  · rw [FuzzyOrderHom.subdeg_directImage T hT, FuzzyOrderHom.subdeg_directImage T hT,
      FuzzyOrderHom.subdeg_directImage T hT]
    exact hφ.2.1 (f.inverseImage T ψ) (f.inverseImage T χ)
  · rw [FuzzyOrderHom.subdeg_directImage T hT]
    exact hφ.2.2

end CanonicalIdeals

section BracketAndRepresentation

/-- A fuzzy lower set $\varphi \in \mathcal{P}_T X$ (on $X : \mathrm{Type}\ u$) is a
forward-Cauchy ideal if it is generated by some directed nonempty forward-Cauchy net in
$\mathrm{Type}\ u$. -/
@[expose] def IsFuzzyIdeal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    [FuzzyRel X] [IsFuzzyOrder T X] (φ : FuzzyLowerSet T X) : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (x : ι → X), IsForwardCauchy x ∧ φ = generatedLowerSet T hT x

/-- Definitional characterization of `IsFuzzyIdeal`. -/
lemma isFuzzyIdeal_iff (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    [FuzzyRel X] [IsFuzzyOrder T X] (φ : FuzzyLowerSet T X) :
    IsFuzzyIdeal T hT φ ↔
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (x : ι → X), IsForwardCauchy x ∧ φ = generatedLowerSet T hT x := Iff.rfl

/-- Bracket supremum-infimum identity for forward-Cauchy nets: for every fuzzy lower set
$\lambda$, $\bigvee_i \bigwedge_{j \ge i} \lambda(x_j) = [\varphi, \lambda]$ where $\varphi$
is the fuzzy lower set generated by $(x_i)$. -/
theorem iSup_iInf_eq_subdeg_of_isForwardCauchy {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)]
    {x : ι → X} (hx : IsForwardCauchy x) (lam : FuzzyLowerSet T X) :
    (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), lam (x j)) =
      FuzzyLowerSet.subdeg (generatedLowerSet T hT x) lam := by
  let φ := generatedLowerSet T hT x
  refine le_antisymm ?_ ?_
  · rw [FuzzyLowerSet.le_subdeg_iff hT]
    intro z
    rw [FuzzyLowerSet.smul_apply]
    change T (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), lam (x j)) (φ z) ≤ lam z
    rw [hT.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [generatedLowerSet_apply, hT.mul_iSup]
    refine iSup_le fun k ↦ ?_
    obtain ⟨m, him, hkm⟩ := directed_of (· ≤ ·) i k
    calc
      T (⨅ (j : ι) (_ : i ≤ j), lam (x j))
          (⨅ (l : ι) (_ : k ≤ l), FuzzyRel.hom z (x l))
        ≤ T (lam (x m)) (FuzzyRel.hom z (x m)) :=
          T.mono (iInf₂_le m him) (iInf₂_le m hkm)
      _ = T (FuzzyRel.hom z (x m)) (lam (x m)) := T.comm _ _
      _ ≤ lam z := lam.mul_hom_le z (x m)
  · set a : unitInterval := FuzzyLowerSet.subdeg φ lam
    set L : unitInterval := ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), lam (x j)
    have hmul : ∀ r : {r : unitInterval // r < 1}, T a r.1 ≤ L := by
      rintro ⟨r, hr⟩
      obtain ⟨i, hi⟩ := (isForwardCauchy_iff_forall_lt x).mp hx r hr
      refine le_iSup_of_le i (le_iInf fun j ↦ le_iInf fun hij ↦ ?_)
      have hrφ : r ≤ φ (x j) := by
        rw [generatedLowerSet_apply]
        exact le_iSup_of_le j (le_iInf fun k ↦ le_iInf fun hjk ↦ (hi j k hij hjk).le)
      have hsmul : FuzzyLowerSet.smul a φ ≤ lam :=
        (FuzzyLowerSet.le_subdeg_iff hT a φ lam).mp le_rfl
      calc
        T a r ≤ T a (φ (x j)) := T.mono le_rfl hrφ
        _ ≤ lam (x j) := hsmul (x j)
    calc
      a = T a 1 := (T.one_right a).symm
      _ = T a (⨆ r : {r : unitInterval // r < 1}, r.1) := by rw [iSup_lt_one_eq_one]
      _ = ⨆ r : {r : unitInterval // r < 1}, T a r.1 := hT.mul_iSup a _
      _ ≤ L := iSup_le hmul

/-- Specialization of `iSup_iInf_eq_subdeg_of_isForwardCauchy` to principal fuzzy lower sets:
$\bigvee_i \bigwedge_{j \ge i} X(x_j, z) = [\varphi, \downarrow_X z]$. -/
theorem iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy {T : TNorm}
    (hT : PaperLib.TNorm.IsContinuous T)
    {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)]
    {x : ι → X} (hx : IsForwardCauchy x) (z : X) :
    (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (x j) z) =
      FuzzyLowerSet.subdeg (generatedLowerSet T hT x) (FuzzyLowerSet.principal T z) :=
  iSup_iInf_eq_subdeg_of_isForwardCauchy hT hx (FuzzyLowerSet.principal T z)

/-- Limit theorem for forward-Cauchy nets evaluated against any fuzzy lower set $\lambda$:
$(\lambda(x_i))$ converges along the directed net filter to $[\varphi, \lambda]$, where $\varphi$
is the fuzzy lower set generated by $(x_i)$. -/
theorem tendsto_apply_of_isForwardCauchy {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {x : ι → X} (hx : IsForwardCauchy x) (lam : FuzzyLowerSet T X) :
    Tendsto (fun i ↦ lam (x i)) atTop
      (𝓝 (FuzzyLowerSet.subdeg (generatedLowerSet T hT x) lam)) := by
  rw [← iSup_iInf_eq_subdeg_of_isForwardCauchy hT hx lam, tendsto_order]
  set L : unitInterval := ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), lam (x j)
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hex : ∃ i : ι, l < ⨅ (j : ι) (_ : i ≤ j), lam (x j) := by
      by_contra hnot
      push Not at hnot
      exact absurd (hl.trans_le (iSup_le hnot)) (lt_irrefl l)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [eventually_atTop]
    exact ⟨i₀, fun k hik ↦ hi₀.trans_le (iInf₂_le k hik)⟩
  · have hu1 : L < T 1 u := by simpa only [T.one_left] using hu
    obtain ⟨r, hr, hru⟩ := hT.exists_mul_gt_of_lt hu1
    obtain ⟨i₀, hi₀⟩ := (isForwardCauchy_iff_forall_lt x).mp hx r hr
    have hex : ∃ j₀ : ι, i₀ ≤ j₀ ∧ lam (x j₀) < T r u := by
      by_contra hnot
      push Not at hnot
      have hle : T r u ≤ ⨅ (j : ι) (_ : i₀ ≤ j), lam (x j) :=
        le_iInf fun j ↦ le_iInf fun hij ↦ hnot j hij
      exact absurd
        (hru.trans_le (hle.trans
          (le_iSup (fun i : ι ↦ ⨅ (j : ι) (_ : i ≤ j), lam (x j)) i₀)))
        (lt_irrefl L)
    obtain ⟨j₀, hij₀, hj₀⟩ := hex
    rw [eventually_atTop]
    refine ⟨j₀, fun k hk ↦ ?_⟩
    by_contra hnot
    have hle : u ≤ lam (x k) := le_of_not_gt hnot
    have hlt : T r u < T r u := calc
      T r u ≤ T r (lam (x k)) := T.mono le_rfl hle
      _ ≤ T (FuzzyRel.hom (x j₀) (x k)) (lam (x k)) :=
        T.mono (hi₀ j₀ k hij₀ hk).le le_rfl
      _ ≤ lam (x j₀) := lam.mul_hom_le (x j₀) (x k)
      _ < T r u := hj₀
    exact lt_irrefl (T r u) hlt

/-- Every fuzzy lower set generated by a directed nonempty forward-Cauchy net satisfies the
canonical ideal laws. -/
theorem isCanonicalIdeal_generatedLowerSet {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {x : ι → X} (hx : IsForwardCauchy x) :
    IsCanonicalIdeal T (generatedLowerSet T hT x) := by
  refine ⟨fun r ψ ↦ ?_, fun ψ χ ↦ ?_, ?_⟩
  · exact tendsto_nhds_unique
      (tendsto_apply_of_isForwardCauchy hT hx (FuzzyLowerSet.smul r ψ))
      (hT.tendsto_mul tendsto_const_nhds (tendsto_apply_of_isForwardCauchy hT hx ψ))
  · exact tendsto_nhds_unique
      (tendsto_apply_of_isForwardCauchy hT hx (ψ ⊔ χ))
      ((tendsto_apply_of_isForwardCauchy hT hx ψ).max
        (tendsto_apply_of_isForwardCauchy hT hx χ))
  · exact tendsto_nhds_unique
      (tendsto_apply_of_isForwardCauchy hT hx ⊥)
      (by simpa only [FuzzyLowerSet.bot_apply] using tendsto_const_nhds)

private noncomputable def setLowerClosure (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (S : Set X) : FuzzyLowerSet T X where
  toFun z := ⨆ (w : X) (_ : w ∈ S), FuzzyRel.hom z w
  mul_hom_le' z₁ z₂ := by
    rw [hT.mul_iSup]
    refine iSup_le fun w ↦ ?_
    rw [hT.mul_iSup]
    refine iSup_le fun hw ↦ le_iSup_of_le w (le_iSup_of_le hw ?_)
    exact IsFuzzyOrder.mul_hom_le (T := T) z₁ z₂ w

private lemma setLowerClosure_eq_one_of_mem (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] {S : Set X} {w : X} (hw : w ∈ S) :
    setLowerClosure T hT S w = 1 :=
  le_antisymm le_one' (le_iSup_of_le w (le_iSup_of_le hw (IsFuzzyOrder.hom_self (T := T) w).ge))

private lemma setLowerClosure_le_of_forall (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] {S : Set X} {x : X} {a : unitInterval}
    (h : ∀ w ∈ S, FuzzyRel.hom x w ≤ a) : setLowerClosure T hT S x ≤ a :=
  iSup_le fun w ↦ iSup_le fun hw ↦ h w hw

private lemma exists_witness_gt_of_canonical {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] {φ : FuzzyLowerSet T X} (hφ : IsCanonicalIdeal T φ)
    {x y : X} {a b c : unitInterval} (ha : a < φ x) (hb : b < φ y) (hc : c < 1) :
    ∃ z : X, c < φ z ∧ a ≤ FuzzyRel.hom x z ∧ b ≤ FuzzyRel.hom y z := by
  by_contra hnot
  push Not at hnot
  let B₁ : Set X := {z : X | FuzzyRel.hom x z < a}
  let B₂ : Set X := {z : X | FuzzyRel.hom y z < b}
  let ψ₁ : FuzzyLowerSet T X := setLowerClosure T hT B₁
  let ψ₂ : FuzzyLowerSet T X := setLowerClosure T hT B₂
  let ψ₃ : FuzzyLowerSet T X := FuzzyLowerSet.smul c ⊤
  have hle : φ ≤ ψ₁ ⊔ ψ₂ ⊔ ψ₃ := by
    intro z
    simp only [ψ₃, FuzzyLowerSet.sup_apply, FuzzyLowerSet.smul_apply,
      FuzzyLowerSet.top_apply, T.one_right]
    by_cases hcz : c < φ z
    · rcases lt_or_ge (FuzzyRel.hom x z) a with hxz | hxz
      · have h1 : ψ₁ z = 1 := setLowerClosure_eq_one_of_mem T hT hxz
        exact le_trans le_one' (by rw [← h1]; exact (le_max_left _ _).trans (le_max_left _ _))
      · have hyz : FuzzyRel.hom y z < b := hnot z hcz hxz
        have h2 : ψ₂ z = 1 := setLowerClosure_eq_one_of_mem T hT hyz
        exact le_trans le_one' (by rw [← h2]; exact (le_max_right _ _).trans (le_max_left _ _))
    · exact (le_of_not_gt hcz).trans (le_max_right _ _)
  have h1 : FuzzyLowerSet.subdeg φ (ψ₁ ⊔ ψ₂ ⊔ ψ₃) = 1 :=
    (FuzzyLowerSet.subdeg_eq_one_iff hT).mpr hle
  rw [hφ.2.1 (ψ₁ ⊔ ψ₂) ψ₃, hφ.2.1 ψ₁ ψ₂] at h1
  have hψ₁_lt : FuzzyLowerSet.subdeg φ ψ₁ < 1 := by
    refine lt_of_le_of_ne le_one' fun heq ↦ ?_
    have hx_le : φ x ≤ ψ₁ x := ((FuzzyLowerSet.subdeg_eq_one_iff hT).mp heq) x
    have hψ₁_le : ψ₁ x ≤ a := setLowerClosure_le_of_forall T hT fun w hw ↦ hw.le
    exact absurd (ha.trans_le (hx_le.trans hψ₁_le)) (lt_irrefl a)
  have hψ₂_lt : FuzzyLowerSet.subdeg φ ψ₂ < 1 := by
    refine lt_of_le_of_ne le_one' fun heq ↦ ?_
    have hy_le : φ y ≤ ψ₂ y := ((FuzzyLowerSet.subdeg_eq_one_iff hT).mp heq) y
    have hψ₂_le : ψ₂ y ≤ b := setLowerClosure_le_of_forall T hT fun w hw ↦ hw.le
    exact absurd (hb.trans_le (hy_le.trans hψ₂_le)) (lt_irrefl b)
  have hψ₃_lt : FuzzyLowerSet.subdeg φ ψ₃ < 1 := by
    dsimp [ψ₃]
    rw [hφ.1 c ⊤, (FuzzyLowerSet.subdeg_eq_one_iff hT).mpr le_top, T.one_right]
    exact hc
  have hlt : max (max (FuzzyLowerSet.subdeg φ ψ₁) (FuzzyLowerSet.subdeg φ ψ₂))
      (FuzzyLowerSet.subdeg φ ψ₃) < 1 :=
    max_lt (max_lt hψ₁_lt hψ₂_lt) hψ₃_lt
  rw [h1] at hlt
  exact lt_irrefl (1 : unitInterval) hlt

private lemma exists_witness_gt_single_of_canonical {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X] {φ : FuzzyLowerSet T X}
    (hφ : IsCanonicalIdeal T φ) {z : X} {r c : unitInterval} (hr : r < φ z) (hc : c < 1) :
    ∃ w : X, c < φ w ∧ r ≤ FuzzyRel.hom z w := by
  obtain ⟨w, hw, hwz, _⟩ := exists_witness_gt_of_canonical hT hφ hr hr hc
  exact ⟨w, hw, hwz⟩

/-- Representation theorem (converse direction): every canonical ideal on $X : \mathrm{Type}\ u$
is generated by a directed nonempty forward-Cauchy net indexed in $\mathrm{Type}\ u$. -/
theorem exists_forwardCauchy_of_isCanonicalIdeal {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type u} [FuzzyRel X] [IsFuzzyOrder T X] {φ : FuzzyLowerSet T X}
    (hφ : IsCanonicalIdeal T φ) : IsFuzzyIdeal T hT φ := by
  classical
  obtain ⟨t, ht_mono, ht_lt, ht_lim, ht_prod⟩ := hT.exists_pow_sequence
  let ι : Type u := {p : X × ULift.{u} ℕ // t p.2.down < φ p.1}
  let instPre : Preorder ι :=
    { le := fun p q ↦ p.1.2.down ≤ q.1.2.down ∧
        PaperLib.TNorm.tProd T t p.1.2.down (q.1.2.down - p.1.2.down) ≤ FuzzyRel.hom p.1.1 q.1.1
      le_refl := fun p ↦ ⟨le_rfl, by
        rw [Nat.sub_self, PaperLib.TNorm.tProd_zero, IsFuzzyOrder.hom_self (T := T) p.1.1]⟩
      le_trans := fun p q r hpq hqr ↦ by
        refine ⟨hpq.1.trans hqr.1, ?_⟩
        have hsub : r.1.2.down - p.1.2.down =
            (q.1.2.down - p.1.2.down) + (r.1.2.down - q.1.2.down) := by omega
        have hadd : p.1.2.down + (q.1.2.down - p.1.2.down) = q.1.2.down := by omega
        rw [hsub, PaperLib.TNorm.tProd_add, hadd]
        exact (T.mono hpq.2 hqr.2).trans (IsFuzzyOrder.mul_hom_le (T := T) p.1.1 q.1.1 r.1.1) }
  have hex_gt : ∀ n : ℕ, ∃ x : X, t n < φ x := by
    intro n
    by_contra hnot
    push Not at hnot
    have hsup : (⨆ x : X, φ x) ≤ t n := iSup_le hnot
    rw [hφ.iSup_eq_one hT] at hsup
    exact absurd (hsup.trans_lt (ht_lt n)) (lt_irrefl (1 : unitInterval))
  let instNE : Nonempty ι :=
    let x₀ := Classical.choose (hex_gt 0)
    ⟨⟨(x₀, ⟨0⟩), Classical.choose_spec (hex_gt 0)⟩⟩
  let instDir : IsDirected ι (· ≤ ·) :=
    { directed := fun p q ↦ by
        let k : ℕ := max p.1.2.down q.1.2.down + 1
        obtain ⟨z, hkz, hxz, hyz⟩ :=
          exists_witness_gt_of_canonical hT hφ p.2 q.2 (ht_lt k)
        have hpk : p.1.2.down < k := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)
        have hqk : q.1.2.down < k := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
        refine ⟨⟨(z, ⟨k⟩), hkz⟩, ⟨hpk.le, ?_⟩, ⟨hqk.le, ?_⟩⟩
        · exact (PaperLib.TNorm.tProd_le_self T t p.1.2.down (Nat.sub_pos_of_lt hpk)).trans hxz
        · exact (PaperLib.TNorm.tProd_le_self T t q.1.2.down (Nat.sub_pos_of_lt hqk)).trans hyz }
  let x : ι → X := fun p ↦ p.1.1
  have hx_fc : IsForwardCauchy x := by
    rw [isForwardCauchy_iff_forall_lt]
    intro r hr
    have hnhds : Set.Ioi r ∈ 𝓝 (1 : unitInterval) := isOpen_Ioi.mem_nhds hr
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_threshUnit.eventually hnhds)
    obtain ⟨x₀, hx₀⟩ := hex_gt m
    refine ⟨⟨(x₀, ⟨m⟩), hx₀⟩, fun p q hp hpq ↦ ?_⟩
    have hm_le : m ≤ p.1.2.down := hp.1
    have hthresh : threshUnit m ≤ threshUnit p.1.2.down := by
      rw [← Subtype.coe_le_coe]
      dsimp [threshUnit]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle' : (m : ℝ) + 2 ≤ (p.1.2.down : ℝ) + 2 := by
        exact_mod_cast Nat.add_le_add_right hm_le 2
      have hdiv : 1 / ((p.1.2.down : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le hpos hle'
      linarith
    have hlt_prod : (threshUnit p.1.2.down : ℝ) <
        (PaperLib.TNorm.tProd T t p.1.2.down (q.1.2.down - p.1.2.down) : ℝ) :=
      ht_prod p.1.2.down (q.1.2.down - p.1.2.down)
    have hlt' : threshUnit p.1.2.down < PaperLib.TNorm.tProd T t p.1.2.down (q.1.2.down -
      p.1.2.down) :=
      Subtype.coe_lt_coe.mpr hlt_prod
    exact lt_of_lt_of_le (lt_of_lt_of_le (hm m le_rfl) hthresh) (hlt'.le.trans hpq.2)
  refine ⟨ι, instPre, instDir, instNE, x, hx_fc,
    FuzzyLowerSet.ext_coe fun z ↦ le_antisymm ?_ ?_⟩
  · have hmul : ∀ r : unitInterval, r < φ z →
        ∀ m : ℕ, T r (threshUnit m) ≤ generatedLowerSet T hT x z := by
      intro r hr m
      obtain ⟨w, hw, hzw⟩ := exists_witness_gt_single_of_canonical hT hφ hr (ht_lt m)
      let p : ι := ⟨(w, ⟨m⟩), hw⟩
      refine le_trans ?_ (le_iSup (fun p' : ι ↦
        ⨅ (q : ι) (_ : p' ≤ q), FuzzyRel.hom z (x q)) p)
      refine le_iInf fun q ↦ le_iInf fun hpq ↦ ?_
      have hprod : threshUnit m ≤ PaperLib.TNorm.tProd T t m (q.1.2.down - m) :=
        Subtype.coe_le_coe.mp (ht_prod m (q.1.2.down - m)).le
      calc
        T r (threshUnit m) ≤ T (FuzzyRel.hom z w) (PaperLib.TNorm.tProd T t m (q.1.2.down - m)) :=
          T.mono hzw hprod
        _ ≤ T (FuzzyRel.hom z w) (FuzzyRel.hom w (x q)) := T.mono le_rfl hpq.2
        _ ≤ FuzzyRel.hom z (x q) := IsFuzzyOrder.mul_hom_le (T := T) z w (x q)
    have hr_le : ∀ r : unitInterval, r < φ z → r ≤ generatedLowerSet T hT x z := by
      intro r hr
      calc
        r = T r 1 := (T.one_right r).symm
        _ = T r (⨆ m : ℕ, threshUnit m) := by rw [iSup_threshUnit_eq_one]
        _ = ⨆ m : ℕ, T r (threshUnit m) := hT.mul_iSup r threshUnit
        _ ≤ generatedLowerSet T hT x z := iSup_le (hmul r hr)
    by_contra hnot
    set g : unitInterval := generatedLowerSet T hT x z
    have hlt : g < φ z := lt_of_not_ge hnot
    let r : unitInterval := ⟨((g : ℝ) + (φ z : ℝ)) / 2,
      by linarith [g.2.1, (φ z).2.1], by linarith [g.2.2, (φ z).2.2]⟩
    have hcoe : (g : ℝ) < (φ z : ℝ) := hlt
    have h1 : g < r := Subtype.coe_lt_coe.mp (by dsimp [r]; linarith)
    have h2 : r < φ z := Subtype.coe_lt_coe.mp (by dsimp [r]; linarith)
    exact absurd (h1.trans_le (hr_le r h2)) (lt_irrefl _)
  · rw [generatedLowerSet_apply]
    refine iSup_le fun p ↦ ?_
    have hmul : ∀ n : ℕ,
        T (⨅ (q : ι) (_ : p ≤ q), FuzzyRel.hom z (x q)) (t n) ≤ φ z := by
      intro n
      let k := max p.1.2.down n
      obtain ⟨y, hy⟩ := hex_gt k
      let q₀ : ι := ⟨(y, ⟨k⟩), hy⟩
      obtain ⟨q, hpq, hq₀q⟩ := instDir.directed p q₀
      have htn : t n ≤ t q.1.2.down := ht_mono.monotone (le_trans (le_max_right _ _) hq₀q.1)
      calc
        T (⨅ (q' : ι) (_ : p ≤ q'), FuzzyRel.hom z (x q')) (t n)
          ≤ T (FuzzyRel.hom z (x q)) (t q.1.2.down) := T.mono (iInf₂_le q hpq) htn
        _ ≤ T (FuzzyRel.hom z (x q)) (φ (x q)) := T.mono le_rfl q.2.le
        _ ≤ φ z := φ.mul_hom_le z (x q)
    calc
      ⨅ (q : ι) (_ : p ≤ q), FuzzyRel.hom z (x q)
        = T (⨅ (q : ι) (_ : p ≤ q), FuzzyRel.hom z (x q)) 1 := (T.one_right _).symm
      _ = T (⨅ (q : ι) (_ : p ≤ q), FuzzyRel.hom z (x q)) (⨆ n : ℕ, t n) := by
        rw [iSup_nat_eq_one_of_tendsto ht_lim]
      _ = ⨆ n : ℕ, T (⨅ (q : ι) (_ : p ≤ q), FuzzyRel.hom z (x q)) (t n) := hT.mul_iSup _ t
      _ ≤ φ z := iSup_le hmul

/-- Representation equivalence: a fuzzy lower set is a forward-Cauchy ideal if and only if it
satisfies the three canonical ideal laws. -/
theorem isFuzzyIdeal_iff_isCanonicalIdeal {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type u}
    [FuzzyRel X] [IsFuzzyOrder T X] (φ : FuzzyLowerSet T X) :
    IsFuzzyIdeal T hT φ ↔ IsCanonicalIdeal T φ :=
  ⟨fun ⟨_, _, _, _, _, hx, hφ⟩ ↦ hφ ▸ isCanonicalIdeal_generatedLowerSet hT hx,
   exists_forwardCauchy_of_isCanonicalIdeal hT⟩

/-- Universe-polymorphic generation theorem: for any directed nonempty forward-Cauchy net
indexed in any universe, its generated fuzzy lower set is a forward-Cauchy ideal. -/
theorem isFuzzyIdeal_generatedLowerSet {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    {ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {x : ι → X} (hx : IsForwardCauchy x) :
    IsFuzzyIdeal T hT (generatedLowerSet T hT x) :=
  (isFuzzyIdeal_iff_isCanonicalIdeal hT _).mpr (isCanonicalIdeal_generatedLowerSet hT hx)

/-- Every principal fuzzy lower set $\downarrow_X x$ is a forward-Cauchy ideal. -/
theorem isFuzzyIdeal_principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    IsFuzzyIdeal T hT (FuzzyLowerSet.principal T x) :=
  (isFuzzyIdeal_iff_isCanonicalIdeal hT _).mpr (IsCanonicalIdeal.principal T hT x)

/-- Direct images along fuzzy-order-preserving maps preserve forward-Cauchy ideals. -/
theorem IsFuzzyIdeal.directImage {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    {Y : Type v}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) {φ : FuzzyLowerSet T X} (hφ : IsFuzzyIdeal T hT φ) :
    IsFuzzyIdeal T hT (f.directImage T hT φ) :=
  (isFuzzyIdeal_iff_isCanonicalIdeal.{v} hT _).mpr
    (((isFuzzyIdeal_iff_isCanonicalIdeal.{u} hT φ).mp hφ).directImage hT f)

/-- Every forward-Cauchy ideal is inhabited in the sense that $\bigvee_{x \in X} \varphi(x) = 1$. -/
theorem IsFuzzyIdeal.iSup_eq_one {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X : Type u}
    [FuzzyRel X] [IsFuzzyOrder T X] {φ : FuzzyLowerSet T X} (hφ : IsFuzzyIdeal T hT φ) :
    (⨆ x : X, φ x) = 1 :=
  ((isFuzzyIdeal_iff_isCanonicalIdeal hT φ).mp hφ).iSup_eq_one hT

end BracketAndRepresentation

section FuzzyIdealType

/-- The fuzzy ordered set $\mathcal{I} X$ of forward-Cauchy ideals on $X$, represented as fuzzy
lower sets satisfying the canonical ideal laws. -/
@[expose] def FuzzyIdeal (T : TNorm) (X : Type*) [FuzzyRel X] : Type _ :=
  {φ : FuzzyLowerSet T X // IsCanonicalIdeal T φ}

namespace FuzzyIdeal

section
variable {T : TNorm} {X : Type*} [FuzzyRel X]

/-- Underlying fuzzy lower set of a `FuzzyIdeal`. -/
@[expose] def toLowerSet (φ : FuzzyIdeal T X) : FuzzyLowerSet T X := φ.1

/-- Canonical ideal proof of a `FuzzyIdeal`. -/
lemma isCanonical (φ : FuzzyIdeal T X) : IsCanonicalIdeal T φ.toLowerSet := φ.2

/-- Construct a `FuzzyIdeal` from a fuzzy lower set satisfying `IsCanonicalIdeal`. -/
@[expose] def mk (φ : FuzzyLowerSet T X) (hφ : IsCanonicalIdeal T φ) : FuzzyIdeal T X := ⟨φ, hφ⟩

@[simp, grind =]
lemma toLowerSet_mk (φ : FuzzyLowerSet T X) (hφ : IsCanonicalIdeal T φ) :
    (mk φ hφ).toLowerSet = φ := rfl

instance instCoeOut : CoeOut (FuzzyIdeal T X) (FuzzyLowerSet T X) where
  coe := toLowerSet

instance instFunLike : FunLike (FuzzyIdeal T X) X unitInterval where
  coe φ := φ.toLowerSet
  coe_injective := fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)

@[simp, grind =]
lemma toLowerSet_apply (φ : FuzzyIdeal T X) (x : X) : φ.toLowerSet x = φ x := rfl

@[simp, grind =]
lemma coe_mk (φ : FuzzyLowerSet T X) (hφ : IsCanonicalIdeal T φ) (x : X) :
    mk φ hφ x = φ x := rfl

/-- Extensionality for `FuzzyIdeal` via underlying fuzzy lower sets. -/
lemma ext {φ ψ : FuzzyIdeal T X} (h : φ.toLowerSet = ψ.toLowerSet) : φ = ψ :=
  Subtype.ext h

/-- Extensionality for `FuzzyIdeal` via pointwise values. -/
@[ext]
lemma ext_coe {φ ψ : FuzzyIdeal T X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Downward closure of a `FuzzyIdeal`. -/
lemma mul_hom_le (φ : FuzzyIdeal T X) (x y : X) : T (FuzzyRel.hom x y) (φ y) ≤ φ x :=
  φ.toLowerSet.mul_hom_le x y

/-- Every `FuzzyIdeal` has total supremum $\bigvee_{x \in X} \varphi(x) = 1$. -/
lemma iSup_eq_one (hT : PaperLib.TNorm.IsContinuous T) (φ : FuzzyIdeal T X) : (⨆ x : X, φ x) = 1 :=
  φ.isCanonical.iSup_eq_one hT

/-- Every `FuzzyIdeal` witnesses that $X$ is nonempty. -/
lemma nonempty (φ : FuzzyIdeal T X) : Nonempty X := φ.isCanonical.nonempty

end

/-- The fuzzy relation on `FuzzyIdeal T X` obtained by restricting fuzzy inclusion degree
`FuzzyLowerSet.subdeg`. -/
noncomputable instance instFuzzyRel (T : TNorm) (X : Type*) [FuzzyRel X] :
    FuzzyRel (FuzzyIdeal T X) where
  hom φ ψ := FuzzyLowerSet.subdeg φ.toLowerSet ψ.toLowerSet

/-- Pointwise formula for the fuzzy relation on `FuzzyIdeal T X`. -/
@[simp, grind =]
lemma hom_apply {T : TNorm} {X : Type*} [FuzzyRel X] (φ ψ : FuzzyIdeal T X) :
    FuzzyRel.hom φ ψ = FuzzyLowerSet.subdeg φ.toLowerSet ψ.toLowerSet := rfl

/-- Under a continuous t-norm $T$, `FuzzyIdeal T X` is a $T$-fuzzy ordered set. -/
lemma isFuzzyOrder {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) (X : Type*) [FuzzyRel X] :
    IsFuzzyOrder T (FuzzyIdeal T X) where
  hom_self φ := (FuzzyLowerSet.isFuzzyOrder hT X).hom_self φ.toLowerSet
  mul_hom_le φ ψ χ :=
    (FuzzyLowerSet.isFuzzyOrder hT X).mul_hom_le φ.toLowerSet ψ.toLowerSet χ.toLowerSet
  eq_of_hom_eq_one _ _ h1 h2 :=
    ext ((FuzzyLowerSet.isFuzzyOrder hT X).eq_of_hom_eq_one h1 h2)

/-- The principal fuzzy lower set $\downarrow_X x$ packaged as a `FuzzyIdeal`. -/
@[expose] def principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (x : X) : FuzzyIdeal T X :=
  mk (FuzzyLowerSet.principal T x) (IsCanonicalIdeal.principal T hT x)

@[simp, grind =]
lemma principal_toLowerSet (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    (principal T hT x).toLowerSet = FuzzyLowerSet.principal T x := rfl

@[simp, grind =]
lemma principal_apply (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] (x y : X) :
    principal T hT x y = FuzzyRel.hom y x := rfl

/-- Package a fuzzy lower set generated by a directed nonempty forward-Cauchy net as a
`FuzzyIdeal`. -/
@[expose] noncomputable def ofGenerated (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
  {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {x : ι → X} (hx : IsForwardCauchy x) : FuzzyIdeal T X :=
  mk (generatedLowerSet T hT x) (isCanonicalIdeal_generatedLowerSet hT hx)

@[simp, grind =]
lemma ofGenerated_toLowerSet (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {x : ι → X} (hx : IsForwardCauchy x) :
    (ofGenerated T hT hx).toLowerSet = generatedLowerSet T hT x := rfl

end FuzzyIdeal

namespace FuzzyOrderHom

/-- Direct image of a `FuzzyIdeal` along a fuzzy-order-preserving map. -/
@[expose] noncomputable def directImageIdeal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
  {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y)
    (φ : FuzzyIdeal T X) : FuzzyIdeal T Y :=
  FuzzyIdeal.mk (f.directImage T hT φ.toLowerSet) (φ.isCanonical.directImage hT f)

@[simp, grind =]
lemma directImageIdeal_toLowerSet (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y)
    (φ : FuzzyIdeal T X) :
    (f.directImageIdeal T hT φ).toLowerSet = f.directImage T hT φ.toLowerSet := rfl

@[simp]
lemma directImageIdeal_principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) (x : X) :
    f.directImageIdeal T hT (FuzzyIdeal.principal T hT x) = FuzzyIdeal.principal T hT (f x) :=
  FuzzyIdeal.ext (f.directImage_principal T hT x)

end FuzzyOrderHom

end FuzzyIdealType

section YonedaCompleteness

/-- An element $c \in X$ is a Yoneda limit of a net $(x_i)_{i \in I}$ if
$X(c, z) = \bigvee_i \bigwedge_{j \ge i} X(x_j, z)$ for all $z \in X$. -/
@[expose] def IsYonedaLimit {X ι : Type*} [FuzzyRel X] [Preorder ι]
    (x : ι → X) (c : X) : Prop :=
  ∀ z : X, FuzzyRel.hom c z = ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (x j) z

/-- Definitional characterization of `IsYonedaLimit`. -/
@[grind =]
lemma isYonedaLimit_iff {X ι : Type*} [FuzzyRel X] [Preorder ι]
    (x : ι → X) (c : X) :
    IsYonedaLimit x c ↔
      ∀ z : X, FuzzyRel.hom c z = ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (x j) z :=
  Iff.rfl

/-- Yoneda limits of directed nonempty forward-Cauchy nets coincide with fuzzy suprema of their
generated ideals. -/
theorem isYonedaLimit_iff_isFuzzySup (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι] [IsDirected ι (· ≤ ·)]
    {x : ι → X} (hx : IsForwardCauchy x) (c : X) :
    IsYonedaLimit x c ↔ IsFuzzySup T (generatedLowerSet T hT x) c := by
  simp only [isYonedaLimit_iff, isFuzzySup_iff,
    iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hx]

/-- Yoneda limits in a $T$-fuzzy ordered set are unique when they exist. -/
theorem IsYonedaLimit.unique {T : TNorm} {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    [Preorder ι] {x : ι → X} {c₁ c₂ : X} (h₁ : IsYonedaLimit x c₁)
    (h₂ : IsYonedaLimit x c₂) : c₁ = c₂ := by
  refine IsFuzzyOrder.eq_of_hom_eq_one (T := T) ?_ ?_
  · rw [h₁ c₂, ← h₂ c₂, IsFuzzyOrder.hom_self (T := T) c₂]
  · rw [h₂ c₁, ← h₁ c₁, IsFuzzyOrder.hom_self (T := T) c₁]

/-- A $T$-fuzzy ordered set $X$ is Yoneda complete if every forward-Cauchy ideal on $X$ admits a
fuzzy supremum in $X$. -/
class IsYonedaComplete (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X] : Prop where
  /-- Every forward-Cauchy ideal on $X$ has a fuzzy supremum. -/
  exists_isFuzzySup : ∀ φ : FuzzyIdeal T X, ∃ c : X, IsFuzzySup T φ.toLowerSet c

/-- Definitional characterization of `IsYonedaComplete`. -/
lemma isYonedaComplete_iff (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X] :
    IsYonedaComplete T X ↔ ∀ φ : FuzzyIdeal T X, ∃ c : X, IsFuzzySup T φ.toLowerSet c :=
  ⟨fun h ↦ h.exists_isFuzzySup, fun h ↦ ⟨h⟩⟩

/-- Characterization of Yoneda completeness in terms of `IsFuzzyIdeal`. -/
theorem isYonedaComplete_iff_isFuzzyIdeal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    (X : Type u)
    [FuzzyRel X] [IsFuzzyOrder T X] :
    IsYonedaComplete T X ↔
      ∀ φ : FuzzyLowerSet T X, IsFuzzyIdeal T hT φ → ∃ c : X, IsFuzzySup T φ c := by
  rw [isYonedaComplete_iff]
  constructor
  · intro h φ hφ
    exact h (FuzzyIdeal.mk φ ((isFuzzyIdeal_iff_isCanonicalIdeal hT φ).mp hφ))
  · intro h φ
    exact h φ.toLowerSet ((isFuzzyIdeal_iff_isCanonicalIdeal hT φ.toLowerSet).mpr φ.isCanonical)

/-- Every directed nonempty forward-Cauchy net in a Yoneda-complete $T$-fuzzy ordered set admits
a Yoneda limit (for any index universe). -/
theorem IsYonedaComplete.exists_isYonedaLimit {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X ι : Type*}
    [FuzzyRel X] [IsFuzzyOrder T X] [IsYonedaComplete T X] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {x : ι → X} (hx : IsForwardCauchy x) :
    ∃ c : X, IsYonedaLimit x c := by
  obtain ⟨c, hc⟩ := IsYonedaComplete.exists_isFuzzySup (T := T) (FuzzyIdeal.ofGenerated T hT hx)
  exact ⟨c, (isYonedaLimit_iff_isFuzzySup T hT hx c).mpr hc⟩

/-- Characterization of Yoneda completeness via existence of Yoneda limits for all directed
nonempty forward-Cauchy nets in the same universe as $X$. -/
theorem isYonedaComplete_iff_isYonedaLimit (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    (X : Type u)
    [FuzzyRel X] [IsFuzzyOrder T X] :
    IsYonedaComplete T X ↔
      ∀ (ι : Type u) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (x : ι → X),
        IsForwardCauchy x → ∃ c : X, IsYonedaLimit x c := by
  constructor
  · intro _ ι _ _ _ x hx
    exact IsYonedaComplete.exists_isYonedaLimit hT hx
  · intro h
    rw [isYonedaComplete_iff_isFuzzyIdeal T hT]
    rintro φ ⟨ι, hPre, hDir, hNE, x, hx, rfl⟩
    obtain ⟨c, hc⟩ := h ι x hx
    exact ⟨c, (isYonedaLimit_iff_isFuzzySup T hT hx c).mp hc⟩

/-- Canonical choice of fuzzy supremum $\sup_X \varphi$ of an ideal $\varphi$ in a
Yoneda-complete $T$-fuzzy ordered set. -/
@[expose] noncomputable def idealSup (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    [IsYonedaComplete T X] (φ : FuzzyIdeal T X) : X :=
  Classical.choose (IsYonedaComplete.exists_isFuzzySup (T := T) φ)

/-- Defining universal property of `idealSup`: `idealSup T φ` is the fuzzy supremum of
$\varphi$. -/
theorem isFuzzySup_idealSup (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    [IsYonedaComplete T X] (φ : FuzzyIdeal T X) :
    IsFuzzySup T φ.toLowerSet (idealSup T φ) :=
  Classical.choose_spec (IsYonedaComplete.exists_isFuzzySup (T := T) φ)

/-- Any fuzzy supremum of an ideal $\varphi$ equals `idealSup T φ`. -/
theorem idealSup_eq_of_isFuzzySup {T : TNorm} {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X]
    [IsYonedaComplete T X] {φ : FuzzyIdeal T X} {c : X} (hc : IsFuzzySup T φ.toLowerSet c) :
    idealSup T φ = c :=
  (isFuzzySup_idealSup T φ).unique hc

/-- The fuzzy supremum of a principal ideal $\downarrow_X x$ is $x$. -/
@[simp]
theorem idealSup_principal (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*} [FuzzyRel X]
    [IsFuzzyOrder T X] [IsYonedaComplete T X] (x : X) :
    idealSup T (FuzzyIdeal.principal T hT x) = x :=
  idealSup_eq_of_isFuzzySup (IsFuzzySup.principal T hT x)

/-- Monotonicity of `idealSup` with respect to fuzzy inclusion degree on ideals:
$\mathcal{I} X(\varphi, \psi) \le X(\sup_X \varphi, \sup_X \psi)$. -/
theorem idealSup_subdeg_le (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X : Type*} [FuzzyRel X]
    [IsFuzzyOrder T X] [IsYonedaComplete T X] (φ ψ : FuzzyIdeal T X) :
    FuzzyRel.hom φ ψ ≤ FuzzyRel.hom (idealSup T φ) (idealSup T ψ) :=
  (isFuzzySup_idealSup T φ).subdeg_le_hom (isFuzzySup_idealSup T ψ) hT

/-- The fuzzy supremum of the direct image of any ideal along a constant map equals the constant
value. -/
theorem idealSup_const (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A X : Type*} [FuzzyRel A]
    [FuzzyRel X] [IsFuzzyOrder T X] [IsYonedaComplete T X] (α : FuzzyIdeal T A) (x : X) :
    idealSup T ((FuzzyOrderHom.const T A x).directImageIdeal T hT α) = x := by
  have hsup := isFuzzySup_idealSup T ((FuzzyOrderHom.const T A x).directImageIdeal T hT α)
  rw [FuzzyOrderHom.directImageIdeal_toLowerSet] at hsup
  exact IsFuzzySup.const_eq hT (α.iSup_eq_one hT) hsup

end YonedaCompleteness

section YonedaContinuity

/-- A fuzzy-order-preserving map $f : X \to Y$ is Yoneda continuous if it preserves fuzzy suprema
of all forward-Cauchy ideals $\varphi \in \mathcal{I} X$. -/
@[expose] def IsYonedaContinuous (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y) : Prop :=
  ∀ (φ : FuzzyIdeal T X) (c : X), IsFuzzySup T φ.toLowerSet c →
    ∀ z : Y, FuzzyRel.hom (f c) z =
      FuzzyLowerSet.subdeg φ.toLowerSet (f.inverseImage T (FuzzyLowerSet.principal T z))

/-- Definitional characterization of `IsYonedaContinuous`. -/
lemma isYonedaContinuous_iff (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y) :
    IsYonedaContinuous T f ↔
      ∀ (φ : FuzzyIdeal T X) (c : X), IsFuzzySup T φ.toLowerSet c →
        ∀ z : Y, FuzzyRel.hom (f c) z =
          FuzzyLowerSet.subdeg φ.toLowerSet (f.inverseImage T (FuzzyLowerSet.principal T z)) :=
  Iff.rfl

/-- Characterization of Yoneda continuity via preservation of ideal fuzzy suprema via direct
images: $f(\sup_X \varphi) = \sup_Y (f_! \varphi)$. -/
theorem isYonedaContinuous_iff_directImage {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (f : FuzzyOrderHom X Y) :
    IsYonedaContinuous T f ↔
      ∀ (φ : FuzzyIdeal T X) (c : X), IsFuzzySup T φ.toLowerSet c →
        IsFuzzySup T (f.directImage T hT φ.toLowerSet) (f c) := by
  simp only [isYonedaContinuous_iff, isFuzzySup_iff, FuzzyOrderHom.subdeg_directImage T hT]

/-- Characterization of Yoneda continuity between Yoneda-complete fuzzy ordered sets via
`idealSup`: $f(\sup_X \varphi) = \sup_Y (f_! \varphi)$ for all $\varphi \in \mathcal{I} X$. -/
theorem isYonedaContinuous_iff_idealSup {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [IsYonedaComplete T X] [IsYonedaComplete T Y] (f : FuzzyOrderHom X Y) :
    IsYonedaContinuous T f ↔
      ∀ φ : FuzzyIdeal T X, f (idealSup T φ) = idealSup T (f.directImageIdeal T hT φ) := by
  rw [isYonedaContinuous_iff_directImage hT]
  constructor
  · intro h φ
    exact (idealSup_eq_of_isFuzzySup (h φ (idealSup T φ) (isFuzzySup_idealSup T φ))).symm
  · intro h φ c hc
    obtain rfl : c = idealSup T φ := (idealSup_eq_of_isFuzzySup hc).symm
    rw [h φ]
    exact isFuzzySup_idealSup T (f.directImageIdeal T hT φ)

/-- A Yoneda-continuous map preserves Yoneda limits of directed nonempty forward-Cauchy nets in
any universe. -/
theorem IsYonedaContinuous.isYonedaLimit {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X Y ι : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {f : FuzzyOrderHom X Y}
    (hf : IsYonedaContinuous T f) {x : ι → X} (hx : IsForwardCauchy x) {c : X}
    (hc : IsYonedaLimit x c) : IsYonedaLimit (fun i ↦ f (x i)) (f c) := by
  intro z
  have hsup : IsFuzzySup T (FuzzyIdeal.ofGenerated T hT hx).toLowerSet c :=
    (isYonedaLimit_iff_isFuzzySup T hT hx c).mp hc
  rw [hf (FuzzyIdeal.ofGenerated T hT hx) c hsup z]
  exact (iSup_iInf_eq_subdeg_of_isForwardCauchy hT hx
    (f.inverseImage T (FuzzyLowerSet.principal T z))).symm

/-- Characterization of Yoneda continuity via preservation of Yoneda limits of directed nonempty
forward-Cauchy nets in the universe of $X$. -/
theorem isYonedaContinuous_iff_isYonedaLimit {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type u}
    {Y : Type*} [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    (f : FuzzyOrderHom X Y) :
    IsYonedaContinuous T f ↔
      ∀ (ι : Type u) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (x : ι → X),
        IsForwardCauchy x → ∀ c : X, IsYonedaLimit x c →
          IsYonedaLimit (fun i ↦ f (x i)) (f c) := by
  constructor
  · intro hf ι _ _ _ x hx c hc
    exact hf.isYonedaLimit hT hx hc
  · intro h φ c hc z
    obtain ⟨ι, _, _, _, x, hx, hφ⟩ :=
      (isFuzzyIdeal_iff_isCanonicalIdeal hT φ.toLowerSet).mpr φ.isCanonical
    have hc' : IsYonedaLimit x c :=
      (isYonedaLimit_iff_isFuzzySup T hT hx c).mpr (hφ ▸ hc)
    have hfc := h ι x hx c hc' z
    rw [hfc]
    have heq := iSup_iInf_eq_subdeg_of_isForwardCauchy hT hx
      (f.inverseImage T (FuzzyLowerSet.principal T z))
    simpa only [← hφ, FuzzyOrderHom.inverseImage_apply, FuzzyLowerSet.principal_apply] using heq

/-- The identity map is Yoneda continuous. -/
theorem isYonedaContinuous_id (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X] :
    IsYonedaContinuous T (FuzzyOrderHom.id X) := by
  intro φ c hc z
  rw [FuzzyOrderHom.id_apply, FuzzyOrderHom.inverseImage_id]
  exact hc z

/-- Composition of Yoneda-continuous maps is Yoneda continuous. -/
theorem IsYonedaContinuous.comp {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y Z : Type*}
    [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]
    {g : FuzzyOrderHom Y Z} {f : FuzzyOrderHom X Y}
    (hg : IsYonedaContinuous T g) (hf : IsYonedaContinuous T f) :
    IsYonedaContinuous T (g.comp f) := by
  intro φ c hc z
  have hfc : IsFuzzySup T (f.directImageIdeal T hT φ).toLowerSet (f c) :=
    (isYonedaContinuous_iff_directImage hT f).mp hf φ c hc
  rw [FuzzyOrderHom.comp_apply, hg (f.directImageIdeal T hT φ) (f c) hfc z,
    FuzzyOrderHom.directImageIdeal_toLowerSet, FuzzyOrderHom.subdeg_directImage T hT,
    FuzzyOrderHom.inverseImage_comp]

/-- Constant maps into a $T$-fuzzy ordered set are Yoneda continuous. -/
theorem isYonedaContinuous_const (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X : Type*)
    {Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (y : Y) :
    IsYonedaContinuous T (FuzzyOrderHom.const T X y) := by
  intro φ c _ z
  rw [FuzzyOrderHom.const_apply]
  have heq : (FuzzyOrderHom.const T X y).inverseImage T (FuzzyLowerSet.principal T z) =
      FuzzyLowerSet.smul (FuzzyRel.hom y z) ⊤ := by
    ext x
    simp only [FuzzyOrderHom.inverseImage_apply, FuzzyOrderHom.const_apply,
      FuzzyLowerSet.principal_apply, FuzzyLowerSet.smul_apply, FuzzyLowerSet.top_apply, T.one_right]
  rw [heq, φ.isCanonical.1 (FuzzyRel.hom y z) ⊤,
    (FuzzyLowerSet.subdeg_eq_one_iff hT).mpr le_top, T.one_right]

/-- The space $[X, Y]_{\mathcal{I}}$ of Yoneda-continuous maps between two $T$-fuzzy ordered
sets. -/
@[expose] def FuzzyContHom (T : TNorm) (X Y : Type*) [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] : Type _ :=
  {f : FuzzyOrderHom X Y // IsYonedaContinuous T f}

namespace FuzzyContHom

section
variable {T : TNorm} {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
  [IsFuzzyOrder T X] [IsFuzzyOrder T Y]

/-- Underlying fuzzy-order-preserving map of a `FuzzyContHom`. -/
@[expose] def toOrderHom (f : FuzzyContHom T X Y) : FuzzyOrderHom X Y := f.1

/-- Yoneda continuity proof of a `FuzzyContHom`. -/
lemma isContinuous (f : FuzzyContHom T X Y) : IsYonedaContinuous T f.toOrderHom := f.2

/-- Construct a `FuzzyContHom` from a fuzzy-order-preserving map and a Yoneda continuity
proof. -/
@[expose] def mk (f : FuzzyOrderHom X Y) (hf : IsYonedaContinuous T f) :
    FuzzyContHom T X Y := ⟨f, hf⟩

@[simp, grind =]
lemma toOrderHom_mk (f : FuzzyOrderHom X Y) (hf : IsYonedaContinuous T f) :
    (mk f hf).toOrderHom = f := rfl

instance instCoeOut : CoeOut (FuzzyContHom T X Y) (FuzzyOrderHom X Y) where
  coe := toOrderHom

instance instFunLike : FunLike (FuzzyContHom T X Y) X Y where
  coe f := f.toOrderHom
  coe_injective := fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)

@[simp, grind =]
lemma toOrderHom_apply (f : FuzzyContHom T X Y) (x : X) : f.toOrderHom x = f x := rfl

@[simp, grind =]
lemma coe_mk (f : FuzzyOrderHom X Y) (hf : IsYonedaContinuous T f) (x : X) :
    mk f hf x = f x := rfl

/-- Degree preservation for a `FuzzyContHom`. -/
lemma hom_le_hom (f : FuzzyContHom T X Y) (x x' : X) :
    FuzzyRel.hom x x' ≤ FuzzyRel.hom (f x) (f x') :=
  f.toOrderHom.hom_le_hom x x'

/-- Extensionality for `FuzzyContHom` via underlying `FuzzyOrderHom`. -/
lemma ext {f g : FuzzyContHom T X Y} (h : f.toOrderHom = g.toOrderHom) : f = g :=
  Subtype.ext h

/-- Extensionality for `FuzzyContHom` via coerced functions. -/
@[ext]
lemma ext_coe {f g : FuzzyContHom T X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

end

end FuzzyContHom

/-- Pointwise fuzzy relation on `FuzzyContHom T X Y`:
$[X, Y]_{\mathcal{I}}(f, g) = \bigwedge_{x \in X} Y(f(x), g(x))$. -/
noncomputable instance instFuzzyRelFuzzyContHom (T : TNorm) {X Y : Type*} [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] : FuzzyRel (FuzzyContHom T X Y) where
  hom f g := ⨅ x : X, FuzzyRel.hom (f x) (g x)

/-- Pointwise evaluation formula for the fuzzy relation on `FuzzyContHom T X Y`. -/
@[simp, grind =]
lemma fuzzyContHom_hom_apply (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (f g : FuzzyContHom T X Y) :
    FuzzyRel.hom f g = ⨅ x : X, FuzzyRel.hom (f x) (g x) := rfl

/-- The pointwise fuzzy relation on `FuzzyContHom T X Y` agrees with that on
`FuzzyOrderHom X Y`. -/
lemma fuzzyContHom_hom_eq (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (f g : FuzzyContHom T X Y) :
    FuzzyRel.hom f g = FuzzyRel.hom f.toOrderHom g.toOrderHom := rfl

/-- The pointwise fuzzy relation makes `FuzzyContHom T X Y` a $T$-fuzzy ordered set. -/
instance instIsFuzzyOrderFuzzyContHom (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] : IsFuzzyOrder T (FuzzyContHom T X Y) where
  hom_self f := (instIsFuzzyOrderFuzzyOrderHom T).hom_self f.toOrderHom
  mul_hom_le f g h :=
    (instIsFuzzyOrderFuzzyOrderHom T).mul_hom_le f.toOrderHom g.toOrderHom h.toOrderHom
  eq_of_hom_eq_one _ _ hfg hgf :=
    FuzzyContHom.ext ((instIsFuzzyOrderFuzzyOrderHom T).eq_of_hom_eq_one hfg hgf)

namespace FuzzyContHom

/-- The identity Yoneda-continuous map on $X$. -/
@[expose] def id (T : TNorm) (X : Type*) [FuzzyRel X] [IsFuzzyOrder T X] : FuzzyContHom T X X :=
  mk (FuzzyOrderHom.id X) (isYonedaContinuous_id T X)

@[simp, grind =]
lemma id_apply (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X] (x : X) :
    id T X x = x := rfl

/-- Composition of Yoneda-continuous maps. -/
@[expose] def comp {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y Z : Type*}
    [FuzzyRel X] [FuzzyRel Y] [FuzzyRel Z]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]
    (g : FuzzyContHom T Y Z) (f : FuzzyContHom T X Y) : FuzzyContHom T X Z :=
  mk (g.toOrderHom.comp f.toOrderHom) (g.isContinuous.comp hT f.isContinuous)

@[simp, grind =]
lemma comp_apply {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y Z : Type*} [FuzzyRel X]
    [FuzzyRel Y]
    [FuzzyRel Z] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]
    (g : FuzzyContHom T Y Z) (f : FuzzyContHom T X Y) (x : X) :
    (g.comp hT f) x = g (f x) := rfl

/-- Constant Yoneda-continuous map into a $T$-fuzzy ordered set. -/
@[expose] def const (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X : Type*) {Y : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (y : Y) :
    FuzzyContHom T X Y :=
  mk (FuzzyOrderHom.const T X y) (isYonedaContinuous_const T hT X y)

@[simp, grind =]
lemma const_apply (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*} [FuzzyRel X]
    [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (y : Y) (x : X) :
    const T hT X y x = y := rfl

/-- Evaluation of Yoneda-continuous maps at a fixed point $x \in X$ as a fuzzy-order-preserving
map $\mathrm{ev}_x : [X, Y]_{\mathcal{I}} \to Y$. -/
@[expose] def evalAt (T : TNorm) (X Y : Type*) [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (x : X) :
    FuzzyOrderHom (FuzzyContHom T X Y) Y where
  toFun f := f x
  hom_le_hom' f g := iInf_le (fun x' ↦ FuzzyRel.hom (f x') (g x')) x

@[simp, grind =]
lemma evalAt_apply (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (x : X) (f : FuzzyContHom T X Y) :
    evalAt T X Y x f = f x := rfl

end FuzzyContHom

end YonedaContinuity

end PaperLib.Order
