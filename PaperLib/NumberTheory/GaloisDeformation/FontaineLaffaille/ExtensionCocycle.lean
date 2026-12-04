/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parabolic Endomorphism Filtrations and the $(\iota - \Phi_0)$ Extension Complex

This module develops the parabolic filtration-preserving endomorphism submodule
$\mathrm{Fil}^0\mathrm{End}_k(V) \le \mathrm{End}_k(V)$, its matrix coordinate description and
quotient dimension in an adapted $\mathbb{Z}$-basis, and the multi-embedding $(\iota - \Phi_0)$
extension complex computing $\dim_k \mathrm{Ext}^1_{\mathcal{MF}}(\bar{M}, \bar{M})$ over an
unramified base of degree $f = [K_0 : \mathbb{Q}_p]$ (J.-M. Fontaine and G. Laffaille,
*Ann. Sci. Éc. Norm. Supér.* (4) **15** (1982), §1.12; L. Clozel, M. Harris, and R. Taylor,
*Publ. Math. Inst. Hautes Études Sci.* **108** (2008), §2.4.1, Lemma 2.4.3):

1. **Parabolic filtration-preserving endomorphisms and flag excess**: `parabolicEndSubmodule`,
   `strictUpperFlagExcess`, matrix vanishing criterion `mem_parabolicEndSubmodule_iff_toMatrix`
   relative to an adapted weighted basis (`Submodule.IsAdaptedZBasis`), explicit $k$-linear
   equivalences `parabolicEndSubmoduleEquiv` and `quotientParabolicEndSubmoduleEquiv`, exact
   cardinal dimension formulas, regular distinct-weight $n(n - 1)/2$ and $n(n + 1)/2$ formulas,
   and sharpness when Hodge–Tate weights collide (`not_binom_two_when_weights_collide`).
2. **Multi-embedding mod-$p$ Fontaine–Laffaille extension complexes and Euler–Poincaré formula**:
   `ModPFLExtComplex`, transition map $\iota - \Phi_0$ (`ModPFLExtComplex.extTransitionMap`),
   $\mathcal{MF}$-endomorphism kernel (`ModPFLExtComplex.endSubmodule`), extension cokernel
   (`ModPFLExtComplex.extOneSpace`), exact rank-nullity identity
   `ModPFLExtComplex.finrank_extOne_add_finrank_parabolic`, and the regular Hodge–Tate weight
   formula $\dim_k \mathrm{Ext}^1_{\mathcal{MF}}(C) = \dim_k \mathrm{End}_{\mathcal{MF}}(C) +
   f \cdot n(n - 1)/2$ (`ModPFLExtComplex.finrank_extOne_regular`).
3. **Concrete unconditional extension complexes**: arbitrary-$f$ rank-one unramified complexes
   `rankOneUnramifiedExtComplex`, arbitrary-$f$ rank-two regular elliptic complexes
   `ellipticRegularExtComplex` in Hodge–Tate weights $(0, 1)$, and the weight-swapping
   supersingular complex `supersingularEllipticExtComplex` with
   $\dim_k \mathrm{End}_{\mathcal{MF}} = 1$ and $\dim_k \mathrm{Ext}^1_{\mathcal{MF}} = 2$.

## Main declarations

* `NumberTheory.FontaineLaffaille.parabolicEndSubmodule`,
  `NumberTheory.FontaineLaffaille.strictUpperFlagExcess`,
  `NumberTheory.FontaineLaffaille.strictUpperFlagExcess_two`,
  `NumberTheory.FontaineLaffaille.strictUpperFlagExcess_const_one`
* `NumberTheory.FontaineLaffaille.mem_parabolicEndSubmodule_iff_toMatrix`,
  `NumberTheory.FontaineLaffaille.parabolicEndSubmoduleEquiv`,
  `NumberTheory.FontaineLaffaille.quotientParabolicEndSubmoduleEquiv`,
  `NumberTheory.FontaineLaffaille.finrank_parabolicEndSubmodule_of_adaptedBasis`,
  `NumberTheory.FontaineLaffaille.finrank_end_sub_parabolicEndSubmodule`,
  `NumberTheory.FontaineLaffaille.finrank_parabolicEndSubmodule_distinct_weights`,
  `NumberTheory.FontaineLaffaille.finrank_quotient_parabolic_distinct_weights`,
  `NumberTheory.FontaineLaffaille.not_binom_two_when_weights_collide`
* `NumberTheory.FontaineLaffaille.ModPFLExtComplex`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.parabolicInclude`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.extTransitionMap`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.endSubmodule`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.extOneSpace`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.finrank_extOne_add_finrank_parabolic`,
  `NumberTheory.FontaineLaffaille.ModPFLExtComplex.finrank_extOne_regular`
* `NumberTheory.FontaineLaffaille.rankOneUnramifiedExtComplex`,
  `NumberTheory.FontaineLaffaille.ellipticRegularExtComplex`,
  `NumberTheory.FontaineLaffaille.supersingularEllipticExtComplex`,
  `NumberTheory.FontaineLaffaille.finrank_end_supersingularEllipticExtComplex`,
  `NumberTheory.FontaineLaffaille.finrank_extOne_supersingularEllipticExtComplex`
-/

public section

namespace PaperLib.NumberTheory.FontaineLaffaille

/-! ### 1. Parabolic filtration-preserving endomorphisms and flag excess -/

section ParabolicSubmodule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The **parabolic filtration-preserving endomorphism submodule**
$\mathrm{Fil}^0\mathrm{End}_k(V) \le \mathrm{End}_k(V)$ of a $\mathbb{Z}$-filtered vector space
$(V, F)$, consisting of all $k$-linear maps $\alpha : V \to V$ satisfying
$\alpha(F(i)) \subseteq F(i)$ for every $i \in \mathbb{Z}$. -/
@[expose] def parabolicEndSubmodule (F : ℤ → Submodule k V) : Submodule k (Module.End k V) where
  carrier := {α : Module.End k V | ∀ i : ℤ, (F i).map α ≤ F i}
  add_mem' {α β} hα hβ i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (F i).add_mem
      (hα i (Submodule.mem_map_of_mem hx))
      (hβ i (Submodule.mem_map_of_mem hx))
  zero_mem' i := by
    rintro _ ⟨_, _, rfl⟩
    exact (F i).zero_mem
  smul_mem' c {α} hα i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (F i).smul_mem c (hα i (Submodule.mem_map_of_mem hx))

/-- Membership criterion for `parabolicEndSubmodule`. -/
@[grind =]
theorem mem_parabolicEndSubmodule_iff {F : ℤ → Submodule k V} {α : Module.End k V} :
    α ∈ parabolicEndSubmodule F ↔ ∀ i : ℤ, (F i).map α ≤ F i :=
  Iff.rfl

/-- The identity endomorphism belongs to `parabolicEndSubmodule F` for any filtration `F`. -/
theorem one_mem_parabolicEndSubmodule (F : ℤ → Submodule k V) :
    (1 : Module.End k V) ∈ parabolicEndSubmodule F := by
  intro i
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- `parabolicEndSubmodule F` is closed under composition of linear endomorphisms. -/
theorem mul_mem_parabolicEndSubmodule {F : ℤ → Submodule k V} {α β : Module.End k V}
    (hα : α ∈ parabolicEndSubmodule F) (hβ : β ∈ parabolicEndSubmodule F) :
    α * β ∈ parabolicEndSubmodule F := by
  intro i
  rintro _ ⟨x, hx, rfl⟩
  exact hα i (Submodule.mem_map_of_mem (hβ i (Submodule.mem_map_of_mem hx)))

end ParabolicSubmodule

section FlagExcess

/-- Strictly upper-triangular flag excess $\Delta_{\mathrm{flag}}(d) = \sum_{i < j} d(i)\,d(j)$
associated to a tuple of graded step multiplicities $d : \mathrm{Fin}\,m \to \mathbb{N}$. -/
@[expose] def strictUpperFlagExcess {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  ∑ p : {q : Fin m × Fin m // q.1 < q.2}, d p.1.1 * d p.1.2

private lemma mul_pred_add_self (n : ℕ) : n * (n - 1) + n = n * n := by
  cases n with
  | zero => rfl
  | succ c =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Combinatorial partition identity on a finite index type $I$: when $w : I \to \mathbb{Z}$ is
injective, off-diagonal pairs split symmetrically into $w(p_1) < w(p_2)$ and $w(p_2) < w(p_1)$,
yielding $2\,\#\{p \in I \times I \mid w(p_1) < w(p_2)\} + |I| = |I|^2$. -/
theorem card_strict_lt_of_injective {I : Type*} [Fintype I] {w : I → ℤ}
    (hw : Function.Injective w) :
    2 * Fintype.card {p : I × I // w p.1 < w p.2} + Fintype.card I =
      Fintype.card I * Fintype.card I := by
  classical
  let D : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ p.1 = p.2)
  let Off : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ ¬ (p.1 = p.2))
  let L : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ w p.1 < w p.2)
  let U : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ w p.2 < w p.1)
  have hDO : D.card + Off.card = Fintype.card I * Fintype.card I := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (I × I)))
      (p := fun p : I × I ↦ p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod] at htot
    exact htot
  have hD : D.card = Fintype.card I := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro s _
      exact ⟨(s, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hOff_part : L.card + U.card = Off.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Off)
      (p := fun p : I × I ↦ w p.1 < w p.2)
    have hL_eq : Off.filter (fun p : I × I ↦ w p.1 < w p.2) = L := by
      ext p
      simp only [Off, L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hlt ↦ ⟨fun heq ↦ absurd (heq ▸ hlt) (lt_irrefl _), hlt⟩⟩
    have hU_eq : Off.filter (fun p : I × I ↦ ¬ (w p.1 < w p.2)) = U := by
      ext p
      simp only [Off, U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hne, hnlt⟩ ↦ ?_, fun hgt ↦ ?_⟩
      · have hwne : w p.1 ≠ w p.2 := fun hweq ↦ hne (hw hweq)
        exact lt_of_le_of_ne (not_lt.mp hnlt) hwne.symm
      · exact ⟨fun heq ↦ absurd (heq ▸ hgt) (lt_irrefl _), by omega⟩
    rw [hL_eq, hU_eq] at hpart
    exact hpart
  have hLU : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      have hlt : w p.1 < w p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      have hlt : w p.2 < w p.1 := (Finset.mem_filter.mp hp).2
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Prod.swap_swap p⟩
  have hL_card : Fintype.card {p : I × I // w p.1 < w p.2} = L.card :=
    Fintype.card_subtype (fun p : I × I ↦ w p.1 < w p.2)
  omega

/-- For two filtration steps ($m = 2$), `strictUpperFlagExcess d` evaluates to $d(0)\,d(1)$. -/
@[simp]
theorem strictUpperFlagExcess_two (d : Fin 2 → ℕ) :
    strictUpperFlagExcess d = d 0 * d 1 := by
  unfold strictUpperFlagExcess
  let p₀ : {q : Fin 2 × Fin 2 // q.1 < q.2} := ⟨(0, 1), Fin.zero_lt_one⟩
  have huniv : (Finset.univ : Finset {q : Fin 2 × Fin 2 // q.1 < q.2}) = {p₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_univ p₀, fun p _ ↦ ?_⟩
    have _hi : p.1.1.1 < p.1.2.1 := p.2
    have _h2 : p.1.2.1 < 2 := p.1.2.2
    have hfst : p.1.1 = 0 := Fin.ext (by omega)
    have hsnd : p.1.2 = 1 := Fin.ext (by omega)
    exact Subtype.ext (Prod.ext hfst hsnd)
  rw [huniv, Finset.sum_singleton]

/-- When every graded multiplicity equals $1$ ($\forall i,\, d(i) = 1$), the strictly
upper-triangular flag excess equals $\binom{m}{2} = m(m - 1)/2$. -/
theorem strictUpperFlagExcess_const_one {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i : Fin m, d i = 1) :
    strictUpperFlagExcess d = m * (m - 1) / 2 := by
  unfold strictUpperFlagExcess
  have hterm : ∀ p : {q : Fin m × Fin m // q.1 < q.2}, d p.1.1 * d p.1.2 = 1 := fun p ↦ by
    rw [hd p.1.1, hd p.1.2]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  let w : Fin m → ℤ := fun i ↦ (i.1 : ℤ)
  have hw : Function.Injective w := fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)
  have hcongr : Fintype.card {q : Fin m × Fin m // q.1 < q.2} =
      Fintype.card {p : Fin m × Fin m // w p.1 < w p.2} := by
    refine Fintype.card_congr
      (Equiv.subtypeEquivRight fun q ↦ ?_)
    change (q.1.1 < q.2.1) ↔ ((q.1.1 : ℤ) < (q.2.1 : ℤ))
    omega
  rw [hcongr]
  have hpart := card_strict_lt_of_injective hw
  rw [Fintype.card_fin] at hpart
  have hpred := mul_pred_add_self m
  have hdouble : 2 * Fintype.card {p : Fin m × Fin m // w p.1 < w p.2} = m * (m - 1) := by
    omega
  rw [← hdouble, Nat.mul_div_cancel_left _ (by omega)]

end FlagExcess

/-! ### 2. Adapted-basis matrix characterization and parabolic quotient dimension -/

section AdaptedBasisMatrix

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype I] [DecidableEq I]

/-- **Matrix entry characterization of parabolic endomorphisms**: with respect to an adapted
$\mathbb{Z}$-basis $(b, w)$ of $(V, F)$, an endomorphism $\alpha \in \mathrm{End}_k(V)$ lies in
`parabolicEndSubmodule F` if and only if its $(t, s)$-matrix entry vanishes whenever
$w(t) < w(s)$. -/
theorem mem_parabolicEndSubmodule_iff_toMatrix {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w)
    {α : Module.End k V} :
    α ∈ parabolicEndSubmodule F ↔
      ∀ t s : I, w t < w s → LinearMap.toMatrix b b α t s = 0 := by
  have hrepr := (Submodule.isAdaptedZBasis_iff_repr b w).mp hB
  have hanti := hB.isExhaustiveSeparatedDecreasing.antitone
  refine ⟨fun hα t s hlt ↦ ?_, fun hmat i ↦ ?_⟩
  · have hbs : b s ∈ F (w s) := by
      rw [hB (w s)]
      exact Submodule.subset_span (Set.mem_image_of_mem b (le_refl (w s)))
    have hαbs : α (b s) ∈ F (w s) := hα (w s) (Submodule.mem_map_of_mem hbs)
    rw [LinearMap.toMatrix_apply]
    exact (hrepr (w s) (α (b s))).mp hαbs t hlt
  · have hsub : F i = Submodule.span k (b '' {s : I | i ≤ w s}) := hB i
    rw [hsub, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs
    rw [← hsub]
    refine hanti hs ?_
    refine (hrepr (w s) (α (b s))).mpr fun t hlt ↦ ?_
    rw [← LinearMap.toMatrix_apply]
    exact hmat t s hlt

/-- Canonical $k$-linear equivalence between `parabolicEndSubmodule F` and functions on pairs
$\{p \in I \times I \mid w(p_2) \le w(p_1)\}$, given by restricting the matrix of an endomorphism
with respect to an adapted basis $(b, w)$. -/
@[expose] noncomputable def parabolicEndSubmoduleEquiv {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) :
    parabolicEndSubmodule F ≃ₗ[k] ({p : I × I // w p.2 ≤ w p.1} → k) where
  toFun α p := LinearMap.toMatrix b b α.1 p.1.1 p.1.2
  map_add' α β := by
    funext p
    simp
  map_smul' c α := by
    funext p
    simp
  invFun c :=
    ⟨(LinearMap.toMatrix b b).symm
        (Matrix.of fun t s ↦ if h : w s ≤ w t then c ⟨(t, s), h⟩ else 0), by
      rw [mem_parabolicEndSubmodule_iff_toMatrix hB]
      intro t s hlt
      rw [LinearEquiv.apply_symm_apply, Matrix.of_apply]
      have hnle : ¬ (w s ≤ w t) := not_le_of_gt hlt
      simp [hnle]⟩
  left_inv α := by
    apply Subtype.ext
    apply (LinearMap.toMatrix b b).injective
    rw [LinearEquiv.apply_symm_apply]
    ext t s
    rw [Matrix.of_apply]
    by_cases hle : w s ≤ w t
    · simp [hle]
    · simp only [hle, ↓reduceDIte]
      have hlt : w t < w s := lt_of_not_ge hle
      exact ((mem_parabolicEndSubmodule_iff_toMatrix hB).mp α.2 t s hlt).symm
  right_inv c := by
    funext ⟨⟨t, s⟩, hle⟩
    change LinearMap.toMatrix b b ((LinearMap.toMatrix b b).symm _) t s = c ⟨(t, s), hle⟩
    rw [LinearEquiv.apply_symm_apply, Matrix.of_apply]
    simp [hle]

/-- Canonical $k$-linear equivalence between the quotient
$\mathrm{End}_k(V) / \mathrm{Fil}^0\mathrm{End}_k(V)$ and functions on strictly weight-decreasing
index pairs $\{p \in I \times I \mid w(p_1) < w(p_2)\}$. -/
@[expose] noncomputable def quotientParabolicEndSubmoduleEquiv {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) :
    (Module.End k V ⧸ parabolicEndSubmodule F) ≃ₗ[k] ({p : I × I // w p.1 < w p.2} → k) := by
  let proj : Module.End k V →ₗ[k] ({p : I × I // w p.1 < w p.2} → k) :=
    { toFun := fun α p ↦ LinearMap.toMatrix b b α p.1.1 p.1.2
      map_add' := fun α β ↦ by
        funext p
        simp
      map_smul' := fun c α ↦ by
        funext p
        simp }
  have hker : parabolicEndSubmodule F ≤ LinearMap.ker proj := by
    intro α hα
    rw [LinearMap.mem_ker]
    funext ⟨⟨t, s⟩, hlt⟩
    exact (mem_parabolicEndSubmodule_iff_toMatrix hB).mp hα t s hlt
  let qMap : (Module.End k V ⧸ parabolicEndSubmodule F) →ₗ[k]
      ({p : I × I // w p.1 < w p.2} → k) :=
    (parabolicEndSubmodule F).liftQ proj hker
  exact
    { qMap with
      invFun := fun c ↦ Submodule.Quotient.mk
        ((LinearMap.toMatrix b b).symm
          (Matrix.of fun t s ↦ if h : w t < w s then c ⟨(t, s), h⟩ else 0))
      left_inv := fun q ↦ by
        obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk ((LinearMap.toMatrix b b).symm _) = Submodule.Quotient.mk α
        rw [Submodule.Quotient.eq, mem_parabolicEndSubmodule_iff_toMatrix hB]
        intro t s hlt
        rw [map_sub, LinearEquiv.apply_symm_apply, Matrix.sub_apply, Matrix.of_apply]
        dsimp only [qMap, proj, Submodule.liftQ_apply]
        simp [hlt]
      right_inv := fun c ↦ by
        funext ⟨⟨t, s⟩, hlt⟩
        change LinearMap.toMatrix b b ((LinearMap.toMatrix b b).symm _) t s = c ⟨(t, s), hlt⟩
        rw [LinearEquiv.apply_symm_apply, Matrix.of_apply]
        simp [hlt] }

end AdaptedBasisMatrix

section ParabolicDimension

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype I]

/-- If $(b, w)$ is an adapted $\mathbb{Z}$-basis of $(V, F)$ indexed by a finite type $I$, then
$\dim_k \mathrm{Fil}^0\mathrm{End}_k(V) = \#\{p \in I \times I \mid w(p_2) \le w(p_1)\}$. -/
theorem finrank_parabolicEndSubmodule_of_adaptedBasis {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) :
    Module.finrank k (parabolicEndSubmodule F) = Fintype.card {p : I × I // w p.2 ≤ w p.1} := by
  classical
  exact (parabolicEndSubmoduleEquiv hB).finrank_eq.trans (Module.finrank_pi k)

/-- If $(b, w)$ is an adapted $\mathbb{Z}$-basis of $(V, F)$ indexed by a finite type $I$, then
$\dim_k (\mathrm{End}_k(V) / \mathrm{Fil}^0\mathrm{End}_k(V)) =
\#\{p \in I \times I \mid w(p_1) < w(p_2)\}$. -/
theorem finrank_end_sub_parabolicEndSubmodule {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) :
    Module.finrank k (Module.End k V ⧸ parabolicEndSubmodule F) =
      Fintype.card {p : I × I // w p.1 < w p.2} := by
  classical
  exact (quotientParabolicEndSubmoduleEquiv hB).finrank_eq.trans (Module.finrank_pi k)

/-- **Regular parabolic quotient dimension**: when $(b, w)$ is an adapted $\mathbb{Z}$-basis of
$(V, F)$ with injective weight map $w : I \to \mathbb{Z}$ ($n = |I|$ distinct Hodge–Tate weights),
$\dim_k (\mathrm{End}_k(V) / \mathrm{Fil}^0\mathrm{End}_k(V)) = n(n - 1)/2$. -/
theorem finrank_quotient_parabolic_distinct_weights {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w)
    (hw : Function.Injective w) :
    Module.finrank k (Module.End k V ⧸ parabolicEndSubmodule F) =
      Fintype.card I * (Fintype.card I - 1) / 2 := by
  rw [finrank_end_sub_parabolicEndSubmodule hB]
  have hpart := card_strict_lt_of_injective hw
  have hpred := mul_pred_add_self (Fintype.card I)
  have hdouble :
      2 * Fintype.card {p : I × I // w p.1 < w p.2} = Fintype.card I * (Fintype.card I - 1) := by
    omega
  rw [← hdouble, Nat.mul_div_cancel_left _ (by omega)]

/-- **Regular parabolic subspace dimension**: when $(b, w)$ is an adapted $\mathbb{Z}$-basis of
$(V, F)$ with injective weight map $w : I \to \mathbb{Z}$ ($n = |I|$ distinct Hodge–Tate weights),
$\dim_k \mathrm{Fil}^0\mathrm{End}_k(V) = n(n + 1)/2$. -/
theorem finrank_parabolicEndSubmodule_distinct_weights {F : ℤ → Submodule k V}
    {b : Module.Basis I k V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w)
    (hw : Function.Injective w) :
    Module.finrank k (parabolicEndSubmodule F) =
      Fintype.card I * (Fintype.card I + 1) / 2 := by
  classical
  rw [finrank_parabolicEndSubmodule_of_adaptedBasis hB]
  let n : ℕ := Fintype.card I
  let m : ℕ := Fintype.card {p : I × I // w p.2 ≤ w p.1}
  let r : ℕ := Fintype.card {p : I × I // w p.1 < w p.2}
  have hsum : m + r = n * n := by
    let P : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ w p.2 ≤ w p.1)
    let Q : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ ¬ (w p.2 ≤ w p.1))
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (I × I)))
      (p := fun p : I × I ↦ w p.2 ≤ w p.1)
    rw [Finset.card_univ, Fintype.card_prod] at htot
    change P.card + Q.card = n * n at htot
    have hm : m = P.card := Fintype.card_subtype _
    have hr : r = Q.card := by
      dsimp only [r, Q]
      rw [Fintype.card_subtype]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    omega
  have hpart : 2 * r + n = n * n := card_strict_lt_of_injective hw
  have hring : 2 * (n * n) + n = n * (n + 1) + n * n := by ring
  have hdouble : 2 * m = n * (n + 1) := by omega
  change m = n * (n + 1) / 2
  rw [← hdouble, Nat.mul_div_cancel_left _ (by omega)]

end ParabolicDimension

section CollidingWeightsSharpness

/-- For a scalar step filtration `Submodule.stepZFiltration k V r` concentrated in a single degree
$r \in \mathbb{Z}$, every linear endomorphism preserves the filtration, so
`parabolicEndSubmodule = ⊤`. -/
@[simp]
theorem parabolicEndSubmodule_stepZFiltration (k V : Type*) [Field k]
    [AddCommGroup V] [Module k V] (r : ℤ) :
    parabolicEndSubmodule (Submodule.stepZFiltration k V r) = ⊤ := by
  rw [eq_top_iff]
  intro α _ i
  rw [Submodule.stepZFiltration_apply]
  split_ifs
  · exact le_top
  · simp

/-- **Sharpness when Hodge–Tate weights collide**: on $V = \mathrm{Fin}\,2 \to k$ with the scalar
step filtration in weight $0$ (colliding weights $w = (0, 0)$), the parabolic quotient dimension
vanishes and therefore differs from $\binom{2}{2} = 2(2 - 1)/2 = 1$. -/
theorem not_binom_two_when_weights_collide (k : Type*) [Field k] :
    Module.finrank k
        (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (Submodule.stepZFiltration k (Fin 2 → k) 0)) = 0 ∧
      Module.finrank k
        (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (Submodule.stepZFiltration k (Fin 2 → k) 0)) ≠
        2 * (2 - 1) / 2 := by
  have hsub :
      Subsingleton
        (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (Submodule.stepZFiltration k (Fin 2 → k) 0)) :=
    Submodule.Quotient.subsingleton_iff.mpr
      (parabolicEndSubmodule_stepZFiltration k (Fin 2 → k) 0)
  have hzero :
      Module.finrank k
        (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (Submodule.stepZFiltration k (Fin 2 → k) 0)) = 0 :=
    Module.finrank_zero_of_subsingleton
  refine ⟨hzero, ?_⟩
  rw [hzero]
  omega

end CollidingWeightsSharpness

/-! ### 3. Multi-embedding mod-$p$ Fontaine–Laffaille extension complexes -/

universe u

/-- A **multi-embedding mod-$p$ Fontaine–Laffaille extension complex** over a field $k$ of
unramified degree $f = [K_0 : \mathbb{Q}_p]$
($k_0 = \mathcal{O}_{K_0}/p \otimes_{\mathbb{F}_p} k \cong k^f$): finite-dimensional filtered
$k$-vector spaces $(V_\tau, F_\tau)_{\tau \in \mathrm{Fin}\,f}$ equipped with a $k$-linear
Frobenius conjugation map
$\Phi_0 : \bigoplus_\tau \mathrm{Fil}^0\mathrm{End}_k(V_\tau) \to
\bigoplus_\tau \mathrm{End}_k(V_\tau)$. -/
structure ModPFLExtComplex (k : Type u) [Field k] (f : ℕ) where
  /-- Embedding-indexed underlying $k$-vector spaces $V_\tau$ ($\tau \in \mathrm{Fin}\,f$). -/
  space : Fin f → Type u
  /-- Additive commutative group structure on each $V_\tau$. -/
  [addCommGroup : ∀ τ : Fin f, AddCommGroup (space τ)]
  /-- $k$-vector space structure on each $V_\tau$. -/
  [module : ∀ τ : Fin f, Module k (space τ)]
  /-- Finite-dimensionality of each $V_\tau$ over $k$. -/
  [finiteDimensional : ∀ τ : Fin f, FiniteDimensional k (space τ)]
  /-- Decreasing Hodge filtration $F_\tau : \mathbb{Z} \to \mathrm{Submodule}\,k\,(V_\tau)$. -/
  fil : ∀ τ : Fin f, ℤ → Submodule k (space τ)
  /-- Linearized Frobenius conjugation $\Phi_0$ from parabolic endomorphisms to ambient
  endomorphisms across embeddings. -/
  frobeniusEndMap :
    (∀ τ : Fin f, parabolicEndSubmodule (fil τ)) →ₗ[k] (∀ τ : Fin f, Module.End k (space τ))

/-- Additive group instance on each embedding component `C.space τ`. -/
instance instAddCommGroupModPFLExtSpace {k : Type u} [Field k] {f : ℕ}
    (C : ModPFLExtComplex k f) (τ : Fin f) : AddCommGroup (C.space τ) :=
  C.addCommGroup τ

/-- $k$-module instance on each embedding component `C.space τ`. -/
instance instModuleModPFLExtSpace {k : Type u} [Field k] {f : ℕ}
    (C : ModPFLExtComplex k f) (τ : Fin f) : Module k (C.space τ) :=
  C.module τ

/-- Finite-dimensionality instance on each embedding component `C.space τ`. -/
@[expose] instance instFiniteDimensionalModPFLExtSpace {k : Type u} [Field k] {f : ℕ}
    (C : ModPFLExtComplex k f) (τ : Fin f) : FiniteDimensional k (C.space τ) :=
  C.finiteDimensional τ

namespace ModPFLExtComplex

section ComplexAndDimension

variable {k : Type u} [Field k] {f : ℕ}

/-- Componentwise canonical inclusion $\iota : \bigoplus_\tau \mathrm{Fil}^0\mathrm{End}_k(V_\tau)
\hookrightarrow \bigoplus_\tau \mathrm{End}_k(V_\tau)$. -/
@[expose] def parabolicInclude (C : ModPFLExtComplex k f) :
    (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) →ₗ[k]
      (∀ τ : Fin f, Module.End k (C.space τ)) where
  toFun α τ := (α τ).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `ModPFLExtComplex.parabolicInclude` at embedding $\tau$. -/
@[simp, grind =]
theorem parabolicInclude_apply (C : ModPFLExtComplex k f)
    (α : ∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) (τ : Fin f) :
    C.parabolicInclude α τ = (α τ).1 :=
  rfl

/-- The two-term extension complex transition map
$\iota - \Phi_0 : \bigoplus_\tau \mathrm{Fil}^0\mathrm{End}_k(V_\tau) \to
\bigoplus_\tau \mathrm{End}_k(V_\tau)$. -/
@[expose] def extTransitionMap (C : ModPFLExtComplex k f) :
    (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) →ₗ[k]
      (∀ τ : Fin f, Module.End k (C.space τ)) :=
  C.parabolicInclude - C.frobeniusEndMap

/-- Evaluation of `ModPFLExtComplex.extTransitionMap`. -/
@[simp, grind =]
theorem extTransitionMap_apply (C : ModPFLExtComplex k f)
    (α : ∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) :
    C.extTransitionMap α = C.parabolicInclude α - C.frobeniusEndMap α :=
  rfl

/-- The $\mathcal{MF}$-endomorphism submodule $\mathrm{End}_{\mathcal{MF}}(C) :=
\ker(\iota - \Phi_0)$ of Frobenius-equivariant filtration-preserving endomorphisms. -/
@[expose] def endSubmodule (C : ModPFLExtComplex k f) :
    Submodule k (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) :=
  LinearMap.ker C.extTransitionMap

/-- Membership in `C.endSubmodule` holds if and only if $\iota(\alpha) = \Phi_0(\alpha)$. -/
@[simp, grind =]
theorem mem_endSubmodule_iff (C : ModPFLExtComplex k f)
    {α : ∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)} :
    α ∈ C.endSubmodule ↔ C.parabolicInclude α = C.frobeniusEndMap α := by
  rw [endSubmodule, LinearMap.mem_ker, extTransitionMap_apply, sub_eq_zero]

/-- The $\mathcal{MF}$-extension space $\mathrm{Ext}^1_{\mathcal{MF}}(C) :=
\mathrm{coker}(\iota - \Phi_0) =
\bigl(\bigoplus_\tau \mathrm{End}_k(V_\tau)\bigr) \mathbin{/\!\!/}
\mathrm{im}(\iota - \Phi_0)$. -/
abbrev extOneSpace (C : ModPFLExtComplex k f) : Type u :=
  (∀ τ : Fin f, Module.End k (C.space τ)) ⧸ LinearMap.range C.extTransitionMap

/-- **Four-term rank-nullity identity for the $(\iota - \Phi_0)$ extension complex**
(Fontaine–Laffaille 1982, §1.12; CHT 2008, Lemma 2.4.3):
$\dim_k \mathrm{Ext}^1_{\mathcal{MF}}(C) +
\dim_k \bigoplus_\tau \mathrm{Fil}^0\mathrm{End}_k(V_\tau) =
\dim_k \mathrm{End}_{\mathcal{MF}}(C) + \dim_k \bigoplus_\tau \mathrm{End}_k(V_\tau)$. -/
theorem finrank_extOne_add_finrank_parabolic (C : ModPFLExtComplex k f) :
    Module.finrank k C.extOneSpace +
        Module.finrank k (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) =
      Module.finrank k C.endSubmodule +
        Module.finrank k (∀ τ : Fin f, Module.End k (C.space τ)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker C.extTransitionMap
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range C.extTransitionMap)
  change Module.finrank k C.extOneSpace +
      Module.finrank k (LinearMap.range C.extTransitionMap) =
    Module.finrank k (∀ τ : Fin f, Module.End k (C.space τ)) at hquot
  change Module.finrank k (LinearMap.range C.extTransitionMap) +
      Module.finrank k C.endSubmodule =
    Module.finrank k (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) at hrn
  omega

/-- **Euler–Poincaré formula for regular mod-$p$ Fontaine–Laffaille modules**
(Clozel–Harris–Taylor 2008, Lemma 2.4.3): if for every embedding $\tau \in \mathrm{Fin}\,f$ the
filtered space $(V_\tau, F_\tau)$ admits an adapted $\mathbb{Z}$-basis indexed by $I$ ($|I| = n$)
with an injective weight map $w_\tau : I \to \mathbb{Z}$, then
$\dim_k \mathrm{Ext}^1_{\mathcal{MF}}(C) = \dim_k \mathrm{End}_{\mathcal{MF}}(C) +
f \cdot n(n - 1)/2$. -/
theorem finrank_extOne_regular (C : ModPFLExtComplex k f) {I : Type*} [Fintype I] {n : ℕ}
    (hn : Fintype.card I = n)
    (b : ∀ τ : Fin f, Module.Basis I k (C.space τ))
    (w : Fin f → I → ℤ)
    (hw : ∀ τ : Fin f, Function.Injective (w τ))
    (hB : ∀ τ : Fin f, Submodule.IsAdaptedZBasis (C.fil τ) (b τ) (w τ)) :
    Module.finrank k C.extOneSpace =
      Module.finrank k C.endSubmodule + f * (n * (n - 1) / 2) := by
  have hbal := C.finrank_extOne_add_finrank_parabolic
  rw [Module.finrank_pi_fintype k, Module.finrank_pi_fintype k] at hbal
  have htau : ∀ τ : Fin f,
      Module.finrank k (Module.End k (C.space τ)) =
        n * (n - 1) / 2 + Module.finrank k (parabolicEndSubmodule (C.fil τ)) := fun τ ↦ by
    have hq := Submodule.finrank_quotient_add_finrank (parabolicEndSubmodule (C.fil τ))
    have hreg := finrank_quotient_parabolic_distinct_weights (hB τ) (hw τ)
    rw [hn] at hreg
    omega
  simp_rw [htau] at hbal
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hbal
  omega

end ComplexAndDimension

end ModPFLExtComplex

/-! ### 4. Concrete unramified rank-one and regular elliptic rank-two witnesses -/

section ConcreteWitnesses

/-- Cyclic predecessor $\tau - 1 \pmod{f}$ on `Fin f` (defined unconditionally for every $f \ge 0$
via `Fin.pos`). -/
@[expose] def cyclicPredFin {f : ℕ} (τ : Fin f) : Fin f :=
  ⟨(τ.1 + f - 1) % f, Nat.mod_lt _ τ.pos⟩

/-- **Rank-one unramified mod-$p$ Fontaine–Laffaille extension complex** of arbitrary degree
$f \ge 0$ and Hodge–Tate weight tuple $r : \mathrm{Fin}\,f \to \mathbb{Z}$, with $V_\tau = k$,
step-$r(\tau)$ filtration, and cyclic shift $(\Phi_0\alpha)_\tau = \alpha_{\tau - 1}$. -/
@[expose] def rankOneUnramifiedExtComplex (k : Type u) [Field k] (f : ℕ) (r : Fin f → ℤ) :
    ModPFLExtComplex k f where
  space _ := k
  fil τ := Submodule.stepZFiltration k k (r τ)
  frobeniusEndMap :=
    { toFun := fun α τ ↦ (α (cyclicPredFin τ)).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The unit basis `Module.Basis.singleton Unit k` with weight $r$ is adapted to
`Submodule.stepZFiltration k k r`. -/
theorem isAdaptedZBasis_stepZFiltration_singleton (k : Type u) [Field k] (r : ℤ) :
    Submodule.IsAdaptedZBasis (Submodule.stepZFiltration k k r)
      (Module.Basis.singleton Unit k) (fun _ : Unit ↦ r) := by
  intro i
  rw [Submodule.stepZFiltration_apply]
  split_ifs with hir
  · have hset : {_s : Unit | i ≤ r} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hir
    rw [hset, Set.image_univ, (Module.Basis.singleton Unit k).span_eq]
  · have hset : {_s : Unit | i ≤ r} = ∅ := by
      ext s
      simp [hir]
    rw [hset, Set.image_empty, Submodule.span_empty]

/-- For `rankOneUnramifiedExtComplex k f r`, the extension space $\mathrm{Ext}^1_{\mathcal{MF}}$
and $\mathrm{End}_{\mathcal{MF}}$ have equal $k$-dimension. -/
theorem finrank_extOne_rankOneUnramifiedExtComplex (k : Type u) [Field k] (f : ℕ)
    (r : Fin f → ℤ) :
    Module.finrank k (rankOneUnramifiedExtComplex k f r).extOneSpace =
      Module.finrank k (rankOneUnramifiedExtComplex k f r).endSubmodule := by
  have hreg := (rankOneUnramifiedExtComplex k f r).finrank_extOne_regular
    (I := Unit) (n := 1) Fintype.card_unit
    (fun _ ↦ Module.Basis.singleton Unit k)
    (fun τ _ ↦ r τ)
    (fun _ s₁ s₂ _ ↦ Subsingleton.elim s₁ s₂)
    (fun τ ↦ isAdaptedZBasis_stepZFiltration_singleton k (r τ))
  simpa using hreg

/-- Regular two-step elliptic Hodge filtration on $k^2 = \mathrm{Fin}\,2 \to k$ with standard
basis weights $(0, 1)$. -/
@[expose] noncomputable def ellipticFiltration (k : Type u) [Field k] :
    ℤ → Submodule k (Fin 2 → k) :=
  fun i ↦ Submodule.span k ((Pi.basisFun k (Fin 2)) '' {s : Fin 2 | i ≤ (![0, 1] : Fin 2 → ℤ) s})

/-- The weight tuple `![0, 1] : Fin 2 → ℤ` is injective. -/
theorem injective_ellipticWeights : Function.Injective (![0, 1] : Fin 2 → ℤ) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · simp at hij
  · fin_cases j
    · simp at hij
    · rfl

/-- The standard basis `Pi.basisFun k (Fin 2)` with weights `![0, 1]` is adapted to
`ellipticFiltration k`. -/
theorem isAdaptedZBasis_ellipticFiltration (k : Type u) [Field k] :
    Submodule.IsAdaptedZBasis (ellipticFiltration k) (Pi.basisFun k (Fin 2)) ![0, 1] :=
  fun _ ↦ rfl

/-- **Rank-two regular elliptic mod-$p$ Fontaine–Laffaille extension complex** over $k_0 = k^f$
with Hodge–Tate weights $(0, 1)$ at every embedding $\tau \in \mathrm{Fin}\,f$ and Frobenius
conjugation $(\Phi_0\alpha)_\tau = \Phi_\tau \circ \alpha_{\tau - 1} \circ \Phi_\tau^{-1}$
induced by linearized Frobenius isomorphisms $\Phi_\tau : k^2 \xrightarrow{\sim} k^2$. -/
@[expose] noncomputable def ellipticRegularExtComplex (k : Type u) [Field k] (f : ℕ)
    (Φ : Fin f → (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)) :
    ModPFLExtComplex k f where
  space _ := Fin 2 → k
  fil _ := ellipticFiltration k
  frobeniusEndMap :=
    { toFun := fun α τ ↦
        (Φ τ).toLinearMap.comp
          ((α (cyclicPredFin τ)).1.comp (Φ τ).symm.toLinearMap)
      map_add' := fun α β ↦ by
        funext τ
        ext v i
        simp
      map_smul' := fun c α ↦ by
        funext τ
        ext v i
        simp }

/-- For any degree $f \ge 0$ and any Frobenius isomorphism family $\Phi$, the rank-two regular
elliptic extension complex satisfies
$\dim_k \mathrm{Ext}^1_{\mathcal{MF}} = \dim_k \mathrm{End}_{\mathcal{MF}} + f$. -/
theorem finrank_extOne_ellipticRegularExtComplex (k : Type u) [Field k] (f : ℕ)
    (Φ : Fin f → (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)) :
    Module.finrank k (ellipticRegularExtComplex k f Φ).extOneSpace =
      Module.finrank k (ellipticRegularExtComplex k f Φ).endSubmodule + f := by
  have hreg := (ellipticRegularExtComplex k f Φ).finrank_extOne_regular
    (I := Fin 2) (n := 2) (Fintype.card_fin 2)
    (fun _ ↦ Pi.basisFun k (Fin 2))
    (fun _ ↦ ![0, 1])
    (fun _ ↦ injective_ellipticWeights)
    (fun _ ↦ isAdaptedZBasis_ellipticFiltration k)
  simpa using hreg

/-- Evaluation of `frobeniusEndMap` on `ellipticRegularExtComplex`. -/
@[simp]
theorem ellipticRegularExtComplex_frobeniusEndMap_apply (k : Type u) [Field k] (f : ℕ)
    (Φ : Fin f → (Fin 2 → k) ≃ₗ[k] (Fin 2 → k))
    (α : ∀ τ : Fin f, parabolicEndSubmodule ((ellipticRegularExtComplex k f Φ).fil τ))
    (τ : Fin f) :
    (ellipticRegularExtComplex k f Φ).frobeniusEndMap α τ =
      (Φ τ).toLinearMap.comp ((α (cyclicPredFin τ)).1.comp (Φ τ).symm.toLinearMap) :=
  rfl

/-- **Supersingular weight-swapping elliptic extension complex** ($f = 1$): the rank-two regular
complex on $k^2$ whose Frobenius isomorphism swaps the weight-$0$ and weight-$1$ basis vectors. -/
@[expose] noncomputable def supersingularEllipticExtComplex (k : Type u) [Field k] :
    ModPFLExtComplex k 1 :=
  ellipticRegularExtComplex k 1
    (fun _ ↦ LinearEquiv.funCongrLeft k k (Equiv.swap (0 : Fin 2) 1))

/-- Explicit $k$-linear equivalence identifying the $\mathcal{MF}$-endomorphism space of
`supersingularEllipticExtComplex k` with scalar multiples of the identity ($k$). -/
@[expose] noncomputable def supersingularEndEquiv (k : Type u) [Field k] :
    (supersingularEllipticExtComplex k).endSubmodule ≃ₗ[k] k where
  toFun α := (α.1 0).1 (Pi.single 0 1) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨fun _ ↦ ⟨c • LinearMap.id,
        (parabolicEndSubmodule (ellipticFiltration k)).smul_mem c
          (one_mem_parabolicEndSubmodule (ellipticFiltration k))⟩, by
      rw [ModPFLExtComplex.mem_endSubmodule_iff]
      funext τ
      have hτ : τ = 0 := Subsingleton.elim τ 0
      subst hτ
      let S : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
        LinearEquiv.funCongrLeft k k (Equiv.swap (0 : Fin 2) 1)
      change (c • LinearMap.id : Module.End k (Fin 2 → k)) =
        S.toLinearMap.comp ((c • LinearMap.id).comp S.symm.toLinearMap)
      ext v i
      simp⟩
  left_inv α := by
    apply Subtype.ext
    funext τ
    have hτ : τ = 0 := Subsingleton.elim τ 0
    subst hτ
    apply Subtype.ext
    let b := Pi.basisFun k (Fin 2)
    let f : Module.End k (Fin 2 → k) := (α.1 0).1
    let S : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
      LinearEquiv.funCongrLeft k k (Equiv.swap (0 : Fin 2) 1)
    have hpara : f ∈ parabolicEndSubmodule (ellipticFiltration k) := (α.1 0).2
    have hmat01 : LinearMap.toMatrix b b f 0 1 = 0 :=
      (mem_parabolicEndSubmodule_iff_toMatrix (isAdaptedZBasis_ellipticFiltration k)).mp
        hpara 0 1 (by simp)
    have hf10 : f (b 1) 0 = 0 := by
      simpa [LinearMap.toMatrix_apply, b] using hmat01
    have heq_end : (supersingularEllipticExtComplex k).parabolicInclude α.1 =
        (supersingularEllipticExtComplex k).frobeniusEndMap α.1 :=
      ((supersingularEllipticExtComplex k).mem_endSubmodule_iff).mp α.2
    have heq0 : f = S.toLinearMap.comp (f.comp S.symm.toLinearMap) := by
      apply LinearMap.ext
      intro x
      funext i
      exact congr_fun (LinearMap.congr_fun (congr_fun heq_end 0) x) i
    have hSb0 : S (b 0) = b 1 := by
      funext j
      fin_cases j
      · simp [S, b]
      · simp [S, b]
    have hfb1 : f (b 1) = S (f (b 0)) := by
      rw [← hSb0]
      have hx := LinearMap.congr_fun heq0 (S (b 0))
      simpa [LinearMap.comp_apply] using hx
    have hf01 : f (b 0) 1 = 0 := by
      have hcoord0 := congr_fun hfb1 0
      change f (b 1) 0 = f (b 0) (Equiv.swap (0 : Fin 2) 1 0) at hcoord0
      rw [Equiv.swap_apply_left, hf10] at hcoord0
      exact hcoord0.symm
    have hdiag : f (b 1) 1 = f (b 0) 0 := by
      have hcoord1 := congr_fun hfb1 1
      change f (b 1) 1 = f (b 0) (Equiv.swap (0 : Fin 2) 1 1) at hcoord1
      rw [Equiv.swap_apply_right] at hcoord1
      exact hcoord1
    dsimp only [b] at hf10 hf01 hdiag
    rw [Pi.basisFun_apply] at hf10 hf01
    rw [Pi.basisFun_apply, Pi.basisFun_apply] at hdiag
    change f (Pi.single 0 1) 0 • LinearMap.id = f
    apply b.ext
    intro i
    dsimp only [b]
    rw [Pi.basisFun_apply]
    fin_cases i
    · funext j
      fin_cases j
      · simp
      · simp [hf01]
    · funext j
      fin_cases j
      · simp [hf10]
      · simp [hdiag]
  right_inv c := by
    change (c • LinearMap.id : Module.End k (Fin 2 → k)) (Pi.single 0 1) 0 = c
    simp

/-- The supersingular weight-swapping rank-two complex has $1$-dimensional endomorphism space
$\mathrm{End}_{\mathcal{MF}}$ (scalar endomorphisms only). -/
@[simp]
theorem finrank_end_supersingularEllipticExtComplex (k : Type u) [Field k] :
    Module.finrank k (supersingularEllipticExtComplex k).endSubmodule = 1 :=
  (supersingularEndEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- The supersingular weight-swapping rank-two complex has $2$-dimensional extension space
$\mathrm{Ext}^1_{\mathcal{MF}}$ ($\dim_k \mathrm{Ext}^1_{\mathcal{MF}} = 1 + 1 = 2$). -/
@[simp]
theorem finrank_extOne_supersingularEllipticExtComplex (k : Type u) [Field k] :
    Module.finrank k (supersingularEllipticExtComplex k).extOneSpace = 2 := by
  rw [supersingularEllipticExtComplex, finrank_extOne_ellipticRegularExtComplex]
  change Module.finrank k (supersingularEllipticExtComplex k).endSubmodule + 1 = 2
  rw [finrank_end_supersingularEllipticExtComplex]

end ConcreteWitnesses

end PaperLib.NumberTheory.FontaineLaffaille
