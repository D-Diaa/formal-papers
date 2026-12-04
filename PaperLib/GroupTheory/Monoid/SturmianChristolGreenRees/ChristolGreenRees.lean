/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.GroupTheory.Semigroup.ZeroInverse
public import TauCeti.RingTheory.PowerSeries.Christol

import Mathlib.Algebra.Group.WithOne.Basic
import PaperLib.GroupTheory.Semigroup.Stability
import TauCeti.RingTheory.Algebraic.LinearIndependent
import TauCeti.RingTheory.PowerSeries.Automatic
import TauCeti.RingTheory.PowerSeries.OreRelation

/-!
# Christol's Ore-Subspace Theorem and the Rees–Suschkewitsch Representation

This module develops two classical algebraic results in
`namespace PaperLib.GroupTheory.Monoid.ChristolGreenRees`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Christol's Ore-Subspace Theorem over $\mathbb{F}_q((t))$**: the algebraicity bridge
   between $K[X]$ and $\mathrm{RatFunc}\, K$ inside $K⸨X⸩$, finite-dimensional Cartier-stable
   subspaces, Ore equations, and the four-way equivalence characterizing $q$-automatic formal
   power series over finite fields.
2. **Green's Relations and the Rees–Suschkewitsch Theorem**: Green's lemma, maximal subgroups
   attached to idempotent $\mathcal{H}$-classes, $\mathcal{D} = \mathcal{J}$ on finite
   semigroups, Rees $0$-matrix semigroups $\mathcal{M}^0[G; I, \Lambda; P]$, complete
   $0$-simplicity, and the Rees–Suschkewitsch representation theorem.

## Main definitions

* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.HasFiniteCartierSubspace`: existence of a
  finite-dimensional Cartier-stable $K$-subspace of $K⟦X⟧$ containing $f$.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.SatisfiesOreEquation`: existence of a
  nontrivial Frobenius-linear Ore equation over $K[X]$ annihilating $f$.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.ReesMatrixWithZero`: the Rees $0$-matrix
  semigroup $\mathcal{M}^0[G; I, \Lambda; P]$ over a sandwich matrix $P : \Lambda \to I \to G^0$.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.IsRegularSandwichMatrix`: row and column
  nonvanishing regularity condition on a sandwich matrix.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.IsCompletelyZeroSimple`: complete
  $0$-simplicity of a semigroup with zero ($0$-simple with a $0$-primitive idempotent).

## Main results

* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.isAlgebraic_poly_iff_isAlgebraic_ratFunc_laurent`:
  algebraicity of $f \in K⟦X⟧$ over $K[X]$ iff its Laurent image is algebraic over `RatFunc K`.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.hasFiniteCartierSubspace_iff_isAutomatic_coeff`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.satisfiesOreEquation_iff_isAlgebraic`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.christol_qAutomatic_iff_algebraicPowerSeries`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.christol_ore_characterization_iff`: Christol's
  theorem and four-way Ore–Cartier equivalence over finite fields.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.green_lemma_rightMul`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.green_lemma_leftMul`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.greenHClass_maximalSubgroup_of_idempotent`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.greenD_iff_greenJ_of_finite`: Green's lemma,
  Green's subgroup theorem, and $\mathcal{D} = \mathcal{J}$ for finite semigroups.
* `PaperLib.GroupTheory.Monoid.ChristolGreenRees.isCompletelyZeroSimple_of_finite_isZeroSimple`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.reesMatrix_completelySimpleZero_iso`,
  `PaperLib.GroupTheory.Monoid.ChristolGreenRees.finite_isZeroSimple_iso_reesMatrix`: complete
  $0$-simplicity of finite $0$-simple semigroups and the Rees–Suschkewitsch theorem.

## References

* G. Christol, T. Kamae, M. Mendès France, and G. Rauzy (1980), *Suites algébriques, automates
  et substitutions*, Bull. Soc. Math. France 108, 401–419, doi:10.24033/bsmf.1926.
* J. A. Green (1951), *On the Structure of Semigroups*, Ann. of Math. (2) 54, 163–172,
  doi:10.2307/1969317.
* D. Rees (1940), *On semi-groups*, Math. Proc. Cambridge Philos. Soc. 36, 387–400,
  doi:10.1017/S0305004100017436.
* J. M. Howie (1995), *Fundamentals of Semigroup Theory*, Oxford University Press,
  doi:10.1093/oso/9780198511946.001.0001.
* M. Lothaire (2002), *Algebraic Combinatorics on Words*, Cambridge University Press,
  doi:10.1017/CBO9781107326019.
-/

public section

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace PaperLib.GroupTheory.Monoid.ChristolGreenRees

/-! ## Christol's Ore-Subspace Theorem over $\mathbb{F}_q((t))$ -/

section ChristolOreSubspace

/-- Over any field $K$, $f \in K⟦X⟧$ is algebraic over $K[X]$ iff its image in $K⸨X⸩$ is algebraic
over $\mathrm{RatFunc}\, K$. -/
theorem isAlgebraic_poly_iff_isAlgebraic_ratFunc_laurent {K : Type*} [Field K] (f : K⟦X⟧) :
    IsAlgebraic K[X] f ↔ IsAlgebraic (RatFunc K) ((f : K⟦X⟧) : K⸨X⸩) := by
  rw [← IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) K⸨X⸩]
  let φ : K⟦X⟧ →ₐ[K[X]] K⸨X⸩ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ K
      commutes' := fun p ↦ (HahnSeries.algebraMap_apply' (Γ := ℤ) (R := K) p).symm }
  refine ⟨fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP0, by
      change aeval (φ f) P = 0; rw [aeval_algHom_apply, hP, map_zero]⟩,
    fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP0, by
      change aeval (φ f) P = 0 at hP; rw [aeval_algHom_apply] at hP
      exact HahnSeries.ofPowerSeries_injective (hP.trans (map_zero φ).symm)⟩⟩

/-- Existence of a finite-dimensional Cartier-stable $K$-subspace of $K⟦X⟧$ containing $f$. -/
def HasFiniteCartierSubspace (K : Type*) [Field K] [Fintype K] (f : K⟦X⟧) : Prop :=
  ∃ V : Submodule K K⟦X⟧, Module.Finite K V ∧ f ∈ V ∧
    ∀ h ∈ V, ∀ r < Fintype.card K, PowerSeries.cartier K (Fintype.card K) r h ∈ V

/-- Definitional expansion of `HasFiniteCartierSubspace`. -/
theorem hasFiniteCartierSubspace_def (K : Type*) [Field K] [Fintype K] (f : K⟦X⟧) :
    HasFiniteCartierSubspace K f = (∃ V : Submodule K K⟦X⟧, Module.Finite K V ∧ f ∈ V ∧
      ∀ h ∈ V, ∀ r < Fintype.card K, PowerSeries.cartier K (Fintype.card K) r h ∈ V) := by rfl

/-- Characterization of `HasFiniteCartierSubspace` by an explicit finite-dimensional
Cartier-stable subspace. -/
theorem hasFiniteCartierSubspace_iff {K : Type*} [Field K] [Fintype K] {f : K⟦X⟧} :
    HasFiniteCartierSubspace K f ↔ ∃ V : Submodule K K⟦X⟧, Module.Finite K V ∧ f ∈ V ∧
      ∀ h ∈ V, ∀ r < Fintype.card K, PowerSeries.cartier K (Fintype.card K) r h ∈ V := by rfl

/-- Existence of a nontrivial Frobenius-linear Ore equation $\sum_{i=0}^{d} P_i f^{q^i} = 0$. -/
def SatisfiesOreEquation (K : Type*) [Field K] [Fintype K] (f : K⟦X⟧) : Prop :=
  ∃ (d : ℕ) (P : ℕ → K[X]), P 0 ≠ 0 ∧
    ∑ i ∈ Finset.range (d + 1), P i • f ^ (Fintype.card K ^ i) = 0

/-- Definitional expansion of `SatisfiesOreEquation`. -/
theorem satisfiesOreEquation_def (K : Type*) [Field K] [Fintype K] (f : K⟦X⟧) :
    SatisfiesOreEquation K f = (∃ (d : ℕ) (P : ℕ → K[X]), P 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (d + 1), P i • f ^ (Fintype.card K ^ i) = 0) := by rfl

/-- Characterization of `SatisfiesOreEquation` by a nontrivial Frobenius-linear relation. -/
theorem satisfiesOreEquation_iff {K : Type*} [Field K] [Fintype K] {f : K⟦X⟧} :
    SatisfiesOreEquation K f ↔ ∃ (d : ℕ) (P : ℕ → K[X]), P 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (d + 1), P i • f ^ (Fintype.card K ^ i) = 0 := by rfl

/-- Finite-dimensional Cartier-stable $K$-subspaces characterize $q$-automatic power series. -/
theorem hasFiniteCartierSubspace_iff_isAutomatic_coeff {K : Type*} [Field K] [Fintype K]
    (f : K⟦X⟧) :
    HasFiniteCartierSubspace K f ↔
      TauCeti.IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) := by
  refine ⟨fun ⟨V, _, hfV, hstab⟩ ↦ ?_, fun haut ↦ ?_⟩
  · have : Finite V := Module.finite_of_finite K
    exact PowerSeries.isAutomatic_coeff_of_finite_cartier_stable
      (Nat.succ_le_of_lt Fintype.one_lt_card) (Set.toFinite (V : Set K⟦X⟧)) hfV hstab
  · obtain ⟨T, hTfin, hfT, hTstab⟩ := PowerSeries.exists_finite_cartier_stable_of_isAlgebraic
      (PowerSeries.isAlgebraic_of_isAutomatic_coeff haut)
    refine ⟨Submodule.span K T, Module.Finite.iff_fg.mpr ⟨hTfin.toFinset, by simp⟩,
      Submodule.subset_span hfT, fun h hh r hr ↦ ?_⟩
    induction hh using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hTstab x hx r hr)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx =>
      have hsm : PowerSeries.cartier K (Fintype.card K) r (c • x) =
          c • PowerSeries.cartier K (Fintype.card K) r x := by
        ext n; simp [PowerSeries.coeff_cartier]
      rw [hsm]; exact Submodule.smul_mem _ c ihx

/-- **Ore's theorem**: $f \in K⟦X⟧$ satisfies a nontrivial Ore equation iff $f$ is algebraic over
$K[X]$. -/
theorem satisfiesOreEquation_iff_isAlgebraic {K : Type*} [Field K] [Fintype K] (f : K⟦X⟧) :
    SatisfiesOreEquation K f ↔ IsAlgebraic K[X] f := by
  refine ⟨fun ⟨d, P, hP0, hsum⟩ ↦ ?_, fun hf ↦ PowerSeries.exists_ore_relation hf⟩
  by_cases hf0 : f = 0
  · subst hf0; exact isAlgebraic_zero
  · have hsum' : ∑ j : Fin (d + 1), P j.1 • f ^ (Fintype.card K ^ (j : ℕ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ P i • f ^ (Fintype.card K ^ i))]; exact hsum
    obtain ⟨Q, hQ0, _, hQeq⟩ :=
      TauCeti.exists_natDegree_le_aeval_eq_zero_of_sum_smul_pow_pow_eq_zero
        (Nat.succ_le_of_lt Fintype.one_lt_card) (i := ⟨0, Nat.succ_pos d⟩) hP0 hf0 hsum'
    exact ⟨Q, hQ0, hQeq⟩

/-- **Christol's theorem over $\mathbb{F}_q((t))$**: the coefficients of $f \in K⟦X⟧$ are
$q$-automatic iff $f$ is algebraic over $\mathrm{RatFunc}\, K$ in $K⸨X⸩$. -/
theorem christol_qAutomatic_iff_algebraicPowerSeries {K : Type*} [Field K] [Fintype K]
    (f : K⟦X⟧) :
    TauCeti.IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) ↔
      IsAlgebraic (RatFunc K) ((f : K⟦X⟧) : K⸨X⸩) :=
  ⟨fun h ↦ (isAlgebraic_poly_iff_isAlgebraic_ratFunc_laurent f).mp
      (PowerSeries.isAlgebraic_of_isAutomatic_coeff h),
    fun h ↦ PowerSeries.isAutomatic_coeff_of_isAlgebraic
      ((isAlgebraic_poly_iff_isAlgebraic_ratFunc_laurent f).mpr h)⟩

/-- **Christol's Ore-subspace characterization**: four-way equivalence over finite fields. -/
theorem christol_ore_characterization_iff {K : Type*} [Field K] [Fintype K] (f : K⟦X⟧) :
    (TauCeti.IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) ↔
      HasFiniteCartierSubspace K f) ∧
    (HasFiniteCartierSubspace K f ↔ SatisfiesOreEquation K f) ∧
    (SatisfiesOreEquation K f ↔ IsAlgebraic (RatFunc K) ((f : K⟦X⟧) : K⸨X⸩)) := by
  have h1 := (hasFiniteCartierSubspace_iff_isAutomatic_coeff f).symm
  have h2 := satisfiesOreEquation_iff_isAlgebraic f
  have h3 : TauCeti.IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) ↔
      IsAlgebraic K[X] f :=
    ⟨PowerSeries.isAlgebraic_of_isAutomatic_coeff, PowerSeries.isAutomatic_coeff_of_isAlgebraic⟩
  exact ⟨h1, h1.symm.trans (h3.trans h2.symm),
    h2.trans (isAlgebraic_poly_iff_isAlgebraic_ratFunc_laurent f)⟩

/-- Positive witness over $\mathbb{F}_2$: $f = \sum_{k \ge 0} X^{2k}$ is algebraic and
$2$-automatic. -/
private theorem christol_positive_witness_zmodTwo :
    let f : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n ↦ if n % 2 = 0 then (1 : ZMod 2) else 0
    TauCeti.IsAutomatic (Fintype.card (ZMod 2)) (fun n ↦ PowerSeries.coeff n f) ∧
      HasFiniteCartierSubspace (ZMod 2) f ∧ SatisfiesOreEquation (ZMod 2) f ∧
      IsAlgebraic (RatFunc (ZMod 2)) ((f : (ZMod 2)⟦X⟧) : (ZMod 2)⸨X⸩) := by
  intro f
  have halg : IsAlgebraic (ZMod 2)[X] f := by
    refine ⟨C (1 - X ^ 2) * X - 1, fun h0 ↦ ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h0; simp at this
    · rw [map_sub, map_mul, aeval_C, aeval_X, map_one, sub_eq_zero]
      have hX2 : (algebraMap (ZMod 2)[X] (ZMod 2)⟦X⟧) (1 - X ^ 2) = 1 - PowerSeries.X ^ 2 := by
        rw [map_sub, map_one, map_pow]; congr 2
        ext n; rw [PowerSeries.algebraMap_apply', PowerSeries.coeff_map, Polynomial.coeff_coe,
          Polynomial.coeff_X, PowerSeries.coeff_X]
        rcases eq_or_ne n 1 with rfl | hne
        · simp
        · simp [hne, hne.symm]
      rw [hX2, sub_mul, one_mul, sq, mul_assoc]
      ext n; rw [map_sub, PowerSeries.coeff_one]
      rcases n with _ | _ | n
      · simp [f]
      · simp [f]
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        simp [f, show (n + 2) % 2 = n % 2 by omega]
  have haut := PowerSeries.isAutomatic_coeff_of_isAlgebraic halg
  have hchar := christol_ore_characterization_iff f
  exact ⟨haut, hchar.1.mp haut, hchar.2.1.mp (hchar.1.mp haut),
    hchar.2.2.mp (hchar.2.1.mp (hchar.1.mp haut))⟩

/-- Negative sharpness witness over $\mathbb{F}_2$: $g = \sum_{k \ge 0} X^{2^{k^2}}$ is neither
$2$-automatic nor algebraic over $\mathrm{RatFunc}(\mathbb{F}_2)$. -/
private theorem christol_negative_witness_zmodTwo :
    let a : ℕ → ZMod 2 := fun n ↦ if ∃ k ≤ n, n = 2 ^ (k * k) then 1 else 0
    let g : (ZMod 2)⟦X⟧ := PowerSeries.mk a
    ¬ TauCeti.IsAutomatic (Fintype.card (ZMod 2)) (fun n ↦ PowerSeries.coeff n g) ∧
      ¬ IsAlgebraic (RatFunc (ZMod 2)) ((g : (ZMod 2)⟦X⟧) : (ZMod 2)⸨X⸩) := by
  intro a g
  have hpow : ∀ e : ℕ, a (2 ^ e) = 1 ↔ ∃ k : ℕ, e = k * k := fun e ↦ by
    simp only [a, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, Nat.pow_right_injective (by decide : 1 < 2) hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, (Nat.le_mul_self k).trans (hk ▸ Nat.lt_two_pow_self.le), by rw [hk]⟩⟩
  have hnot : ¬ TauCeti.IsAutomatic (Fintype.card (ZMod 2)) (fun n ↦ PowerSeries.coeff n g) := by
    have hcoeff : (fun n ↦ PowerSeries.coeff n g) = a := by ext n; simp [g]
    have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hcoeff]; intro haut
    let seq : ℕ → ℕ → ZMod 2 := fun m n ↦ a (Fintype.card (ZMod 2) ^ (m * m) * n)
    have hinj : Function.Injective seq := fun m₁ m₂ hseq ↦ by
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim Eq.symm fun hgt ↦
          (this m₂ m₁ hseq.symm hgt).symm
      exfalso; have hev := congrFun hseq (2 ^ (2 * m₁ + 1))
      simp only [seq, hq, ← pow_add] at hev
      rw [(hpow _).mpr ⟨m₁ + 1, by ring⟩] at hev
      obtain ⟨k, hk⟩ := (hpow _).mp hev.symm
      rcases le_or_gt k m₂ with hle | hgt <;> nlinarith
    exact Set.infinite_range_of_injective hinj
      (haut.finite_kernel.subset (Set.range_subset_iff.mpr fun m ↦
        TauCeti.mem_kernel.mpr ⟨m * m, 0, by rw [hq]; positivity, by ext n; simp [seq]⟩))
  exact ⟨hnot, fun halg ↦ hnot ((christol_qAutomatic_iff_algebraicPowerSeries g).mpr halg)⟩

end ChristolOreSubspace

/-! ## Green's Relations and the Rees–Suschkewitsch Theorem -/

universe u

section GreenRelationsAndReesMatrix

/-- **Green's lemma (right-multiplication form)** between $\mathcal{L}$-classes. -/
theorem green_lemma_rightMul {S : Type*} [Semigroup S] {a b : S} {u v : WithOne S}
    (hu : (a : WithOne S) * u = b) (hv : (b : WithOne S) * v = a) :
    ∃ e : { x : S // Semigroup.GreenL x a } ≃ { x : S // Semigroup.GreenL x b },
      ∀ x, ((e x).1 : WithOne S) = (x.1 : WithOne S) * u ∧ Semigroup.GreenR x.1 (e x).1 :=
  ⟨Semigroup.greenLClassEquiv hu hv, fun x ↦ by
    have h1 := Semigroup.coe_greenLClassEquiv hu hv x
    exact ⟨by change WithOne.coe (Semigroup.greenLClassEquiv hu hv x : S) = WithOne.coe x.1 * u
              rw [h1, Semigroup.coe_mulWithOneRight],
      Semigroup.greenR_greenLClassEquiv hu hv x⟩⟩

/-- **Green's lemma (left-multiplication form)** between $\mathcal{R}$-classes. -/
theorem green_lemma_leftMul {S : Type*} [Semigroup S] {a b : S} {p q : WithOne S}
    (hp : p * (a : WithOne S) = b) (hq : q * (b : WithOne S) = a) :
    ∃ e : { x : S // Semigroup.GreenR x a } ≃ { x : S // Semigroup.GreenR x b },
      ∀ x, ((e x).1 : WithOne S) = p * (x.1 : WithOne S) ∧ Semigroup.GreenL x.1 (e x).1 :=
  ⟨Semigroup.greenRClassEquiv hp hq, fun x ↦ by
    have h1 := Semigroup.coe_greenRClassEquiv hp hq x
    exact ⟨by change WithOne.coe (Semigroup.greenRClassEquiv hp hq x : S) = p * WithOne.coe x.1
              rw [h1, Semigroup.coe_mulWithOneLeft],
      Semigroup.greenL_greenRClassEquiv hp hq x⟩⟩

/-- **Green's theorem**: the $\mathcal{H}$-class of an idempotent $e$ is a maximal subgroup. -/
theorem greenHClass_maximalSubgroup_of_idempotent {S : Type*} [Semigroup S] {e : S}
    (he : IsIdempotentElem e) :
    ∃ (G : Group { x : S // Semigroup.GreenH x e }),
      (@One.one _ G.toOne).1 = e ∧
        ∀ x y : { x : S // Semigroup.GreenH x e },
          (@HMul.hMul _ _ _ (@instHMul _ G.toMul) x y).1 = x.1 * y.1 :=
  ⟨Semigroup.greenHClassGroup he, rfl, fun _ _ ↦ rfl⟩

/-- On every finite semigroup, Green's relations $\mathcal{D}$ and $\mathcal{J}$ coincide. -/
theorem greenD_iff_greenJ_of_finite {S : Type*} [Semigroup S] [Finite S] {a b : S} :
    Semigroup.GreenD a b ↔ Semigroup.GreenJ a b :=
  (Semigroup.isStable_of_finite (S := S)).greenD_iff_greenJ

/-- The **Rees $0$-matrix semigroup** $\mathcal{M}^0[G; I, \Lambda; P]$. -/
inductive ReesMatrixWithZero (G I Λ : Type*) (P : Λ → I → WithZero G)
  /-- The distinguished zero element of $\mathcal{M}^0[G; I, \Lambda; P]$. -/
  | zero
  /-- A nonzero matrix unit $(i, g, \lambda) \in I \times G \times \Lambda$. -/
  | mk (row : I) (val : G) (col : Λ)

private lemma withZero_eq_zero_or_coe {G : Type*} (x : WithZero G) :
    x = 0 ∨ ∃ g : G, x = (g : WithZero G) := by
  cases x with | zero => exact Or.inl rfl | coe g => exact Or.inr ⟨g, rfl⟩

namespace ReesMatrixWithZero

variable {G I Λ : Type*} {P : Λ → I → WithZero G}

instance instZero : Zero (ReesMatrixWithZero G I Λ P) := ⟨zero⟩

/-- The `zero` constructor equals the `Zero` instance `0`. -/
theorem zero_eq : (zero : ReesMatrixWithZero G I Λ P) = 0 := by rfl

/-- Every matrix unit `mk i g l` is nonzero. -/
@[simp] theorem mk_ne_zero (i : I) (g : G) (l : Λ) :
    (mk i g l : ReesMatrixWithZero G I Λ P) ≠ 0 := by rintro ⟨⟩

/-- Zero is distinct from every matrix unit `mk i g l`. -/
@[simp] theorem zero_ne_mk (i : I) (g : G) (l : Λ) :
    (0 : ReesMatrixWithZero G I Λ P) ≠ mk i g l := by rintro ⟨⟩

/-- Canonical equivalence with `Option (I × G × Λ)`. -/
def equivOption (G I Λ : Type*) (P : Λ → I → WithZero G) :
    ReesMatrixWithZero G I Λ P ≃ Option (I × G × Λ) where
  toFun | zero => none | mk i g l => some (i, g, l)
  invFun | none => zero | some (i, g, l) => mk i g l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨i, g, l⟩ <;> rfl

/-- Extensionality for `ReesMatrixWithZero` via `equivOption`. -/
@[ext] theorem ext {x y : ReesMatrixWithZero G I Λ P}
    (h : equivOption G I Λ P x = equivOption G I Λ P y) : x = y :=
  (equivOption G I Λ P).injective h

instance instDecidableEq [DecidableEq G] [DecidableEq I] [DecidableEq Λ] :
    DecidableEq (ReesMatrixWithZero G I Λ P) := fun x y ↦
  decidable_of_iff (equivOption G I Λ P x = equivOption G I Λ P y)
    (equivOption G I Λ P).injective.eq_iff

instance instFinite [Finite G] [Finite I] [Finite Λ] : Finite (ReesMatrixWithZero G I Λ P) :=
  Finite.of_equiv _ (equivOption G I Λ P).symm

instance instNontrivial [Nonempty G] [Nonempty I] [Nonempty Λ] :
    Nontrivial (ReesMatrixWithZero G I Λ P) :=
  ⟨⟨0, mk (Classical.arbitrary I) (Classical.arbitrary G) (Classical.arbitrary Λ),
    zero_ne_mk _ _ _⟩⟩

/-- Multiplication in $\mathcal{M}^0[G; I, \Lambda; P]$. -/
def mul [Mul G] : ReesMatrixWithZero G I Λ P → ReesMatrixWithZero G I Λ P →
    ReesMatrixWithZero G I Λ P
  | zero, _ => zero
  | _, zero => zero
  | mk i a l, mk j b m => match P l j with | 0 => zero | (p : G) => mk i (a * p * b) m

instance instMul [Mul G] : Mul (ReesMatrixWithZero G I Λ P) := ⟨mul⟩

/-- Left multiplication by `0` in `ReesMatrixWithZero` yields `0`. -/
@[simp, grind =] theorem zero_mul_eq [Mul G] (x : ReesMatrixWithZero G I Λ P) :
    (0 : ReesMatrixWithZero G I Λ P) * x = 0 := by cases x <;> rfl

/-- Right multiplication by `0` in `ReesMatrixWithZero` yields `0`. -/
@[simp, grind =] theorem mul_zero_eq [Mul G] (x : ReesMatrixWithZero G I Λ P) :
    x * (0 : ReesMatrixWithZero G I Λ P) = 0 := by cases x <;> rfl

/-- Product of two matrix units vanishes when the corresponding sandwich entry is `0`. -/
@[simp] theorem mk_mul_mk_of_zero [Mul G] {i j : I} {a b : G} {l m : Λ} (h : P l j = 0) :
    (mk i a l : ReesMatrixWithZero G I Λ P) * mk j b m = 0 := by
  change mul (mk i a l) (mk j b m) = zero; simp [mul, h]

/-- Product of two matrix units when the corresponding sandwich entry is `p : G`. -/
@[simp] theorem mk_mul_mk_of_coe [Mul G] {i j : I} {a b p : G} {l m : Λ}
    (h : P l j = (p : WithZero G)) :
    (mk i a l : ReesMatrixWithZero G I Λ P) * mk j b m = mk i (a * p * b) m := by
  change mul (mk i a l) (mk j b m) = mk i (a * p * b) m; simp [mul, h]

instance instSemigroupWithZero [Semigroup G] :
    SemigroupWithZero (ReesMatrixWithZero G I Λ P) where
  mul := mul
  zero := zero
  zero_mul := zero_mul_eq
  mul_zero := mul_zero_eq
  mul_assoc x y z := by
    cases x with | zero => simp [zero_eq] | mk i a l =>
    cases y with | zero => simp [zero_eq] | mk j b m =>
    cases z with | zero => simp [zero_eq] | mk k c n =>
    rcases withZero_eq_zero_or_coe (P l j) with h1 | ⟨p1, h1⟩ <;>
      rcases withZero_eq_zero_or_coe (P m k) with h2 | ⟨p2, h2⟩ <;> simp [h1, h2, mul_assoc]

/-- Over a group $G$, `(i, a, l)` is idempotent iff $P(l, i) = a^{-1}$. -/
@[simp] theorem isIdempotentElem_mk_iff [Group G] {i : I} {a : G} {l : Λ} :
    IsIdempotentElem (mk i a l : ReesMatrixWithZero G I Λ P) ↔
      P l i = ((a⁻¹ : G) : WithZero G) := by
  rw [IsIdempotentElem]
  rcases withZero_eq_zero_or_coe (P l i) with h | ⟨p, h⟩
  · rw [mk_mul_mk_of_zero h, h]
    exact ⟨fun h0 ↦ absurd h0.symm (mk_ne_zero _ _ _), fun h0 ↦ absurd h0 WithZero.zero_ne_coe⟩
  · rw [mk_mul_mk_of_coe h, h, WithZero.coe_inj]
    exact ⟨fun heq ↦ eq_inv_of_mul_eq_one_right
        (mul_right_cancel (b := a) (by simpa using (mk.inj heq).2.1)),
      fun hp ↦ by rw [hp, mul_inv_cancel, one_mul]⟩

end ReesMatrixWithZero

/-- Regularity of a sandwich matrix: every row and column contains a nonzero entry. -/
def IsRegularSandwichMatrix {G I Λ : Type*} (P : Λ → I → WithZero G) : Prop :=
  (∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ (∀ i : I, ∃ l : Λ, P l i ≠ 0)

/-- Definitional expansion of `IsRegularSandwichMatrix`. -/
theorem isRegularSandwichMatrix_def {G I Λ : Type*} (P : Λ → I → WithZero G) :
    IsRegularSandwichMatrix P =
      ((∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ (∀ i : I, ∃ l : Λ, P l i ≠ 0)) := by rfl

/-- Characterization of `IsRegularSandwichMatrix` by row and column nonvanishing. -/
theorem isRegularSandwichMatrix_iff {G I Λ : Type*} {P : Λ → I → WithZero G} :
    IsRegularSandwichMatrix P ↔
      (∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ (∀ i : I, ∃ l : Λ, P l i ≠ 0) := by rfl

/-- Complete $0$-simplicity: $0$-simple with a $0$-primitive idempotent. -/
def IsCompletelyZeroSimple (S : Type*) [Semigroup S] [Zero S] : Prop :=
  Semigroup.IsZeroSimple S ∧ ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e

/-- Definitional expansion of `IsCompletelyZeroSimple`. -/
theorem isCompletelyZeroSimple_def (S : Type*) [Semigroup S] [Zero S] :
    IsCompletelyZeroSimple S =
      (Semigroup.IsZeroSimple S ∧ ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e) := by rfl

/-- Characterization of `IsCompletelyZeroSimple` as $0$-simplicity together with a
$0$-primitive idempotent. -/
theorem isCompletelyZeroSimple_iff {S : Type*} [Semigroup S] [Zero S] :
    IsCompletelyZeroSimple S ↔
      Semigroup.IsZeroSimple S ∧ ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e := by rfl

/-- Complete $0$-simplicity is preserved and reflected by zero-preserving multiplicative
isomorphisms. -/
theorem isCompletelyZeroSimple_iff_of_mulEquiv {S T : Type*} [Semigroup S] [Zero S]
    [Semigroup T] [Zero T] (φ : S ≃* T) (h0 : φ 0 = 0) :
    IsCompletelyZeroSimple S ↔ IsCompletelyZeroSimple T := by
  rw [isCompletelyZeroSimple_iff, isCompletelyZeroSimple_iff, MulEquiv.isZeroSimple_iff φ h0]
  exact and_congr_right fun _ ↦ ⟨fun ⟨e, he⟩ ↦ ⟨φ e, he.map_mulEquiv φ h0⟩, fun ⟨e, he⟩ ↦
    ⟨φ.symm e, (MulEquiv.isZeroPrimitiveIdempotent_iff φ h0).mp (by simpa using he)⟩⟩

namespace ReesMatrixWithZero

variable {G I Λ : Type*} [Group G] {P : Λ → I → WithZero G}

/-- Over a regular sandwich matrix, two nonzero matrix units are $\mathcal{R}$-equivalent iff
they share the same row index. -/
theorem greenR_mk_iff (hP : IsRegularSandwichMatrix P) {i j : I} {a b : G} {l m : Λ} :
    Semigroup.GreenR (mk i a l : ReesMatrixWithZero G I Λ P) (mk j b m) ↔ i = j := by
  have hle : ∀ {i₀ : I} {a₀ b₀ : G} {l₀ m₀ : Λ},
      Semigroup.GreenRLE (mk i₀ a₀ l₀ : ReesMatrixWithZero G I Λ P) (mk i₀ b₀ m₀) := by
    intro i₀ a₀ b₀ l₀ m₀; obtain ⟨k, hk⟩ := hP.1 m₀
    obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hk
    refine Semigroup.greenRLE_iff.mpr
      ⟨(mk k (p⁻¹ * b₀⁻¹ * a₀) l₀ : ReesMatrixWithZero G I Λ P), ?_⟩
    rw [← WithOne.coe_mul, mk_mul_mk_of_coe hp.symm]; congr 1; group
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨hle, hle⟩⟩
  obtain ⟨u, hu⟩ := Semigroup.greenRLE_iff.mp h1
  cases u with
  | one => simp only [mul_one, WithOne.coe_inj] at hu; exact (mk.inj hu).1.symm
  | coe s => cases s with
    | zero =>
      rw [← WithOne.coe_mul, zero_eq, mul_zero_eq, WithOne.coe_inj] at hu
      exact absurd hu (zero_ne_mk _ _ _)
    | mk k c n =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      rcases withZero_eq_zero_or_coe (P m k) with hp | ⟨p, hp⟩
      · rw [mk_mul_mk_of_zero hp] at hu; exact absurd hu (zero_ne_mk _ _ _)
      · rw [mk_mul_mk_of_coe hp] at hu; exact (mk.inj hu).1.symm

/-- Over a regular sandwich matrix, two nonzero matrix units are $\mathcal{L}$-equivalent iff
they share the same column index. -/
theorem greenL_mk_iff (hP : IsRegularSandwichMatrix P) {i j : I} {a b : G} {l m : Λ} :
    Semigroup.GreenL (mk i a l : ReesMatrixWithZero G I Λ P) (mk j b m) ↔ l = m := by
  have hle : ∀ {i₀ j₀ : I} {a₀ b₀ : G} {l₀ : Λ},
      Semigroup.GreenLLE (mk i₀ a₀ l₀ : ReesMatrixWithZero G I Λ P) (mk j₀ b₀ l₀) := by
    intro i₀ j₀ a₀ b₀ l₀; obtain ⟨n, hn⟩ := hP.2 j₀
    obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hn
    refine Semigroup.greenLLE_iff.mpr
      ⟨(mk i₀ (a₀ * b₀⁻¹ * p⁻¹) n : ReesMatrixWithZero G I Λ P), ?_⟩
    rw [← WithOne.coe_mul, mk_mul_mk_of_coe hp.symm]; congr 1; group
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨hle, hle⟩⟩
  obtain ⟨u, hu⟩ := Semigroup.greenLLE_iff.mp h1
  cases u with
  | one => simp only [one_mul, WithOne.coe_inj] at hu; exact (mk.inj hu).2.2.symm
  | coe s => cases s with
    | zero =>
      rw [← WithOne.coe_mul, zero_eq, zero_mul_eq, WithOne.coe_inj] at hu
      exact absurd hu (zero_ne_mk _ _ _)
    | mk k c n =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      rcases withZero_eq_zero_or_coe (P n j) with hp | ⟨p, hp⟩
      · rw [mk_mul_mk_of_zero hp] at hu; exact absurd hu (zero_ne_mk _ _ _)
      · rw [mk_mul_mk_of_coe hp] at hu; exact (mk.inj hu).2.2.symm

/-- Over a regular sandwich matrix, two nonzero matrix units are $\mathcal{H}$-equivalent iff
they share both row and column indices. -/
theorem greenH_mk_iff (hP : IsRegularSandwichMatrix P) {i j : I} {a b : G} {l m : Λ} :
    Semigroup.GreenH (mk i a l : ReesMatrixWithZero G I Λ P) (mk j b m) ↔ i = j ∧ l = m := by
  rw [Semigroup.greenH_iff, greenL_mk_iff hP, greenR_mk_iff hP, and_comm]

/-- Over a regular sandwich matrix, all nonzero matrix units are $\mathcal{D}$-equivalent. -/
theorem greenD_mk (hP : IsRegularSandwichMatrix P) (i j : I) (a b : G) (l m : Λ) :
    Semigroup.GreenD (mk i a l : ReesMatrixWithZero G I Λ P) (mk j b m) :=
  Semigroup.greenD_iff.mpr ⟨mk j b l, (greenL_mk_iff hP).mpr rfl, (greenR_mk_iff hP).mpr rfl⟩

/-- Over a regular sandwich matrix, all nonzero matrix units are $\mathcal{J}$-equivalent. -/
theorem greenJ_mk (hP : IsRegularSandwichMatrix P) (i j : I) (a b : G) (l m : Λ) :
    Semigroup.GreenJ (mk i a l : ReesMatrixWithZero G I Λ P) (mk j b m) :=
  (greenD_mk hP i j a b l m).greenJ

private lemma exists_ne_zero_of_row_zero_obstruction [Nonempty I]
    {x y : ReesMatrixWithZero G I Λ P} (hxy : x * y ≠ 0)
    (hideal : ∀ J : Set (ReesMatrixWithZero G I Λ P),
      Semigroup.IsTwoSidedIdeal J → J.Nonempty → J = {0} ∨ J = Set.univ)
    (l : Λ) (hzero : ∀ i : I, P l i = 0) : False := by
  let J : Set (ReesMatrixWithZero G I Λ P) := { s | s = 0 ∨ ∃ i g, s = mk i g l }
  have hJ : Semigroup.IsTwoSidedIdeal J := ⟨fun s z hz ↦ by
    rcases hz with rfl | ⟨i, g, rfl⟩
    · exact Or.inl (mul_zero_eq s)
    · cases s with | zero => exact Or.inl rfl | mk j b m =>
      rcases withZero_eq_zero_or_coe (P m i) with hp | ⟨p, hp⟩
      · exact Or.inl (mk_mul_mk_of_zero hp)
      · exact Or.inr ⟨j, b * p * g, mk_mul_mk_of_coe hp⟩,
    fun z s hz ↦ by
    rcases hz with rfl | ⟨i, g, rfl⟩
    · exact Or.inl (zero_mul_eq s)
    · cases s with
      | zero => exact Or.inl rfl
      | mk j b m => exact Or.inl (mk_mul_mk_of_zero (hzero j))⟩
  have hm0 : mk (Classical.arbitrary I) 1 l ∈ J := Or.inr ⟨_, 1, rfl⟩
  rcases hideal J hJ ⟨_, hm0⟩ with h0 | huniv
  · rw [h0] at hm0; exact mk_ne_zero _ _ _ (Set.mem_singleton_iff.mp hm0)
  · cases x with | zero => exact hxy rfl | mk ix gx lx =>
    cases y with | zero => exact hxy (mul_zero_eq _) | mk iy gy ly =>
    rcases (huniv ▸ Set.mem_univ (mk ix gx lx) : mk ix gx lx ∈ J) with h0 | ⟨_, _, heq⟩
    · exact mk_ne_zero _ _ _ h0
    · exact hxy (mk_mul_mk_of_zero ((mk.inj heq).2.2 ▸ hzero iy))

private lemma exists_ne_zero_of_col_zero_obstruction [Nonempty Λ]
    {x y : ReesMatrixWithZero G I Λ P} (hxy : x * y ≠ 0)
    (hideal : ∀ J : Set (ReesMatrixWithZero G I Λ P),
      Semigroup.IsTwoSidedIdeal J → J.Nonempty → J = {0} ∨ J = Set.univ)
    (i : I) (hzero : ∀ l : Λ, P l i = 0) : False := by
  let J : Set (ReesMatrixWithZero G I Λ P) := { s | s = 0 ∨ ∃ g l, s = mk i g l }
  have hJ : Semigroup.IsTwoSidedIdeal J := ⟨fun s z hz ↦ by
    rcases hz with rfl | ⟨g, l, rfl⟩
    · exact Or.inl (mul_zero_eq s)
    · cases s with
      | zero => exact Or.inl rfl
      | mk j b m => exact Or.inl (mk_mul_mk_of_zero (hzero m)),
    fun z s hz ↦ by
    rcases hz with rfl | ⟨g, l, rfl⟩
    · exact Or.inl (zero_mul_eq s)
    · cases s with | zero => exact Or.inl rfl | mk j b m =>
      rcases withZero_eq_zero_or_coe (P l j) with hp | ⟨p, hp⟩
      · exact Or.inl (mk_mul_mk_of_zero hp)
      · exact Or.inr ⟨g * p * b, m, mk_mul_mk_of_coe hp⟩⟩
  have hm0 : mk i 1 (Classical.arbitrary Λ) ∈ J := Or.inr ⟨1, _, rfl⟩
  rcases hideal J hJ ⟨_, hm0⟩ with h0 | huniv
  · rw [h0] at hm0; exact mk_ne_zero _ _ _ (Set.mem_singleton_iff.mp hm0)
  · cases x with | zero => exact hxy rfl | mk ix gx lx =>
    cases y with | zero => exact hxy (mul_zero_eq _) | mk iy gy ly =>
    rcases (huniv ▸ Set.mem_univ (mk iy gy ly) : mk iy gy ly ∈ J) with h0 | ⟨_, _, heq⟩
    · exact mk_ne_zero _ _ _ h0
    · exact hxy (mk_mul_mk_of_zero ((mk.inj heq).1 ▸ hzero lx))

/-- For nonempty index sets, $\mathcal{M}^0[G; I, \Lambda; P]$ is $0$-simple iff $P$ is
regular. -/
theorem isZeroSimple_iff [Nonempty I] [Nonempty Λ] :
    Semigroup.IsZeroSimple (ReesMatrixWithZero G I Λ P) ↔ IsRegularSandwichMatrix P := by
  rw [Semigroup.isZeroSimple_iff]
  refine ⟨fun ⟨⟨x, y, hxy⟩, hideal⟩ ↦ ⟨fun l ↦ ?_, fun i ↦ ?_⟩, fun hP ↦ ⟨?_, ?_⟩⟩
  · by_contra hzero; push Not at hzero
    exact exists_ne_zero_of_row_zero_obstruction hxy hideal l hzero
  · by_contra hzero; push Not at hzero
    exact exists_ne_zero_of_col_zero_obstruction hxy hideal i hzero
  · obtain ⟨i, hi⟩ := hP.1 (Classical.arbitrary Λ)
    obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hi
    exact ⟨mk i 1 (Classical.arbitrary Λ), mk i 1 (Classical.arbitrary Λ), by
      rw [mk_mul_mk_of_coe hp.symm]; exact mk_ne_zero _ _ _⟩
  · intro J hJ hJne
    by_cases hsub : J ⊆ {0}
    · left; exact Set.Subset.antisymm hsub fun _ hx ↦ by
        obtain ⟨z, hz⟩ := hJne
        rw [Set.mem_singleton_iff.mp hx, ← Set.mem_singleton_iff.mp (hsub hz)]; exact hz
    · right; rw [Set.eq_univ_iff_forall]
      obtain ⟨z, hzJ, hz0⟩ := Set.not_subset.mp hsub
      cases z with | zero => exact absurd rfl hz0 | mk i a l =>
      obtain ⟨k, hk⟩ := hP.1 l; obtain ⟨p1, hp1⟩ := WithZero.ne_zero_iff_exists.mp hk
      obtain ⟨m, hm⟩ := hP.2 i; obtain ⟨p2, hp2⟩ := WithZero.ne_zero_iff_exists.mp hm
      intro y; cases y with
      | zero => have h := hJ.2 (mk i a l) 0 hzJ; rwa [mul_zero_eq] at h
      | mk j b n =>
        have h2 := hJ.2 _ (mk k 1 n) (hJ.1 (mk j (b * p1⁻¹ * a⁻¹ * p2⁻¹) m) _ hzJ)
        rw [mk_mul_mk_of_coe hp2.symm, mk_mul_mk_of_coe hp1.symm] at h2
        convert h2 using 2; group

/-- Every nonzero sandwich entry $P(l, i) = p \in G$ yields a $0$-primitive idempotent
$(i, p^{-1}, l)$. -/
theorem isZeroPrimitiveIdempotent_of_coe {i : I} {l : Λ} {p : G} (hp : P l i = (p : WithZero G)) :
    Semigroup.IsZeroPrimitiveIdempotent (mk i p⁻¹ l : ReesMatrixWithZero G I Λ P) := by
  rw [Semigroup.isZeroPrimitiveIdempotent_iff]
  refine ⟨isIdempotentElem_mk_iff.mpr (by rw [inv_inv]; exact hp), mk_ne_zero _ _ _,
    fun f hf hef hfe ↦ ?_⟩
  cases f with | zero => exact Or.inl rfl | mk j b m =>
  right
  rcases withZero_eq_zero_or_coe (P l j) with h0 | ⟨q, hq⟩
  · rw [mk_mul_mk_of_zero h0] at hef; exact absurd hef (zero_ne_mk _ _ _)
  · rw [mk_mul_mk_of_coe hq] at hef; obtain ⟨hij, _, _⟩ := mk.inj hef; subst hij
    rcases withZero_eq_zero_or_coe (P m i) with h0 | ⟨r, hr⟩
    · rw [mk_mul_mk_of_zero h0] at hfe; exact absurd hfe (zero_ne_mk _ _ _)
    · rw [mk_mul_mk_of_coe hr] at hfe; obtain ⟨_, _, hlm⟩ := mk.inj hfe; subst hlm
      have hinv := isIdempotentElem_mk_iff.mp hf
      rw [hp, WithZero.coe_inj] at hinv; simp [hinv]

/-- A Rees $0$-matrix semigroup with nonempty index sets and regular sandwich matrix is
completely $0$-simple. -/
theorem isCompletelyZeroSimple [Nonempty I] [Nonempty Λ] (hP : IsRegularSandwichMatrix P) :
    IsCompletelyZeroSimple (ReesMatrixWithZero G I Λ P) := by
  refine ⟨isZeroSimple_iff.mpr hP, ?_⟩
  obtain ⟨i, hi⟩ := hP.1 (Classical.arbitrary Λ)
  obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hi
  exact ⟨mk i p⁻¹ (Classical.arbitrary Λ), isZeroPrimitiveIdempotent_of_coe hp.symm⟩

end ReesMatrixWithZero

private lemma exists_mul_eq_of_isZeroSimple {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {x : S} (hx : x ≠ 0) (y : S) : ∃ a b : S, a * x * b = y := by
  have hSS : { s : S | ∃ u v : S, s = u * v } = Set.univ := by
    have hI : Semigroup.IsTwoSidedIdeal { s : S | ∃ u v : S, s = u * v } :=
      ⟨by rintro s _ ⟨u, v, rfl⟩; exact ⟨s * u, v, (mul_assoc s u v).symm⟩,
        by rintro _ s ⟨u, v, rfl⟩; exact ⟨u, v * s, mul_assoc u v s⟩⟩
    obtain ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
    exact (hS.twoSidedIdeal_eq hI ⟨a * b, a, b, rfl⟩).resolve_left fun h0 ↦
      hab (Set.mem_singleton_iff.mp (h0 ▸ ⟨a, b, rfl⟩))
  have hA : { z : S | ∀ a b : S, a * z * b = 0 } = {0} := by
    have hI : Semigroup.IsTwoSidedIdeal { z : S | ∀ a b : S, a * z * b = 0 } :=
      ⟨fun s z hz a b ↦ by rw [← mul_assoc]; exact hz (a * s) b,
        fun z s hz a b ↦ by rw [mul_assoc, mul_assoc]; simpa [mul_assoc] using hz a (s * b)⟩
    exact (hS.twoSidedIdeal_eq hI ⟨0, fun a b ↦ by simp⟩).resolve_right fun hu ↦ by
      obtain ⟨u, v, huv⟩ := hS.exists_mul_ne_zero
      obtain ⟨p, q, hpq⟩ : u ∈ { s : S | ∃ a b : S, s = a * b } := hSS ▸ Set.mem_univ u
      exact huv (hpq.symm ▸ (hu ▸ Set.mem_univ q) p v)
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : S, a * x * b ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (Set.mem_singleton_iff.mp (hA ▸ h0))
  have hJ : Semigroup.IsTwoSidedIdeal { s : S | ∃ a b : S, s = a * x * b } :=
    ⟨by rintro s _ ⟨a, b, rfl⟩; exact ⟨s * a, b, by simp [mul_assoc]⟩,
      by rintro _ s ⟨a, b, rfl⟩; exact ⟨a, b * s, by simp [mul_assoc]⟩⟩
  have hu := (hS.twoSidedIdeal_eq hJ ⟨a₀ * x * b₀, a₀, b₀, rfl⟩).resolve_left fun h0 ↦
    hab₀ (Set.mem_singleton_iff.mp (h0 ▸ ⟨a₀, b₀, rfl⟩))
  obtain ⟨a, b, hab⟩ : y ∈ { s : S | ∃ a b : S, s = a * x * b } := hu ▸ Set.mem_univ y
  exact ⟨a, b, hab.symm⟩

/-- Every finite $0$-simple semigroup is completely $0$-simple. -/
theorem isCompletelyZeroSimple_of_finite_isZeroSimple {S : Type*} [SemigroupWithZero S] [Finite S]
    (hS : Semigroup.IsZeroSimple S) : IsCompletelyZeroSimple S := by
  refine ⟨hS, ?_⟩
  obtain ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
  obtain ⟨u, v, huv⟩ := exists_mul_eq_of_isZeroSimple hS hab (a * b)
  have hpow_ne : ∀ n : ℕ+, Semigroup.ppow u n ≠ 0 := fun n h0 ↦ by
    have hmul : ∀ m : ℕ+, Semigroup.ppow u m * (a * b) * Semigroup.ppow v m = a * b := fun m ↦ by
      induction m using PNat.recOn with
      | one => simpa [Semigroup.ppow_one] using huv
      | succ m ih =>
        have hv : Semigroup.ppow v (m + 1) = v * Semigroup.ppow v m :=
          calc Semigroup.ppow v (m + 1) = Semigroup.ppow v m * v := Semigroup.ppow_succ v m
            _ = Semigroup.ppow v m * Semigroup.ppow v 1 := by rw [Semigroup.ppow_one]
            _ = Semigroup.ppow v 1 * Semigroup.ppow v m := Semigroup.ppow_comm v m 1
            _ = v * Semigroup.ppow v m := by rw [Semigroup.ppow_one]
        calc Semigroup.ppow u (m + 1) * (a * b) * Semigroup.ppow v (m + 1)
            = Semigroup.ppow u m * (u * (a * b) * v) * Semigroup.ppow v m := by
              rw [Semigroup.ppow_succ, hv]; simp only [mul_assoc]
          _ = a * b := by rw [huv, ih]
    have := hmul n; rw [h0, zero_mul, zero_mul] at this; exact hab this.symm
  obtain ⟨e₁, he₁m, he₁id⟩ :=
    (Semigroup.existsUnique_isIdempotentElem_mem_closure_singleton (x := u) inferInstance).exists
  have he₁0 : e₁ ≠ 0 := by
    have hsub : Subsemigroup.closure ({u} : Set S) ≤
        ⟨{ y : S | ∃ n : ℕ+, y = Semigroup.ppow u n }, by
          rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩; exact ⟨n + m, (Semigroup.ppow_add u n m).symm⟩⟩ :=
      Subsemigroup.closure_le.mpr fun _ hx ↦
        ⟨1, by rw [Set.mem_singleton_iff.mp hx, Semigroup.ppow_one]⟩
    obtain ⟨n, rfl⟩ := hsub he₁m; exact hpow_ne n
  have : Finite (Semigroup.IdempotentPoset S) :=
    Finite.of_injective Semigroup.IdempotentPoset.val fun x y h ↦ by cases x; cases y; cases h; rfl
  let E : Set (Semigroup.IdempotentPoset S) := { e | e.val ≠ 0 }
  obtain ⟨e, heE, hmin⟩ := (Set.toFinite E).exists_minimal ⟨⟨e₁, he₁id⟩, he₁0⟩
  refine ⟨e.val, Semigroup.isZeroPrimitiveIdempotent_iff.mpr
    ⟨e.isIdempotent, heE, fun f hf hef hfe ↦ ?_⟩⟩
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · right; have hle : (⟨f, hf⟩ : Semigroup.IdempotentPoset S) ≤ e :=
      Semigroup.IdempotentPoset.le_iff.mpr ⟨hfe, hef⟩
    exact congrArg Semigroup.IdempotentPoset.val (le_antisymm hle (hmin hf0 hle))

/-- In a $0$-simple semigroup with $0$-primitive idempotent $e_0$, every nonzero element of
$e_0 S e_0$ has a two-sided inverse in $e_0 S e_0 \setminus \{0\}$. -/
private lemma exists_inv_localSubgroup {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀p : Semigroup.IsZeroPrimitiveIdempotent e₀)
    (x : { s : S // e₀ * s = s ∧ s * e₀ = s ∧ s ≠ 0 }) :
    ∃ y : { s : S // e₀ * s = s ∧ s * e₀ = s ∧ s ≠ 0 }, y.1 * x.1 = e₀ ∧ x.1 * y.1 = e₀ := by
  have he₀ : e₀ * e₀ = e₀ := he₀p.isIdempotentElem
  have he₀0 : e₀ ≠ 0 := he₀p.ne_zero
  obtain ⟨a, b, hab⟩ := exists_mul_eq_of_isZeroSimple hS x.2.2.2 e₀
  let a' := e₀ * a * e₀
  let b' := e₀ * b * e₀
  have hab' : a' * x.1 * b' = e₀ :=
    calc a' * x.1 * b' = e₀ * (a * (e₀ * x.1) * e₀) * (b * e₀) := by simp only [a', b', mul_assoc]
      _ = e₀ * (a * x.1 * b) * e₀ := by rw [x.2.1, mul_assoc a, x.2.2.1]; simp only [mul_assoc]
      _ = e₀ := by rw [hab, he₀, he₀]
  have hfg : ∀ {u v : S}, e₀ * u = u → u * e₀ = u → e₀ * v = v → u * v = e₀ → v * u = e₀ :=
    fun {u v} hu1 hu2 hv1 huv ↦ by
      have hid : IsIdempotentElem (v * u) := by
        change (v * u) * (v * u) = v * u; rw [mul_assoc v, ← mul_assoc u, huv, hu1]
      have hne : v * u ≠ 0 := fun h0 ↦ he₀0 (by
        have : e₀ * e₀ = u * (v * u) * v := by rw [← huv]; simp only [mul_assoc]
        rw [he₀, h0, mul_zero, zero_mul] at this; exact this)
      exact (he₀p.eq_zero_or_eq hid (by rw [← mul_assoc, hv1])
        (by rw [mul_assoc, hu2])).resolve_left hne
  have ha1 : e₀ * a' = a' := by simp [a', ← mul_assoc, he₀]
  have ha2 : a' * e₀ = a' := by simp [a', mul_assoc, he₀]
  have hb1 : e₀ * b' = b' := by simp [b', ← mul_assoc, he₀]
  have h1 : x.1 * (b' * a') = e₀ := by
    have := hfg (u := a') (v := x.1 * b') ha1 ha2 (by rw [← mul_assoc, x.2.1])
      (by rw [← mul_assoc, hab'])
    rwa [mul_assoc] at this
  have h2 : (b' * a') * x.1 = e₀ :=
    hfg (u := x.1) (v := b' * a') x.2.1 x.2.2.1 (by rw [← mul_assoc, hb1]) h1
  exact ⟨⟨b' * a', by rw [← mul_assoc, hb1], by rw [mul_assoc, ha2],
    fun h0 ↦ he₀0 (by rw [← h2, h0, zero_mul])⟩, h2, h1⟩

/-- **Rees–Suschkewitsch Theorem**: $S$ is completely $0$-simple iff it is isomorphic (preserving
`0`) to a Rees $0$-matrix semigroup $\mathcal{M}^0[G; I, \Lambda; P]$ over a regular matrix $P$. -/
theorem reesMatrix_completelySimpleZero_iso {S : Type u} [SemigroupWithZero S] :
    IsCompletelyZeroSimple S ↔
      ∃ (G : Type u) (_ : Group G) (I Λ : Type u) (_ : Nonempty I) (_ : Nonempty Λ)
        (P : Λ → I → WithZero G), IsRegularSandwichMatrix P ∧
        ∃ φ : S ≃* ReesMatrixWithZero G I Λ P, φ 0 = 0 := by
  refine ⟨fun ⟨hS, e₀, he₀p⟩ ↦ ?_, fun ⟨G, _, I, Λ, _, _, P, hP, φ, h0⟩ ↦
    (isCompletelyZeroSimple_iff_of_mulEquiv φ h0).mpr
      (ReesMatrixWithZero.isCompletelyZeroSimple hP)⟩
  classical
  have he₀ : e₀ * e₀ = e₀ := he₀p.isIdempotentElem
  have he₀0 : e₀ ≠ 0 := he₀p.ne_zero
  -- Step 1: Structure group G = e₀ S e₀ \ {0} and one-sided inverses in S e₀ and e₀ S.
  let G := { x : S // e₀ * x = x ∧ x * e₀ = x ∧ x ≠ 0 }
  choose ginv hginvL hginvR using exists_inv_localSubgroup hS he₀p
  let : Group G :=
    { mul := fun x y ↦ ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2.1],
        fun h0 ↦ y.2.2.2 (by
          have := congrArg ((ginv x).1 * ·) h0
          rw [← mul_assoc, hginvL, y.2.1, mul_zero] at this; exact this)⟩
      one := ⟨e₀, he₀, he₀, he₀0⟩
      inv := ginv
      mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
      one_mul := fun a ↦ Subtype.ext a.2.1
      mul_one := fun a ↦ Subtype.ext a.2.2.1
      inv_mul_cancel := fun a ↦ Subtype.ext (hginvL a) }
  have hL_inv : ∀ x : S, x * e₀ = x → x ≠ 0 → ∃ x' : S, e₀ * x' = x' ∧ x' * x = e₀ :=
    fun x hx hx0 ↦ by
    obtain ⟨a, b, hab⟩ := exists_mul_eq_of_isZeroSimple hS hx0 e₀
    have hy0 : e₀ * a * x ≠ 0 := fun h0 ↦ he₀0 (by
      have : (e₀ * a * x) * b = e₀ * e₀ := by rw [← hab]; simp only [mul_assoc]
      rw [h0, zero_mul, he₀] at this; exact this.symm)
    let y : G := ⟨e₀ * a * x, by simp [← mul_assoc, he₀], by simp [mul_assoc, hx], hy0⟩
    exact ⟨y⁻¹.1 * (e₀ * a), by rw [← mul_assoc, y⁻¹.2.1], by
      rw [mul_assoc, mul_assoc, ← mul_assoc e₀ a x]; exact hginvL y⟩
  have hR_inv : ∀ y : S, e₀ * y = y → y ≠ 0 → ∃ y' : S, y' * e₀ = y' ∧ y * y' = e₀ :=
    fun y hy hy0 ↦ by
    obtain ⟨a, b, hab⟩ := exists_mul_eq_of_isZeroSimple hS hy0 e₀
    have hz0 : y * b * e₀ ≠ 0 := fun h0 ↦ he₀0 (by
      have : a * (y * b * e₀) = e₀ * e₀ := by rw [← hab]; simp only [mul_assoc]
      rw [h0, mul_zero, he₀] at this; exact this.symm)
    let z : G := ⟨y * b * e₀, by simp [← mul_assoc, hy], by simp [mul_assoc, he₀], hz0⟩
    exact ⟨(b * e₀) * z⁻¹.1, by rw [mul_assoc, z⁻¹.2.2.1],
      by rw [← mul_assoc, ← mul_assoc]; exact hginvR z⟩
  -- Step 2: Index sets I, Λ, representatives r_i, q_l, and sandwich matrix P(l, i) = q_l r_i.
  let L0 := { x : S // x * e₀ = x ∧ x ≠ 0 }
  let R0 := { y : S // e₀ * y = y ∧ y ≠ 0 }
  let setI : Setoid L0 := ⟨fun x y ↦ Semigroup.GreenR x.1 y.1,
    ⟨fun x ↦ Semigroup.GreenR.refl x.1, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
  let setL : Setoid R0 := ⟨fun x y ↦ Semigroup.GreenL x.1 y.1,
    ⟨fun x ↦ Semigroup.GreenL.refl x.1, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
  let I := Quotient setI
  let Λ := Quotient setL
  let r : I → S := fun i ↦ (Quotient.out i).1
  let q : Λ → S := fun l ↦ (Quotient.out l).1
  have hr_e : ∀ i, r i * e₀ = r i := fun i ↦ (Quotient.out i).2.1
  have hq_e : ∀ l, e₀ * q l = q l := fun l ↦ (Quotient.out l).2.1
  choose r' hr'e hr'mul using fun i ↦ hL_inv (r i) (hr_e i) (Quotient.out i).2.2
  choose q' hq'e hq'mul using fun l ↦ hR_inv (q l) (hq_e l) (Quotient.out l).2.2
  let P : Λ → I → WithZero G := fun l i ↦
    if h : q l * r i = 0 then 0
    else (⟨q l * r i, by rw [← mul_assoc, hq_e], by rw [mul_assoc, hr_e], h⟩ : G)
  have hrep_r : ∀ x : L0, ∃ g : G, r (Quotient.mk setI x) * g.1 = x.1 := fun x ↦ by
    let i := Quotient.mk setI x
    obtain ⟨u, hu⟩ := Semigroup.greenRLE_iff.mp ((Quotient.exact (Quotient.out_eq i)).symm).1
    have hmul : r i * (r' i * x.1) = x.1 := by
      cases u with
      | one => simp only [mul_one, WithOne.coe_inj] at hu
               rw [← hu, ← mul_assoc, mul_assoc (r i), hr'mul, hr_e]
      | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
                 rw [← hu, ← mul_assoc, ← mul_assoc, mul_assoc (r i), hr'mul, hr_e]
    exact ⟨⟨r' i * x.1, by rw [← mul_assoc, hr'e], by rw [mul_assoc, x.2.1],
      fun h0 ↦ x.2.2 (by rw [← hmul, h0, mul_zero])⟩, hmul⟩
  have hrep_q : ∀ y : R0, ∃ g : G, g.1 * q (Quotient.mk setL y) = y.1 := fun y ↦ by
    let l := Quotient.mk setL y
    obtain ⟨u, hu⟩ := Semigroup.greenLLE_iff.mp ((Quotient.exact (Quotient.out_eq l)).symm).1
    have hmul : (y.1 * q' l) * q l = y.1 := by
      cases u with
      | one => simp only [one_mul, WithOne.coe_inj] at hu
               rw [← hu, mul_assoc, ← mul_assoc (q l), hq'mul, hq_e]
      | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
                 rw [← hu, mul_assoc, mul_assoc, ← mul_assoc (q l), hq'mul, hq_e]
    exact ⟨⟨y.1 * q' l, by rw [← mul_assoc, y.2.1], by rw [mul_assoc, hq'e],
      fun h0 ↦ y.2.2 (by rw [← hmul, h0, zero_mul])⟩, hmul⟩
  -- Step 3: Regularity of the sandwich matrix P.
  have hP_reg : IsRegularSandwichMatrix P := ⟨fun l ↦ by
    have hq'0 : q' l ≠ 0 := fun h0 ↦ he₀0 (by rw [← hq'mul l, h0, mul_zero])
    let i := Quotient.mk setI ⟨q' l, hq'e l, hq'0⟩
    obtain ⟨g, hg⟩ := hrep_r ⟨q' l, hq'e l, hq'0⟩; change r i * g.1 = q' l at hg
    refine ⟨i, by dsimp only [P]; split_ifs with h0
                  · exact absurd (by rw [← hq'mul l, ← hg, ← mul_assoc, h0, zero_mul]) he₀0
                  · exact WithZero.coe_ne_zero⟩,
    fun i ↦ by
    have hr'0 : r' i ≠ 0 := fun h0 ↦ he₀0 (by rw [← hr'mul i, h0, zero_mul])
    let l := Quotient.mk setL ⟨r' i, hr'e i, hr'0⟩
    obtain ⟨g, hg⟩ := hrep_q ⟨r' i, hr'e i, hr'0⟩; change g.1 * q l = r' i at hg
    refine ⟨l, by dsimp only [P]; split_ifs with h0
                  · exact absurd (by rw [← hr'mul i, ← hg, mul_assoc, h0, mul_zero]) he₀0
                  · exact WithZero.coe_ne_zero⟩⟩
  -- Step 4: Homomorphism f : M⁰[G; I, Λ; P] → S and injectivity.
  let f : ReesMatrixWithZero G I Λ P → S := fun x ↦ match x with
    | .zero => 0 | .mk i a l => r i * a.1 * q l
  have hf_mul : ∀ x y, f (x * y) = f x * f y := fun x y ↦ by
    cases x with | zero => simp [f, ReesMatrixWithZero.zero_eq] | mk i a l =>
    cases y with | zero => simp [f, ReesMatrixWithZero.zero_eq] | mk j b m =>
    by_cases h0 : q l * r j = 0
    · rw [ReesMatrixWithZero.mk_mul_mk_of_zero (by dsimp only [P]; split_ifs; rfl)]
      change (0 : S) = (r i * a.1 * q l) * (r j * b.1 * q m)
      have hprod : (r i * a.1 * q l) * (r j * b.1 * q m) = 0 := by
        calc (r i * a.1 * q l) * (r j * b.1 * q m)
            = r i * a.1 * ((q l * r j) * b.1 * q m) := by simp only [mul_assoc]
          _ = 0 := by rw [h0, zero_mul, zero_mul, mul_zero]
      exact hprod.symm
    · let p : G := ⟨q l * r j, by rw [← mul_assoc, hq_e], by rw [mul_assoc, hr_e], h0⟩
      rw [ReesMatrixWithZero.mk_mul_mk_of_coe (p := p) (by dsimp only [P]; split_ifs; rfl)]
      change r i * (a.1 * (q l * r j) * b.1) * q m = (r i * a.1 * q l) * (r j * b.1 * q m)
      simp only [mul_assoc]
  have hf_inj : Function.Injective f := by
    have hf_ne0 : ∀ i a l, f (.mk i a l) ≠ 0 := fun i a l h0 ↦ a.2.2.2 (by
      have := congrArg (fun z ↦ r' i * z * q' l) h0; simp only [f, mul_zero, zero_mul] at this
      rwa [← mul_assoc, ← mul_assoc, hr'mul, a.2.1, mul_assoc, hq'mul, a.2.2.1] at this)
    intro x y hxy
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | mk j b m => exact absurd hxy.symm (hf_ne0 j b m)
    | mk i a l =>
      cases y with
      | zero => exact absurd hxy (hf_ne0 i a l)
      | mk j b m =>
        have hRle : ∀ {i₁ i₂ : I} {a₁ a₂ : G} {l₁ l₂ : Λ}, r i₁ * a₁.1 * q l₁ = r i₂ * a₂.1 * q l₂ →
            Semigroup.GreenRLE (r i₁) (r i₂) := fun {i₁ i₂ a₁ a₂ l₁ l₂} heq ↦
          Semigroup.greenRLE_iff.mpr ⟨(a₂.1 * q l₂ * q' l₁ * a₁⁻¹.1 : S), by
            rw [← WithOne.coe_mul, WithOne.coe_inj]
            have h1 := congrArg (· * q' l₁) heq; simp only [mul_assoc, hq'mul, a₁.2.2.1] at h1
            have h2 := congrArg (· * a₁⁻¹.1) h1
            rw [mul_assoc (r i₁)] at h2
            change r i₁ * (a₁.1 * (ginv a₁).1) = _ at h2
            rw [hginvR a₁, hr_e] at h2
            simpa only [mul_assoc] using h2.symm⟩
        have hLle : ∀ {i₁ i₂ : I} {a₁ a₂ : G} {l₁ l₂ : Λ}, r i₁ * a₁.1 * q l₁ = r i₂ * a₂.1 * q l₂ →
            Semigroup.GreenLLE (q l₁) (q l₂) := fun {i₁ i₂ a₁ a₂ l₁ l₂} heq ↦
          Semigroup.greenLLE_iff.mpr ⟨(a₁⁻¹.1 * r' i₁ * r i₂ * a₂.1 : S), by
            rw [← WithOne.coe_mul, WithOne.coe_inj]
            have h1 := congrArg (r' i₁ * ·) heq; simp only [← mul_assoc, hr'mul, a₁.2.1] at h1
            have h2 := congrArg (a₁⁻¹.1 * ·) h1
            rw [← mul_assoc a₁⁻¹.1] at h2
            change (ginv a₁).1 * a₁.1 * q l₁ = _ at h2
            rw [hginvL a₁, hq_e] at h2
            simpa only [← mul_assoc] using h2.symm⟩
        have hij : i = j := by
          rw [← Quotient.out_eq i, ← Quotient.out_eq j]
          exact Quotient.sound ⟨hRle hxy, hRle hxy.symm⟩
        have hlm : l = m := by
          rw [← Quotient.out_eq l, ← Quotient.out_eq m]
          exact Quotient.sound ⟨hLle hxy, hLle hxy.symm⟩
        subst hij; subst hlm
        congr 1; exact Subtype.ext (by
          have h1 := congrArg (fun z ↦ r' i * z * q' l) hxy; simp only [f] at h1
          rwa [← mul_assoc, ← mul_assoc, hr'mul, a.2.1, mul_assoc, hq'mul, a.2.2.1,
            ← mul_assoc, ← mul_assoc, hr'mul, b.2.1, mul_assoc, hq'mul, b.2.2.1] at h1)
  -- Step 5: Surjectivity and assembling the zero-preserving isomorphism.
  have hf_surj : Function.Surjective f := fun s ↦ by
    by_cases hs : s = 0
    · exact ⟨.zero, hs.symm⟩
    · obtain ⟨a, b, hab⟩ := exists_mul_eq_of_isZeroSimple hS he₀0 s
      let x : L0 := ⟨a * e₀, by rw [mul_assoc, he₀], fun h0 ↦ hs (by rw [← hab, h0, zero_mul])⟩
      let y : R0 := ⟨e₀ * b, by rw [← mul_assoc, he₀], fun h0 ↦ hs (by
        calc s = a * e₀ * b := hab.symm
          _ = a * (e₀ * e₀) * b := by rw [he₀]
          _ = a * e₀ * (e₀ * b) := by simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero])⟩
      obtain ⟨gx, hgx⟩ := hrep_r x; obtain ⟨gy, hgy⟩ := hrep_q y
      refine ⟨.mk (Quotient.mk setI x) (gx * gy) (Quotient.mk setL y), ?_⟩
      change r _ * (gx.1 * gy.1) * q _ = s
      rw [← mul_assoc, hgx, mul_assoc, hgy]; change a * e₀ * (e₀ * b) = s
      rw [mul_assoc, ← mul_assoc e₀, he₀, ← mul_assoc, hab]
  let eEquiv : ReesMatrixWithZero G I Λ P ≃* S :=
    MulEquiv.ofBijective (⟨f, hf_mul⟩ : ReesMatrixWithZero G I Λ P →ₙ* S) ⟨hf_inj, hf_surj⟩
  exact ⟨G, inferInstance, I, Λ, ⟨Quotient.mk setI ⟨e₀, he₀, he₀0⟩⟩,
    ⟨Quotient.mk setL ⟨e₀, he₀, he₀0⟩⟩, P, hP_reg, eEquiv.symm, eEquiv.symm_apply_eq.mpr rfl⟩

/-- Every finite $0$-simple semigroup is isomorphic (preserving `0`) to a Rees $0$-matrix
semigroup. -/
theorem finite_isZeroSimple_iso_reesMatrix {S : Type u} [SemigroupWithZero S] [Finite S]
    (hS : Semigroup.IsZeroSimple S) :
    ∃ (G : Type u) (_ : Group G) (I Λ : Type u) (_ : Nonempty I) (_ : Nonempty Λ)
      (P : Λ → I → WithZero G), IsRegularSandwichMatrix P ∧
      ∃ φ : S ≃* ReesMatrixWithZero G I Λ P, φ 0 = 0 :=
  reesMatrix_completelySimpleZero_iso.mp (isCompletelyZeroSimple_of_finite_isZeroSimple hS)

/-- Positive witness: the $2 \times 2$ Rees $0$-matrix semigroup over `Multiplicative (ZMod 2)`
with identity sandwich matrix is finite, nontrivial, and completely $0$-simple. -/
private theorem reesMatrix_positive_witness :
    let G := Multiplicative (ZMod 2)
    let P : Fin 2 → Fin 2 → WithZero G := fun l i ↦ if l = i then (1 : G) else 0
    IsRegularSandwichMatrix P ∧ Nontrivial (ReesMatrixWithZero G (Fin 2) (Fin 2) P) ∧
      Finite (ReesMatrixWithZero G (Fin 2) (Fin 2) P) ∧
      IsCompletelyZeroSimple (ReesMatrixWithZero G (Fin 2) (Fin 2) P) := by
  intro G P
  have hP : IsRegularSandwichMatrix P := ⟨fun l ↦ ⟨l, by simp [P]⟩, fun i ↦ ⟨i, by simp [P]⟩⟩
  exact ⟨hP, inferInstance, inferInstance, ReesMatrixWithZero.isCompletelyZeroSimple hP⟩

/-- Negative sharpness witness: an all-zero row breaks $0$-simplicity. -/
private theorem reesMatrix_negative_witness_zeroRow :
    let G := Multiplicative (ZMod 2)
    let P : Fin 2 → Fin 2 → WithZero G := fun l i ↦ if l = 0 ∧ i = 0 then (1 : G) else 0
    ¬ IsRegularSandwichMatrix P ∧
      ¬ Semigroup.IsZeroSimple (ReesMatrixWithZero G (Fin 2) (Fin 2) P) ∧
      ¬ IsCompletelyZeroSimple (ReesMatrixWithZero G (Fin 2) (Fin 2) P) := by
  intro G P
  have hnot : ¬ IsRegularSandwichMatrix P := fun h ↦ by obtain ⟨i, hi⟩ := h.1 1; simp [P] at hi
  have hnotS : ¬ Semigroup.IsZeroSimple (ReesMatrixWithZero G (Fin 2) (Fin 2) P) := by
    rw [ReesMatrixWithZero.isZeroSimple_iff]; exact hnot
  exact ⟨hnot, hnotS, fun h ↦ hnotS h.1⟩

end GreenRelationsAndReesMatrix

end PaperLib.GroupTheory.Monoid.ChristolGreenRees
