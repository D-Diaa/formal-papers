module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Chebyshev Systems, Uniform Asymptotic Scales, and Écalle–Roussarie Compensators

Foundational analytical toolkit for local bifurcation theory, Dulac maps, and Abelian integral
cyclicity bounds:

1. **Chebyshev systems and Rolle differentiation–division**: `Bifurcation.IsChebyshevSystem`
   (every nontrivial linear combination of `n` functions on an interval `I` has at most `n - 1`
   distinct roots), `Bifurcation.IsCompleteChebyshevSystem` (every prefix is a Chebyshev system),
   the Rolle differentiation–division step `Bifurcation.isChebyshevSystem_of_deriv_div`, the
   iterated tower predicate `Bifurcation.IsRolleChebyshevTower`, root-count bounds
   `Bifurcation.zero_card_le_of_isCompleteChebyshevSystem`, and the canonical monomial instantiation
   `Bifurcation.isCompleteChebyshevSystem_monomial`.
2. **Parameter-uniform asymptotic expansions in a scale**:
   `Bifurcation.HasUniformAsymptoticExpansionAt` uniformly over a parameter set `S` as
   `η → 𝓝[>] 0`, uniqueness of expansion coefficients
   (`Bifurcation.HasUniformAsymptoticExpansionAt.coeff_eq`), invariance under multiplication by a
   scalar weight (`Bifurcation.HasUniformAsymptoticExpansionAt.mul_left`), and leading-term
   equivalence and nonvanishing from vanishing order
   (`Bifurcation.HasUniformAsymptoticExpansionAt.isEquivalent_of_vanishingOrder`).
3. **Écalle–Roussarie compensators**: `Bifurcation.ecalleRoussarieCompensator`,
   `Bifurcation.inverseCompensator`, `Bifurcation.sqrtCompensator`, and
   `Bifurcation.hyperbolicCompensator`, their `@[simp]` evaluation rules, mutual inverse
   identities, pointwise and weighted uniform convergence as `ν → 0`, small-`x` asymptotics, and
   higher-order `x`-derivative formulas including homogeneous two-variable polynomial
   representations for iterated derivatives of `inverseCompensator`.

## Main declarations

* `Bifurcation.IsChebyshevSystem`, `Bifurcation.IsCompleteChebyshevSystem`,
  `Bifurcation.isChebyshevSystem_of_deriv_div`, `Bifurcation.IsRolleChebyshevTower`,
  `Bifurcation.zero_card_le_of_isCompleteChebyshevSystem`,
  `Bifurcation.isCompleteChebyshevSystem_monomial`
* `Bifurcation.HasUniformAsymptoticExpansionAt`,
  `Bifurcation.HasUniformAsymptoticExpansionAt.coeff_eq`,
  `Bifurcation.HasUniformAsymptoticExpansionAt.mul_left`,
  `Bifurcation.HasUniformAsymptoticExpansionAt.isEquivalent_of_vanishingOrder`
* `Bifurcation.ecalleRoussarieCompensator`, `Bifurcation.inverseCompensator`,
  `Bifurcation.sqrtCompensator`, `Bifurcation.hyperbolicCompensator`,
  `Bifurcation.ecalleRoussarieCompensator_exp_neg_inverseCompensator`,
  `Bifurcation.uniform_tendsto_rpow_ecalleRoussarieCompensator`,
  `Bifurcation.uniform_tendsto_rpow_inverseCompensator`,
  `Bifurcation.uniform_tendsto_sqrtCompensator`,
  `Bifurcation.iteratedDeriv_log_add`,
  `Bifurcation.exists_homogPoly_iteratedDeriv_inverseCompensator`
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Bifurcation

/-! ### Chebyshev Systems and Rolle Differentiation–Division -/

/-- A tuple of `n` real-valued functions `φ : Fin n → ℝ → ℝ` forms a *Chebyshev system* (Haar
system) on `I : Set ℝ` if every nontrivial linear combination `∑ i, c i * φ i x` (`c ≠ 0`) has at
most `n - 1` distinct roots in `I`. -/
@[expose] def IsChebyshevSystem {n : ℕ} (I : Set ℝ) (φ : Fin n → ℝ → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, c ≠ 0 → ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ I →
    (∀ x ∈ Z, ∑ i, c i * φ i x = 0) → Z.card ≤ n - 1

/-- A tuple `φ : Fin n → ℝ → ℝ` is a *complete Chebyshev system* on `I` if every prefix
`(φ₀, …, φ_{k-1})` (`k ≤ n`) forms a Chebyshev system on `I`. -/
@[expose] def IsCompleteChebyshevSystem {n : ℕ} (I : Set ℝ) (φ : Fin n → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ n), IsChebyshevSystem I (fun i : Fin k ↦ φ (Fin.castLE hk i))

/-- Any complete Chebyshev system is in particular a Chebyshev system of full length `n`. -/
theorem IsCompleteChebyshevSystem.isChebyshevSystem {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ}
    (hφ : IsCompleteChebyshevSystem I φ) : IsChebyshevSystem I φ := by
  simpa using hφ n le_rfl

/-- An empty family of functions is vacuously a Chebyshev system on any set `I`. -/
theorem isChebyshevSystem_zero (I : Set ℝ) (φ : Fin 0 → ℝ → ℝ) : IsChebyshevSystem I φ := by
  intro c hc
  exact False.elim (hc (Subsingleton.elim c 0))

/-- A singleton family `(φ₀)` is a Chebyshev system on `I` if and only if `φ₀` has no zeros on
`I`. -/
theorem isChebyshevSystem_one_iff {I : Set ℝ} {φ : Fin 1 → ℝ → ℝ} :
    IsChebyshevSystem I φ ↔ ∀ x ∈ I, φ 0 x ≠ 0 := by
  constructor
  · intro hφ x hx hx0
    have hc : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      norm_num at this
    have hcard := hφ (fun _ ↦ 1) hc {x} (by simpa using hx) (by simp [hx0])
    simp at hcard
  · intro hne c hc Z hZI hZ
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0)
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hxZ
    have hsum := hZ x hxZ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
    exact mul_ne_zero hc0 (hne x (hZI hxZ)) hsum

/-- A Chebyshev system of length `n` on a set `I` containing at least `n` points is linearly
independent as functions `I → ℝ`. -/
theorem linearIndependent_of_isChebyshevSystem {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ}
    (hφ : IsChebyshevSystem I φ)
    (hcard : ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ I ∧ S.card = n) :
    LinearIndependent ℝ (fun (i : Fin n) (x : I) ↦ φ i x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hcne
  have hcne' : c ≠ 0 := fun h0 ↦ hcne (fun i ↦ congr_fun h0 i)
  have hn : 1 ≤ n := by
    obtain ⟨i, _⟩ := not_forall.mp hcne
    exact Fin.pos i
  rcases hcard with ⟨S, hSI, hScard⟩
  have hS : ∀ x ∈ S, ∑ i, c i * φ i x = 0 := by
    intro x hxS
    have := congr_fun hc ⟨x, hSI hxS⟩
    simpa [Finset.sum_apply] using this
  have hle := hφ c hcne' S hSI hS
  rw [hScard] at hle
  exact absurd hle (Nat.not_le_of_gt (Nat.sub_lt hn Nat.one_pos))

/-- **Rolle differentiation–division step**: if `φ₀ > 0` on an interval `I` and the derived-quotient
family `((φ₁/φ₀)', …, (φ_m/φ₀)')` is a Chebyshev system of length `m` on `I`, then
`(φ₀, φ₁, …, φ_m)` is a Chebyshev system of length `m + 1` on `I`. -/
theorem isChebyshevSystem_of_deriv_div {m : ℕ} {I : Set ℝ} {φ : Fin (m + 1) → ℝ → ℝ}
    (hI : I.OrdConnected) (hdiff : ∀ i, DifferentiableOn ℝ (φ i) I)
    (hpos : ∀ x ∈ I, 0 < φ 0 x)
    (hderiv : IsChebyshevSystem I (fun j : Fin m ↦ deriv (fun x ↦ φ j.succ x / φ 0 x))) :
    IsChebyshevSystem I φ := by
  intro c hc Z hZI hZ
  let d : Fin m → ℝ := fun j ↦ c j.succ
  by_cases hd : d = 0
  · have hc0 : c 0 ≠ 0 := by
      intro h0
      apply hc
      ext i
      refine Fin.cases h0 (fun j ↦ ?_) i
      exact congr_fun hd j
    have hZempty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxZ
      have hsum := hZ x hxZ
      rw [Fin.sum_univ_succ] at hsum
      have htail : ∑ j : Fin m, c j.succ * φ j.succ x = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [show c j.succ = d j from rfl, hd]
      rw [htail, add_zero] at hsum
      exact mul_ne_zero hc0 (ne_of_gt (hpos x (hZI hxZ))) hsum
    simp [hZempty]
  · have hm : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      exact hd (Subsingleton.elim d 0)
    by_contra hlt
    have hZcard : m + 1 ≤ Z.card := by omega
    let e : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
    have he_mem : ∀ k : Fin Z.card, e k ∈ Z := fun k ↦ Z.orderEmbOfFin_mem rfl k
    let H : ℝ → ℝ := fun x ↦ ∑ j : Fin m, d j * (φ j.succ x / φ 0 x)
    have hH_const : ∀ x ∈ Z, H x = -c 0 := by
      intro x hxZ
      have hxI : x ∈ I := hZI hxZ
      have hφ0 : φ 0 x ≠ 0 := ne_of_gt (hpos x hxI)
      have hsum := hZ x hxZ
      rw [Fin.sum_univ_succ] at hsum
      have hfactor : c 0 * φ 0 x + ∑ j : Fin m, d j * φ j.succ x = φ 0 x * (c 0 + H x) := by
        dsimp only [H]
        rw [mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hφ0]
      rw [hfactor] at hsum
      rcases mul_eq_zero.mp hsum with h0 | h0
      · exact False.elim (hφ0 h0)
      · linarith
    have hH_diff_Ioo : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b →
        ContinuousOn H (Set.Icc a b) ∧
          ∀ x ∈ Set.Ioo a b,
            HasDerivAt H (∑ j : Fin m, d j * deriv (fun t ↦ φ j.succ t / φ 0 t) x) x := by
      intro a b ha hb hab
      have hIcc : Set.Icc a b ⊆ I := hI.out ha hb
      have hIoo_sub : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hIcc
      have hquot_diff : ∀ j : Fin m, DifferentiableOn ℝ (fun t ↦ φ j.succ t / φ 0 t) I :=
        fun j ↦ (hdiff j.succ).div (hdiff 0) (fun t ht ↦ ne_of_gt (hpos t ht))
      refine ⟨?_, ?_⟩
      · have hsum_cont : ∀ s : Finset (Fin m),
            ContinuousOn (fun x ↦ ∑ j ∈ s, d j * (φ j.succ x / φ 0 x)) (Set.Icc a b) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            exact (continuousOn_const.mul ((hquot_diff j).continuousOn.mono hIcc)).add ih
        exact hsum_cont Finset.univ
      · intro x hx
        have hx_nhds : Set.Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
        have hterm : ∀ j : Fin m,
            HasDerivAt (fun t ↦ d j * (φ j.succ t / φ 0 t))
              (d j * deriv (fun t ↦ φ j.succ t / φ 0 t) x) x := by
          intro j
          have hda : DifferentiableAt ℝ (fun t ↦ φ j.succ t / φ 0 t) x :=
            ((hquot_diff j).mono hIoo_sub).differentiableAt hx_nhds
          exact hda.hasDerivAt.const_mul (d j)
        simpa [H] using HasDerivAt.fun_sum fun j _ ↦ hterm j
    have hrolle : ∀ r : Fin m, ∃ ξ ∈ Set.Ioo (e ⟨r.1, by omega⟩) (e ⟨r.1 + 1, by omega⟩),
        ∑ j : Fin m, d j * deriv (fun t ↦ φ j.succ t / φ 0 t) ξ = 0 := by
      intro r
      let a := e ⟨r.1, by omega⟩
      let b := e ⟨r.1 + 1, by omega⟩
      have hab : a < b := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have haI : a ∈ I := hZI (he_mem _)
      have hbI : b ∈ I := hZI (he_mem _)
      obtain ⟨hcont, hder⟩ := hH_diff_Ioo haI hbI hab
      have hHab : H a = H b := by
        rw [hH_const a (he_mem _), hH_const b (he_mem _)]
      exact exists_hasDerivAt_eq_zero hab hcont hHab hder
    choose ξ hξ_mem hξ_zero using hrolle
    have hξ_strict : StrictMono ξ := by
      intro r₁ r₂ hr
      have h1 : ξ r₁ < e ⟨r₁.1 + 1, by omega⟩ := (hξ_mem r₁).2
      have h2 : e ⟨r₁.1 + 1, by omega⟩ ≤ e ⟨r₂.1, by omega⟩ :=
        e.monotone (Fin.mk_le_mk.mpr (by omega))
      have h3 : e ⟨r₂.1, by omega⟩ < ξ r₂ := (hξ_mem r₂).1
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
    let W : Finset ℝ := Finset.univ.image ξ
    have hW_card : W.card = m := by
      rw [Finset.card_image_of_injective _ hξ_strict.injective, Finset.card_fin]
    have hW_sub : (↑W : Set ℝ) ⊆ I := by
      intro x hxW
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxW) with ⟨r, _, rfl⟩
      have haI : e ⟨r.1, by omega⟩ ∈ I := hZI (he_mem _)
      have hbI : e ⟨r.1 + 1, by omega⟩ ∈ I := hZI (he_mem _)
      exact hI.out haI hbI (Set.Ioo_subset_Icc_self (hξ_mem r))
    have hW_zero : ∀ x ∈ W, ∑ j : Fin m, d j * deriv (fun t ↦ φ j.succ t / φ 0 t) x = 0 := by
      intro x hxW
      rcases Finset.mem_image.mp hxW with ⟨r, _, rfl⟩
      exact hξ_zero r
    have hW_le := hderiv d hd W hW_sub hW_zero
    rw [hW_card] at hW_le
    omega

/-- Recursive Rolle differentiation–division tower condition (extended complete Chebyshev
tower) on `I : Set ℝ`: at every stage `0 ≤ r < n`, the leading entry is strictly positive on `I`
and the derived quotients `(φ_{j+1}/φ₀)'` are differentiable on `I`. -/
@[expose] def IsRolleChebyshevTower : {n : ℕ} → Set ℝ → (Fin n → ℝ → ℝ) → Prop
  | 0, _, _ => True
  | _ + 1, I, φ =>
      (∀ i, DifferentiableOn ℝ (φ i) I) ∧ (∀ x ∈ I, 0 < φ 0 x) ∧
        IsRolleChebyshevTower I (fun j ↦ deriv (fun x ↦ φ j.succ x / φ 0 x))

/-- Every Rolle differentiation–division tower on an interval `I` is a Chebyshev system on `I`. -/
theorem IsRolleChebyshevTower.isChebyshevSystem :
    ∀ {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ},
      I.OrdConnected → IsRolleChebyshevTower I φ → IsChebyshevSystem I φ
  | 0, _, _, _, _ => isChebyshevSystem_zero _ _
  | _ + 1, _, _, hI, ⟨hdiff, hpos, hnext⟩ =>
      isChebyshevSystem_of_deriv_div hI hdiff hpos (hnext.isChebyshevSystem hI)

private lemma isRolleChebyshevTower_prefix :
    ∀ {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ},
      I.OrdConnected → IsRolleChebyshevTower I φ →
        ∀ (k : ℕ) (hk : k ≤ n), IsRolleChebyshevTower I (fun i : Fin k ↦ φ (Fin.castLE hk i))
  | _, _, _, _, _, 0, _ => trivial
  | 0, _, _, _, _, k + 1, hk => by omega
  | m + 1, I, φ, hI, ⟨hdiff, hpos, hnext⟩, r + 1, hk => by
    refine ⟨fun i ↦ hdiff (Fin.castLE hk i), hpos, ?_⟩
    have hr : r ≤ m := Nat.succ_le_succ_iff.mp hk
    have heq : (fun j : Fin r ↦
        deriv (fun x ↦ φ (Fin.castLE hk j.succ) x / φ (Fin.castLE hk 0) x)) =
        (fun j : Fin r ↦
          deriv (fun x ↦ φ (Fin.castLE hr j).succ x / φ 0 x)) := by
      ext j x
      rfl
    rw [heq]
    exact isRolleChebyshevTower_prefix hI hnext r hr

/-- Every Rolle differentiation–division tower on an interval `I` is a complete Chebyshev system
on `I`. -/
theorem IsRolleChebyshevTower.isCompleteChebyshevSystem {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ}
    (hI : I.OrdConnected) (hφ : IsRolleChebyshevTower I φ) : IsCompleteChebyshevSystem I φ :=
  fun k hk ↦ (isRolleChebyshevTower_prefix hI hφ k hk).isChebyshevSystem hI

/-- **Zero-count bound for complete Chebyshev systems**: any nontrivial linear combination of a
prefix of length `k ≤ n` of a complete Chebyshev system on `I` has at most `k - 1` distinct roots
in `I`. -/
theorem zero_card_le_of_isCompleteChebyshevSystem {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ}
    (hφ : IsCompleteChebyshevSystem I φ) {k : ℕ} (hk : k ≤ n) {c : Fin k → ℝ} (hc : c ≠ 0)
    {Z : Finset ℝ} (hZI : (↑Z : Set ℝ) ⊆ I)
    (hZ : ∀ x ∈ Z, ∑ i, c i * φ (Fin.castLE hk i) x = 0) :
    Z.card ≤ k - 1 :=
  hφ k hk c hc Z hZI hZ

private lemma isRolleChebyshevTower_scaled_monomial :
    ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, 0 < a i) →
      IsRolleChebyshevTower Set.univ (fun (i : Fin n) (x : ℝ) ↦ a i * x ^ (i : ℕ))
  | 0, _, _ => trivial
  | m + 1, a, ha => by
    refine ⟨fun i ↦ ((differentiable_pow (i : ℕ)).const_mul (a i)).differentiableOn, ?_, ?_⟩
    · intro x _
      simpa using ha 0
    · let a' : Fin m → ℝ := fun j ↦ a j.succ / a 0 * ((j : ℕ) + 1 : ℝ)
      have ha' : ∀ j : Fin m, 0 < a' j := by
        intro j
        have hpos : (0 : ℝ) < (j : ℕ) + 1 := by positivity
        exact mul_pos (div_pos (ha j.succ) (ha 0)) hpos
      have hfun : (fun j : Fin m ↦
          deriv (fun x : ℝ ↦ (fun i t ↦ a i * t ^ (i : ℕ)) j.succ x /
            (fun i t ↦ a i * t ^ (i : ℕ)) 0 x)) =
          (fun (j : Fin m) (x : ℝ) ↦ a' j * x ^ (j : ℕ)) := by
        ext j x
        have hsimp : (fun t : ℝ ↦ (fun i s ↦ a i * s ^ (i : ℕ)) j.succ t /
            (fun i s ↦ a i * s ^ (i : ℕ)) 0 t) =
            (fun t : ℝ ↦ (a j.succ / a 0) * t ^ ((j : ℕ) + 1)) := by
          ext t
          simp only [Fin.val_succ, Fin.val_zero, pow_zero, mul_one]
          ring
        rw [hsimp]
        have hd : HasDerivAt (fun t : ℝ ↦ (a j.succ / a 0) * t ^ ((j : ℕ) + 1))
            ((a j.succ / a 0) * (((j : ℕ) + 1 : ℕ) * x ^ (j : ℕ))) x :=
          (hasDerivAt_pow ((j : ℕ) + 1) x).const_mul (a j.succ / a 0)
        rw [hd.deriv]
        simp only [Nat.cast_add, Nat.cast_one, a']
        ring
      rw [hfun]
      exact isRolleChebyshevTower_scaled_monomial m a' ha'

/-- The canonical monomial basis `(1, x, x^2, …, x^{n-1})` is a complete Chebyshev system on `ℝ`. -/
theorem isCompleteChebyshevSystem_monomial (n : ℕ) :
    IsCompleteChebyshevSystem Set.univ (fun (i : Fin n) (x : ℝ) ↦ x ^ (i : ℕ)) := by
  have ht := isRolleChebyshevTower_scaled_monomial n (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  simpa using ht.isCompleteChebyshevSystem Set.ordConnected_univ

/-- Multiplying a complete Chebyshev system on `I` by a weight `w` that vanishes nowhere on `I`
preserves complete Chebyshevness on `I`. -/
theorem isCompleteChebyshevSystem_mul_ne_zero {n : ℕ} {I : Set ℝ} {φ : Fin n → ℝ → ℝ}
    {w : ℝ → ℝ} (hφ : IsCompleteChebyshevSystem I φ) (hw : ∀ x ∈ I, w x ≠ 0) :
    IsCompleteChebyshevSystem I (fun i x ↦ w x * φ i x) := by
  intro k hk c hc Z hZI hZ
  refine hφ k hk c hc Z hZI fun x hxZ ↦ ?_
  have hsum := hZ x hxZ
  have hfac : ∑ i : Fin k, c i * (w x * φ (Fin.castLE hk i) x) =
      w x * ∑ i : Fin k, c i * φ (Fin.castLE hk i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfac] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (hw x (hZI hxZ))

/-! ### Parameter-Uniform Asymptotic Expansions in a Scale -/

/-- A function `f ν η` has a *parameter-uniform asymptotic expansion* on `ν ∈ S` as `η → 𝓝[>] 0`
with respect to the scale `(ψ : ℕ → ℝ → ℝ → ℝ)` and coefficients `(c : ℕ → ℝ → ℝ)` if for every
truncation order `N : ℕ`, there exist `C > 0` and `d > 0` independent of `(ν, η)` such that
`|f ν η - ∑ k ∈ Finset.range (N + 1), c k ν * ψ k ν η| ≤ C * |ψ (N + 1) ν η|` for all `ν ∈ S`
and `η ∈ (0, d)`. -/
@[expose] def HasUniformAsymptoticExpansionAt (f : ℝ → ℝ → ℝ) (ψ : ℕ → ℝ → ℝ → ℝ)
    (c : ℕ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ N : ℕ, ∃ C > 0, ∃ d > 0, ∀ ν ∈ S, ∀ η ∈ Set.Ioo (0 : ℝ) d,
    |f ν η - ∑ k ∈ Finset.range (N + 1), c k ν * ψ k ν η| ≤ C * |ψ (N + 1) ν η|

/-- **Uniqueness of asymptotic expansion coefficients**: if `f` admits uniform asymptotic
expansions with coefficients `c₁` and `c₂` at `ν ∈ S`, and the scale satisfies
`ψ (k + 1) ν η =o[𝓝[>] 0] ψ k ν η` with `ψ k ν η ≠ 0` eventually as `η → 𝓝[>] 0`, then
`c₁ k ν = c₂ k ν` for every `k : ℕ`. -/
theorem HasUniformAsymptoticExpansionAt.coeff_eq {f : ℝ → ℝ → ℝ} {ψ : ℕ → ℝ → ℝ → ℝ}
    {c₁ c₂ : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf₁ : HasUniformAsymptoticExpansionAt f ψ c₁ S)
    (hf₂ : HasUniformAsymptoticExpansionAt f ψ c₂ S)
    {ν : ℝ} (hν : ν ∈ S)
    (hscale : ∀ k : ℕ, (fun η ↦ ψ (k + 1) ν η) =o[𝓝[>] 0] (fun η ↦ ψ k ν η))
    (hne : ∀ k : ℕ, ∀ᶠ η in 𝓝[>] 0, ψ k ν η ≠ 0) (k : ℕ) :
    c₁ k ν = c₂ k ν := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hck
    obtain ⟨C₁, hC₁, d₁, hd₁, h1⟩ := hf₁ k
    obtain ⟨C₂, hC₂, d₂, hd₂, h2⟩ := hf₂ k
    have hdiff_pos : 0 < |c₁ k ν - c₂ k ν| := abs_sub_pos.mpr hck
    have hC_pos : 0 < C₁ + C₂ := add_pos hC₁ hC₂
    have hε_pos : 0 < |c₁ k ν - c₂ k ν| / (2 * (C₁ + C₂)) := by positivity
    have ho := (hscale k).bound hε_pos
    have hIoo : ∀ᶠ η in 𝓝[>] 0, η ∈ Set.Ioo (0 : ℝ) (min d₁ d₂) :=
      Ioo_mem_nhdsGT (lt_min hd₁ hd₂)
    obtain ⟨η, hη_Ioo, hη_ne, hη_o⟩ := (hIoo.and ((hne k).and ho)).exists
    have hη₁ : η ∈ Set.Ioo (0 : ℝ) d₁ := ⟨hη_Ioo.1, lt_of_lt_of_le hη_Ioo.2 (min_le_left _ _)⟩
    have hη₂ : η ∈ Set.Ioo (0 : ℝ) d₂ := ⟨hη_Ioo.1, lt_of_lt_of_le hη_Ioo.2 (min_le_right _ _)⟩
    have hprefix : ∑ j ∈ Finset.range k, c₁ j ν * ψ j ν η =
        ∑ j ∈ Finset.range k, c₂ j ν * ψ j ν η :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
    have hterm : (c₂ k ν - c₁ k ν) * ψ k ν η =
        (f ν η - ∑ j ∈ Finset.range (k + 1), c₁ j ν * ψ j ν η) -
          (f ν η - ∑ j ∈ Finset.range (k + 1), c₂ j ν * ψ j ν η) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hprefix]
      ring
    have hbound1 : |(c₁ k ν - c₂ k ν) * ψ k ν η| ≤ (C₁ + C₂) * |ψ (k + 1) ν η| := by
      have habs : |(c₁ k ν - c₂ k ν) * ψ k ν η| = |(c₂ k ν - c₁ k ν) * ψ k ν η| := by
        rw [← abs_neg, ← neg_mul, neg_sub]
      rw [habs, hterm]
      calc
        |(f ν η - ∑ j ∈ Finset.range (k + 1), c₁ j ν * ψ j ν η) -
            (f ν η - ∑ j ∈ Finset.range (k + 1), c₂ j ν * ψ j ν η)|
          ≤ |f ν η - ∑ j ∈ Finset.range (k + 1), c₁ j ν * ψ j ν η| +
              |f ν η - ∑ j ∈ Finset.range (k + 1), c₂ j ν * ψ j ν η| := abs_sub _ _
        _ ≤ C₁ * |ψ (k + 1) ν η| + C₂ * |ψ (k + 1) ν η| :=
              add_le_add (h1 ν hν η hη₁) (h2 ν hν η hη₂)
        _ = (C₁ + C₂) * |ψ (k + 1) ν η| := by ring
    have hbound2 : (C₁ + C₂) * |ψ (k + 1) ν η| ≤ (|c₁ k ν - c₂ k ν| / 2) * |ψ k ν η| := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hη_o
      calc
        (C₁ + C₂) * |ψ (k + 1) ν η|
          ≤ (C₁ + C₂) * ((|c₁ k ν - c₂ k ν| / (2 * (C₁ + C₂))) * |ψ k ν η|) :=
              mul_le_mul_of_nonneg_left hη_o (le_of_lt hC_pos)
        _ = (|c₁ k ν - c₂ k ν| / 2) * |ψ k ν η| := by
              field_simp [ne_of_gt hC_pos]
    rw [abs_mul] at hbound1
    have hψ_pos : 0 < |ψ k ν η| := abs_pos.mpr hη_ne
    nlinarith

/-- Multiplying both `f` and every scale element `ψ k` by an arbitrary weight `M ν η` preserves
`HasUniformAsymptoticExpansionAt` with the exact same coefficients `c k ν`. -/
theorem HasUniformAsymptoticExpansionAt.mul_left {f : ℝ → ℝ → ℝ} {ψ : ℕ → ℝ → ℝ → ℝ}
    {c : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : HasUniformAsymptoticExpansionAt f ψ c S) (M : ℝ → ℝ → ℝ) :
    HasUniformAsymptoticExpansionAt (fun ν η ↦ M ν η * f ν η)
      (fun k ν η ↦ M ν η * ψ k ν η) c S := by
  intro N
  obtain ⟨C, hC, d, hd, hbound⟩ := hf N
  refine ⟨C, hC, d, hd, fun ν hν η hη ↦ ?_⟩
  have hfactor : M ν η * f ν η - ∑ k ∈ Finset.range (N + 1), c k ν * (M ν η * ψ k ν η) =
      M ν η * (f ν η - ∑ k ∈ Finset.range (N + 1), c k ν * ψ k ν η) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, abs_mul, abs_mul]
  calc
    |M ν η| * |f ν η - ∑ k ∈ Finset.range (N + 1), c k ν * ψ k ν η|
      ≤ |M ν η| * (C * |ψ (N + 1) ν η|) :=
          mul_le_mul_of_nonneg_left (hbound ν hν η hη) (abs_nonneg _)
    _ = C * (|M ν η| * |ψ (N + 1) ν η|) := by ring

/-- When `M ν η` is uniformly nonvanishing on `S ×ˢ Ioo 0 d₀`, multiplying by `M` preserves both
the uniform asymptotic expansion and the eventual nonvanishing of the scale. -/
theorem HasUniformAsymptoticExpansionAt.mul_left_nonvanishing {f : ℝ → ℝ → ℝ}
    {ψ : ℕ → ℝ → ℝ → ℝ} {c : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : HasUniformAsymptoticExpansionAt f ψ c S) {M : ℝ → ℝ → ℝ}
    (hM : ∃ d₀ > 0, ∀ ν ∈ S, ∀ η ∈ Set.Ioo (0 : ℝ) d₀, M ν η ≠ 0) :
    HasUniformAsymptoticExpansionAt (fun ν η ↦ M ν η * f ν η)
        (fun k ν η ↦ M ν η * ψ k ν η) c S ∧
      ∀ {ν : ℝ}, ν ∈ S → ∀ {k : ℕ}, (∀ᶠ η in 𝓝[>] 0, ψ k ν η ≠ 0) →
        ∀ᶠ η in 𝓝[>] 0, M ν η * ψ k ν η ≠ 0 := by
  refine ⟨hf.mul_left M, ?_⟩
  intro ν hν k hψ
  obtain ⟨d₀, hd₀, hMne⟩ := hM
  filter_upwards [Ioo_mem_nhdsGT hd₀, hψ] with η hη hψne
  exact mul_ne_zero (hMne ν hν η hη) hψne

/-- **Vanishing-order leading asymptotic**: if `c k ν = 0` for all `k < m` and `c m ν ≠ 0`, and
`ψ (m + 1) ν η =o[𝓝[>] 0] ψ m ν η`, then `f ν η ~[𝓝[>] 0] c m ν * ψ m ν η`. -/
theorem HasUniformAsymptoticExpansionAt.isEquivalent_of_vanishingOrder {f : ℝ → ℝ → ℝ}
    {ψ : ℕ → ℝ → ℝ → ℝ} {c : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : HasUniformAsymptoticExpansionAt f ψ c S) {ν : ℝ} (hν : ν ∈ S) {m : ℕ}
    (hzero : ∀ k < m, c k ν = 0) (hcm : c m ν ≠ 0)
    (hscale : (fun η ↦ ψ (m + 1) ν η) =o[𝓝[>] 0] (fun η ↦ ψ m ν η)) :
    (fun η ↦ f ν η) ~[𝓝[>] 0] (fun η ↦ c m ν * ψ m ν η) := by
  apply Asymptotics.IsLittleO.isEquivalent
  obtain ⟨C, hC, d, hd, hbound⟩ := hf m
  have ho_const : (fun η ↦ C * |ψ (m + 1) ν η|) =o[𝓝[>] 0] (fun η ↦ c m ν * ψ m ν η) := by
    have h1 : (fun η ↦ C * |ψ (m + 1) ν η|) =o[𝓝[>] 0] (fun η ↦ ψ m ν η) :=
      (hscale.norm_left).const_mul_left C
    exact h1.const_mul_right hcm
  refine Asymptotics.IsBigO.trans_isLittleO ?_ ho_const
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with η hη
  have hsum : ∑ k ∈ Finset.range (m + 1), c k ν * ψ k ν η = c m ν * ψ m ν η := by
    rw [Finset.sum_range_succ]
    have hprev : ∑ k ∈ Finset.range m, c k ν * ψ k ν η = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hzero k (Finset.mem_range.mp hk)]
    rw [hprev, zero_add]
  have hb := hbound ν hν η hη
  rw [hsum] at hb
  simpa [Real.norm_eq_abs, abs_of_pos hC] using hb

/-- Under the hypotheses of `HasUniformAsymptoticExpansionAt.isEquivalent_of_vanishingOrder`, if
`ψ m ν η ≠ 0` eventually as `η → 𝓝[>] 0`, then `f ν η ≠ 0` for all sufficiently small `η > 0`. -/
theorem HasUniformAsymptoticExpansionAt.eventually_ne_of_vanishingOrder {f : ℝ → ℝ → ℝ}
    {ψ : ℕ → ℝ → ℝ → ℝ} {c : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : HasUniformAsymptoticExpansionAt f ψ c S) {ν : ℝ} (hν : ν ∈ S) {m : ℕ}
    (hzero : ∀ k < m, c k ν = 0) (hcm : c m ν ≠ 0)
    (hscale : (fun η ↦ ψ (m + 1) ν η) =o[𝓝[>] 0] (fun η ↦ ψ m ν η))
    (hne : ∀ᶠ η in 𝓝[>] 0, ψ m ν η ≠ 0) :
    ∀ᶠ η in 𝓝[>] 0, f ν η ≠ 0 := by
  have heq := hf.isEquivalent_of_vanishingOrder hν hzero hcm hscale
  have hbound := heq.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hne, hbound] with η hψ hb
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  have hsub : |c m ν * ψ m ν η| - |f ν η| ≤ |f ν η - c m ν * ψ m ν η| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  have hpos : 0 < |c m ν * ψ m ν η| := abs_pos.mpr (mul_ne_zero hcm hψ)
  intro hf0
  rw [hf0, zero_sub, abs_neg] at hb
  linarith

/-! ### Écalle–Roussarie Compensators -/

/-- The *Écalle–Roussarie compensator* `ω(x, ν) = (x^{-ν} - 1) / ν` for `ν ≠ 0` and `-log x` at
`ν = 0`. -/
noncomputable def ecalleRoussarieCompensator (x ν : ℝ) : ℝ :=
  if ν = 0 then -Real.log x else (x ^ (-ν) - 1) / ν

/-- Unfolding identity for `ecalleRoussarieCompensator`. -/
theorem ecalleRoussarieCompensator_def :
    ecalleRoussarieCompensator = fun x ν ↦ if ν = 0 then -Real.log x else (x ^ (-ν) - 1) / ν := by
  rfl

/-- At `ν = 0`, the Écalle–Roussarie compensator specializes to `-Real.log x`. -/
@[simp]
theorem ecalleRoussarieCompensator_zero (x : ℝ) :
    ecalleRoussarieCompensator x 0 = -Real.log x := by
  simp [ecalleRoussarieCompensator]

/-- For `ν ≠ 0`, `ecalleRoussarieCompensator x ν = (x ^ (-ν) - 1) / ν`. -/
@[simp]
theorem ecalleRoussarieCompensator_of_ne_zero (x : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    ecalleRoussarieCompensator x ν = (x ^ (-ν) - 1) / ν :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hν h)

/-- The *inverse Écalle–Roussarie compensator* `ω⁻¹(x, ν) = log(1 + ν / x) / ν` for `ν ≠ 0` and
`x⁻¹` at `ν = 0`. -/
noncomputable def inverseCompensator (x ν : ℝ) : ℝ :=
  if ν = 0 then x⁻¹ else Real.log (1 + ν / x) / ν

/-- Unfolding identity for `inverseCompensator`. -/
theorem inverseCompensator_def :
    inverseCompensator = fun x ν ↦ if ν = 0 then x⁻¹ else Real.log (1 + ν / x) / ν := by
  rfl

/-- At `ν = 0`, `inverseCompensator x 0 = x⁻¹`. -/
@[simp]
theorem inverseCompensator_zero (x : ℝ) :
    inverseCompensator x 0 = x⁻¹ := by
  simp [inverseCompensator]

/-- For `ν ≠ 0`, `inverseCompensator x ν = Real.log (1 + ν / x) / ν`. -/
@[simp]
theorem inverseCompensator_of_ne_zero (x : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    inverseCompensator x ν = Real.log (1 + ν / x) / ν :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hν h)

/-- The *square-root compensator* `√(x + ν) - √ν` arising in semi-hyperbolic / saddle-node Dulac
expansions. -/
noncomputable def sqrtCompensator (x ν : ℝ) : ℝ :=
  Real.sqrt (x + ν) - Real.sqrt ν

/-- Unfolding identity for `sqrtCompensator`. -/
theorem sqrtCompensator_def :
    sqrtCompensator = fun x ν ↦ Real.sqrt (x + ν) - Real.sqrt ν := by
  rfl

/-- Pointwise evaluation of `sqrtCompensator`. -/
theorem sqrtCompensator_apply (x ν : ℝ) :
    sqrtCompensator x ν = Real.sqrt (x + ν) - Real.sqrt ν := by
  rfl

/-- At `ν = 0`, `sqrtCompensator x 0 = Real.sqrt x`. -/
@[simp]
theorem sqrtCompensator_zero (x : ℝ) :
    sqrtCompensator x 0 = Real.sqrt x := by
  simp [sqrtCompensator]

/-- The *hyperbolic compensator* `(x + ν)⁻¹` arising as the `x`-derivative of
`Real.log (x + ν)`. -/
noncomputable def hyperbolicCompensator (x ν : ℝ) : ℝ :=
  (x + ν)⁻¹

/-- Unfolding identity for `hyperbolicCompensator`. -/
theorem hyperbolicCompensator_def :
    hyperbolicCompensator = fun x ν ↦ (x + ν)⁻¹ := by
  rfl

/-- Pointwise evaluation of `hyperbolicCompensator`. -/
theorem hyperbolicCompensator_apply (x ν : ℝ) :
    hyperbolicCompensator x ν = (x + ν)⁻¹ := by
  rfl

/-- At `ν = 0`, `hyperbolicCompensator x 0 = x⁻¹`. -/
@[simp]
theorem hyperbolicCompensator_zero (x : ℝ) :
    hyperbolicCompensator x 0 = x⁻¹ := by
  simp [hyperbolicCompensator]

/-- Logarithmic power representation `inverseCompensator x ν = -Real.log ((1 + ν / x) ^ (-1 / ν))`
for `0 < x`, `0 < x + ν`, and `ν ≠ 0`. -/
theorem inverseCompensator_eq_neg_log_rpow {x ν : ℝ} (hx : 0 < x) (hxν : 0 < x + ν) (hν : ν ≠ 0) :
    inverseCompensator x ν = -Real.log ((1 + ν / x) ^ (-1 / ν)) := by
  have h1 : 0 < 1 + ν / x := by
    have : 1 + ν / x = (x + ν) / x := by field_simp [ne_of_gt hx]
    rw [this]
    exact div_pos hxν hx
  rw [inverseCompensator_of_ne_zero x hν, Real.log_rpow h1]
  ring

/-- **Exact inverse identity**: for all `0 < x` and `0 < x + ν` (including `ν = 0`),
`ecalleRoussarieCompensator (Real.exp (-inverseCompensator x ν)) ν = x⁻¹`. -/
theorem ecalleRoussarieCompensator_exp_neg_inverseCompensator {x ν : ℝ} (hx : 0 < x)
    (hxν : 0 < x + ν) :
    ecalleRoussarieCompensator (Real.exp (-inverseCompensator x ν)) ν = x⁻¹ := by
  by_cases hν : ν = 0
  · subst hν
    simp [Real.log_exp]
  · rw [inverseCompensator_of_ne_zero x hν, ecalleRoussarieCompensator_of_ne_zero _ hν]
    have h1 : 0 < 1 + ν / x := by
      have : 1 + ν / x = (x + ν) / x := by field_simp [ne_of_gt hx]
      rw [this]
      exact div_pos hxν hx
    rw [← Real.exp_mul]
    have hexp : -(Real.log (1 + ν / x) / ν) * -ν = Real.log (1 + ν / x) := by
      field_simp [hν]
    rw [hexp, Real.exp_log h1]
    field_simp [hν, ne_of_gt hx]
    ring

private lemma tendsto_nhds_of_tendsto_nhdsWithin_ne {g : ℝ → ℝ} {a : ℝ}
    (hlim : Tendsto g (𝓝[≠] a) (𝓝 (g a))) :
    Tendsto g (𝓝 a) (𝓝 (g a)) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hpunct := hlim ε hε
  rw [eventually_nhdsWithin_iff] at hpunct
  filter_upwards [hpunct] with y hy
  by_cases hya : y = a
  · subst hya
    simpa using hε
  · exact hy hya

/-- Pointwise convergence `ecalleRoussarieCompensator x ν → -Real.log x` as `ν → 0` for `0 < x`. -/
theorem tendsto_ecalleRoussarieCompensator {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν ↦ ecalleRoussarieCompensator x ν) (𝓝 0) (𝓝 (-Real.log x)) := by
  have hderiv : HasDerivAt (fun ν : ℝ ↦ Real.exp (-ν * Real.log x)) (-Real.log x) 0 := by
    have hlin : HasDerivAt (fun ν : ℝ ↦ -ν * Real.log x) (-Real.log x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const (Real.log x)
    simpa using hlin.exp
  have hslope : Tendsto (fun ν : ℝ ↦ (Real.exp (-ν * Real.log x) - 1) / ν) (𝓝[≠] 0)
      (𝓝 (-Real.log x)) := by
    refine hderiv.tendsto_slope_zero.congr fun ν ↦ ?_
    simp [Real.exp_zero]
    ring
  have heq : (fun ν ↦ ecalleRoussarieCompensator x ν) =ᶠ[𝓝[≠] 0]
      (fun ν ↦ (Real.exp (-ν * Real.log x) - 1) / ν) := by
    filter_upwards [self_mem_nhdsWithin] with ν (hν : ν ≠ 0)
    rw [ecalleRoussarieCompensator_of_ne_zero x hν, Real.rpow_def_of_pos hx]
    ring_nf
  have hlim_punct : Tendsto (fun ν ↦ ecalleRoussarieCompensator x ν) (𝓝[≠] 0)
      (𝓝 (ecalleRoussarieCompensator x 0)) := by
    rw [ecalleRoussarieCompensator_zero]
    exact hslope.congr' heq.symm
  rw [← ecalleRoussarieCompensator_zero x]
  exact tendsto_nhds_of_tendsto_nhdsWithin_ne hlim_punct

private lemma abs_exp_sub_one_sub_le (t : ℝ) :
    |Real.exp t - 1 - t| ≤ 3 * t ^ 2 * Real.exp |t| := by
  by_cases ht1 : |t| ≤ 1
  · have hb := Real.exp_bound (x := t) (n := 2) ht1 (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) = 1 + t := by
      simp [Finset.sum_range_succ]
    rw [hsum] at hb
    have hexp : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have hrew : Real.exp t - (1 + t) = Real.exp t - 1 - t := by ring
    rw [hrew, sq_abs] at hb
    have hnum : t ^ 2 * ((2 + 1 : ℕ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ 3 * t ^ 2 := by
      norm_num
      nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg t]
  · push Not at ht1
    have h1_le_sq : 1 ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hexp_ge1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have habs_le_exp : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have hexp_t : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    have htri : |Real.exp t - 1 - t| ≤ Real.exp |t| + 1 + |t| := by
      have h1 : |Real.exp t - 1| ≤ |Real.exp t| + |(1 : ℝ)| := abs_sub (Real.exp t) 1
      rw [abs_one, abs_of_pos (Real.exp_pos t)] at h1
      calc
        |Real.exp t - 1 - t| ≤ |Real.exp t - 1| + |t| := abs_sub _ _
        _ ≤ Real.exp |t| + 1 + |t| := by linarith
    have h3 : Real.exp |t| + 1 + |t| ≤ 3 * Real.exp |t| := by linarith
    have hsq : 3 * Real.exp |t| ≤ 3 * t ^ 2 * Real.exp |t| := by
      nlinarith [Real.exp_pos |t|]
    linarith

/-- Quantitative weighted error bound for `ecalleRoussarieCompensator x ν + Real.log x` on
`x ∈ (0, 1]` and `|ν| ≤ δ / 2`. -/
theorem rpow_mul_abs_ecalleRoussarieCompensator_add_log_le {δ : ℝ} (hδ : 0 < δ)
    {ν : ℝ} (hν : |ν| ≤ δ / 2) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x| ≤ (48 / δ ^ 2) * |ν| := by
  by_cases hν0 : ν = 0
  · subst hν0
    simp
  · rw [ecalleRoussarieCompensator_of_ne_zero x hν0]
    conv_lhs => rhs; rw [Real.rpow_def_of_pos hx.1]
    set u : ℝ := -Real.log x
    have hu_nonneg : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hx.1) hx.2)
    have hlogx : Real.log x = -u := by simp [u]
    have hrew : (Real.exp (Real.log x * -ν) - 1) / ν + Real.log x =
        (Real.exp (ν * u) - 1 - ν * u) / ν := by
      have hmul : Real.log x * -ν = ν * u := by rw [hlogx]; ring
      rw [hmul, hlogx]
      field_simp [hν0]
      ring
    rw [hrew, abs_div]
    have habs_νu : |ν * u| = |ν| * u := by rw [abs_mul, abs_of_nonneg hu_nonneg]
    have hrem : |Real.exp (ν * u) - 1 - ν * u| / |ν| ≤
        3 * |ν| * u ^ 2 * Real.exp (|ν| * u) := by
      have h1 := abs_exp_sub_one_sub_le (ν * u)
      rw [habs_νu, mul_pow, ← sq_abs] at h1
      rw [div_le_iff₀ (abs_pos.mpr hν0)]
      calc
        |Real.exp (ν * u) - 1 - ν * u|
          ≤ 3 * (|ν| ^ 2 * u ^ 2) * Real.exp (|ν| * u) := h1
        _ = 3 * |ν| * u ^ 2 * Real.exp (|ν| * u) * |ν| := by ring
    have hexp1 : Real.exp (|ν| * u) ≤ x ^ (-δ / 2) := by
      rw [Real.rpow_def_of_pos hx.1]
      apply Real.exp_le_exp.mpr
      have : Real.log x * (-δ / 2) = (δ / 2) * u := by rw [hlogx]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hν hu_nonneg
    have hu_bound : u ≤ (4 / δ) * x ^ (-δ / 4) := by
      have hadd : (δ / 4) * u + 1 ≤ Real.exp ((δ / 4) * u) := Real.add_one_le_exp _
      have hexp2 : Real.exp ((δ / 4) * u) = x ^ (-δ / 4) := by
        rw [Real.rpow_def_of_pos hx.1]
        congr 1
        rw [hlogx]
        ring
      rw [hexp2] at hadd
      have hle1 : (δ / 4) * u ≤ x ^ (-δ / 4) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have hu2 : u ^ 2 ≤ (16 / δ ^ 2) * x ^ (-δ / 2) := by
      have hsq := pow_le_pow_left₀ hu_nonneg hu_bound 2
      have hrpow : (x ^ (-δ / 4)) ^ 2 = x ^ (-δ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx.1)]
        congr 1
        norm_num
        ring
      calc
        u ^ 2 ≤ ((4 / δ) * x ^ (-δ / 4)) ^ 2 := hsq
        _ = (16 / δ ^ 2) * (x ^ (-δ / 4)) ^ 2 := by ring
        _ = (16 / δ ^ 2) * x ^ (-δ / 2) := by rw [hrpow]
    have hx_split : x ^ δ * (x ^ (-δ / 2) * x ^ (-δ / 2)) = 1 := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
      have hzero : δ + (-δ / 2 + -δ / 2) = 0 := by ring
      rw [hzero, Real.rpow_zero]
    have hx_pos : 0 ≤ x ^ δ := Real.rpow_nonneg (le_of_lt hx.1) δ
    calc
      x ^ δ * (|Real.exp (ν * u) - 1 - ν * u| / |ν|)
        ≤ x ^ δ * (3 * |ν| * u ^ 2 * Real.exp (|ν| * u)) :=
            mul_le_mul_of_nonneg_left hrem hx_pos
      _ ≤ x ^ δ * (3 * |ν| * ((16 / δ ^ 2) * x ^ (-δ / 2)) * x ^ (-δ / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_pos
            exact mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by positivity)) hexp1
              (Real.exp_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg ν))
                (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hx.1) _)))
      _ = (48 / δ ^ 2) * |ν| * (x ^ δ * (x ^ (-δ / 2) * x ^ (-δ / 2))) := by ring
      _ = (48 / δ ^ 2) * |ν| := by rw [hx_split, mul_one]

/-- Uniform bound on `x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x|` over
`(ν, x) ∈ [-δ/2, δ/2] × (0, 1]`. -/
theorem uniform_bound_rpow_ecalleRoussarieCompensator {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ ν ∈ Set.Icc (-δ / 2) (δ / 2), ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x| ≤ C := by
  refine ⟨24 / δ, by positivity, fun ν hν x hx ↦ ?_⟩
  have habs : |ν| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hν.1], hν.2⟩
  calc
    x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x|
      ≤ (48 / δ ^ 2) * |ν| := rpow_mul_abs_ecalleRoussarieCompensator_add_log_le hδ habs hx
    _ ≤ (48 / δ ^ 2) * (δ / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 24 / δ := by field_simp [ne_of_gt hδ]; norm_num

/-- Uniform convergence `x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x| → 0` as `ν → 0`
uniformly in `x ∈ (0, 1]`. -/
theorem uniform_tendsto_rpow_ecalleRoussarieCompensator {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∃ r > 0, ∀ ν, |ν| < r → ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x| < ε := by
  intro ε hε
  refine ⟨min (δ / 2) (ε * δ ^ 2 / 96), by positivity, fun ν hν x hx ↦ ?_⟩
  have hν1 : |ν| ≤ δ / 2 := le_of_lt (lt_of_lt_of_le hν (min_le_left _ _))
  have hν2 : |ν| < ε * δ ^ 2 / 96 := lt_of_lt_of_le hν (min_le_right _ _)
  calc
    x ^ δ * |ecalleRoussarieCompensator x ν + Real.log x|
      ≤ (48 / δ ^ 2) * |ν| := rpow_mul_abs_ecalleRoussarieCompensator_add_log_le hδ hν1 hx
    _ < (48 / δ ^ 2) * (ε * δ ^ 2 / 96) :=
          mul_lt_mul_of_pos_left hν2 (by positivity)
    _ = ε / 2 := by field_simp [ne_of_gt hδ]; norm_num
    _ < ε := half_lt_self hε

/-- Pointwise convergence `inverseCompensator x ν → x⁻¹` as `ν → 0` for `0 < x`. -/
theorem tendsto_inverseCompensator {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν ↦ inverseCompensator x ν) (𝓝 0) (𝓝 x⁻¹) := by
  have _ := hx.ne'
  have hlin : HasDerivAt (fun ν : ℝ ↦ 1 + ν / x) x⁻¹ 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).div_const x).const_add 1
  have hlog : HasDerivAt (fun ν : ℝ ↦ Real.log (1 + ν / x)) x⁻¹ 0 := by
    have h1 : (1 : ℝ) + 0 / x ≠ 0 := by norm_num
    simpa using hlin.log h1
  have hslope : Tendsto (fun ν : ℝ ↦ Real.log (1 + ν / x) / ν) (𝓝[≠] 0) (𝓝 x⁻¹) := by
    refine hlog.tendsto_slope_zero.congr fun ν ↦ ?_
    simp [Real.log_one]
    ring
  have heq : (fun ν ↦ inverseCompensator x ν) =ᶠ[𝓝[≠] 0]
      (fun ν ↦ Real.log (1 + ν / x) / ν) := by
    filter_upwards [self_mem_nhdsWithin] with ν (hν : ν ≠ 0)
    exact inverseCompensator_of_ne_zero x hν
  have hlim_punct : Tendsto (fun ν ↦ inverseCompensator x ν) (𝓝[≠] 0)
      (𝓝 (inverseCompensator x 0)) := by
    rw [inverseCompensator_zero]
    exact hslope.congr' heq.symm
  rw [← inverseCompensator_zero x]
  exact tendsto_nhds_of_tendsto_nhdsWithin_ne hlim_punct

/-- Uniform quantitative bound `|x ^ (1 + δ) * inverseCompensator x ν - x ^ δ| ≤ ν ^ δ` for
`δ ∈ (0, 1]`, `0 ≤ ν`, and `0 < x`. -/
theorem rpow_mul_inverseCompensator_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    |x ^ (1 + δ) * inverseCompensator x ν - x ^ δ| ≤ ν ^ δ := by
  by_cases hν0 : ν = 0
  · subst hν0
    have h1 : x ^ (1 + δ) * x⁻¹ = x ^ δ := by
      rw [Real.rpow_add hx, Real.rpow_one]
      field_simp [ne_of_gt hx]
    simp [h1, Real.zero_rpow (ne_of_gt hδ0)]
  · have hν_pos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    rw [inverseCompensator_of_ne_zero x hν0]
    set t : ℝ := ν / x
    have ht : 0 < t := div_pos hν_pos hx
    have hlog_upper : Real.log (1 + t) ≤ t := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
    have hlog_lower : t / (1 + t) ≤ Real.log (1 + t) := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
      have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        field_simp [show 1 + t ≠ 0 by linarith]
        ring
      linarith
    have hdiff_eq : x ^ (1 + δ) * (Real.log (1 + ν / x) / ν) - x ^ δ =
        -(x ^ δ * (1 - Real.log (1 + t) / t)) := by
      rw [Real.rpow_add hx, Real.rpow_one]
      have : x * x ^ δ * (Real.log (1 + t) / ν) - x ^ δ =
          -(x ^ δ * (1 - Real.log (1 + t) / (ν / x))) := by
        field_simp [ne_of_gt hx, hν0]
        ring
      simpa [t] using this
    rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx δ)]
    have hnonneg : 0 ≤ 1 - Real.log (1 + t) / t := by
      rw [sub_nonneg, div_le_one ht]
      exact hlog_upper
    have hupper : 1 - Real.log (1 + t) / t ≤ t / (1 + t) := by
      have hdiv : 1 / (1 + t) ≤ Real.log (1 + t) / t := by
        rw [div_le_div_iff₀ (by linarith) ht]
        rw [div_le_iff₀ (by linarith)] at hlog_lower
        linarith
      have hsub : 1 - 1 / (1 + t) = t / (1 + t) := by
        field_simp [show 1 + t ≠ 0 by linarith]
        ring
      linarith
    rw [abs_of_nonneg hnonneg]
    have hx_eq : x = ν / t := by
      dsimp [t]
      field_simp [ne_of_gt hx, hν0]
    have hrpow_x : x ^ δ = ν ^ δ * t ^ (-δ) := by
      rw [hx_eq, Real.div_rpow (le_of_lt hν_pos) (le_of_lt ht), div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt ht)]
    have ht_pow : t ^ (-δ) * (t / (1 + t)) ≤ 1 := by
      have hmul : t ^ (-δ) * t = t ^ (1 - δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1
        ring
      have hle_1t : t ^ (1 - δ) ≤ 1 + t := by
        by_cases ht1 : t ≤ 1
        · calc
            t ^ (1 - δ) ≤ 1 := Real.rpow_le_one (le_of_lt ht) ht1 (by linarith)
            _ ≤ 1 + t := by linarith
        · push Not at ht1
          calc
            t ^ (1 - δ) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
            _ = t := Real.rpow_one t
            _ ≤ 1 + t := by linarith
      calc
        t ^ (-δ) * (t / (1 + t)) = (t ^ (-δ) * t) / (1 + t) := by ring
        _ = t ^ (1 - δ) / (1 + t) := by rw [hmul]
        _ ≤ 1 := (div_le_one (by linarith)).mpr hle_1t
    calc
      x ^ δ * (1 - Real.log (1 + t) / t)
        ≤ x ^ δ * (t / (1 + t)) :=
            mul_le_mul_of_nonneg_left hupper (Real.rpow_nonneg (le_of_lt hx) δ)
      _ = ν ^ δ * (t ^ (-δ) * (t / (1 + t))) := by rw [hrpow_x]; ring
      _ ≤ ν ^ δ * 1 :=
            mul_le_mul_of_nonneg_left ht_pow (Real.rpow_nonneg (le_of_lt hν_pos) δ)
      _ = ν ^ δ := mul_one _

/-- Uniform convergence `x ^ (1 + δ) * inverseCompensator x ν → x ^ δ` on `x > 0` as
`ν → 𝓝[≥] 0` for `δ ∈ (0, 1]`. -/
theorem uniform_tendsto_rpow_inverseCompensator {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ ε > 0, ∃ r > 0, ∀ ν ∈ Set.Ico (0 : ℝ) r, ∀ x > 0,
      |x ^ (1 + δ) * inverseCompensator x ν - x ^ δ| < ε := by
  intro ε hε
  refine ⟨(ε / 2) ^ (1 / δ), Real.rpow_pos_of_pos (half_pos hε) _, fun ν hν x hx ↦ ?_⟩
  calc
    |x ^ (1 + δ) * inverseCompensator x ν - x ^ δ|
      ≤ ν ^ δ := rpow_mul_inverseCompensator_sub_le hδ0 hδ1 hν.1 hx
    _ < ((ε / 2) ^ (1 / δ)) ^ δ :=
          Real.rpow_lt_rpow hν.1 hν.2 hδ0
    _ = ε / 2 := by
          rw [← Real.rpow_mul (le_of_lt (half_pos hε)), one_div_mul_cancel (ne_of_gt hδ0),
            Real.rpow_one]
    _ < ε := half_lt_self hε

/-- Uniform convergence `sqrtCompensator x ν → Real.sqrt x` on `x ≥ 0` as `ν → 𝓝[≥] 0`. -/
theorem uniform_tendsto_sqrtCompensator :
    ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc (0 : ℝ) δ, ∀ x ≥ 0,
      |sqrtCompensator x ν - Real.sqrt x| < ε := by
  intro ε hε
  refine ⟨(ε / 2) ^ 2, by positivity, fun ν hν x hx ↦ ?_⟩
  have h1 : Real.sqrt x ≤ Real.sqrt (x + ν) := Real.sqrt_le_sqrt (by linarith [hν.1])
  have h2 : Real.sqrt (x + ν) ≤ Real.sqrt x + Real.sqrt ν := by
    have hsq1 : Real.sqrt (x + ν) ^ 2 = x + ν := Real.sq_sqrt (by linarith [hν.1])
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hsq3 : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.1
    nlinarith [Real.sqrt_nonneg (x + ν), Real.sqrt_nonneg x, Real.sqrt_nonneg ν]
  have habs : |sqrtCompensator x ν - Real.sqrt x| ≤ Real.sqrt ν := by
    rw [sqrtCompensator_apply, abs_le]
    constructor <;> linarith [Real.sqrt_nonneg ν]
  have hsqrt : Real.sqrt ν ≤ ε / 2 := by
    calc
      Real.sqrt ν ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hν.2
      _ = ε / 2 := Real.sqrt_sq (le_of_lt (half_pos hε))
  linarith [half_lt_self hε]

/-- Explicit quadratic remainder bound for `sqrtCompensator x ν` near `x = 0` when `0 < ν`. -/
theorem abs_sqrtCompensator_sub_linear_le {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : -ν ≤ x) :
    |sqrtCompensator x ν - x / (2 * Real.sqrt ν)| ≤ x ^ 2 / (2 * ν * Real.sqrt ν) := by
  have hxν : 0 ≤ x + ν := by linarith
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsxν : 0 ≤ Real.sqrt (x + ν) := Real.sqrt_nonneg _
  have hsum_pos : 0 < Real.sqrt (x + ν) + Real.sqrt ν := by linarith
  have hsq1 : Real.sqrt (x + ν) ^ 2 = x + ν := Real.sq_sqrt hxν
  have hsq2 : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt (le_of_lt hν)
  have hrat1 : Real.sqrt (x + ν) - Real.sqrt ν = x / (Real.sqrt (x + ν) + Real.sqrt ν) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    nlinarith
  have hrat2 : sqrtCompensator x ν - x / (2 * Real.sqrt ν) =
      -x ^ 2 / (2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν) ^ 2) := by
    rw [sqrtCompensator_apply, hrat1]
    have hdiff : Real.sqrt ν - Real.sqrt (x + ν) =
        -x / (Real.sqrt (x + ν) + Real.sqrt ν) := by
      have : -(x / (Real.sqrt (x + ν) + Real.sqrt ν)) =
          -x / (Real.sqrt (x + ν) + Real.sqrt ν) := by ring
      linarith
    calc
      x / (Real.sqrt (x + ν) + Real.sqrt ν) - x / (2 * Real.sqrt ν)
        = x * (Real.sqrt ν - Real.sqrt (x + ν)) /
            (2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν)) := by
            field_simp [ne_of_gt hsum_pos, ne_of_gt hsν]
            ring
      _ = x * (-x / (Real.sqrt (x + ν) + Real.sqrt ν)) /
            (2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν)) := by rw [hdiff]
      _ = -x ^ 2 / (2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν) ^ 2) := by
            field_simp [ne_of_gt hsum_pos, ne_of_gt hsν]
  have hden_pos : 0 < 2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν) ^ 2 := by positivity
  have hnum_pos : 0 < 2 * ν * Real.sqrt ν := by positivity
  rw [hrat2, abs_div, abs_neg, abs_pow, sq_abs, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left (sq_nonneg x) hnum_pos ?_
  have hge : ν ≤ (Real.sqrt (x + ν) + Real.sqrt ν) ^ 2 := by nlinarith
  calc
    2 * ν * Real.sqrt ν = 2 * Real.sqrt ν * ν := by ring
    _ ≤ 2 * Real.sqrt ν * (Real.sqrt (x + ν) + Real.sqrt ν) ^ 2 :=
          mul_le_mul_of_nonneg_left hge (by positivity)

/-- Small-`x` asymptotic expansion `sqrtCompensator x ν - x / (2 * Real.sqrt ν) = O(x^2)` as
`x → 0` for any fixed `0 < ν`. -/
theorem sqrtCompensator_sub_linear_isBigO {ν : ℝ} (hν : 0 < ν) :
    (fun x ↦ sqrtCompensator x ν - x / (2 * Real.sqrt ν)) =O[𝓝 0] (fun x ↦ x ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (2 * ν * Real.sqrt ν), ?_⟩
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), -ν ≤ x :=
    Ici_mem_nhds (neg_lt_zero.mpr hν)
  filter_upwards [hnhds] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs, one_div_mul_eq_div]
  exact abs_sqrtCompensator_sub_linear_le hν hx

/-- Pointwise convergence `hyperbolicCompensator x ν → x⁻¹` as `ν → 0` for `0 < x`. -/
theorem tendsto_hyperbolicCompensator {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν ↦ hyperbolicCompensator x ν) (𝓝 0) (𝓝 x⁻¹) := by
  have hcont : ContinuousAt (fun ν : ℝ ↦ (x + ν)⁻¹) 0 :=
    (continuousAt_const.add continuousAt_id).inv₀ (by simpa using ne_of_gt hx)
  simpa [hyperbolicCompensator] using hcont.tendsto

/-- First `x`-derivative of `inverseCompensator`: for `0 < x` and `0 ≤ ν`,
`d/dx (inverseCompensator x ν) = -(x⁻¹ * hyperbolicCompensator x ν)`. -/
theorem hasDerivAt_inverseCompensator {x ν : ℝ} (hx : 0 < x) (hν : 0 ≤ ν) :
    HasDerivAt (fun t ↦ inverseCompensator t ν) (-(x⁻¹ * hyperbolicCompensator x ν)) x := by
  by_cases hν0 : ν = 0
  · subst hν0
    have heq : (fun t ↦ inverseCompensator t 0) = (fun t : ℝ ↦ t⁻¹) :=
      funext inverseCompensator_zero
    rw [heq]
    refine (hasDerivAt_inv (ne_of_gt hx)).congr_deriv ?_
    simp only [hyperbolicCompensator_zero, sq]
    ring
  · have heq : (fun t ↦ inverseCompensator t ν) = (fun t ↦ Real.log (1 + ν / t) / ν) :=
      funext fun t ↦ inverseCompensator_of_ne_zero t hν0
    rw [heq]
    have h1 : 1 + ν / x ≠ 0 := by
      have : 0 < 1 + ν / x := by positivity
      exact ne_of_gt this
    have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + ν / t) (-(ν / x ^ 2)) x := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ ν / t) (-ν / x ^ 2) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hx)).const_mul ν
      simpa [neg_div] using hdiv.const_add 1
    refine ((hd_inner.log h1).div_const ν).congr_deriv ?_
    simp only [hyperbolicCompensator_apply]
    field_simp [ne_of_gt hx, hν0, show x + ν ≠ 0 by linarith]

/-! ### Higher-Order Derivatives of Compensators -/

/-- `x`-derivative of powers of the hyperbolic compensator:
`d/dx ((x + ν)⁻ᵏ) = -k * (x + ν)⁻⁽ᵏ⁺¹⁾` for `x + ν ≠ 0`. -/
theorem hasDerivAt_hyperbolicCompensator_pow (k : ℕ) {x ν : ℝ} (hxν : x + ν ≠ 0) :
    HasDerivAt (fun t ↦ hyperbolicCompensator t ν ^ k)
      (-(k : ℝ) * hyperbolicCompensator x ν ^ (k + 1)) x := by
  have hbase : HasDerivAt (fun t ↦ hyperbolicCompensator t ν)
      (-(hyperbolicCompensator x ν ^ 2)) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ t + ν) 1 x := (hasDerivAt_id x).add_const ν
    refine (hadd.inv hxν).congr_deriv ?_
    simp only [hyperbolicCompensator_apply, sq]
    field_simp [hxν]
  refine (hbase.pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hxν]

/-- Closed-form `(k + 1)`-st derivative of `t ↦ Real.log (t + ν)` for `0 < x + ν`. -/
theorem iteratedDeriv_log_add (k : ℕ) {x ν : ℝ} (hxν : 0 < x + ν) :
    iteratedDeriv (k + 1) (fun t ↦ Real.log (t + ν)) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * hyperbolicCompensator x ν ^ (k + 1) := by
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_one]
    have hadd : HasDerivAt (fun t : ℝ ↦ t + ν) 1 x := (hasDerivAt_id x).add_const ν
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t + ν)) (x + ν)⁻¹ x := by
      simpa using hadd.log (ne_of_gt hxν)
    simpa [hyperbolicCompensator] using hd.deriv
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k + 1) (fun t ↦ Real.log (t + ν)) =ᶠ[𝓝 x]
        (fun t ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * hyperbolicCompensator t ν ^ (k + 1)) := by
      have hopen : IsOpen {t : ℝ | 0 < t + ν} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hxν] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_hyperbolicCompensator_pow (k + 1) (ne_of_gt hxν)).const_mul
      ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    rw [hd.deriv]
    simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma hasDerivAt_mvPolynomial_eval_fin2 (Q : MvPolynomial (Fin 2) ℝ)
    {u v : ℝ → ℝ} {u' v' x : ℝ} (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ MvPolynomial.eval ![u t, v t] Q)
      (MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 Q) * u' +
        MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 Q) * v') x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [hasDerivAt_const]
  | add P₁ P₂ ih₁ ih₂ =>
    have hder :
        (MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 P₁) * u' +
          MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 P₁) * v') +
        (MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 P₂) * u' +
          MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 P₂) * v') =
        MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 (P₁ + P₂)) * u' +
          MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 (P₁ + P₂)) * v' := by
      simp only [map_add]
      ring
    convert (ih₁.fun_add ih₂).congr_deriv hder using 1
    ext t
    simp [map_add]
  | mul_X P i ih =>
    fin_cases i
    · have hX0 : HasDerivAt (fun t ↦ MvPolynomial.eval ![u t, v t] (MvPolynomial.X 0)) u' x := by
        simpa using hu
      have hder :
          (MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 P) * u' +
            MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 P) * v') *
            MvPolynomial.eval ![u x, v x] (MvPolynomial.X 0) +
          MvPolynomial.eval ![u x, v x] P * u' =
          MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 0)) * u' +
            MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 (P * MvPolynomial.X 0)) * v' := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X]
        ring
      convert (ih.fun_mul hX0).congr_deriv hder using 1
      · ext t
        simp [map_mul]
      · rfl
    · have hX1 : HasDerivAt (fun t ↦ MvPolynomial.eval ![u t, v t] (MvPolynomial.X 1)) v' x := by
        simpa using hv
      have hder :
          (MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 P) * u' +
            MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 P) * v') *
            MvPolynomial.eval ![u x, v x] (MvPolynomial.X 1) +
          MvPolynomial.eval ![u x, v x] P * v' =
          MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 1)) * u' +
            MvPolynomial.eval ![u x, v x] (MvPolynomial.pderiv 1 (P * MvPolynomial.X 1)) * v' := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X]
        ring
      convert (ih.fun_mul hX1).congr_deriv hder using 1
      · ext t
        simp [map_mul]
      · rfl

/-- **Universal homogeneous polynomial structure of iterated derivatives of `inverseCompensator`**:
for every `k ≥ 1`, there exists a universal (`ν`-independent) homogeneous two-variable polynomial
`P : MvPolynomial (Fin 2) ℝ` of degree `k + 1` such that for all `0 < x` and `0 ≤ ν`,
`iteratedDeriv k (fun t ↦ inverseCompensator t ν) x = MvPolynomial.eval ![x⁻¹, (x + ν)⁻¹] P`. -/
theorem exists_homogPoly_iteratedDeriv_inverseCompensator {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (k + 1) ∧
      ∀ {x ν : ℝ}, 0 < x → 0 ≤ ν →
        iteratedDeriv k (fun t ↦ inverseCompensator t ν) x =
          MvPolynomial.eval ![x⁻¹, hyperbolicCompensator x ν] P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero =>
    refine ⟨-(MvPolynomial.X 0 * MvPolynomial.X 1), ?_, ?_⟩
    · exact ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))).neg
    · intro x ν hx hν
      rw [iteratedDeriv_one, (hasDerivAt_inverseCompensator hx hν).deriv]
      simp
  | succ m ih =>
    obtain ⟨P, hP_hom, hP_eval⟩ := ih (by omega)
    let P' : MvPolynomial (Fin 2) ℝ :=
      -(MvPolynomial.pderiv 0 P * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.pderiv 1 P * MvPolynomial.X 1 ^ 2)
    refine ⟨P', ?_, ?_⟩
    · have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X ℝ 0
      have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X ℝ 1
      have h0 : (MvPolynomial.pderiv 0 P * MvPolynomial.X 0 ^ 2).IsHomogeneous (m + 1 + 1 + 1) := by
        have hp0 := hP_hom.pderiv (i := (0 : Fin 2))
        simpa [Nat.add_sub_cancel] using hp0.mul (hX0.pow 2)
      have h1 : (MvPolynomial.pderiv 1 P * MvPolynomial.X 1 ^ 2).IsHomogeneous (m + 1 + 1 + 1) := by
        have hp1 := hP_hom.pderiv (i := (1 : Fin 2))
        simpa [Nat.add_sub_cancel] using hp1.mul (hX1.pow 2)
      exact (h0.add h1).neg
    · intro x ν hx hν
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (m + 1) (fun t ↦ inverseCompensator t ν) =ᶠ[𝓝 x]
          (fun t ↦ MvPolynomial.eval ![t⁻¹, hyperbolicCompensator t ν] P) := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        exact hP_eval ht hν
      rw [hev.deriv_eq]
      have hu : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x⁻¹ ^ 2)) x := by
        simpa [sq] using hasDerivAt_inv (ne_of_gt hx)
      have hv : HasDerivAt (fun t : ℝ ↦ hyperbolicCompensator t ν)
          (-(hyperbolicCompensator x ν ^ 2)) x := by
        have h1 := hasDerivAt_hyperbolicCompensator_pow 1 (by linarith : x + ν ≠ 0)
        simpa [pow_one] using h1
      have hcomp := hasDerivAt_mvPolynomial_eval_fin2 P hu hv
      rw [hcomp.deriv]
      simp only [P', map_neg, map_add, map_mul, map_pow, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

end Bifurcation
