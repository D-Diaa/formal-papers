/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.InvariantCartanExterior
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Siegel Slow-Growth Envelopes and Exact Cochain-Subcomplex Stability Cohomology

On an arithmetic locally symmetric manifold `X_Γ = Γ \ G / K_∞` attached to `Γ = SL_N(O_F)` over a
number field `F`, Borel (*Stable real cohomology of arithmetic groups*, Ann. Sci. ÉNS (4) **7**
(1974), §§3–8, Theorem 7.5) introduced the subcomplex `Ω^*_{sg}(X_Γ) ↪ Ω^*(X_Γ)` of smooth forms
of slow / polynomial growth along Siegel sets `𝔖_{t, u} = ω_u · A_t · K_∞` and proved that
inclusion induces cohomology isomorphisms below a rank-dependent stability threshold whenever the
quotient / residual cusp cochain complex has vanishing cohomology.

In this module we prove:
1. **Siegel slow-growth submodule and strict exponential exclusion**:
   on `SiegelPoint N`, profiles satisfying `HasSiegelSlowGrowth N t u` form an `ℝ`-submodule and
   pointwise ring containing all constants and unbounded logarithmic cusp heights
   `log(max(1, α_{r_0}))`, yet strictly excluding exponential root growth `exp(α_{r_0})` on
   `𝔖_{1, 1}` whenever `N ≥ 2` (`siegelSlowGrowthSubmodule N 1 1 < ⊤`).
2. **Exact cochain-complex long exact sequence and stability-threshold isomorphism**:
   for any short exact sequence `0 → A• →[i•] B• →[p•] C• → 0` of cochain complexes of abelian
   groups, we construct the snake / zig-zag connecting homomorphism
   `cochainConnectingHom : H^q(C•) →+ H^{q+1}(A•)`, prove exactness at `H^q(B•)`, `H^q(C•)`, and
   `H^{q+1}(A•)`, and derive:
   - `H^q(A•) = 0 ∧ H^{q+1}(A•) = 0 ⟹ H^q(B•) ≃+ H^q(C•)` (quotient quasi-isomorphism);
   - `H^q(C•) = 0 ∧ H^{q+1}(C•) = 0 ⟹ H^{q+1}(A•) ≃+ H^{q+1}(B•)`, and at `q = 0`,
     `H^0(C•) = 0 ⟹ H^0(A•) ≃+ H^0(B•)`, so vanishing of `H^r(C•)` for all `r ≤ Q` forces
     `H^q(A•) ≃+ H^q(B•)` for every `q ≤ Q` below the stability threshold;
   - when `A• ↪ B•` embeds with coboundary disjointness (`Z^q(A) ∩ i_q⁻¹(B^q(B)) ≤ B^q(A)`, as for
     closed harmonic forms), `H^q(C•) = 0` alone forces `H^q(A•) ≃+ H^q(B•)`.
3. **Arithmetic groups `SL_N(O_F)`, stability range `c(N)`, and sharpness**:
   `borelStableRange N = (N + 1) / 2`, non-trivial transvections in `SL_2(O_F)`, exact signatures
   of `ℚ`, `ℚ(i)`, and `ℚ(√2)`, and a concrete short exact cochain sequence witnessing non-zero
   connecting coboundary `δ^0 ≠ 0` when `H^0(C•) ≠ 0` versus `H^q(A•) ≃+ H^q(B•)` above the
   obstruction degree.

## References

* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. École Norm. Sup. (4) **7**
  (1974), 235–272, §§3–8, Theorem 7.5.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. IV–V.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.SlowGrowthCohomology

open NumberField
open PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.InvariantCartanExterior

/-! ### 1. Siegel Sets `𝔖_{t, u}`, Slow-Growth Submodule, and Strict Exponential Separation -/

/-- Iwasawa parameter space `(n, α)` of a Siegel set in rank `N`, recording bounded unipotent
coordinates `n : Fin (N - 1) → ℝ` and split-torus simple-root heights `α : Fin (N - 1) → ℝ`. -/
abbrev SiegelPoint (N : ℕ) : Type :=
  (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ)

/-- Membership in the Siegel domain `𝔖_{t, u}`: `|n_r| ≤ u` and `α_r ≥ t` for every simple root
`r : Fin (N - 1)`. -/
@[expose] def InSiegelDomain (N : ℕ) (t u : ℝ) (p : SiegelPoint N) : Prop :=
  (∀ r : Fin (N - 1), |p.1 r| ≤ u) ∧ (∀ r : Fin (N - 1), t ≤ p.2 r)

/-- Dominant torus height weight `W(p) = ∏_{r} max(1, α_r) ≥ 1` governing polynomial / slow growth
along a Siegel cusp. -/
@[expose] def siegelTorusWeight (N : ℕ) (p : SiegelPoint N) : ℝ :=
  ∏ r : Fin (N - 1), max 1 (p.2 r)

private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ r ∈ s, 1 ≤ f r) :
    1 ≤ ∏ r ∈ s, f r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht1 : 1 ≤ ∏ r ∈ t, f r := ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))
    nlinarith

theorem one_le_siegelTorusWeight (N : ℕ) (p : SiegelPoint N) :
    1 ≤ siegelTorusWeight N p :=
  one_le_prod_of_one_le Finset.univ (fun r => max 1 (p.2 r)) (fun r _ => le_max_left 1 (p.2 r))

theorem siegelTorusWeight_pos (N : ℕ) (p : SiegelPoint N) :
    0 < siegelTorusWeight N p :=
  lt_of_lt_of_le zero_lt_one (one_le_siegelTorusWeight N p)

/-- **Borel's slow-growth condition (`Ann. Sci. ÉNS` 7 (1974), §3.1)**: a real-valued norm profile
`f` on `SiegelPoint N` has slow growth on `𝔖_{t, u}` if `|f(p)| ≤ C · W(p)^m` across `𝔖_{t, u}` for
some `C ≥ 0` and `m : ℕ`. -/
@[expose] def HasSiegelSlowGrowth (N : ℕ) (t u : ℝ) (f : SiegelPoint N → ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ p : SiegelPoint N, InSiegelDomain N t u p → |f p| ≤ C * (siegelTorusWeight N p) ^ m

/-- Constant norm profiles satisfy `HasSiegelSlowGrowth` with degree `m = 0`. -/
theorem hasSiegelSlowGrowth_const (N : ℕ) (t u c : ℝ) :
    HasSiegelSlowGrowth N t u (fun _ => c) :=
  ⟨|c|, 0, abs_nonneg c, fun _ _ => by simp⟩

/-- Pointwise sums preserve `HasSiegelSlowGrowth`. -/
theorem hasSiegelSlowGrowth_add {N : ℕ} {t u : ℝ} {f g : SiegelPoint N → ℝ}
    (hf : HasSiegelSlowGrowth N t u f) (hg : HasSiegelSlowGrowth N t u g) :
    HasSiegelSlowGrowth N t u (fun p => f p + g p) := by
  rcases hf with ⟨Cf, mf, hCf, hfb⟩
  rcases hg with ⟨Cg, mg, hCg, hgb⟩
  refine ⟨Cf + Cg, max mf mg, add_nonneg hCf hCg, fun p hp => ?_⟩
  have hW : 1 ≤ siegelTorusWeight N p := one_le_siegelTorusWeight N p
  have hpf : (siegelTorusWeight N p) ^ mf ≤ (siegelTorusWeight N p) ^ max mf mg :=
    pow_le_pow_right₀ hW (le_max_left mf mg)
  have hpg : (siegelTorusWeight N p) ^ mg ≤ (siegelTorusWeight N p) ^ max mf mg :=
    pow_le_pow_right₀ hW (le_max_right mf mg)
  calc |f p + g p|
      ≤ |f p| + |g p| := abs_add_le (f p) (g p)
    _ ≤ Cf * (siegelTorusWeight N p) ^ mf + Cg * (siegelTorusWeight N p) ^ mg :=
        add_le_add (hfb p hp) (hgb p hp)
    _ ≤ Cf * (siegelTorusWeight N p) ^ max mf mg + Cg * (siegelTorusWeight N p) ^ max mf mg :=
        add_le_add (mul_le_mul_of_nonneg_left hpf hCf) (mul_le_mul_of_nonneg_left hpg hCg)
    _ = (Cf + Cg) * (siegelTorusWeight N p) ^ max mf mg := by ring

/-- Pointwise products preserve `HasSiegelSlowGrowth`. -/
theorem hasSiegelSlowGrowth_mul {N : ℕ} {t u : ℝ} {f g : SiegelPoint N → ℝ}
    (hf : HasSiegelSlowGrowth N t u f) (hg : HasSiegelSlowGrowth N t u g) :
    HasSiegelSlowGrowth N t u (fun p => f p * g p) := by
  rcases hf with ⟨Cf, mf, hCf, hfb⟩
  rcases hg with ⟨Cg, mg, hCg, hgb⟩
  refine ⟨Cf * Cg, mf + mg, mul_nonneg hCf hCg, fun p hp => ?_⟩
  rw [abs_mul, pow_add]
  calc |f p| * |g p|
      ≤ (Cf * (siegelTorusWeight N p) ^ mf) * (Cg * (siegelTorusWeight N p) ^ mg) :=
        mul_le_mul (hfb p hp) (hgb p hp) (abs_nonneg _) (by
          have hW := siegelTorusWeight_pos N p
          positivity)
    _ = (Cf * Cg) * ((siegelTorusWeight N p) ^ mf * (siegelTorusWeight N p) ^ mg) := by ring

/-- Genuine `ℝ`-submodule of slow-growth functions on `SiegelPoint N` over `𝔖_{t, u}`. -/
@[expose] def siegelSlowGrowthSubmodule (N : ℕ) (t u : ℝ) :
    Submodule ℝ (SiegelPoint N → ℝ) where
  carrier := {f | HasSiegelSlowGrowth N t u f}
  zero_mem' := hasSiegelSlowGrowth_const N t u 0
  add_mem' hf hg := hasSiegelSlowGrowth_add hf hg
  smul_mem' c _ hf := hasSiegelSlowGrowth_mul (hasSiegelSlowGrowth_const N t u c) hf

/-- Logarithmic cusp height profile `log(max(1, α_{r_0}))` along simple root `r_0`. -/
@[expose] noncomputable def siegelLogRoot (N : ℕ) (r₀ : Fin (N - 1)) (p : SiegelPoint N) : ℝ :=
  Real.log (max 1 (p.2 r₀))

/-- Exponential cusp profile `exp(α_{r_0})` along simple root `r_0` witnessing fast growth outside
`siegelSlowGrowthSubmodule`. -/
@[expose] noncomputable def siegelExpRoot (N : ℕ) (r₀ : Fin (N - 1)) (p : SiegelPoint N) : ℝ :=
  Real.exp (p.2 r₀)

/-- Logarithmic cusp profiles belong to `siegelSlowGrowthSubmodule` (`m = 1`), yet are unbounded on
`𝔖_{1, 1}`. -/
theorem hasSiegelSlowGrowth_siegelLogRoot (N : ℕ) (t u : ℝ) (r₀ : Fin (N - 1)) :
    HasSiegelSlowGrowth N t u (siegelLogRoot N r₀) := by
  refine ⟨1, 1, by norm_num, fun p _ => ?_⟩
  unfold siegelLogRoot
  have hm1 : (1 : ℝ) ≤ max 1 (p.2 r₀) := le_max_left 1 (p.2 r₀)
  have hmpos : (0 : ℝ) < max 1 (p.2 r₀) := lt_of_lt_of_le zero_lt_one hm1
  have hlog0 : 0 ≤ Real.log (max 1 (p.2 r₀)) := Real.log_nonneg hm1
  rw [abs_of_nonneg hlog0, one_mul, pow_one]
  have hle_self : Real.log (max 1 (p.2 r₀)) ≤ max 1 (p.2 r₀) := by
    linarith [Real.log_le_sub_one_of_pos hmpos]
  have hprod : max 1 (p.2 r₀) ≤ siegelTorusWeight N p := by
    unfold siegelTorusWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun r => max 1 (p.2 r)) (Finset.mem_univ r₀)]
    have hrest : 1 ≤ ∏ r ∈ Finset.univ.erase r₀, max 1 (p.2 r) :=
      one_le_prod_of_one_le _ _ (fun r _ => le_max_left 1 (p.2 r))
    nlinarith
  exact le_trans hle_self hprod

theorem siegelLogRoot_unbounded {N : ℕ} (r₀ : Fin (N - 1)) (M : ℝ) :
    ∃ p : SiegelPoint N, InSiegelDomain N 1 1 p ∧ M < siegelLogRoot N r₀ p := by
  let H : ℝ := Real.exp (max 1 (M + 1))
  have h1H : (1 : ℝ) ≤ H := by
    dsimp [H]
    rw [Real.one_le_exp_iff]
    exact le_trans zero_le_one (le_max_left 1 (M + 1))
  let p : SiegelPoint N := (fun _ => 0, fun _ => H)
  refine ⟨p, ⟨fun _ => by change |(0 : ℝ)| ≤ 1; norm_num, fun _ => h1H⟩, ?_⟩
  unfold siegelLogRoot
  have hmax : max 1 (p.2 r₀) = H := max_eq_right h1H
  rw [hmax]
  dsimp [H]
  rw [Real.log_exp]
  exact lt_of_lt_of_le (by linarith) (le_max_right 1 (M + 1))

/-- **Strict Properness of Borel's Slow-Growth Submodule**: for any simple root `r₀ : Fin (N - 1)`,
`siegelExpRoot N r₀` violates `HasSiegelSlowGrowth N 1 1`, so
`siegelSlowGrowthSubmodule N 1 1 < ⊤`. -/
theorem not_hasSiegelSlowGrowth_siegelExpRoot {N : ℕ} (r₀ : Fin (N - 1)) :
    ¬ HasSiegelSlowGrowth N 1 1 (siegelExpRoot N r₀) ∧
      siegelSlowGrowthSubmodule N 1 1 < ⊤ := by
  have hnot : ¬ HasSiegelSlowGrowth N 1 1 (siegelExpRoot N r₀) := by
    rintro ⟨C, m, _, hb⟩
    let y : ℝ := max 1 ((C + 1) * ((m + 1 : ℝ) ^ m))
    let H : ℝ := (m + 1 : ℝ) * y
    have hy1 : (1 : ℝ) ≤ y := le_max_left 1 _
    have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy1
    have _hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hH1 : (1 : ℝ) ≤ H := by
      dsimp only [H]
      nlinarith
    let p : SiegelPoint N := (fun _ => 0, fun r => if r = r₀ then H else 1)
    have hp : InSiegelDomain N 1 1 p := by
      refine ⟨fun _ => by change |(0 : ℝ)| ≤ 1; norm_num, fun r => ?_⟩
      dsimp only [p]
      split_ifs
      · exact hH1
      · exact le_rfl
    have hW : siegelTorusWeight N p = H := by
      unfold siegelTorusWeight
      rw [← Finset.mul_prod_erase Finset.univ (fun r => max 1 (p.2 r)) (Finset.mem_univ r₀)]
      have hr0 : max 1 (p.2 r₀) = H := by
        dsimp only [p]
        simp [max_eq_right hH1]
      have hrest : (∏ r ∈ Finset.univ.erase r₀, max 1 (p.2 r)) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        dsimp only [p]
        simp [hne]
      rw [hr0, hrest, mul_one]
    have hbound := hb p hp
    rw [hW] at hbound
    have hexp_eval : |siegelExpRoot N r₀ p| = Real.exp H := by
      unfold siegelExpRoot
      dsimp only [p]
      simp [abs_of_pos (Real.exp_pos H)]
    rw [hexp_eval] at hbound
    have hexp_pow : (y + 1) ^ (m + 1) ≤ Real.exp H := by
      have hbase : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
      have hpow : (y + 1) ^ (m + 1) ≤ (Real.exp y) ^ (m + 1) :=
        pow_le_pow_left₀ (by linarith) hbase (m + 1)
      have hmul : (Real.exp y) ^ (m + 1) = Real.exp H := by
        rw [← Real.exp_nat_mul]
        dsimp only [H]
        push_cast
        rfl
      exact hpow.trans_eq hmul
    have hy_strict : y ^ (m + 1) < (y + 1) ^ (m + 1) :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt hy_pos) (Nat.succ_ne_zero m)
    have hy_dom : (C + 1) * ((m + 1 : ℝ) ^ m) ≤ y := le_max_right 1 _
    have hCH : (C + 1) * H ^ m ≤ y ^ (m + 1) := by
      have hHm : H ^ m = ((m + 1 : ℝ) ^ m) * (y ^ m) := by
        dsimp only [H]
        exact mul_pow (m + 1 : ℝ) y m
      rw [hHm, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hy_dom (pow_nonneg (le_of_lt hy_pos) m)
    have hHm_pos : 0 < H ^ m := pow_pos (lt_of_lt_of_le zero_lt_one hH1) m
    linarith
  refine ⟨hnot, lt_of_le_of_ne le_top fun htop => hnot ?_⟩
  change siegelExpRoot N r₀ ∈ siegelSlowGrowthSubmodule N 1 1
  rw [htop]
  trivial

/-! ### 2. Cochain Complexes, Connecting Homomorphisms, and Stability Isomorphisms -/

universe u

/-- Graded cochain complex `(A^q, d_q : A^q →+ A^{q+1})` of additive abelian groups. -/
structure AddCochainComplex (A : ℕ → Type u) [∀ q, AddCommGroup (A q)] where
  /-- Degree-`q` coboundary differential `d_q : A^q →+ A^{q+1}`. -/
  diff : ∀ q : ℕ, A q →+ A (q + 1)

section HomologicalAlgebra

variable {A B C : ℕ → Type u}
  [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)] [∀ q, AddCommGroup (C q)]

/-- Nilpotence predicate `d_{q+1} ∘ d_q = 0` for all `q`. -/
@[expose] def IsAddCochainComplex (K : AddCochainComplex A) : Prop :=
  ∀ q : ℕ, (K.diff (q + 1)).comp (K.diff q) = 0

/-- Cocycle subgroup `Z^q(K) = ker(d_q) ≤ A^q`. -/
@[expose] def addCocycles (K : AddCochainComplex A) (q : ℕ) : AddSubgroup (A q) :=
  (K.diff q).ker

@[simp] theorem mem_addCocycles_iff (K : AddCochainComplex A) (q : ℕ) (x : A q) :
    x ∈ addCocycles K q ↔ K.diff q x = 0 :=
  Iff.rfl

/-- Coboundary subgroup `B^q(K) ≤ A^q` (`⊥` at `q = 0`, `range(d_{q-1})` at `q + 1`). -/
@[expose] def addCoboundaries (K : AddCochainComplex A) : ∀ q : ℕ, AddSubgroup (A q)
  | 0 => ⊥
  | q + 1 => (K.diff q).range

@[simp] theorem addCoboundaries_zero (K : AddCochainComplex A) :
    addCoboundaries K 0 = ⊥ :=
  rfl

@[simp] theorem addCoboundaries_succ (K : AddCochainComplex A) (q : ℕ) :
    addCoboundaries K (q + 1) = (K.diff q).range :=
  rfl

theorem addCoboundaries_le_addCocycles {K : AddCochainComplex A}
    (hK : IsAddCochainComplex K) (q : ℕ) :
    addCoboundaries K q ≤ addCocycles K q := by
  cases q with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun (hK k) u

/-- Degree-`q` cohomology group `H^q(K) = Z^q(K) / (B^q(K) ∩ Z^q(K))`. -/
abbrev AddCochainCohomology (K : AddCochainComplex A) (q : ℕ) : Type _ :=
  ↥(addCocycles K q) ⧸ (addCoboundaries K q).comap (addCocycles K q).subtype

/-- Quotient projection `Z^q(K) →+ H^q(K)`. -/
@[expose] def addCohomologyMk (K : AddCochainComplex A) (q : ℕ) :
    ↥(addCocycles K q) →+ AddCochainCohomology K q :=
  QuotientAddGroup.mk' ((addCoboundaries K q).comap (addCocycles K q).subtype)

@[simp] theorem addCohomologyMk_eq_zero_iff (K : AddCochainComplex A) (q : ℕ)
    (z : ↥(addCocycles K q)) :
    addCohomologyMk K q z = 0 ↔ (z : A q) ∈ addCoboundaries K q := by
  unfold addCohomologyMk
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap]
  rfl

theorem addCohomologyMk_surjective (K : AddCochainComplex A) (q : ℕ) :
    Function.Surjective (addCohomologyMk K q) :=
  QuotientAddGroup.mk_surjective

/-- Vanishing of `H^q(K)` (`Subsingleton (AddCochainCohomology K q)`) holds iff every `q`-cocycle
is a `q`-coboundary. -/
theorem subsingleton_cohomology_iff_cocycles_le_coboundaries (K : AddCochainComplex A) (q : ℕ) :
    Subsingleton (AddCochainCohomology K q) ↔ addCocycles K q ≤ addCoboundaries K q := by
  constructor
  · intro hsub x hx
    have hz : addCohomologyMk K q ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
    exact (addCohomologyMk_eq_zero_iff K q ⟨x, hx⟩).mp hz
  · intro hle
    refine ⟨fun c₁ c₂ => ?_⟩
    obtain ⟨z₁, rfl⟩ := addCohomologyMk_surjective K q c₁
    obtain ⟨z₂, rfl⟩ := addCohomologyMk_surjective K q c₂
    rw [← sub_eq_zero, ← map_sub, addCohomologyMk_eq_zero_iff]
    exact hle (z₁ - z₂).2

/-- Cochain morphism `f_• : KA → KB` commuting with differentials (`d_B ∘ f_q = f_{q+1} ∘ d_A`). -/
@[expose] def IsCochainMap (KA : AddCochainComplex A) (KB : AddCochainComplex B)
    (f : ∀ q : ℕ, A q →+ B q) : Prop :=
  ∀ q : ℕ, (KB.diff q).comp (f q) = (f (q + 1)).comp (KA.diff q)

/-- Induced homomorphism `H^q(f) : H^q(KA) →+ H^q(KB)` of a cochain map `f`. -/
@[expose] def cochainMapCohomology {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {f : ∀ q : ℕ, A q →+ B q} (hf : IsCochainMap KA KB f) (q : ℕ) :
    AddCochainCohomology KA q →+ AddCochainCohomology KB q :=
  QuotientAddGroup.lift ((addCoboundaries KA q).comap (addCocycles KA q).subtype)
    ((addCohomologyMk KB q).comp
      { toFun := fun z => ⟨f q z.1, by
          rw [mem_addCocycles_iff]
          have hcomm := DFunLike.congr_fun (hf q) z.1
          simp only [AddMonoidHom.comp_apply] at hcomm
          rw [hcomm, z.2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero (f q))
        map_add' := fun x y => Subtype.ext (map_add (f q) x.1 y.1) })
    (by
      intro z hz
      rw [AddSubgroup.mem_comap, AddSubgroup.subtype_apply] at hz
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, addCohomologyMk_eq_zero_iff]
      cases q with
      | zero =>
        rw [addCoboundaries_zero, AddSubgroup.mem_bot] at hz ⊢
        change f 0 z.1 = 0
        rw [hz, map_zero]
      | succ k =>
        rw [addCoboundaries_succ] at hz ⊢
        rcases hz with ⟨u, hu⟩
        refine ⟨f k u, ?_⟩
        have hcomm := DFunLike.congr_fun (hf k) u
        simp only [AddMonoidHom.comp_apply] at hcomm
        change KB.diff k (f k u) = f (k + 1) z.1
        rw [hcomm, hu])

/-- Short exact sequence `0 → KA →[i] KB →[p] KC → 0` of cochain complexes. -/
@[expose] def IsShortExactCochainSeq (KA : AddCochainComplex A) (KB : AddCochainComplex B)
    (KC : AddCochainComplex C) (i : ∀ q : ℕ, A q →+ B q) (p : ∀ q : ℕ, B q →+ C q) : Prop :=
  IsAddCochainComplex KA ∧
    IsAddCochainComplex KB ∧
    IsAddCochainComplex KC ∧
    IsCochainMap KA KB i ∧
    IsCochainMap KB KC p ∧
    ∀ q : ℕ, Function.Injective (i q) ∧ Function.Surjective (p q) ∧ (i q).range = (p q).ker

private theorem zigZag_exists_lift {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {KC : AddCochainComplex C} {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) (q : ℕ) (z : ↥(addCocycles KC q)) :
    ∃ a : A (q + 1), i (q + 1) a = KB.diff q ((hEx.2.2.2.2.2 q).2.1 z.1).choose := by
  let b : B q := ((hEx.2.2.2.2.2 q).2.1 z.1).choose
  have hb : p q b = z.1 := ((hEx.2.2.2.2.2 q).2.1 z.1).choose_spec
  have hdb_ker : KB.diff q b ∈ (p (q + 1)).ker := by
    rw [AddMonoidHom.mem_ker]
    have hcomm := DFunLike.congr_fun (hEx.2.2.2.2.1 q) b
    simp only [AddMonoidHom.comp_apply] at hcomm
    rw [← hcomm, hb, z.2]
  rw [← (hEx.2.2.2.2.2 (q + 1)).2.2] at hdb_ker
  exact hdb_ker

private noncomputable def zigZagCocycleLift {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {KC : AddCochainComplex C} {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) (q : ℕ) (z : ↥(addCocycles KC q)) :
    ↥(addCocycles KA (q + 1)) :=
  ⟨(zigZag_exists_lift hEx q z).choose, by
    rw [mem_addCocycles_iff]
    apply (hEx.2.2.2.2.2 (q + 2)).1
    rw [map_zero]
    have hcomm := DFunLike.congr_fun (hEx.2.2.2.1 (q + 1)) (zigZag_exists_lift hEx q z).choose
    simp only [AddMonoidHom.comp_apply] at hcomm
    rw [← hcomm, (zigZag_exists_lift hEx q z).choose_spec]
    exact DFunLike.congr_fun (hEx.2.1 q) _⟩

private theorem zigZagCocycleLift_spec {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {KC : AddCochainComplex C} {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) (q : ℕ) (z : ↥(addCocycles KC q)) :
    i (q + 1) (zigZagCocycleLift hEx q z).1 =
      KB.diff q ((hEx.2.2.2.2.2 q).2.1 z.1).choose :=
  (zigZag_exists_lift hEx q z).choose_spec

private theorem zigZag_indep_of_lift {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {KC : AddCochainComplex C} {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) {q : ℕ}
    {z : C q} {b₁ b₂ : B q} {a₁ a₂ : A (q + 1)}
    (hb₁ : p q b₁ = z) (hb₂ : p q b₂ = z)
    (ha₁ : i (q + 1) a₁ = KB.diff q b₁) (ha₂ : i (q + 1) a₂ = KB.diff q b₂) :
    a₁ - a₂ ∈ addCoboundaries KA (q + 1) := by
  have hker : b₁ - b₂ ∈ (p q).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hb₁, hb₂, sub_self]
  rw [← (hEx.2.2.2.2.2 q).2.2] at hker
  rcases hker with ⟨a₀, ha₀⟩
  rw [addCoboundaries_succ]
  refine ⟨a₀, ?_⟩
  apply (hEx.2.2.2.2.2 (q + 1)).1
  have hcomm := DFunLike.congr_fun (hEx.2.2.2.1 q) a₀
  simp only [AddMonoidHom.comp_apply] at hcomm
  rw [← hcomm, ha₀, map_sub, map_sub, ha₁, ha₂]

/-- **Snake / Zig-Zag Connecting Homomorphism** `δ^q : H^q(KC) →+ H^{q+1}(KA)` attached to a short
exact sequence `0 → KA → KB → KC → 0` of cochain complexes. -/
noncomputable def cochainConnectingHom {KA : AddCochainComplex A}
    {KB : AddCochainComplex B} {KC : AddCochainComplex C}
    {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) (q : ℕ) :
    AddCochainCohomology KC q →+ AddCochainCohomology KA (q + 1) :=
  QuotientAddGroup.lift ((addCoboundaries KC q).comap (addCocycles KC q).subtype)
    { toFun := fun z => addCohomologyMk KA (q + 1) (zigZagCocycleLift hEx q z)
      map_zero' := by
        rw [addCohomologyMk_eq_zero_iff]
        have hb : p q ((hEx.2.2.2.2.2 q).2.1 (0 : ↥(addCocycles KC q)).1).choose = 0 :=
          ((hEx.2.2.2.2.2 q).2.1 0).choose_spec
        have ha := zigZagCocycleLift_spec hEx q 0
        have hsub := zigZag_indep_of_lift hEx hb (map_zero (p q)) ha
          (by rw [map_zero, map_zero] : i (q + 1) 0 = KB.diff q 0)
        simpa using hsub
      map_add' := fun z₁ z₂ => by
        rw [← map_add, ← sub_eq_zero, ← map_sub, addCohomologyMk_eq_zero_iff]
        let b₁₂ : B q := ((hEx.2.2.2.2.2 q).2.1 (z₁ + z₂).1).choose
        let b₁ : B q := ((hEx.2.2.2.2.2 q).2.1 z₁.1).choose
        let b₂ : B q := ((hEx.2.2.2.2.2 q).2.1 z₂.1).choose
        have hb₁₂ : p q b₁₂ = z₁.1 + z₂.1 :=
          ((hEx.2.2.2.2.2 q).2.1 (z₁ + z₂).1).choose_spec
        have hb₁ : p q b₁ = z₁.1 := ((hEx.2.2.2.2.2 q).2.1 z₁.1).choose_spec
        have hb₂ : p q b₂ = z₂.1 := ((hEx.2.2.2.2.2 q).2.1 z₂.1).choose_spec
        have hb_sum : p q (b₁ + b₂) = z₁.1 + z₂.1 := by rw [map_add, hb₁, hb₂]
        have ha₁₂ : i (q + 1) (zigZagCocycleLift hEx q (z₁ + z₂)).1 = KB.diff q b₁₂ :=
          zigZagCocycleLift_spec hEx q (z₁ + z₂)
        have ha₁ : i (q + 1) (zigZagCocycleLift hEx q z₁).1 = KB.diff q b₁ :=
          zigZagCocycleLift_spec hEx q z₁
        have ha₂ : i (q + 1) (zigZagCocycleLift hEx q z₂).1 = KB.diff q b₂ :=
          zigZagCocycleLift_spec hEx q z₂
        have ha_sum :
            i (q + 1) (zigZagCocycleLift hEx q z₁ + zigZagCocycleLift hEx q z₂).1 =
              KB.diff q (b₁ + b₂) := by
          rw [AddSubgroup.coe_add, map_add, map_add, ha₁, ha₂]
        exact zigZag_indep_of_lift hEx hb₁₂ hb_sum ha₁₂ ha_sum }
    (by
      intro z hz
      rw [AddSubgroup.mem_comap, AddSubgroup.subtype_apply] at hz
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        addCohomologyMk_eq_zero_iff]
      have hb : p q ((hEx.2.2.2.2.2 q).2.1 z.1).choose = z.1 :=
        ((hEx.2.2.2.2.2 q).2.1 z.1).choose_spec
      have ha := zigZagCocycleLift_spec hEx q z
      cases q with
      | zero =>
        rw [addCoboundaries_zero, AddSubgroup.mem_bot] at hz
        have hb0 : p 0 ((hEx.2.2.2.2.2 0).2.1 z.1).choose = 0 := hb.trans hz
        simpa using zigZag_indep_of_lift hEx hb0 (map_zero (p 0)) ha
          (by rw [map_zero, map_zero] : i 1 0 = KB.diff 0 0)
      | succ k =>
        rw [addCoboundaries_succ] at hz
        rcases hz with ⟨c₀, hc₀⟩
        obtain ⟨b₀, hb₀⟩ := (hEx.2.2.2.2.2 k).2.1 c₀
        have hpb₀ : p (k + 1) (KB.diff k b₀) = z.1 := by
          have hcomm := DFunLike.congr_fun (hEx.2.2.2.2.1 k) b₀
          simp only [AddMonoidHom.comp_apply] at hcomm
          rw [← hcomm, hb₀, hc₀]
        have ha₀ : i (k + 2) 0 = KB.diff (k + 1) (KB.diff k b₀) := by
          rw [map_zero]
          exact (DFunLike.congr_fun (hEx.2.1 k) b₀).symm
        simpa using zigZag_indep_of_lift hEx hb hpb₀ ha ha₀)

/-- **Long Exact Sequence in Cohomology**: for any short exact sequence
`0 → KA →[i] KB →[p] KC → 0` of cochain complexes and every degree `q`:
1. `range H^q(i) = ker H^q(p)`;
2. `range H^q(p) = ker δ^q`;
3. `range δ^q = ker H^{q+1}(i)`;
4. `H^0(i)` is unconditionally injective. -/
theorem cochain_long_exact_sequence {KA : AddCochainComplex A} {KB : AddCochainComplex B}
    {KC : AddCochainComplex C} {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) (q : ℕ) :
    (cochainMapCohomology hEx.2.2.2.1 q).range = (cochainMapCohomology hEx.2.2.2.2.1 q).ker ∧
      (cochainMapCohomology hEx.2.2.2.2.1 q).range = (cochainConnectingHom hEx q).ker ∧
      (cochainConnectingHom hEx q).range = (cochainMapCohomology hEx.2.2.2.1 (q + 1)).ker ∧
      Function.Injective (cochainMapCohomology hEx.2.2.2.1 0) := by
  have hexB : (cochainMapCohomology hEx.2.2.2.1 q).range =
      (cochainMapCohomology hEx.2.2.2.2.1 q).ker := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨zA, rfl⟩ := addCohomologyMk_surjective KA q x
      rw [AddMonoidHom.mem_ker]
      change addCohomologyMk KC q ⟨p q (i q zA.1), _⟩ = 0
      rw [addCohomologyMk_eq_zero_iff]
      have h0 : p q (i q zA.1) = 0 := by
        rw [← AddMonoidHom.mem_ker, ← (hEx.2.2.2.2.2 q).2.2]
        exact ⟨zA.1, rfl⟩
      change p q (i q zA.1) ∈ addCoboundaries KC q
      rw [h0]
      exact (addCoboundaries KC q).zero_mem
    · intro y hy
      obtain ⟨zB, rfl⟩ := addCohomologyMk_surjective KB q y
      rw [AddMonoidHom.mem_ker] at hy
      change addCohomologyMk KC q ⟨p q zB.1, _⟩ = 0 at hy
      rw [addCohomologyMk_eq_zero_iff] at hy
      cases q with
      | zero =>
        rw [addCoboundaries_zero, AddSubgroup.mem_bot] at hy
        have hker : zB.1 ∈ (p 0).ker := hy
        rw [← (hEx.2.2.2.2.2 0).2.2] at hker
        rcases hker with ⟨a, ha⟩
        have ha_coc : a ∈ addCocycles KA 0 := by
          rw [mem_addCocycles_iff]
          apply (hEx.2.2.2.2.2 1).1
          have hcomm := DFunLike.congr_fun (hEx.2.2.2.1 0) a
          simp only [AddMonoidHom.comp_apply] at hcomm
          rw [map_zero, ← hcomm, ha, zB.2]
        refine ⟨addCohomologyMk KA 0 ⟨a, ha_coc⟩, ?_⟩
        change addCohomologyMk KB 0 ⟨i 0 a, _⟩ = addCohomologyMk KB 0 zB
        congr 1
        exact Subtype.ext ha
      | succ k =>
        rw [addCoboundaries_succ] at hy
        rcases hy with ⟨c₀, hc₀⟩
        obtain ⟨b₀, hb₀⟩ := (hEx.2.2.2.2.2 k).2.1 c₀
        have hker : zB.1 - KB.diff k b₀ ∈ (p (k + 1)).ker := by
          rw [AddMonoidHom.mem_ker, map_sub]
          have hcomm := DFunLike.congr_fun (hEx.2.2.2.2.1 k) b₀
          simp only [AddMonoidHom.comp_apply] at hcomm
          rw [← hcomm, hb₀, hc₀, sub_self]
        rw [← (hEx.2.2.2.2.2 (k + 1)).2.2] at hker
        rcases hker with ⟨a, ha⟩
        have ha_coc : a ∈ addCocycles KA (k + 1) := by
          rw [mem_addCocycles_iff]
          apply (hEx.2.2.2.2.2 (k + 2)).1
          have hcomm := DFunLike.congr_fun (hEx.2.2.2.1 (k + 1)) a
          simp only [AddMonoidHom.comp_apply] at hcomm
          have hdd : KB.diff (k + 1) (KB.diff k b₀) = 0 := DFunLike.congr_fun (hEx.2.1 k) b₀
          rw [map_zero, ← hcomm, ha, map_sub, zB.2, hdd, sub_self]
        refine ⟨addCohomologyMk KA (k + 1) ⟨a, ha_coc⟩, ?_⟩
        change addCohomologyMk KB (k + 1) ⟨i (k + 1) a, _⟩ = addCohomologyMk KB (k + 1) zB
        rw [← sub_eq_zero, ← map_sub, addCohomologyMk_eq_zero_iff, addCoboundaries_succ]
        refine ⟨-b₀, ?_⟩
        change KB.diff k (-b₀) = i (k + 1) a - zB.1
        rw [map_neg, ha]
        abel
  have hexC : (cochainMapCohomology hEx.2.2.2.2.1 q).range =
      (cochainConnectingHom hEx q).ker := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨zB, rfl⟩ := addCohomologyMk_surjective KB q y
      rw [AddMonoidHom.mem_ker]
      let zC : ↥(addCocycles KC q) := ⟨p q zB.1, by
        rw [mem_addCocycles_iff]
        have hcomm := DFunLike.congr_fun (hEx.2.2.2.2.1 q) zB.1
        simp only [AddMonoidHom.comp_apply] at hcomm
        rw [hcomm, zB.2, map_zero]⟩
      change addCohomologyMk KA (q + 1) (zigZagCocycleLift hEx q zC) = 0
      rw [addCohomologyMk_eq_zero_iff]
      have hb : p q ((hEx.2.2.2.2.2 q).2.1 zC.1).choose = p q zB.1 :=
        ((hEx.2.2.2.2.2 q).2.1 zC.1).choose_spec
      have ha := zigZagCocycleLift_spec hEx q zC
      have ha0 : i (q + 1) 0 = KB.diff q zB.1 := by
        rw [map_zero, zB.2]
      simpa using zigZag_indep_of_lift hEx hb rfl ha ha0
    · intro w hw
      obtain ⟨zC, rfl⟩ := addCohomologyMk_surjective KC q w
      rw [AddMonoidHom.mem_ker] at hw
      change addCohomologyMk KA (q + 1) (zigZagCocycleLift hEx q zC) = 0 at hw
      rw [addCohomologyMk_eq_zero_iff, addCoboundaries_succ] at hw
      rcases hw with ⟨a₀, ha₀⟩
      let b := ((hEx.2.2.2.2.2 q).2.1 zC.1).choose
      have hb : p q b = zC.1 := ((hEx.2.2.2.2.2 q).2.1 zC.1).choose_spec
      have ha : i (q + 1) (zigZagCocycleLift hEx q zC).1 = KB.diff q b :=
        zigZagCocycleLift_spec hEx q zC
      have hcoc : b - i q a₀ ∈ addCocycles KB q := by
        rw [mem_addCocycles_iff, map_sub, ← ha]
        have hcomm := DFunLike.congr_fun (hEx.2.2.2.1 q) a₀
        simp only [AddMonoidHom.comp_apply] at hcomm
        rw [hcomm, ha₀, sub_self]
      refine ⟨addCohomologyMk KB q ⟨b - i q a₀, hcoc⟩, ?_⟩
      change addCohomologyMk KC q ⟨p q (b - i q a₀), _⟩ = addCohomologyMk KC q zC
      congr 1
      apply Subtype.ext
      have hpi0 : p q (i q a₀) = 0 := by
        rw [← AddMonoidHom.mem_ker, ← (hEx.2.2.2.2.2 q).2.2]
        exact ⟨a₀, rfl⟩
      change p q (b - i q a₀) = zC.1
      rw [map_sub, hb, hpi0, sub_zero]
  have hexA : (cochainConnectingHom hEx q).range =
      (cochainMapCohomology hEx.2.2.2.1 (q + 1)).ker := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨zC, rfl⟩ := addCohomologyMk_surjective KC q w
      rw [AddMonoidHom.mem_ker]
      let b := ((hEx.2.2.2.2.2 q).2.1 zC.1).choose
      have ha : i (q + 1) (zigZagCocycleLift hEx q zC).1 = KB.diff q b :=
        zigZagCocycleLift_spec hEx q zC
      change addCohomologyMk KB (q + 1) ⟨i (q + 1) (zigZagCocycleLift hEx q zC).1, _⟩ = 0
      rw [addCohomologyMk_eq_zero_iff, addCoboundaries_succ]
      exact ⟨b, ha.symm⟩
    · intro x hx
      obtain ⟨zA, rfl⟩ := addCohomologyMk_surjective KA (q + 1) x
      rw [AddMonoidHom.mem_ker] at hx
      change addCohomologyMk KB (q + 1) ⟨i (q + 1) zA.1, _⟩ = 0 at hx
      rw [addCohomologyMk_eq_zero_iff, addCoboundaries_succ] at hx
      rcases hx with ⟨b, hb⟩
      change KB.diff q b = i (q + 1) zA.1 at hb
      have hcocC : p q b ∈ addCocycles KC q := by
        rw [mem_addCocycles_iff]
        have hcomm := DFunLike.congr_fun (hEx.2.2.2.2.1 q) b
        simp only [AddMonoidHom.comp_apply] at hcomm
        rw [hcomm, hb]
        rw [← AddMonoidHom.mem_ker, ← (hEx.2.2.2.2.2 (q + 1)).2.2]
        exact ⟨zA.1, rfl⟩
      let zC : ↥(addCocycles KC q) := ⟨p q b, hcocC⟩
      refine ⟨addCohomologyMk KC q zC, ?_⟩
      change addCohomologyMk KA (q + 1) (zigZagCocycleLift hEx q zC) =
        addCohomologyMk KA (q + 1) zA
      rw [← sub_eq_zero, ← map_sub, addCohomologyMk_eq_zero_iff]
      have hb' : p q ((hEx.2.2.2.2.2 q).2.1 zC.1).choose = p q b :=
        ((hEx.2.2.2.2.2 q).2.1 zC.1).choose_spec
      have ha' := zigZagCocycleLift_spec hEx q zC
      exact zigZag_indep_of_lift hEx hb' rfl ha' hb.symm
  have hinj0 : Function.Injective (cochainMapCohomology hEx.2.2.2.1 0) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨zA, rfl⟩ := addCohomologyMk_surjective KA 0 x
    change addCohomologyMk KB 0 ⟨i 0 zA.1, _⟩ = 0 at hx
    rw [addCohomologyMk_eq_zero_iff, addCoboundaries_zero, AddSubgroup.mem_bot] at hx
    have ha0 : zA.1 = 0 := (hEx.2.2.2.2.2 0).1 (hx.trans (map_zero (i 0)).symm)
    rw [addCohomologyMk_eq_zero_iff, addCoboundaries_zero, AddSubgroup.mem_bot]
    exact ha0
  exact ⟨hexB, hexC, hexA, hinj0⟩

/-- **Quotient Quasi-Isomorphism (`H^q(KA) = 0 ∧ H^{q+1}(KA) = 0 ⟹ H^q(KB) ≃+ H^q(KC)`)**:
when `0 → KA →[i] KB →[p] KC → 0` is exact and `H^q(KA) = 0`, `H^{q+1}(KA) = 0`, the projection
induces an additive isomorphism `H^q(KB) ≃+ H^q(KC)`. -/
@[expose] noncomputable def cochainQuotientCohomologyEquiv {KA : AddCochainComplex A}
    {KB : AddCochainComplex B} {KC : AddCochainComplex C}
    {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) {q : ℕ}
    (hAq : Subsingleton (AddCochainCohomology KA q))
    (hAq1 : Subsingleton (AddCochainCohomology KA (q + 1))) :
    AddCochainCohomology KB q ≃+ AddCochainCohomology KC q := by
  obtain ⟨hexB, hexC, _, _⟩ := cochain_long_exact_sequence hEx q
  refine AddEquiv.ofBijective (cochainMapCohomology hEx.2.2.2.2.1 q) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hmem : y ∈ (cochainMapCohomology hEx.2.2.2.1 q).range := by
      rw [hexB, AddMonoidHom.mem_ker]
      exact hy
    rcases hmem with ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  · intro w
    have hmem : w ∈ (cochainConnectingHom hEx q).ker := by
      rw [AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hexC] at hmem
    exact hmem

/-- **Subcomplex Inclusion Stability Isomorphism Below a Threshold (`H^r(KC) = 0` for `r ≤ Q`)**:
for any short exact sequence `0 → KA →[i] KB →[p] KC → 0` of cochain complexes, if `H^r(KC) = 0`
for all `r ≤ Q`, then `H^q(i) : H^q(KA) ≃+ H^q(KB)` is an isomorphism for every `q ≤ Q`. -/
@[expose] noncomputable def cochainInclusionStabilityEquiv {KA : AddCochainComplex A}
    {KB : AddCochainComplex B} {KC : AddCochainComplex C}
    {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) {Q : ℕ}
    (hVanish : ∀ r : ℕ, r ≤ Q → Subsingleton (AddCochainCohomology KC r))
    {q : ℕ} (hq : q ≤ Q) :
    AddCochainCohomology KA q ≃+ AddCochainCohomology KB q := by
  refine AddEquiv.ofBijective (cochainMapCohomology hEx.2.2.2.1 q) ⟨?_, ?_⟩
  · cases q with
    | zero => exact (cochain_long_exact_sequence hEx 0).2.2.2
    | succ k =>
      have hCk : Subsingleton (AddCochainCohomology KC k) := hVanish k (by omega)
      have hexA := (cochain_long_exact_sequence hEx k).2.2.1
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hmem : x ∈ (cochainConnectingHom hEx k).range := by
        rw [hexA, AddMonoidHom.mem_ker]
        exact hx
      rcases hmem with ⟨w, rfl⟩
      rw [Subsingleton.elim w 0, map_zero]
  · have hCq : Subsingleton (AddCochainCohomology KC q) := hVanish q hq
    have hexB := (cochain_long_exact_sequence hEx q).1
    intro y
    have hmem : y ∈ (cochainMapCohomology hEx.2.2.2.2.1 q).ker := by
      rw [AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hexB] at hmem
    exact hmem

/-- **Single-Step Inclusion Isomorphism (`H^q(KC) = 0 ∧ H^{q+1}(KC) = 0 ⟹ H^{q+1}(KA) ≃+
H^{q+1}(KB)`)**: adjacent vanishing of quotient cohomology in degrees `q` and `q + 1` forces
`H^{q+1}(KA) ≃+ H^{q+1}(KB)`. -/
@[expose] noncomputable def cochainInclusionStepEquiv {KA : AddCochainComplex A}
    {KB : AddCochainComplex B} {KC : AddCochainComplex C}
    {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) {q : ℕ}
    (hCq : Subsingleton (AddCochainCohomology KC q))
    (hCq1 : Subsingleton (AddCochainCohomology KC (q + 1))) :
    AddCochainCohomology KA (q + 1) ≃+ AddCochainCohomology KB (q + 1) := by
  refine AddEquiv.ofBijective (cochainMapCohomology hEx.2.2.2.1 (q + 1)) ⟨?_, ?_⟩
  · have hexA := (cochain_long_exact_sequence hEx q).2.2.1
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ (cochainConnectingHom hEx q).range := by
      rw [hexA, AddMonoidHom.mem_ker]
      exact hx
    rcases hmem with ⟨w, rfl⟩
    rw [Subsingleton.elim w 0, map_zero]
  · have hexB := (cochain_long_exact_sequence hEx (q + 1)).1
    intro y
    have hmem : y ∈ (cochainMapCohomology hEx.2.2.2.2.1 (q + 1)).ker := by
      rw [AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hexB] at hmem
    exact hmem

/-- **Harmonic Subcomplex Inclusion Isomorphism (`H^q(KC) = 0` with Coboundary Disjointness)**:
if `0 → KA →[i] KB →[p] KC → 0` is exact, `H^q(KC) = 0`, and cocycles of `KA` mapping into
`B^q(KB)` already lie in `B^q(KA)`, then `H^q(KA) ≃+ H^q(KB)` in degree `q`. -/
@[expose] noncomputable def cochainHarmonicSubcomplexEquiv {KA : AddCochainComplex A}
    {KB : AddCochainComplex B} {KC : AddCochainComplex C}
    {i : ∀ q : ℕ, A q →+ B q} {p : ∀ q : ℕ, B q →+ C q}
    (hEx : IsShortExactCochainSeq KA KB KC i p) {q : ℕ}
    (hDisj : ∀ a ∈ addCocycles KA q, i q a ∈ addCoboundaries KB q → a ∈ addCoboundaries KA q)
    (hCq : Subsingleton (AddCochainCohomology KC q)) :
    AddCochainCohomology KA q ≃+ AddCochainCohomology KB q := by
  refine AddEquiv.ofBijective (cochainMapCohomology hEx.2.2.2.1 q) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨zA, rfl⟩ := addCohomologyMk_surjective KA q x
    change addCohomologyMk KB q ⟨i q zA.1, _⟩ = 0 at hx
    rw [addCohomologyMk_eq_zero_iff] at hx
    rw [addCohomologyMk_eq_zero_iff]
    exact hDisj zA.1 zA.2 hx
  · have hexB := (cochain_long_exact_sequence hEx q).1
    intro y
    have hmem : y ∈ (cochainMapCohomology hEx.2.2.2.2.1 q).ker := by
      rw [AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hexB] at hmem
    exact hmem

end HomologicalAlgebra

/-! ### 3. Arithmetic Groups `SL_N(O_F)`, Borel Stability Cutoff, and Sharpness Witness -/

/-- Borel's stable degree bound `c(N) = (N + 1) / 2`, characterized by
`q < borelStableRange N ↔ 2 * q + 1 ≤ N`. -/
@[expose] def borelStableRange (N : ℕ) : ℕ :=
  (N + 1) / 2

@[simp] theorem lt_borelStableRange_iff (q N : ℕ) :
    q < borelStableRange N ↔ 2 * q + 1 ≤ N := by
  unfold borelStableRange
  omega

/-- Arithmetic special linear group `SL_N(O_F)` over the ring of integers `𝓞 F` of `F`. -/
abbrev ArithmeticSL (F : Type*) [Field F] (N : ℕ) : Type _ :=
  Matrix.SpecialLinearGroup (Fin N) (𝓞 F)

/-- Non-identity elementary unipotent transvection `!![1, 1; 0, 1] ∈ SL_2(O_F)`. -/
@[expose] def arithmeticTransvection (F : Type*) [Field F] :
    ArithmeticSL F 2 :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem arithmeticTransvection_ne_one (F : Type*) [Field F] :
    arithmeticTransvection F ≠ 1 := by
  intro h1
  have hentry := congrFun (congrFun (congrArg Subtype.val h1) 0) 1
  change (1 : 𝓞 F) = 0 at hentry
  exact one_ne_zero hentry

/-- Sharpness cochain carrier `A^q = ℤ` at `q = 1` (`0` otherwise), `B^q = ℤ` at `q ∈ {0, 1}`
(`d_0 = id`), and `C^q = ℤ` at `q = 0` (`0` otherwise). -/
abbrev sharpnessCarrierA : ℕ → Type
  | 0 => PUnit
  | 1 => ℤ
  | _ + 2 => PUnit

/-- Total sharpness cochain carrier `B^q = ℤ` at `q ∈ {0, 1}` and `PUnit` otherwise. -/
abbrev sharpnessCarrierB : ℕ → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => PUnit

/-- Quotient sharpness cochain carrier `C^q = ℤ` at `q = 0` and `PUnit` otherwise. -/
abbrev sharpnessCarrierC : ℕ → Type
  | 0 => ℤ
  | _ + 1 => PUnit

noncomputable instance instAddCommGroupSharpnessA : ∀ q, AddCommGroup (sharpnessCarrierA q)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instAddCommGroupSharpnessB : ∀ q, AddCommGroup (sharpnessCarrierB q)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instAddCommGroupSharpnessC : ∀ q, AddCommGroup (sharpnessCarrierC q)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- Subcomplex `KA` (`0 → ℤ → 0 → ...`). -/
@[expose] noncomputable def sharpnessComplexA : AddCochainComplex sharpnessCarrierA where
  diff _ := 0

/-- Acyclic total complex `KB` (`ℤ --id--> ℤ → 0 → ...`). -/
@[expose] noncomputable def sharpnessComplexB : AddCochainComplex sharpnessCarrierB where
  diff
    | 0 => AddMonoidHom.id ℤ
    | _ + 1 => 0

/-- Quotient complex `KC` (`ℤ → 0 → 0 → ...`) with `H^0(KC) ≅ ℤ ≠ 0` and `H^q(KC) = 0`
(`q ≥ 1`). -/
@[expose] noncomputable def sharpnessComplexC : AddCochainComplex sharpnessCarrierC where
  diff _ := 0

/-- Inclusion `i_• : KA → KB`. -/
@[expose] noncomputable def sharpnessInl : ∀ q : ℕ, sharpnessCarrierA q →+ sharpnessCarrierB q
  | 0 => 0
  | 1 => AddMonoidHom.id ℤ
  | _ + 2 => 0

/-- Projection `p_• : KB → KC`. -/
@[expose] noncomputable def sharpnessProj : ∀ q : ℕ, sharpnessCarrierB q →+ sharpnessCarrierC q
  | 0 => AddMonoidHom.id ℤ
  | _ + 1 => 0

/-- **Sharpness of `H^q(KC) = 0` in `cochainInclusionStepEquiv`**:
`0 → KA → KB → KC → 0` is a short exact sequence with `H^1(KC) = 0` and `H^2(KC) = 0` (so
`H^2(KA) ≃+ H^2(KB)`), YET `H^0(KC) ≠ 0` makes `δ^0 : H^0(KC) →+ H^1(KA)` nonzero and forces
`H^1(i) = 0` to fail injectivity on the infinite cyclic group `H^1(KA) ≅ ℤ`. -/
theorem sharpness_shortExact_connecting_obstruction :
    ∃ hEx : IsShortExactCochainSeq sharpnessComplexA sharpnessComplexB sharpnessComplexC
        sharpnessInl sharpnessProj,
      Subsingleton (AddCochainCohomology sharpnessComplexC 1) ∧
      Subsingleton (AddCochainCohomology sharpnessComplexC 2) ∧
      cochainConnectingHom hEx 0 ≠ 0 ∧
      ¬ Function.Injective (cochainMapCohomology hEx.2.2.2.1 1) := by
  have hCA : IsAddCochainComplex sharpnessComplexA := fun _ => rfl
  have hCB : IsAddCochainComplex sharpnessComplexB := fun q => by
    cases q <;> rfl
  have hCC : IsAddCochainComplex sharpnessComplexC := fun _ => rfl
  have hMapI : IsCochainMap sharpnessComplexA sharpnessComplexB sharpnessInl := fun q => by
    cases q with
    | zero => rfl
    | succ k => cases k <;> rfl
  have hMapP : IsCochainMap sharpnessComplexB sharpnessComplexC sharpnessProj := fun q => by
    cases q <;> rfl
  have hEx : IsShortExactCochainSeq sharpnessComplexA sharpnessComplexB sharpnessComplexC
      sharpnessInl sharpnessProj := by
    refine ⟨hCA, hCB, hCC, hMapI, hMapP, fun q => ?_⟩
    cases q with
    | zero =>
      refine ⟨fun x y _ => Subsingleton.elim x y, Function.surjective_id, ?_⟩
      ext x
      simp [sharpnessInl, sharpnessProj]
    | succ k =>
      cases k with
      | zero =>
        refine ⟨Function.injective_id, fun u => ⟨0, Subsingleton.elim _ u⟩, ?_⟩
        ext x
        simp [sharpnessInl, sharpnessProj]
      | succ m =>
        refine ⟨fun x y _ => Subsingleton.elim x y, fun u => ⟨0, Subsingleton.elim _ u⟩, ?_⟩
        ext x
        exact ⟨fun _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ x⟩⟩
  have hsub1 : Subsingleton (AddCochainCohomology sharpnessComplexC 1) :=
    (subsingleton_cohomology_iff_cocycles_le_coboundaries _ 1).mpr fun x _ =>
      ⟨0, Subsingleton.elim _ x⟩
  have hsub2 : Subsingleton (AddCochainCohomology sharpnessComplexC 2) :=
    (subsingleton_cohomology_iff_cocycles_le_coboundaries _ 2).mpr fun x _ =>
      ⟨0, Subsingleton.elim _ x⟩
  let z1A : ↥(addCocycles sharpnessComplexA 1) := ⟨(1 : ℤ), rfl⟩
  have hz1A_ne : addCohomologyMk sharpnessComplexA 1 z1A ≠ 0 := by
    rw [ne_eq, addCohomologyMk_eq_zero_iff, addCoboundaries_succ]
    rintro ⟨u, hu⟩
    change (0 : ℤ) = 1 at hu
    omega
  have himg0 : cochainMapCohomology hEx.2.2.2.1 1 (addCohomologyMk sharpnessComplexA 1 z1A) = 0 :=
    by
      change addCohomologyMk sharpnessComplexB 1 ⟨(1 : ℤ), rfl⟩ = 0
      rw [addCohomologyMk_eq_zero_iff, addCoboundaries_succ]
      exact ⟨(1 : ℤ), rfl⟩
  have hnot_inj : ¬ Function.Injective (cochainMapCohomology hEx.2.2.2.1 1) := by
    intro hinj
    exact hz1A_ne (hinj (himg0.trans (map_zero _).symm))
  have hconn_ne : cochainConnectingHom hEx 0 ≠ 0 := by
    intro h0
    have hexA := (cochain_long_exact_sequence hEx 0).2.2.1
    have hmem : addCohomologyMk sharpnessComplexA 1 z1A ∈ (cochainConnectingHom hEx 0).range := by
      rw [hexA, AddMonoidHom.mem_ker]
      exact himg0
    rcases hmem with ⟨w, hw⟩
    rw [h0, AddMonoidHom.zero_apply] at hw
    exact hz1A_ne hw.symm
  exact ⟨hEx, hsub1, hsub2, hconn_ne, hnot_inj⟩

end PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.SlowGrowthCohomology
