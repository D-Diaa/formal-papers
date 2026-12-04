/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for $p$-Adic $L$-Functions: Teichmüller Lift, $\log_p$, and $B_{n, \chi}$

Textbook analytic and arithmetic foundations for Kubota–Leopoldt $p$-adic Dirichlet
$L$-functions and Iwasawa theory at an odd prime $p$, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Teichmüller Lift, Diamond Projection, $p$-Adic Powers, and $\log_p$**: Hensel lift
   $\omega_p : \mathbb{Z}_p \to \mathbb{Z}_p$ (`klTeichmuller`) and its `DirichletCharacter`
   packaging `klTeichmullerDirichlet`, diamond projection $\langle x \rangle \in 1 + p\mathbb{Z}_p$
   (`klDiamond`), Mahler-binomial exponentiation $u^s$ (`klPadicPow`) with Lipschitz bound
   $\|u^{s_1} - u^{s_2}\|_p \le p^{-1}\|s_1 - s_2\|_p$, the $p$-adic logarithm $\log_p$
   (`klPadicLogUnit`, `klPadicLog`) with exact valuation $\|\log_p(u)\|_p = \|u - 1\|_p$, and the
   Iwasawa coordinate $\gamma(x) \in \mathbb{Z}_p$ (`klIwasawaCoord`) satisfying
   $\langle x \rangle = (1 + p)^{\gamma(x)}$.
2. **Generalized Bernoulli Numbers and Euler-Factor Removal**: Raabe multiplication
   $m^k \sum_{j = 0}^{m - 1} B_k((x + j)/m) = m B_k(x)$ (`klBernoulli_raabe`), generalized
   Bernoulli numbers $B_{n, \chi}$ (`klGenBernoulli`), exact link to $\zeta(1 - n)$ at modulus
   $1$ (`klGenBernoulli_modOne_and_zeta`), parity vanishing (`klGenBernoulli_eq_zero_of_parity`),
   and prime-power level-change Euler-factor removal (`klGenBernoulli_changeLevel_prime_pow`),
   plus the Faulhaber $p$-adic bound $\|B_m\|_p \le p$ (`klBernoulli_norm_le_p`) and the
   pole-limit congruence $\|B_{(p - 1) p^k} - (1 - 1/p)\|_p \le p^{-k}$
   (`klBernoulli_tendsto_one_sub_inv_p`).

## References

* K. Iwasawa, *Lectures on $p$-Adic $L$-Functions*, Annals of Mathematics Studies **74**,
  Princeton University Press, 1972.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 4 and 5.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Shared Ultrametric and Finset Helpers -/

section Helpers

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) (f : ι → α → E) (g : ι → E)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private lemma ultra_tsum_tendsto {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] {l : Filter α} (f : ℕ → α → E) (g : ℕ → E) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hb_anti : Antitone b)
    (hfb : ∀ k x, ‖f k x‖ ≤ b k) (hgb : ∀ k, ‖g k‖ ≤ b k)
    (hlim : ∀ k, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun x ↦ ∑' k, f k x) l (𝓝 (∑' k, g k)) := by
  have hsg : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hgb hb
  have hsf : ∀ x, Summable (fun k ↦ f k x) := fun x ↦
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hfb k x) hb
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) ε hε
  have hbN : b N < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg (g N)).trans (hgb N))] at h
  filter_upwards
    [Metric.tendsto_nhds.mp (tendsto_sum_finset (range N) f g fun k _ ↦ hlim k) ε hε] with x hx
  rw [dist_eq_norm] at hx ⊢
  rw [← (hsf x).sum_add_tsum_nat_add N, ← hsg.sum_add_tsum_nat_add N]
  have hre : (∑ k ∈ range N, f k x + ∑' k, f (k + N) x) -
      (∑ k ∈ range N, g k + ∑' k, g (k + N)) =
      (∑ k ∈ range N, f k x - ∑ k ∈ range N, g k) +
      ((∑' k, f (k + N) x) - ∑' k, g (k + N)) := by abel
  rw [hre]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx
    ((ultra_sub_le _ _).trans_lt (max_lt ?_ ?_)))
  · exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦
      (hfb (k + N) x).trans (hb_anti (Nat.le_add_left N k))).trans_lt hbN
  · exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦
      (hgb (k + N)).trans (hb_anti (Nat.le_add_left N k))).trans_lt hbN

private lemma sum_range_mul_eq_double {M : Type*} [AddCommMonoid M] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → M) :
    ∑ a ∈ range (d * m), f a = ∑ b ∈ range d, ∑ j ∈ range m, f (b + d * j) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun x _ ↦ x.1 + d * x.2)
    (fun x hx ↦ by
      simp only [mem_product, mem_range] at hx ⊢
      calc x.1 + d * x.2 < d + d * x.2 := Nat.add_lt_add_right hx.1 _
        _ = d * (x.2 + 1) := by ring
        _ ≤ d * m := Nat.mul_le_mul_left d hx.2)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      simp only [mem_product, mem_range] at hx₁ hx₂
      have h1 : (x₁.1 + d * x₁.2) % d = (x₂.1 + d * x₂.2) % d := congrArg (· % d) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h1
      exact Prod.ext h1 (by nlinarith))
    (fun a ha ↦ ⟨(a % d, a / d), by
      simp only [mem_product, mem_range] at ha ⊢
      exact ⟨Nat.mod_lt a hd, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using ha)⟩,
      Nat.mod_add_div a d⟩)
    (fun _ _ ↦ rfl)

private lemma norm_le_p_inv_of_lt_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp hx
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one y)

private lemma isOpen_padicUnit (p : ℕ) [Fact p.Prime] : IsOpen {y : ℤ_[p] | ‖y‖ = 1} := by
  have heq : {y : ℤ_[p] | ‖y‖ = 1} = {y : ℤ_[p] | (1 / 2 : ℝ) < ‖y‖} := by
    ext y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by_contra fun hne ↦ ?_⟩
    have hle := (norm_le_p_inv_of_lt_one (lt_of_le_of_ne (PadicInt.norm_le_one y) hne)).trans
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (Fact.out : p.Prime).two_le))
    linarith
  rw [heq]; exact isOpen_lt continuous_const continuous_norm

private lemma padicInt_continuous_coe {p : ℕ} [Fact p.Prime] :
    Continuous (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := PadicInt.isOpenEmbedding_coe.continuous

private lemma padicInt_isInducing_coe {p : ℕ} [Fact p.Prime] :
    Topology.IsInducing (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := PadicInt.isOpenEmbedding_coe.isInducing

end Helpers

/-! ### 1. Teichmüller Lift $\omega_p$, Diamond Character, $p$-Adic Powers, and $\log_p$ -/

section TeichmullerAndLog

/-- Canonical topological generator $u = 1 + p \in 1 + p\mathbb{Z}_p$ of $1 + p\mathbb{Z}_p$. -/
def klTopoGen (p : ℕ) [Fact p.Prime] : ℤ_[p] := 1 + (p : ℤ_[p])

/-- The canonical topological generator satisfies $(1 + p) - 1 = p$. -/
@[simp] lemma klTopoGen_sub_one (p : ℕ) [Fact p.Prime] : klTopoGen p - 1 = (p : ℤ_[p]) := by
  simp [klTopoGen]

private lemma teich_existsUnique {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    ∃! z : ℤ_[p], z ^ p = z ∧ ‖z - a‖ < 1 := by
  have hp : p.Prime := Fact.out
  let F : ℤ_[p][X] := Polynomial.X ^ p - Polynomial.X
  have hd : F.derivative = Polynomial.C (p : ℤ_[p]) * Polynomial.X ^ (p - 1) - 1 := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  have hdn : ‖F.derivative.aeval a‖ = 1 := by
    rw [hd, map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_self, RingHom.id_apply]
    have h1 : ‖(p : ℤ_[p]) * a ^ (p - 1)‖ < 1 := by
      rw [norm_mul, PadicInt.norm_p]
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
        (PadicInt.norm_le_one _)).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    rw [sub_eq_add_neg,
      PadicInt.norm_add_eq_max_of_ne (by rw [norm_neg, norm_one]; exact h1.ne),
      norm_neg, norm_one, max_eq_right h1.le]
  have hfa : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hdn, one_pow]
    have hred : PadicInt.toZMod (a ^ p - a) = 0 := by
      rw [map_sub, map_pow, ZMod.pow_card, sub_self]
    have hmem : a ^ p - a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by rwa [← PadicInt.ker_toZMod]
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
    simpa [F] using hmem
  obtain ⟨z, hz0, hzd, _, huniq⟩ := hensels_lemma (F := F) (a := a) hfa
  rw [hdn] at hzd huniq
  exact ⟨z, ⟨sub_eq_zero.mp (by simpa [F] using hz0), hzd⟩,
    fun z' ⟨h1, h2⟩ ↦ huniq z' (by simp [F, h1]) h2⟩

/-- Teichmüller lift $\omega_p : \mathbb{Z}_p \to \mathbb{Z}_p$, the unique element satisfying
$\omega_p(x)^p = \omega_p(x)$ and $\|\omega_p(x) - x\|_p < 1$. -/
def klTeichmuller (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] := (teich_existsUnique x).choose

/-- Core properties of $\omega_p$: idempotence $\omega_p(x)^p = \omega_p(x)$, congruence
$\|\omega_p(x) - x\|_p \le p^{-1}$, uniqueness, zero/one/minus-one values, multiplicativity,
unit-norm preservation, and local constancy. -/
theorem klTeichmuller_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ x, klTeichmuller p x ^ p = klTeichmuller p x ∧ ‖klTeichmuller p x - x‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ x z, z ^ p = z → ‖z - x‖ < 1 → z = klTeichmuller p x) ∧
    (klTeichmuller p 0 = 0 ∧ klTeichmuller p 1 = 1 ∧ klTeichmuller p (-1) = -1) ∧
    (∀ x, klTeichmuller p x = 0 ↔ ‖x‖ < 1) ∧
    (∀ x, ‖x‖ = 1 → ‖klTeichmuller p x‖ = 1) ∧
    (∀ x y, klTeichmuller p (x * y) = klTeichmuller p x * klTeichmuller p y) ∧
    (∀ x y, ‖x - y‖ < 1 → klTeichmuller p x = klTeichmuller p y) := by
  have hp : p.Prime := Fact.out
  have hspec : ∀ x, klTeichmuller p x ^ p = klTeichmuller p x ∧ ‖klTeichmuller p x - x‖ < 1 :=
    fun x ↦ (teich_existsUnique x).choose_spec.1
  have huniq : ∀ x z, z ^ p = z → ‖z - x‖ < 1 → z = klTeichmuller p x :=
    fun x z h1 h2 ↦ (teich_existsUnique x).choose_spec.2 z ⟨h1, h2⟩
  refine ⟨fun x ↦ ⟨(hspec x).1, norm_le_p_inv_of_lt_one (hspec x).2⟩, huniq,
    ⟨(huniq 0 0 (zero_pow hp.ne_zero) (by simp)).symm, (huniq 1 1 (one_pow p) (by simp)).symm,
      (huniq (-1) (-1) (hp.odd_of_ne_two hp2).neg_one_pow (by simp)).symm⟩,
    fun x ↦ ⟨fun h0 ↦ by have h := (hspec x).2; rw [h0, zero_sub, norm_neg] at h; exact h,
      fun hx ↦ (huniq x 0 (zero_pow hp.ne_zero) (by simpa using hx)).symm⟩,
    fun x hx ↦ by
      have hlt : ‖klTeichmuller p x - x‖ < ‖x‖ := hx.symm ▸ (hspec x).2
      rw [show klTeichmuller p x = (klTeichmuller p x - x) + x by ring,
        PadicInt.norm_add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hx],
    fun x y ↦ (huniq (x * y) (klTeichmuller p x * klTeichmuller p y)
      (by rw [mul_pow, (hspec x).1, (hspec y).1]) (by
        rw [show klTeichmuller p x * klTeichmuller p y - x * y =
          klTeichmuller p x * (klTeichmuller p y - y) + (klTeichmuller p x - x) * y by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans_lt (hspec y).2
        · rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans_lt (hspec x).2)).symm,
    fun x y hxy ↦ (huniq x (klTeichmuller p y) (hspec y).1 (by
      rw [show klTeichmuller p y - x = (klTeichmuller p y - y) - (x - y) by ring]
      exact (ultra_sub_le _ _).trans_lt (max_lt (hspec y).2 hxy))).symm⟩

/-- The Teichmüller character bundled as a `DirichletCharacter ℤ_[p] p` ($p$ odd). -/
def klTeichmullerDirichlet (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    DirichletCharacter ℤ_[p] p where
  toFun a := klTeichmuller p (a.val : ℤ_[p])
  map_one' := by
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]; exact (klTeichmuller_props hp2).2.2.1.2.1
  map_mul' a b := by
    rw [← (klTeichmuller_props hp2).2.2.2.2.2.1, ← Nat.cast_mul]
    apply (klTeichmuller_props hp2).2.2.2.2.2.2
    obtain ⟨k, hk⟩ : (p : ℤ) ∣ ((a * b).val : ℤ) - ((a.val * b.val : ℕ) : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
    have hsub : ((a * b).val : ℤ_[p]) - ((a.val * b.val : ℕ) : ℤ_[p]) =
        (p : ℤ_[p]) * (k : ℤ_[p]) := by exact_mod_cast hk
    rw [hsub, norm_mul, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      (PadicInt.norm_le_one _)).trans_lt
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  map_nonunit' a ha := by
    rw [(klTeichmuller_props hp2).2.2.2.1, PadicInt.norm_natCast_lt_one_iff]
    by_contra hnd
    exact ha (by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime a.val p).mpr
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd).symm)

/-- On natural numbers $n$, `klTeichmullerDirichlet p hp2 n = klTeichmuller p n`. -/
theorem klTeichmullerDirichlet_natCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    klTeichmullerDirichlet p hp2 (n : ZMod p) = klTeichmuller p (n : ℤ_[p]) := by
  change klTeichmuller p (((n : ZMod p).val : ℕ) : ℤ_[p]) = klTeichmuller p (n : ℤ_[p])
  apply (klTeichmuller_props hp2).2.2.2.2.2.2
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ (((n : ZMod p).val : ℕ) : ℤ) - (n : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  have hsub : (((n : ZMod p).val : ℕ) : ℤ_[p]) - (n : ℤ_[p]) = (p : ℤ_[p]) * (k : ℤ_[p]) := by
    exact_mod_cast hk
  rw [hsub, norm_mul, PadicInt.norm_p]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
    (PadicInt.norm_le_one _)).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- Explicit evaluation of `klTeichmullerDirichlet` on $a \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem klTeichmullerDirichlet_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    klTeichmullerDirichlet p hp2 a = klTeichmuller p (a.val : ℤ_[p]) := by
  unfold klTeichmullerDirichlet; rfl

/-- Diamond projection $\langle x \rangle = x \cdot \omega_p(x)^{-1} \in 1 + p\mathbb{Z}_p$ on
$\mathbb{Z}_p^\times$ ($0$ on $p\mathbb{Z}_p$). -/
def klDiamond (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) : ℤ_[p] :=
  if hx : ‖x‖ = 1 then
    x * (((PadicInt.isUnit_iff.mpr ((klTeichmuller_props hp2).2.2.2.2.1 x hx)).unit⁻¹ : ℤ_[p]ˣ) :
      ℤ_[p])
  else 0

/-- Core properties of $\langle \cdot \rangle$: decomposition $x = \omega_p(x) \langle x \rangle$,
principal-unit congruence $\|\langle x \rangle - 1\|_p \le p^{-1}$, multiplicativity, identity on
$1 + p\mathbb{Z}_p$, and continuity. -/
theorem klDiamond_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ {x : ℤ_[p]}, ‖x‖ = 1 → klTeichmuller p x * klDiamond p hp2 x = x) ∧
    (∀ {x : ℤ_[p]}, ‖x‖ = 1 → ‖klDiamond p hp2 x - 1‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ {x y : ℤ_[p]}, ‖x‖ = 1 → ‖y‖ = 1 →
      klDiamond p hp2 (x * y) = klDiamond p hp2 x * klDiamond p hp2 y) ∧
    (∀ {u : ℤ_[p]}, ‖u - 1‖ < 1 → klDiamond p hp2 u = u) ∧
    Continuous (klDiamond p hp2) := by
  have hdec : ∀ {x : ℤ_[p]}, ‖x‖ = 1 → klTeichmuller p x * klDiamond p hp2 x = x :=
    fun {x} hx ↦ by
      unfold klDiamond; rw [dite_eq_left hx]
      set u := (PadicInt.isUnit_iff.mpr ((klTeichmuller_props hp2).2.2.2.2.1 x hx)).unit
      change (u : ℤ_[p]) * (x * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = x
      rw [mul_left_comm, Units.mul_inv, mul_one]
  refine ⟨hdec, fun {x} hx ↦ ?_, fun {x y} hx hy ↦ ?_, fun {u} hu ↦ ?_, ?_⟩
  · have hm : klTeichmuller p x * (klDiamond p hp2 x - 1) = x - klTeichmuller p x := by
      rw [mul_sub, mul_one, hdec hx]
    have h1 := congrArg norm hm
    rw [norm_mul, (klTeichmuller_props hp2).2.2.2.2.1 x hx, one_mul] at h1
    exact h1.le.trans (by rw [norm_sub_rev]; exact ((klTeichmuller_props hp2).1 x).2)
  · have hxy : ‖x * y‖ = 1 := by rw [norm_mul, hx, hy, mul_one]
    have hne : klTeichmuller p (x * y) ≠ 0 := fun h0 ↦ by
      have := (klTeichmuller_props hp2).2.2.2.2.1 (x * y) hxy
      rw [h0, norm_zero] at this; norm_num at this
    apply mul_left_cancel₀ hne
    rw [hdec hxy, (klTeichmuller_props hp2).2.2.2.2.2.1, mul_mul_mul_comm, hdec hx, hdec hy]
  · have hu1 : ‖u‖ = 1 := by
      rw [show u = (u - 1) + 1 by ring,
        PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hu.ne),
        norm_one, max_eq_right hu.le]
    have hw : klTeichmuller p u = 1 :=
      ((klTeichmuller_props hp2).2.2.2.2.2.2 u 1 hu).trans (klTeichmuller_props hp2).2.2.1.2.1
    simpa [hw] using hdec hu1
  · rw [Metric.continuous_iff]; intro x ε hε
    by_cases hx : ‖x‖ = 1
    · refine ⟨min 1 ε, lt_min one_pos hε, fun y hy ↦ ?_⟩
      have hxylt : ‖y - x‖ < 1 := (lt_min_iff.mp hy).1.trans_eq' (dist_eq_norm y x)
      have hy1 : ‖y‖ = 1 := by
        rw [show y = (y - x) + x by ring,
          PadicInt.norm_add_eq_max_of_ne (by rw [hx]; exact hxylt.ne),
          hx, max_eq_right hxylt.le]
      have hw := (klTeichmuller_props hp2).2.2.2.2.2.2 y x hxylt
      have hm : klTeichmuller p x * (klDiamond p hp2 y - klDiamond p hp2 x) = y - x := by
        rw [mul_sub, ← hw, hdec hy1, hw, hdec hx]
      have h1 := congrArg norm hm
      rw [norm_mul, (klTeichmuller_props hp2).2.2.2.2.1 x hx, one_mul] at h1
      rw [dist_eq_norm, h1, ← dist_eq_norm]; exact (lt_min_iff.mp hy).2
    · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
      refine ⟨1, one_pos, fun y hy ↦ ?_⟩
      have hylt : ‖y‖ < 1 := by
        rw [show y = (y - x) + x by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (by rwa [← dist_eq_norm]) hxlt)
      simp [klDiamond, hx, hylt.ne, hε]

/-- Vanishing of $\langle x \rangle$ on the maximal ideal $p\mathbb{Z}_p$. -/
theorem klDiamond_eq_zero_of_lt_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ_[p]}
    (hx : ‖x‖ < 1) : klDiamond p hp2 x = 0 := by
  unfold klDiamond; simp [hx.ne]

/-- $p$-adic exponentiation $u^s = \sum_{k = 0}^\infty \binom{s}{k} (u - 1)^k \in \mathbb{Z}_p$
for $u \in 1 + p\mathbb{Z}_p$ and $s \in \mathbb{Z}_p$. -/
def klPadicPow (p : ℕ) [Fact p.Prime] (u s : ℤ_[p]) : ℤ_[p] :=
  ∑' k : ℕ, mahler k s * (u - 1) ^ k

/-- Series expansion $u^s = \sum_{k = 0}^\infty \binom{s}{k} (u - 1)^k$ of `klPadicPow`. -/
theorem klPadicPow_eq_tsum {p : ℕ} [Fact p.Prime] (u s : ℤ_[p]) :
    klPadicPow p u s = ∑' k : ℕ, mahler k s * (u - 1) ^ k := by
  unfold klPadicPow; rfl

private lemma klPadicPow_summable {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u - 1‖ < 1)
    (s : ℤ_[p]) : Summable (fun k : ℕ ↦ mahler k s * (u - 1) ^ k) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu)

private lemma mahler_succ_mul {p : ℕ} [Fact p.Prime] (k : ℕ) (s : ℤ_[p]) :
    ((k + 1 : ℕ) : ℤ_[p]) * mahler (k + 1) s = s * mahler k (s - 1) :=
  congrFun ((continuous_const.mul (mahler (k + 1)).continuous).ext_on PadicInt.denseRange_natCast
    (continuous_id.mul ((mahler k).continuous.comp (continuous_id.sub continuous_const))) (by
      rintro _ ⟨n, rfl⟩
      simp only [Pi.mul_apply, Function.comp_apply, id_eq, Pi.sub_apply]
      cases n with
      | zero =>
        rw [mahler_natCast_eq, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul]
      | succ m =>
        rw [show ((m + 1 : ℕ) : ℤ_[p]) - 1 = (m : ℤ_[p]) by push_cast; ring,
          mahler_natCast_eq, mahler_natCast_eq]
        exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq m k).symm) )) s

/-- Core properties of $u^s$: continuity, natural powers, exponential law $u^{s + t} = u^s u^t$,
and Lipschitz bound $\|u^{s_1} - u^{s_2}\|_p \le p^{-1} \|s_1 - s_2\|_p$. -/
theorem klPadicPow_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ_[p]}
    (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) :
    Continuous (klPadicPow p u) ∧
    (∀ n : ℕ, klPadicPow p u (n : ℤ_[p]) = u ^ n) ∧
    (∀ s t : ℤ_[p], klPadicPow p u (s + t) = klPadicPow p u s * klPadicPow p u t) ∧
    (∀ s₁ s₂ : ℤ_[p], ‖klPadicPow p u s₁ - klPadicPow p u s₂‖ ≤ (p : ℝ)⁻¹ * ‖s₁ - s₂‖) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hu_lt : ‖u - 1‖ < 1 := hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hc : Continuous (klPadicPow p u) :=
    continuous_tsum (fun k ↦ (mahler k).continuous.mul continuous_const)
      (summable_geometric_of_lt_one (norm_nonneg _) hu_lt) fun k _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _)
  have hnat : ∀ n : ℕ, klPadicPow p u (n : ℤ_[p]) = u ^ n := fun n ↦ by
    rw [klPadicPow, tsum_eq_sum (s := range (n + 1)) (fun k hk ↦ by
      rw [mahler_natCast_eq, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero,
        zero_mul])]
    rw [show u ^ n = ((u - 1) + 1) ^ n by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mahler_natCast_eq, one_pow, mul_one, mul_comm]
  have hadd : ∀ s t : ℤ_[p], klPadicPow p u (s + t) = klPadicPow p u s * klPadicPow p u t :=
    fun s t ↦ by
      have hl : ∀ m : ℕ, klPadicPow p u ((m : ℤ_[p]) + t) =
          klPadicPow p u (m : ℤ_[p]) * klPadicPow p u t := fun m ↦
        congrFun ((hc.comp (continuous_const.add continuous_id)).ext_on PadicInt.denseRange_natCast
          (continuous_const.mul hc) (by
            rintro _ ⟨n, rfl⟩
            simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, id_eq]
            rw [← Nat.cast_add, hnat, hnat, hnat, pow_add])) t
      exact congrFun ((hc.comp (continuous_id.add continuous_const)).ext_on
        PadicInt.denseRange_natCast (hc.mul continuous_const) (by
          rintro _ ⟨m, rfl⟩; exact hl m)) s
  refine ⟨hc, hnat, hadd, fun s₁ s₂ ↦ ?_⟩
  rw [show klPadicPow p u s₁ - klPadicPow p u s₂ =
      klPadicPow p u s₂ * (klPadicPow p u (s₁ - s₂) - 1) by
        rw [mul_sub, mul_one, ← hadd, add_sub_cancel], norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
  set s := s₁ - s₂
  have hsub : klPadicPow p u s - 1 = ∑' k : ℕ, mahler (k + 1) s * (u - 1) ^ (k + 1) := by
    rw [klPadicPow, (klPadicPow_summable hu_lt s).tsum_eq_zero_add]
    simp [mahler_apply]
  rw [hsub]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_
  have hnm : ‖mahler (k + 1) s‖ ≤ ‖s‖ / ‖((k + 1 : ℕ) : ℤ_[p])‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))),
      mul_comm, ← norm_mul, mahler_succ_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have hnk : ‖((k + 1 : ℕ) : ℤ_[p])‖ = ((p : ℝ) ^ multiplicity p (k + 1))⁻¹ := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
      Padic.valuation_natCast, zpow_neg, zpow_natCast]
  have hk_le : ∀ j : ℕ, j + 1 ≤ p ^ j := fun j ↦ by
    induction j with | zero => simp | succ m ih =>
      calc m + 2 ≤ p * (m + 1) := by nlinarith
        _ ≤ p * p ^ m := Nat.mul_le_mul_left p ih
        _ = p ^ (m + 1) := by rw [pow_succ']
  have hvp_le : (p : ℝ) ^ multiplicity p (k + 1) ≤ (p : ℝ) ^ k := by
    exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1))).trans (hk_le k)
  calc ‖mahler (k + 1) s * (u - 1) ^ (k + 1)‖ = ‖mahler (k + 1) s‖ * ‖u - 1‖ ^ (k + 1) := by
        rw [norm_mul, norm_pow]
    _ ≤ (‖s‖ / ‖((k + 1 : ℕ) : ℤ_[p])‖) * (p : ℝ)⁻¹ ^ (k + 1) := by gcongr
    _ = ((p : ℝ)⁻¹ * ((p : ℝ) ^ multiplicity p (k + 1) * (p : ℝ)⁻¹ ^ k)) * ‖s‖ := by
        rw [hnk, div_inv_eq_mul, pow_succ']; ring
    _ ≤ ((p : ℝ)⁻¹ * ((p : ℝ) ^ k * (p : ℝ)⁻¹ ^ k)) * ‖s‖ := by gcongr
    _ = (p : ℝ)⁻¹ * ‖s‖ := by
        rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_pow, mul_one]

/-- The $p$-adic logarithm on principal units:
$\log_p^{\mathrm{unit}}(u) = \sum_{k = 0}^\infty \frac{(-1)^k}{k + 1} (u - 1)^{k + 1}$. -/
def klPadicLogUnit (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℚ_[p] :=
  ∑' k : ℕ, ((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)

/-- Unfolding formula for `klPadicLogUnit`. -/
theorem klPadicLogUnit_eq (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) :
    klPadicLogUnit p u = ∑' k : ℕ,
      ((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1) := by
  unfold klPadicLogUnit; rfl

/-- The $p$-adic logarithm $\log_p : \mathbb{Z}_p \to \mathbb{Q}_p$, equal to
$\log_p^{\mathrm{unit}}(\langle x \rangle)$ on $\mathbb{Z}_p^\times$ and $0$ on $p\mathbb{Z}_p$. -/
def klPadicLog (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) : ℚ_[p] :=
  if ‖x‖ = 1 then klPadicLogUnit p (klDiamond p hp2 x) else 0

/-- Unfolding formula for `klPadicLog`. -/
theorem klPadicLog_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    klPadicLog p hp2 x = if ‖x‖ = 1 then klPadicLogUnit p (klDiamond p hp2 x) else 0 := by
  unfold klPadicLog; rfl

private lemma padic_log_term_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ_[p]}
    (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)‖ ≤
      (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k := by
  have hp : p.Prime := Fact.out
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, PadicInt.norm_coe]
  have hdiv : 1 / ‖((k + 1 : ℕ) : ℚ_[p])‖ ≤ (k + 1 : ℝ) := by
    rw [one_div, inv_le_comm₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
      (by positivity),
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
      Padic.valuation_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (by exact_mod_cast hp.pos) _)
      (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1)))
  have h2k : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h : ∀ j : ℕ, j + 1 ≤ 2 ^ j := fun j ↦ by
      induction j with | zero => simp | succ m ih => rw [pow_succ']; omega
    exact_mod_cast h k
  calc (1 / ‖((k + 1 : ℕ) : ℚ_[p])‖) * ‖u - 1‖ ^ (k + 1)
      ≤ (2 : ℝ) ^ k * (p : ℝ)⁻¹ ^ (k + 1) := by gcongr; exact hdiv.trans h2k
    _ = (p : ℝ)⁻¹ * ((2 : ℝ) * (p : ℝ)⁻¹) ^ k := by rw [pow_succ', mul_pow]; ring
    _ ≤ (p : ℝ)⁻¹ * ((2 : ℝ) * (3 : ℝ)⁻¹) ^ k := by gcongr
    _ = (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k := by ring_nf

/-- Derivative of $s \mapsto u^s$ at $0$, exact valuation
$\|\log_p^{\mathrm{unit}}(u)\|_p = \|u - 1\|_p$, multiplicativity, continuity, and
$\log_p^{\mathrm{unit}}(u^s) = s \log_p^{\mathrm{unit}}(u)$. -/
theorem klPadicLogUnit_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ {u : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ‖klPadicLogUnit p u‖ = ‖u - 1‖) ∧
    (∀ {u : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ →
      Tendsto (fun h : ℤ_[p] ↦ (((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p])))
        (𝓝[≠] (0 : ℤ_[p])) (𝓝 (klPadicLogUnit p u))) ∧
    (∀ {u v : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ‖v - 1‖ ≤ (p : ℝ)⁻¹ →
      klPadicLogUnit p (u * v) = klPadicLogUnit p u + klPadicLogUnit p v) ∧
    ContinuousOn (klPadicLogUnit p) {v : ℤ_[p] | ‖v - 1‖ ≤ (p : ℝ)⁻¹} ∧
    (∀ {u : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ∀ s : ℤ_[p],
      klPadicLogUnit p (klPadicPow p u s) = (s : ℚ_[p]) * klPadicLogUnit p u) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnorm : ∀ {u : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ‖klPadicLogUnit p u‖ = ‖u - 1‖ :=
    fun {u} hu ↦ by
      by_cases h1 : u = 1
      · subst h1; simp [klPadicLogUnit]
      · have hsum : Summable (fun k : ℕ ↦
            ((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) :=
          NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
            rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
            exact squeeze_zero (fun _ ↦ norm_nonneg _) (padic_log_term_le hp2 hu) (by
              simpa using (tendsto_const_nhds (x := (p : ℝ)⁻¹)).mul
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
                  (by norm_num : (2 / 3 : ℝ) < 1)))
        have htail : klPadicLogUnit p u - ((u - 1 : ℤ_[p]) : ℚ_[p]) =
            ∑' k : ℕ, ((-1 : ℚ_[p]) ^ (k + 1) / ((k + 2 : ℕ) : ℚ_[p])) *
              ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 2) := by
          rw [klPadicLogUnit, hsum.tsum_eq_zero_add]
          simp only [pow_zero, Nat.zero_add, Nat.cast_one, div_one, pow_one, one_mul,
            add_sub_cancel_left]
        have hlt : ‖klPadicLogUnit p u - ((u - 1 : ℤ_[p]) : ℚ_[p])‖ < ‖u - 1‖ := by
          rw [htail]
          refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_).trans_lt
            (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
              (by norm_num : (1 / 3 : ℝ) < 1))
          rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
            PadicInt.norm_coe]
          have hnk : ((p : ℝ) ^ multiplicity p (k + 2))⁻¹ = ‖((k + 2 : ℕ) : ℚ_[p])‖ := by
            rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega)),
              Padic.valuation_natCast, zpow_neg, zpow_natCast]
          have hv : multiplicity p (k + 2) ≤ k := by
            have hle : p ^ multiplicity p (k + 2) ≤ k + 2 :=
              Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p (k + 2))
            by_contra hgt; push Not at hgt
            have h3 : ∀ j : ℕ, j + 3 ≤ 3 ^ (j + 1) := fun j ↦ by
              induction j with | zero => decide | succ m ih => rw [pow_succ']; omega
            have hp_pow : 3 ^ (k + 1) ≤ p ^ multiplicity p (k + 2) :=
              (Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right hp.pos hgt)
            have := h3 k; omega
          rw [← hnk, one_div, inv_inv, pow_succ, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc (p : ℝ) ^ multiplicity p (k + 2) * ‖u - 1‖ ^ (k + 1)
              ≤ (p : ℝ) ^ k * (p : ℝ)⁻¹ ^ (k + 1) := by gcongr; exact_mod_cast hp.one_le
            _ = (p : ℝ)⁻¹ := by
                rw [pow_succ, ← mul_assoc, ← mul_pow,
                  mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_pow, one_mul]
            _ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
        rw [show klPadicLogUnit p u =
            (klPadicLogUnit p u - ((u - 1 : ℤ_[p]) : ℚ_[p])) + ((u - 1 : ℤ_[p]) : ℚ_[p]) by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [PadicInt.norm_coe]; exact hlt.ne), PadicInt.norm_coe, max_eq_right hlt.le]
  have hderiv : ∀ {u : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ →
      Tendsto (fun h : ℤ_[p] ↦ (((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p])))
        (𝓝[≠] (0 : ℤ_[p])) (𝓝 (klPadicLogUnit p u)) := fun {u} hu ↦ by
    have hu_lt : ‖u - 1‖ < 1 := hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    let F : ℕ → ℤ_[p] → ℚ_[p] := fun k h ↦
      ((mahler k (h - 1) : ℤ_[p]) : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p]) *
        ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)
    let G : ℕ → ℚ_[p] := fun k ↦
      ((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)
    have hm_neg1 : ∀ k : ℕ, mahler k (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ k := fun k ↦ by
      induction k with
      | zero => simp [mahler_apply]
      | succ m ih =>
        have hadd := congrFun
          (((mahler (p := p) (m + 1)).continuous.comp
              (continuous_id.add (continuous_const (y := (1 : ℤ_[p]))))).ext_on
            PadicInt.denseRange_natCast
            ((mahler (p := p) (m + 1)).continuous.add (mahler (p := p) m).continuous) (by
              rintro _ ⟨n, rfl⟩
              simp only [Function.comp_apply, Pi.add_apply, id_eq]
              rw [← Nat.cast_succ, mahler_natCast_eq, mahler_natCast_eq, mahler_natCast_eq,
                Nat.choose_succ_succ, Nat.cast_add, add_comm])) (-1)
        have hz : mahler (m + 1) (0 : ℤ_[p]) = 0 := by
          simpa using mahler_natCast_eq (p := p) (m + 1) 0
        simp only [Function.comp_apply, Pi.add_apply, id_eq] at hadd
        rw [neg_add_cancel, hz, ih] at hadd; linear_combination -hadd
    have hlim_F : Tendsto (fun h ↦ ∑' k, F k h) (𝓝[≠] (0 : ℤ_[p])) (𝓝 (klPadicLogUnit p u)) :=
      ultra_tsum_tendsto F G (fun k ↦ (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k)
        (by
          have h0 : Tendsto (fun k : ℕ ↦ (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k) atTop (𝓝 ((p : ℝ)⁻¹ * 0)) :=
            tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
          simpa using h0)
        (fun _ _ hab ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab)
          (inv_nonneg.mpr (Nat.cast_nonneg p)))
        (fun k h ↦ le_trans (by
          simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
            PadicInt.norm_coe]
          gcongr; exact PadicInt.norm_le_one _) (padic_log_term_le hp2 hu k))
        (padic_log_term_le hp2 hu)
        (fun k ↦ by
          have hc : Continuous (F k) :=
            ((padicInt_continuous_coe.comp ((mahler k).continuous.comp
              (continuous_id.sub continuous_const))).div_const _).mul continuous_const
          rw [← (by simp [F, G, hm_neg1] : F k 0 = G k)]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine hlim_F.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    have hsub : klPadicPow p u h - 1 = ∑' k : ℕ, mahler (k + 1) h * (u - 1) ^ (k + 1) := by
      rw [klPadicPow, (klPadicPow_summable hu_lt h).tsum_eq_zero_add]; simp [mahler_apply]
    have hcoe : (((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p])) =
        ∑' k : ℕ, ((mahler (k + 1) h : ℤ_[p]) : ℚ_[p]) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1) := by
      rw [hsub]
      have hsq : Summable (fun k : ℕ ↦
          ((mahler (k + 1) h : ℤ_[p]) : ℚ_[p]) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) :=
        NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
          rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul, norm_pow, PadicInt.norm_coe, PadicInt.norm_coe]
            exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _))
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu_lt).comp
              (tendsto_add_atTop_nat 1))
      have hlim_coe := padicInt_continuous_coe.continuousAt.tendsto.comp
        ((klPadicPow_summable hu_lt h).comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat
      have hlim_coe' : Tendsto (fun n ↦ ∑ k ∈ range n,
          ((mahler (k + 1) h : ℤ_[p]) : ℚ_[p]) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) atTop
          (𝓝 ((∑' k : ℕ, mahler (k + 1) h * (u - 1) ^ (k + 1) : ℤ_[p]) : ℚ_[p])) :=
        hlim_coe.congr fun n ↦ by
          simp only [Function.comp_apply, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow]
      exact tendsto_nhds_unique hlim_coe' hsq.hasSum.tendsto_sum_nat
    dsimp only; rw [hcoe, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    have hcq : ((k + 1 : ℕ) : ℚ_[p]) * ((mahler (k + 1) h : ℤ_[p]) : ℚ_[p]) =
        (h : ℚ_[p]) * ((mahler k (h - 1) : ℤ_[p]) : ℚ_[p]) := by
      simpa [PadicInt.coe_mul, PadicInt.coe_natCast] using
        congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (mahler_succ_mul k h)
    have hh0 : (h : ℚ_[p]) ≠ 0 := mt PadicInt.coe_eq_zero.mp (Set.mem_compl_singleton_iff.mp hh)
    have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [F]; field_simp [hh0, hk0]
    linear_combination -hcq * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)
  have hmul : ∀ {u v : ℤ_[p]}, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ‖v - 1‖ ≤ (p : ℝ)⁻¹ →
      klPadicLogUnit p (u * v) = klPadicLogUnit p u + klPadicLogUnit p v := fun {u v} hu hv ↦ by
    have huv : ‖u * v - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one u)).trans hv) hu)
    have hmul_pow : ∀ h : ℤ_[p], klPadicPow p (u * v) h = klPadicPow p u h * klPadicPow p v h :=
      congrFun ((klPadicPow_props hp2 huv).1.ext_on PadicInt.denseRange_natCast
        ((klPadicPow_props hp2 hu).1.mul (klPadicPow_props hp2 hv).1) (by
          rintro _ ⟨n, rfl⟩
          dsimp only
          rw [(klPadicPow_props hp2 huv).2.1, (klPadicPow_props hp2 hu).2.1,
            (klPadicPow_props hp2 hv).2.1, mul_pow]))
    have hv0 : Tendsto (fun h : ℤ_[p] ↦ ((klPadicPow p v h : ℤ_[p]) : ℚ_[p]))
        (𝓝[≠] (0 : ℤ_[p])) (𝓝 1) := by
      have h0 : ((klPadicPow p v 0 : ℤ_[p]) : ℚ_[p]) = 1 := by
        simpa using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) ((klPadicPow_props hp2 hv).2.1 0)
      rw [← h0]
      exact (padicInt_continuous_coe.comp
        (klPadicPow_props hp2 hv).1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := ((hderiv hu).mul hv0).add (hderiv hv); rw [mul_one] at hcomb
    have _ : NeBot (𝓝[≠] (0 : ℤ_[p])) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
      exact ⟨(p : ℤ_[p]) ^ k, pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero), by
        rwa [dist_zero_left, PadicInt.norm_p_pow]⟩
    refine tendsto_nhds_unique (hderiv huv)
      (hcomb.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_))
    have hh0 : (h : ℚ_[p]) ≠ 0 := mt PadicInt.coe_eq_zero.mp (Set.mem_compl_singleton_iff.mp hh)
    dsimp only; rw [hmul_pow]; push_cast; field_simp [hh0]; ring
  have hcont : ContinuousOn (klPadicLogUnit p) {v : ℤ_[p] | ‖v - 1‖ ≤ (p : ℝ)⁻¹} :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_tsum
      (fun k ↦ continuous_const.mul
        ((padicInt_continuous_coe.comp
          ((continuous_subtype_val (p := fun v : ℤ_[p] ↦ ‖v - 1‖ ≤ (p : ℝ)⁻¹)).sub
            continuous_const)).pow (k + 1)))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left _)
      fun k v ↦ padic_log_term_le hp2 v.2 k)
  refine ⟨hnorm, hderiv, hmul, hcont, fun {u} hu s ↦ ?_⟩
  have hmaps : ∀ z : ℤ_[p], ‖klPadicPow p u z - 1‖ ≤ (p : ℝ)⁻¹ := fun z ↦ by
    have h := (klPadicPow_props hp2 hu).2.2.2 z 0
    have h0 : klPadicPow p u 0 = 1 := by simpa using (klPadicPow_props hp2 hu).2.1 0
    rw [h0, sub_zero] at h
    exact h.trans
      (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one z))
  refine congrFun ((hcont.comp_continuous (klPadicPow_props hp2 hu).1 hmaps).ext_on
    PadicInt.denseRange_natCast
    (Continuous.mul (f := fun x : ℤ_[p] ↦ (x : ℚ_[p])) (g := fun _ ↦ klPadicLogUnit p u)
      padicInt_continuous_coe continuous_const) ?_) s
  rintro _ ⟨n, rfl⟩
  change klPadicLogUnit p (klPadicPow p u (n : ℤ_[p])) = ((n : ℤ_[p]) : ℚ_[p]) * klPadicLogUnit p u
  rw [(klPadicPow_props hp2 hu).2.1]
  induction n with
  | zero => simp [klPadicLogUnit]
  | succ m ih =>
    have hmp : ‖u ^ m - 1‖ ≤ (p : ℝ)⁻¹ := by
      simpa [(klPadicPow_props hp2 hu).2.1] using hmaps (m : ℤ_[p])
    rw [pow_succ, hmul hmp hu, ih, Nat.cast_succ, PadicInt.coe_add, PadicInt.coe_natCast,
      PadicInt.coe_one, add_mul, one_mul]

/-- The $p$-adic logarithm on principal units vanishes at $1$. -/
@[simp] theorem klPadicLogUnit_one (p : ℕ) [Fact p.Prime] : klPadicLogUnit p 1 = 0 := by
  simp [klPadicLogUnit]

/-- Multiplicativity and continuity of $\log_p : \mathbb{Z}_p \to \mathbb{Q}_p$ ($p$ odd). -/
theorem klPadicLog_mul_and_continuous {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ {x y : ℤ_[p]}, ‖x‖ = 1 → ‖y‖ = 1 →
      klPadicLog p hp2 (x * y) = klPadicLog p hp2 x + klPadicLog p hp2 y) ∧
    Continuous (klPadicLog p hp2) := by
  refine ⟨fun {x y} hx hy ↦ ?_, ?_⟩
  · have hxy : ‖x * y‖ = 1 := by rw [norm_mul, hx, hy, mul_one]
    simp only [klPadicLog, hx, hy, hxy, ↓reduceIte, (klDiamond_props hp2).2.2.1 hx hy]
    exact (klPadicLogUnit_props hp2).2.2.1
      ((klDiamond_props hp2).2.1 hx) ((klDiamond_props hp2).2.1 hy)
  · rw [continuous_iff_continuousAt]; intro x
    by_cases hx : ‖x‖ = 1
    · have hcont : ContinuousOn (fun y ↦ klPadicLogUnit p (klDiamond p hp2 y))
          {y : ℤ_[p] | ‖y‖ = 1} :=
        (klPadicLogUnit_props hp2).2.2.2.1.comp (klDiamond_props hp2).2.2.2.2.continuousOn
          fun _ hy ↦ (klDiamond_props hp2).2.1 hy
      exact (hcont.continuousAt ((isOpen_padicUnit p).mem_nhds hx)).congr
        (Filter.eventually_of_mem ((isOpen_padicUnit p).mem_nhds hx) fun y hy ↦ by
          have hy1 : ‖y‖ = 1 := Set.mem_ofPred_eq.mp hy
          simp [klPadicLog, hy1])
    · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
      exact (continuousAt_const (y := (0 : ℚ_[p]))).congr
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hxlt)
          fun y hy ↦ by
            have hylt : ‖y‖ < 1 := Set.mem_ofPred_eq.mp hy
            simp [klPadicLog, hylt.ne])

/-- Iwasawa coordinate $\gamma(x) = \log_p(\langle x \rangle) / \log_p(1 + p) \in \mathbb{Z}_p$
on $\mathbb{Z}_p^\times$ ($0$ on $p\mathbb{Z}_p$), with
$\langle x \rangle = (1 + p)^{\gamma(x)}$. -/
def klIwasawaCoord (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) : ℤ_[p] :=
  if hx : ‖x‖ = 1 then
    ⟨klPadicLogUnit p (klDiamond p hp2 x) / klPadicLogUnit p (klTopoGen p), by
      change ‖klPadicLogUnit p (klDiamond p hp2 x) / klPadicLogUnit p (klTopoGen p)‖ ≤ 1
      have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
      rw [norm_div, (klPadicLogUnit_props hp2).1 hu, klTopoGen_sub_one, PadicInt.norm_p,
        (klPadicLogUnit_props hp2).1 ((klDiamond_props hp2).2.1 hx)]
      exact (div_le_one (inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))).mpr
        ((klDiamond_props hp2).2.1 hx)⟩
  else 0

/-- Core properties of $\gamma$: $\langle x \rangle = (1 + p)^{\gamma(x)}$, additivity,
$\gamma(1 + p) = 1$, and continuity. -/
theorem klIwasawaCoord_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ {x : ℤ_[p]}, ‖x‖ = 1 →
      klPadicPow p (klTopoGen p) (klIwasawaCoord p hp2 x) = klDiamond p hp2 x) ∧
    (∀ {x y : ℤ_[p]}, ‖x‖ = 1 → ‖y‖ = 1 →
      klIwasawaCoord p hp2 (x * y) = klIwasawaCoord p hp2 x + klIwasawaCoord p hp2 y) ∧
    klIwasawaCoord p hp2 (klTopoGen p) = 1 ∧
    Continuous (klIwasawaCoord p hp2) := by
  have hp : p.Prime := Fact.out
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hu_lt : ‖klTopoGen p - 1‖ < 1 :=
    hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hlog_ne : klPadicLogUnit p (klTopoGen p) ≠ 0 := fun h0 ↦ by
    have hn := (klPadicLogUnit_props hp2).1 hu
    rw [h0, norm_zero, klTopoGen_sub_one, PadicInt.norm_p] at hn
    exact (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hn.symm
  refine ⟨fun {x} hx ↦ ?_, fun {x y} hx hy ↦ ?_, ?_, ?_⟩
  · set g := klIwasawaCoord p hp2 x
    set v := klPadicPow p (klTopoGen p) g
    have hwinv : ‖klPadicPow p (klTopoGen p) (-g) - 1‖ ≤ (p : ℝ)⁻¹ := by
      have h := (klPadicPow_props hp2 hu).2.2.2 (-g) 0
      rw [show klPadicPow p (klTopoGen p) 0 = 1 by
        simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
      exact h.trans
        (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one _))
    set w := klDiamond p hp2 x * klPadicPow p (klTopoGen p) (-g)
    have hw_sub : ‖w - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [show w - 1 = klDiamond p hp2 x * (klPadicPow p (klTopoGen p) (-g) - 1) +
        (klDiamond p hp2 x - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hwinv)
        ((klDiamond_props hp2).2.1 hx))
    have hlog_w : klPadicLogUnit p w = 0 := by
      rw [(klPadicLogUnit_props hp2).2.2.1 ((klDiamond_props hp2).2.1 hx) hwinv,
        (klPadicLogUnit_props hp2).2.2.2.2 hu, PadicInt.coe_neg]
      have hcoe : ((g : ℤ_[p]) : ℚ_[p]) =
          klPadicLogUnit p (klDiamond p hp2 x) / klPadicLogUnit p (klTopoGen p) := by
        simp [g, klIwasawaCoord, hx]
      rw [hcoe, neg_mul, div_mul_cancel₀ _ hlog_ne, add_neg_cancel]
    have hw1 : w = 1 := sub_eq_zero.mp (norm_eq_zero.mp (by
      have hn := (klPadicLogUnit_props hp2).1 hw_sub; rw [hlog_w, norm_zero] at hn; exact hn.symm))
    have hneg_mul : klPadicPow p (klTopoGen p) (-g) * v = 1 := by
      rw [← (klPadicPow_props hp2 hu).2.2.1, neg_add_cancel]
      simpa using (klPadicPow_props hp2 hu).2.1 0
    calc v = w * v := by rw [hw1, one_mul]
      _ = klDiamond p hp2 x * (klPadicPow p (klTopoGen p) (-g) * v) := by ring
      _ = klDiamond p hp2 x := by rw [hneg_mul, mul_one]
  · have hxy : ‖x * y‖ = 1 := by rw [norm_mul, hx, hy, mul_one]
    apply Subtype.ext
    change ((klIwasawaCoord p hp2 (x * y) : ℤ_[p]) : ℚ_[p]) =
      ((klIwasawaCoord p hp2 x : ℤ_[p]) : ℚ_[p]) + ((klIwasawaCoord p hp2 y : ℤ_[p]) : ℚ_[p])
    simp only [klIwasawaCoord, hx, hy, hxy, ↓reduceDIte, (klDiamond_props hp2).2.2.1 hx hy]
    exact (by
      rw [(klPadicLogUnit_props hp2).2.2.1 ((klDiamond_props hp2).2.1 hx)
        ((klDiamond_props hp2).2.1 hy), add_div])
  · have hu1 : ‖klTopoGen p‖ = 1 := by
      rw [show klTopoGen p = (klTopoGen p - 1) + 1 by ring,
        PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hu_lt.ne),
        norm_one, max_eq_right hu_lt.le]
    apply Subtype.ext
    change ((klIwasawaCoord p hp2 (klTopoGen p) : ℤ_[p]) : ℚ_[p]) = 1
    simp only [klIwasawaCoord, hu1, ↓reduceDIte, (klDiamond_props hp2).2.2.2.1 hu_lt]
    exact div_self hlog_ne
  · rw [continuous_iff_continuousAt]; intro x
    by_cases hx : ‖x‖ = 1
    · have hcont : ContinuousOn (fun y ↦
          klPadicLogUnit p (klDiamond p hp2 y) / klPadicLogUnit p (klTopoGen p))
          {y : ℤ_[p] | ‖y‖ = 1} :=
        ((klPadicLogUnit_props hp2).2.2.2.1.comp (klDiamond_props hp2).2.2.2.2.continuousOn
          fun _ hy ↦ (klDiamond_props hp2).2.1 hy).div_const _
      exact padicInt_isInducing_coe.continuousAt_iff.mpr <|
        (hcont.continuousAt ((isOpen_padicUnit p).mem_nhds hx)).congr
          (Filter.eventually_of_mem ((isOpen_padicUnit p).mem_nhds hx) fun y hy ↦ by
            have hy1 : ‖y‖ = 1 := Set.mem_ofPred_eq.mp hy
            simp [Function.comp_apply, klIwasawaCoord, hy1])
    · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
      exact (continuousAt_const (y := (0 : ℤ_[p]))).congr
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hxlt)
          fun y hy ↦ by
            have hylt : ‖y‖ < 1 := Set.mem_ofPred_eq.mp hy
            simp [klIwasawaCoord, hylt.ne])

end TeichmullerAndLog

/-! ### 2. Generalized Bernoulli Numbers and Euler-Factor Removal -/

section GeneralizedBernoulli

/-- Raabe multiplication: $m^k \sum_{j = 0}^{m - 1} B_k((x + j) / m) = m B_k(x)$ for $m \ge 1$. -/
theorem klBernoulli_raabe (m k : ℕ) (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ k * ∑ j ∈ range m, (Polynomial.bernoulli k).eval ((x + j) / m) =
      (m : ℚ) * (Polynomial.bernoulli k).eval x := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let LHS : PowerSeries ℚ := ∑ j ∈ range m, PowerSeries.mk fun n ↦
    Polynomial.aeval ((x + j) / m) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
  let RHS : PowerSeries ℚ := PowerSeries.rescale (m : ℚ)⁻¹
    (PowerSeries.mk fun n ↦ Polynomial.aeval x ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))
  have hexp : (∑ j ∈ range m, PowerSeries.rescale ((x + j) / m) (PowerSeries.exp ℚ)) *
      (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1) =
      PowerSeries.rescale (x / m) (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
    have hstep : ∀ j : ℕ, PowerSeries.rescale ((x + j) / m) (PowerSeries.exp ℚ) =
        PowerSeries.rescale (x / m) (PowerSeries.exp ℚ) *
          (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ)) ^ j := fun j ↦ by
      rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale,
        PowerSeries.exp_mul_exp_eq_exp_add]
      congr 1; field_simp [hm0]
    simp_rw [hstep, ← Finset.mul_sum, mul_assoc]
    rw [geom_sum_mul, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale,
      mul_inv_cancel₀ hm0, PowerSeries.rescale_one, RingHom.id_apply]
  have hLHS : LHS * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X * ∑ j ∈ range m, PowerSeries.rescale ((x + j) / m) (PowerSeries.exp ℚ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Polynomial.bernoulli_generating_function ((x + j) / m)
  have hRHS : RHS * (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1) =
      PowerSeries.C (m : ℚ)⁻¹ * PowerSeries.X *
        PowerSeries.rescale (x / m) (PowerSeries.exp ℚ) := by
    have h := congrArg (PowerSeries.rescale (m : ℚ)⁻¹)
      (Polynomial.bernoulli_generating_function (A := ℚ) x)
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_rescale] at h
    rw [← div_eq_mul_inv] at h; simpa [RHS, mul_assoc] using h
  have hprod : (LHS * (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1)) *
      (PowerSeries.exp ℚ - 1) =
      (PowerSeries.C (m : ℚ) * RHS *
        (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1)) * (PowerSeries.exp ℚ - 1) := by
    have hcm : PowerSeries.C (m : ℚ) * PowerSeries.C (m : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm0, map_one]
    calc _ = (LHS * (PowerSeries.exp ℚ - 1)) *
              (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1) := by ring
      _ = PowerSeries.X *
            ((∑ j ∈ range m, PowerSeries.rescale ((x + j) / m) (PowerSeries.exp ℚ)) *
              (PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1)) := by rw [hLHS, mul_assoc]
      _ = PowerSeries.C (m : ℚ) * (PowerSeries.C (m : ℚ)⁻¹ * PowerSeries.X *
            PowerSeries.rescale (x / m) (PowerSeries.exp ℚ)) * (PowerSeries.exp ℚ - 1) := by
          rw [hexp]
          calc PowerSeries.X *
                (PowerSeries.rescale (x / m) (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1))
              = (PowerSeries.C (m : ℚ) * PowerSeries.C (m : ℚ)⁻¹) * PowerSeries.X *
                  PowerSeries.rescale (x / m) (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
                rw [hcm, one_mul]; ring
            _ = _ := by ring
      _ = _ := by rw [← hRHS]; ring
  have hne1 : PowerSeries.exp ℚ - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (PowerSeries.coeff 1) h0; simp at this
  have hne2 : PowerSeries.rescale (m : ℚ)⁻¹ (PowerSeries.exp ℚ) - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (PowerSeries.coeff 1) h0; simp [hm0] at this
  have hc := congrArg (PowerSeries.coeff k) (mul_right_cancel₀ hne2 (mul_right_cancel₀ hne1 hprod))
  simp only [LHS, RHS, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale] at hc
  have haeval : ∀ (y : ℚ) (P : ℚ[X]), Polynomial.aeval y P = P.eval y := fun y P ↦ rfl
  simp only [haeval, Polynomial.eval_smul, smul_eq_mul] at hc
  rw [← Finset.mul_sum] at hc
  have h2 : ∑ j ∈ range m, (Polynomial.bernoulli k).eval ((x + j) / m) =
      (m : ℚ) * (m : ℚ)⁻¹ ^ k * (Polynomial.bernoulli k).eval x :=
    mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (by linear_combination hc)
  rw [h2, ← mul_assoc, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hm0, one_pow, mul_one]

/-- Generalized Bernoulli number $B_{n, \chi} = M^{n - 1} \sum_{a = 0}^{M - 1} \chi(a) B_n(a / M)$
for $n \ge 1$ and a Dirichlet character $\chi$ of modulus $M \ge 1$. -/
def klGenBernoulli {K : Type*} [CommRing K] [Algebra ℚ K] (n : ℕ) {M : ℕ}
    (χ : DirichletCharacter K M) : K :=
  (M : K) ^ (n - 1) *
    ∑ a ∈ range M, χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M))

/-- Explicit sum formula for generalized Bernoulli numbers $B_{n, \chi}$. -/
theorem klGenBernoulli_eq {K : Type*} [CommRing K] [Algebra ℚ K] (n : ℕ) {M : ℕ}
    (χ : DirichletCharacter K M) :
    klGenBernoulli n χ = (M : K) ^ (n - 1) *
      ∑ a ∈ range M, χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M)) := by
  unfold klGenBernoulli; rfl

/-- At modulus $1$, $B_{n, \mathbf{1}} = B_n$ and $\zeta(1 - n) = -B_{n, \mathbf{1}} / n$
for all $n \ge 2$. -/
theorem klGenBernoulli_modOne_and_zeta {n : ℕ} (hn : 2 ≤ n) :
    klGenBernoulli n (1 : DirichletCharacter ℚ 1) = bernoulli n ∧
      riemannZeta (1 - (n : ℂ)) = -(klGenBernoulli n (1 : DirichletCharacter ℂ 1)) / (n : ℂ) := by
  have h1 : ∀ {K : Type} [CommRing K] [Algebra ℚ K],
      klGenBernoulli n (1 : DirichletCharacter K 1) = algebraMap ℚ K (bernoulli n) := by
    intro K _ _
    simp only [klGenBernoulli, Nat.cast_one, one_pow, one_mul, range_one, sum_singleton,
      Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero]
    rw [Subsingleton.elim (0 : ZMod 1) (1 : ZMod 1), map_one, one_mul]
  refine ⟨by simpa using h1 (K := ℚ), ?_⟩
  rw [h1]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show (1 - ((k + 1 : ℕ) : ℂ)) = -(k : ℂ) by push_cast; ring,
    riemannZeta_neg_nat_eq_bernoulli]
  by_cases hodd : Odd k
  · rw [hodd.neg_one_pow, eq_ratCast]; push_cast; ring
  · rw [bernoulli_eq_zero_of_odd (Nat.not_odd_iff_even.mp hodd).add_one (by omega)]; simp

/-- Parity vanishing: for $M > 1$ and $n \ge 1$, $\chi(-1) = -(-1)^n \implies B_{n, \chi} = 0$. -/
theorem klGenBernoulli_eq_zero_of_parity {K : Type*} [Field K] [CharZero K]
    {n M : ℕ} (hM : 1 < M) {χ : DirichletCharacter K M}
    (hpar : χ (-1) = -((-1 : K) ^ n)) : klGenBernoulli n χ = 0 := by
  unfold klGenBernoulli
  suffices hsum : ∑ a ∈ range M,
      χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M)) = 0 by rw [hsum, mul_zero]
  have _ : Fact (1 < M) := ⟨hM⟩
  have h0 : χ (0 : ZMod M) = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hrg : range M = insert 0 (Ico 1 M) := by
    ext a; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrg, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_mul, zero_add]
  have hflip : ∑ a ∈ Ico 1 M, χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M)) =
      -(∑ a ∈ Ico 1 M, χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ ↦ M - a) (fun a ha ↦ by simp only [mem_Ico] at ha ⊢; omega)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by simp only [mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ ⟨M - b, by simp only [mem_Ico] at hb ⊢; omega,
        by simp only [mem_Ico] at hb; omega⟩)
      fun a ha ↦ ?_
    simp only [mem_Ico] at ha
    have hcast : ((M - a : ℕ) : ZMod M) = -(a : ZMod M) := by
      rw [Nat.cast_sub ha.2.le, ZMod.natCast_self, zero_sub]
    have hdiv : (((M - a : ℕ) : ℚ) / M) = 1 - (a : ℚ) / M := by
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub ha.2.le]; field_simp [hM0]
    rw [hcast, show -(a : ZMod M) = (-1 : ZMod M) * (a : ZMod M) by ring, map_mul, hpar, hdiv,
      Polynomial.bernoulli_eval_one_sub, map_mul, map_pow, map_neg, map_one]
    have hsq : ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by rw [← mul_pow]; simp
    symm
    calc -(-((-1 : K) ^ n) * χ a * ((-1 : K) ^ n *
          algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M))))
        = (((-1 : K) ^ n * (-1 : K) ^ n) *
          (χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / M)))) := by ring
      _ = _ := by rw [hsq, one_mul]
  exact (mul_eq_zero.mp (by linear_combination hflip : (2 : K) * _ = 0)).resolve_left two_ne_zero

/-- **Euler-factor removal under prime-power level change**: for any prime $p$, $n \ge 1$,
$r \ge 1$, and character $\chi$ of modulus $M \ge 1$,
$$B_{n, \chi_{M p^r}} = \bigl(1 - \chi(p) p^{n - 1}\bigr) B_{n, \chi}.$$ -/
theorem klGenBernoulli_changeLevel_prime_pow {K : Type*} [Field K] [CharZero K]
    {p n M r : ℕ} [Fact p.Prime] [NeZero M] (hn : 1 ≤ n) (hr : 1 ≤ r)
    (χ : DirichletCharacter K M) :
    klGenBernoulli n (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) =
      (1 - χ (p : ZMod M) * (p : K) ^ (n - 1)) * klGenBernoulli n χ := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (M * p ^ r) := ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r hp.ne_zero)⟩
  have hRstep : ∀ (m : ℕ), 0 < m →
      ((M * m : ℕ) : K) ^ (n - 1) * ∑ a ∈ range (M * m),
        χ (a : ZMod M) * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * m))) =
      klGenBernoulli n χ := fun m hm ↦ by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [sum_range_mul_eq_double M m (NeZero.pos M), klGenBernoulli]
    push_cast; rw [mul_pow, mul_assoc]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [show ∀ j : ℕ, χ ((b : ZMod M) + (M : ZMod M) * (j : ZMod M)) = χ b from fun j ↦ by
      rw [ZMod.natCast_self, zero_mul, add_zero], ← Finset.mul_sum]
    have hR' : (m : ℚ) ^ (n - 1) * ∑ j ∈ range m,
        (Polynomial.bernoulli n).eval (((b : ℚ) / M + j) / m) =
        (Polynomial.bernoulli n).eval ((b : ℚ) / M) :=
      mul_left_cancel₀ hm0 (by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]; exact klBernoulli_raabe m n hm _)
    have hRK := congrArg (algebraMap ℚ K) hR'
    simp only [map_mul, map_pow, map_natCast, map_sum] at hRK
    simp_rw [show ∀ j : ℕ, ((b : ℚ) + (M : ℚ) * (j : ℚ)) / ((M : ℚ) * m) =
        ((b : ℚ) / M + j) / m from fun j ↦ by field_simp [hm0, hM0]]
    calc (m : K) ^ (n - 1) * (χ b * ∑ j ∈ range m,
            algebraMap ℚ K ((Polynomial.bernoulli n).eval (((b : ℚ) / M + j) / m)))
        = χ b * ((m : K) ^ (n - 1) * ∑ j ∈ range m,
            algebraMap ℚ K ((Polynomial.bernoulli n).eval (((b : ℚ) / M + j) / m))) := by ring
      _ = _ := by rw [hRK]
  have hr0 : r ≠ 0 := by omega
  have hch : ∀ a : ℕ, (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) a =
      if p ∣ a then 0 else χ (a : ZMod M) := fun a ↦ by
    by_cases hpa : p ∣ a
    · rw [ite_eq_left hpa]
      exact MulChar.map_nonunit _ (by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc ↦ hp.not_dvd_one
          (hc.symm ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self p hr0) M) hpa))
    · rw [ite_eq_right hpa]
      by_cases hMa : Nat.Coprime a M
      · have hcop : IsCoprime (a : ℤ) ((M * p ^ r : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr
            (hMa.mul_right ((hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right r))
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right M (p ^ r)) hcop
      · rw [MulChar.map_nonunit _ (by
            rw [ZMod.isUnit_iff_coprime]
            exact fun hc ↦ hMa (hc.coprime_dvd_right (dvd_mul_right M (p ^ r)))),
          MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
  have hsplit : ∑ a ∈ range (M * p ^ r),
      (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) a *
        algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * p ^ r))) =
      ∑ a ∈ range (M * p ^ r), χ (a : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * p ^ r))) -
      χ (p : ZMod M) * ∑ b ∈ range (M * p ^ (r - 1)), χ (b : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / (M * p ^ (r - 1)))) := by
    have h1 : ∑ a ∈ range (M * p ^ r),
        (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) a *
          algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * p ^ r))) =
        ∑ a ∈ (range (M * p ^ r)).filter (fun a ↦ ¬p ∣ a), χ (a : ZMod M) *
          algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * p ^ r))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (range (M * p ^ r)) (fun a ↦ ¬p ∣ a)]
      have hzero : ∑ a ∈ (range (M * p ^ r)).filter (fun a ↦ ¬¬p ∣ a),
          (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) a *
            algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / (M * p ^ r))) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          rw [hch a, ite_eq_left (by simpa using (mem_filter.mp ha).2), zero_mul]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [hch a, ite_eq_right (mem_filter.mp ha).2]
    rw [eq_sub_iff_add_eq, h1]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (range (M * p ^ r)) (fun a ↦ ¬p ∣ a)]
    congr 1; symm; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ ↦ p * b)
      (fun b hb ↦ by
        simp only [mem_filter, mem_range, not_not] at hb ⊢
        exact ⟨by
          calc p * b < p * (M * p ^ (r - 1)) := Nat.mul_lt_mul_of_pos_left hb hp.pos
            _ = M * (p * p ^ (r - 1)) := by ring
            _ = M * p ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr], dvd_mul_right p b⟩)
      (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)
      (fun a ha ↦ by
        simp only [mem_filter, mem_range, not_not] at ha
        obtain ⟨b, rfl⟩ := ha.2
        refine ⟨b, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := p) ?_), rfl⟩
        calc p * b < M * p ^ r := ha.1
          _ = M * (p * p ^ (r - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hr]
          _ = p * (M * p ^ (r - 1)) := by ring)
      fun b _ ↦ ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv : ((b : ℚ) / (M * p ^ (r - 1))) = ((p * b : ℕ) : ℚ) / (M * p ^ r) := by
      have : (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      rw [this, Nat.cast_mul]; field_simp [hp0]
    rw [Nat.cast_mul, map_mul, mul_assoc, hdiv]
  change ((M * p ^ r : ℕ) : K) ^ (n - 1) * ∑ a ∈ range (M * p ^ r),
      (DirichletCharacter.changeLevel (dvd_mul_right M (p ^ r)) χ) a *
        algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / ((M * p ^ r : ℕ) : ℚ))) = _
  simp_rw [Nat.cast_mul, Nat.cast_pow]
  rw [hsplit, mul_sub]
  have hpow_r : ((M : K) * (p : K) ^ r) ^ (n - 1) =
      (p : K) ^ (n - 1) * ((M * p ^ (r - 1) : ℕ) : K) ^ (n - 1) := by
    rw [← mul_pow]; congr 1
    exact_mod_cast (by
      calc M * p ^ r = M * (p * p ^ (r - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        _ = p * (M * p ^ (r - 1)) := by ring)
  rw [show ((M : K) * (p : K) ^ r) ^ (n - 1) * ∑ a ∈ range (M * p ^ r), _ = klGenBernoulli n χ from
    by simpa [Nat.cast_mul, Nat.cast_pow] using hRstep (p ^ r) (pow_pos hp.pos r), hpow_r]
  have hr1 := hRstep (p ^ (r - 1)) (pow_pos hp.pos (r - 1))
  simp only [Nat.cast_pow] at hr1
  have h2 : (p : K) ^ (n - 1) * ((M * p ^ (r - 1) : ℕ) : K) ^ (n - 1) *
      (χ (p : ZMod M) * ∑ b ∈ range (M * p ^ (r - 1)),
        χ (b : ZMod M) * algebraMap ℚ K ((Polynomial.bernoulli n).eval
          ((b : ℚ) / ((M : ℚ) * (p : ℚ) ^ (r - 1))))) =
      χ (p : ZMod M) * (p : K) ^ (n - 1) * klGenBernoulli n χ := by
    rw [← hr1]; ring
  rw [h2]; ring

/-- Elementary Faulhaber $p$-adic bound $\|B_m\|_p \le p$ for every prime $p$ and
$m \in \mathbb{N}$. -/
theorem klBernoulli_norm_le_p (p m : ℕ) [Fact p.Prime] :
    ‖(bernoulli m : ℚ_[p])‖ ≤ (p : ℝ) := by
  have hp : p.Prime := Fact.out
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hF := sum_range_pow p m
    rw [Finset.sum_range_succ, Nat.choose_symm_add, Nat.choose_one_right, Nat.add_sub_cancel_left,
      pow_one] at hF
    have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
    have hpm : (p : ℚ) * bernoulli m =
        ∑ k ∈ range p, (k : ℚ) ^ m -
          ∑ i ∈ range m, bernoulli i * (m.choose i : ℚ) *
            ((p : ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ)) := by
      have hterm : bernoulli m * ((m + 1 : ℕ) : ℚ) * (p : ℚ) / (m + 1 : ℚ) =
          (p : ℚ) * bernoulli m := by push_cast; field_simp [hm1]
      have hsub : ∑ i ∈ range m, bernoulli i * ((m + 1).choose i : ℚ) *
            (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ) =
          ∑ i ∈ range m, bernoulli i * (m.choose i : ℚ) *
            ((p : ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := mem_range.mp hi
        have hr0 : ((m + 1 - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hch : ((m + 1 - i : ℕ) : ℚ) * ((m + 1).choose i : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose i : ℚ) := by
          have hn : (m + 1 - i) * (m + 1).choose i = (m + 1) * m.choose i := by
            have h1 := Nat.add_one_mul_choose_eq m (m - i)
            rw [Nat.choose_symm (by omega), show m - i + 1 = m + 1 - i by omega,
              ← Nat.choose_symm (by omega : m + 1 - i ≤ m + 1),
              show m + 1 - (m + 1 - i) = i by omega] at h1
            linarith
          exact_mod_cast hn
        push_cast at hch; field_simp [hm1, hr0]
        linear_combination bernoulli i * (p : ℚ) ^ (m + 1 - i) * hch
      rw [hterm, hsub] at hF; linear_combination -hF
    have hpb : ‖((((p : ℚ) * bernoulli m : ℚ) : ℚ_[p]))‖ ≤ 1 := by
      rw [hpm, Rat.cast_sub, Rat.cast_sum, Rat.cast_sum]
      refine (ultra_sub_le _ _).trans (max_le ?_ ?_)
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ by
          push_cast; rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one (k : ℤ_[p]))
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi ↦ ?_
        have him : i < m := mem_range.mp hi
        set r := m + 1 - i
        have hr2 : 2 ≤ r := by omega
        push_cast; rw [norm_mul, norm_mul, norm_div, norm_pow, Padic.norm_p]
        have hv : multiplicity p r ≤ r - 1 := by
          have h1 : p ^ multiplicity p r ≤ r := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p r)
          have h2 : r < p ^ r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le r)
          have hlt : multiplicity p r < r :=
            (Nat.pow_lt_pow_iff_right hp.one_lt).mp (h1.trans_lt h2)
          omega
        have hfrac : (p : ℝ)⁻¹ ^ r / ‖(r : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega)),
            Padic.valuation_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul]
          calc (p : ℝ)⁻¹ ^ r * (p : ℝ) ^ multiplicity p r
              ≤ (p : ℝ)⁻¹ ^ r * (p : ℝ) ^ (r - 1) := by gcongr; exact_mod_cast hp.one_le
            _ = (p : ℝ)⁻¹ := by
                rw [show (p : ℝ)⁻¹ ^ r = (p : ℝ)⁻¹ ^ (r - 1) * (p : ℝ)⁻¹ by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                  mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero),
                  one_pow, one_mul]
        calc ‖(bernoulli i : ℚ_[p])‖ * ‖((m.choose i : ℕ) : ℚ_[p])‖ *
              ((p : ℝ)⁻¹ ^ r / ‖(r : ℚ_[p])‖)
            ≤ (p : ℝ) * 1 * (p : ℝ)⁻¹ := by
              gcongr
              · exact ih i him
              · exact PadicInt.norm_le_one (m.choose i : ℤ_[p])
          _ = 1 := by rw [mul_one, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero)]
    rw [Rat.cast_mul, Rat.cast_natCast, norm_mul, Padic.norm_p] at hpb
    have hmul := mul_le_mul_of_nonneg_left hpb (Nat.cast_nonneg p)
    rwa [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_mul, mul_one] at hmul

/-- **Bernoulli Limit at the Pole**: for odd prime $p$ and $n_k = (p - 1) p^k$ ($k \ge 1$),
$\|B_{n_k} - (1 - 1/p)\|_p \le p^{-k}$. -/
theorem klBernoulli_tendsto_one_sub_inv_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ k : ℕ, 1 ≤ k →
      ‖(bernoulli ((p - 1) * p ^ k) : ℚ_[p]) - (1 - (p : ℚ_[p])⁻¹)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  intro k hk; set n := (p - 1) * p ^ k
  have hn_pos : 0 < n := Nat.mul_pos (by omega) (pow_pos hp.pos k)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hF_div : (∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) - (bernoulli n : ℚ) =
      ∑ j ∈ Ico 1 (n + 1), (bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) *
        (p : ℚ) ^ j / (n + 1 : ℚ)) := by
    have hF := sum_range_pow p n
    have hrg : range p = insert 0 (Ico 1 p) := by
      ext a; simp only [mem_range, mem_insert, mem_Ico]; have := hp.pos; omega
    rw [hrg, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow hn_pos.ne', zero_add] at hF
    have hrhs : ∑ i ∈ range (n + 1), bernoulli i * ((n + 1).choose i : ℚ) *
        (p : ℚ) ^ (n + 1 - i) / (n + 1 : ℚ) =
        (p : ℚ) * bernoulli n + (p : ℚ) * ∑ j ∈ Ico 1 (n + 1),
          bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) * (p : ℚ) ^ j / (n + 1 : ℚ) := by
      rw [Finset.sum_range_succ, Nat.choose_symm_add, Nat.choose_one_right, Nat.add_sub_cancel_left,
        pow_one, show bernoulli n * ((n + 1 : ℕ) : ℚ) * (p : ℚ) / (n + 1 : ℚ) =
          (p : ℚ) * bernoulli n by
            have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
            push_cast; field_simp [hn1], add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ n - i)
        (fun i hi ↦ by simp only [mem_range, mem_Ico] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨n - j, by simp only [mem_Ico, mem_range] at hj ⊢; omega,
          by simp only [mem_Ico] at hj; omega⟩)
        fun i hi ↦ by
          rw [Nat.sub_sub_self (mem_range.mp hi).le,
            show n + 1 - i = (n - i) + 1 by have := mem_range.mp hi; omega, pow_succ']; ring
    rw [hrhs] at hF; field_simp [hp0] at hF ⊢; linear_combination hF
  have heuler : ‖((∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) : ℚ_[p]) - (1 - (p : ℚ_[p])⁻¹)‖ ≤
      (p : ℝ) ^ (-(k : ℤ)) := by
    have hsum1 : (1 - (p : ℚ)⁻¹) = (∑ _a ∈ Ico 1 p, (1 : ℚ)) / (p : ℚ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_le,
        Nat.cast_one]; field_simp [hp0]
    have hdiff : ((∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) : ℚ_[p]) - (1 - (p : ℚ_[p])⁻¹) =
        (∑ a ∈ Ico 1 p, ((a : ℚ_[p]) ^ n - 1)) / (p : ℚ_[p]) := by
      simpa using congrArg (Rat.cast (K := ℚ_[p]))
        (by rw [hsum1, ← sub_div, ← Finset.sum_sub_distrib] :
          (∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) - (1 - (p : ℚ)⁻¹) =
          (∑ a ∈ Ico 1 p, ((a : ℚ) ^ n - 1)) / (p : ℚ))
    rw [hdiff, norm_div, Padic.norm_p, div_inv_eq_mul]
    have hle : ‖∑ a ∈ Ico 1 p, ((a : ℚ_[p]) ^ n - 1)‖ ≤ (p : ℝ) ^ (-(k + 1 : ℤ)) :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (zpow_nonneg (Nat.cast_nonneg p) _) fun a ha ↦ by
          have hcop : Nat.Coprime a (p ^ (k + 1)) :=
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1
              (mem_Ico.mp ha).2)).symm.pow_right (k + 1)
          have htot : Nat.totient (p ^ (k + 1)) = n := by
            rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]; simp [n, mul_comm]
          obtain ⟨m, hm⟩ : (p ^ (k + 1) : ℤ) ∣ ((a ^ n : ℕ) : ℤ) - 1 := by
            rw [← Int.modEq_iff_dvd]
            exact (Int.natCast_modEq_iff.mpr (htot ▸ Nat.ModEq.pow_totient hcop)).symm
          have hcast : (a : ℚ_[p]) ^ n - 1 = (p : ℚ_[p]) ^ (k + 1) * (m : ℚ_[p]) := by
            exact_mod_cast hm
          rw [hcast, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
          exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
            (PadicInt.norm_le_one (m : ℤ_[p]))
    calc _ ≤ (p : ℝ) ^ (-(k + 1 : ℤ)) * (p : ℝ) := by gcongr
      _ = (p : ℝ) ^ (-(k : ℤ)) := by
        rw [← zpow_add_one₀ (by exact_mod_cast hp.ne_zero)]; congr 1; omega
  have hrem : ‖∑ j ∈ Ico 1 (n + 1), ((bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) *
      (p : ℚ) ^ j / (n + 1 : ℚ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zpow_nonneg (Nat.cast_nonneg p) _) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1; have hjn : j ≤ n := by have := (mem_Ico.mp hj).2; omega
    have hch : ((n + 1).choose (n - j) : ℚ) / (n + 1 : ℚ) =
        ((n : ℚ) / ((j : ℚ) * (j + 1 : ℚ))) * ((n - 1).choose (j - 1) : ℚ) := by
      have h1 : (n + 1).choose (n - j) = (n + 1).choose (j + 1) := by
        rw [show n - j = (n + 1) - (j + 1) by omega, Nat.choose_symm (by omega)]
      have h2q : ((j + 1 : ℕ) : ℚ) * ((n + 1).choose (j + 1) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (n.choose j : ℚ) := by
        exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n j).symm)
      have h3q : (j : ℚ) * (n.choose j : ℚ) = (n : ℚ) * ((n - 1).choose (j - 1) : ℚ) := by
        exact_mod_cast (by
          rw [mul_comm]
          simpa [Nat.sub_add_cancel hj1, Nat.sub_add_cancel hn_pos] using
            (Nat.add_one_mul_choose_eq (n - 1) (j - 1)).symm)
      rw [h1]
      have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
      have hj0 : (j : ℚ) ≠ 0 := by positivity
      have hj10 : (j + 1 : ℚ) ≠ 0 := by positivity
      field_simp [hn1, hj0, hj10]; push_cast at h2q
      linear_combination (j : ℚ) * h2q + (n + 1 : ℚ) * h3q
    rw [show bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) * (p : ℚ) ^ j / (n + 1 : ℚ) =
      bernoulli (n - j) * ((n - 1).choose (j - 1) : ℚ) * (n : ℚ) *
        ((p : ℚ) ^ j / ((j : ℚ) * (j + 1 : ℚ))) by
      rw [show bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) * (p : ℚ) ^ j / (n + 1 : ℚ) =
        bernoulli (n - j) * (((n + 1).choose (n - j) : ℚ) / (n + 1 : ℚ)) * (p : ℚ) ^ j by ring,
        hch]; ring]
    push_cast
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
      have hnm1 : Odd (n - 1) ∧ 1 < n - 1 := by
        have hpk : 3 ≤ p ^ k := (by omega : 3 ≤ p).trans (Nat.le_self_pow (by omega) p)
        have hne : n = 2 * (m * p ^ k) := by
          dsimp only [n]; rw [show p - 1 = 2 * m by omega]; ring
        have hmpk : 3 ≤ m * p ^ k := by nlinarith
        refine ⟨⟨m * p ^ k - 1, by omega⟩, by omega⟩
      rw [bernoulli_eq_zero_of_odd hnm1.1 hnm1.2]; simp
    · rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Padic.norm_p]
      have hn_norm : ‖(n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [show (n : ℚ_[p]) = ((p - 1 : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ k by simp [n],
          norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact mul_le_of_le_one_left (zpow_nonneg (Nat.cast_nonneg p) _)
          (PadicInt.norm_le_one ((p - 1 : ℕ) : ℤ_[p]))
      have hfrac : (p : ℝ)⁻¹ ^ j / ‖(j : ℚ_[p]) * ((j : ℚ_[p]) + 1)‖ ≤ (p : ℝ)⁻¹ := by
        have hv : multiplicity p (j * (j + 1)) ≤ j - 1 := by
          have hcop : Nat.Coprime j (j + 1) :=
            Nat.coprime_self_add_right.mpr (Nat.coprime_one_right j)
          rw [Nat.multiplicity_mul (by omega) (by omega)]
          have hmax : multiplicity p j = 0 ∨ multiplicity p (j + 1) = 0 := by
            by_cases hd1 : p ∣ j
            · right; apply multiplicity_eq_zero_of_not_dvd
              intro hd2; exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hd2 hd1)
            · left; exact multiplicity_eq_zero_of_not_dvd hd1
          have hpow3 : ∀ r : ℕ, 2 ≤ r → r + 1 < 3 ^ r := fun r hr ↦ by
            induction r with
            | zero => omega
            | succ m ih =>
              rcases eq_or_ne m 1 with rfl | _
              · decide
              · have := ih (by omega); rw [pow_succ']; omega
          have h3j := hpow3 j hj2
          have hle : ∀ t, 0 < t → t ≤ j + 1 → multiplicity p t ≤ j - 1 := fun t ht0 htle ↦ by
            by_contra hgt; push Not at hgt
            have h1 := Nat.le_of_dvd ht0 (pow_multiplicity_dvd p t)
            have h2 : 3 ^ j ≤ p ^ multiplicity p t :=
              (Nat.pow_le_pow_left hp3 j).trans (Nat.pow_le_pow_right hp.pos (by omega))
            omega
          have hle_j := hle j (by omega) (by omega)
          have hle_j1 := hle (j + 1) (by omega) le_rfl
          rcases hmax with h0 | h0 <;> omega
        rw [show (j : ℚ_[p]) * ((j : ℚ_[p]) + 1) = ((j * (j + 1) : ℕ) : ℚ_[p]) by push_cast; ring,
          div_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by positivity))),
          Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by positivity)),
          Padic.valuation_natCast, zpow_neg, zpow_natCast]
        calc (p : ℝ)⁻¹ ^ j = (p : ℝ)⁻¹ * ((p : ℝ) ^ (j - 1))⁻¹ := by
              rw [← inv_pow, ← pow_succ', Nat.sub_add_cancel (by omega)]
          _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) ^ multiplicity p (j * (j + 1)))⁻¹ := by
              gcongr; exact_mod_cast hp.one_le
      calc _ ≤ (p : ℝ) * 1 * (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ)⁻¹ := by
            gcongr
            · exact klBernoulli_norm_le_p p (n - j)
            · exact PadicInt.norm_le_one ((n - 1).choose (j - 1) : ℤ_[p])
        _ = (p : ℝ) ^ (-(k : ℤ)) := by
            rw [mul_one, mul_right_comm, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_mul]
  have hcast : ((∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) : ℚ_[p]) - (bernoulli n : ℚ_[p]) =
      ∑ j ∈ Ico 1 (n + 1), ((bernoulli (n - j) * ((n + 1).choose (n - j) : ℚ) *
        (p : ℚ) ^ j / (n + 1 : ℚ) : ℚ) : ℚ_[p]) := by
    rw [← Rat.cast_sum, ← hF_div, Rat.cast_sub, Rat.cast_div]
  rw [show (bernoulli n : ℚ_[p]) - (1 - (p : ℚ_[p])⁻¹) =
    (((∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) : ℚ_[p]) - (1 - (p : ℚ_[p])⁻¹)) -
    (((∑ a ∈ Ico 1 p, (a : ℚ) ^ n) / (p : ℚ) : ℚ_[p]) - (bernoulli n : ℚ_[p])) by ring, hcast]
  exact (ultra_sub_le _ _).trans (max_le heuler hrem)

end GeneralizedBernoulli

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
