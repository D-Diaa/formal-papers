/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Ordinal.FormalCantor
public import PaperLib.SetTheory.Ordinal.Hessenberg

/-!
# Exponential Towers, the First Epsilon Number $\varepsilon_0$, and Gentzen's Jump Operator

This module formalizes finite-height base-$b$ exponential towers `PaperLib.Ordinal.expTower`
($b_m(\beta)$), the base-$\omega$ exponential tower `PaperLib.Ordinal.omegaTower` ($\omega_m$), the
tower characterization and arithmetic closure of ordinals below the first epsilon number
$\varepsilon_0$ (`Ordinal.epsilon 0`), finite-base single-monomial decompositions, doubling bounds,
and height-$2$ tower absorption bounds for finite bases $b > 2$, Gentzen's jump operator
`PaperLib.Ordinal.gentzenJump` and its iterates `PaperLib.Ordinal.gentzenJumpIter` reducing
transfinite induction up to $\omega_m$ to arithmetic induction, and exact $\omega$-tower
evaluations of finite-base towers at $\omega^2$. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Ordinal.expTower`: $m$-fold iterated base-$b$ exponential tower $b_m(\beta)$ on
  `Ordinal`.
* `PaperLib.Ordinal.omegaTower`: finite-height base-$\omega$ exponential tower $\omega_m$ with
  $\omega_0 = 1$ and $\omega_{m+1} = \omega^{\omega_m}$.
* `PaperLib.Ordinal.gentzenJump`: Gentzen's jump operator $\mathsf{j}[P](\alpha)$ on ordinal
  predicates.
* `PaperLib.Ordinal.gentzenJumpIter`: $m$-fold iterated Gentzen jump $\mathsf{j}^m[P]$.

## Main results

* `PaperLib.Ordinal.omegaTower_lt_epsilon_zero`,
  `PaperLib.Ordinal.lt_epsilon_zero_iff_exists_lt_omegaTower`: $\omega$-tower supremum
  characterization of $\varepsilon_0$.
* `PaperLib.Ordinal.opow_lt_epsilon_zero`, `PaperLib.Ordinal.expTower_lt_epsilon_zero`,
  `PaperLib.Ordinal.nadd_lt_epsilon_zero`, `PaperLib.Ordinal.nmul_lt_epsilon_zero`,
  `PaperLib.Ordinal.naddList_lt_epsilon_zero`: closure of $[0, \varepsilon_0)$ under
  exponentiation, iterated towers, and Hessenberg natural operations.
* `PaperLib.Ordinal.natCast_opow_eq_omega0_opow_mul`,
  `PaperLib.Ordinal.nadd_self_natCast_opow`, `PaperLib.Ordinal.natCast_opow_add_self_le`,
  `PaperLib.Ordinal.nmul_self_expTower_two`, `PaperLib.Ordinal.one_nadd_expTower_two_nmul_lt`,
  `PaperLib.Ordinal.nadd_nmul_expTower_two_lt`,
  `PaperLib.Ordinal.nadd_nmul_lt_nadd_nmul_of_pos_right`: finite-base single-monomial
  decompositions, doubling bounds, and height-$2$ absorption bounds for bases $b > 2$.
* `PaperLib.Ordinal.isProgressive_gentzenJump`, `PaperLib.Ordinal.isProgressive_gentzenJumpIter`,
  `PaperLib.Ordinal.exists_lt_omega0_opow_mul_natCast`,
  `PaperLib.Ordinal.apply_of_isProgressive_of_lt_omegaTower`: preservation of `Order.IsProgressive`
  under Gentzen's jump and constructive step-down along $\omega_m$.
* `PaperLib.Ordinal.natCast_opow_omegaTower_succ`, `PaperLib.Ordinal.natCast_opow_omega0_sq`,
  `PaperLib.Ordinal.expTower_natCast_succ_omega0_sq`,
  `PaperLib.Ordinal.natCast_opow_expTower_natCast_omega0_sq`: exact $\omega$-tower evaluations of
  finite-base towers at $\omega^2$.

## References

* G. Gentzen, *Beweisbarkeit und Unbeweisbarkeit von Anfangsfällen der transfiniten Induktion in
  der reinen Zahlentheorie*, Math. Ann. **119** (1943), 140–161, `doi:10.1007/bf01564760`.
* K. Schütte, *Proof Theory*, Grundlehren der mathematischen Wissenschaften **225**,
  Springer-Verlag, Berlin, 1977, `doi:10.1007/978-3-642-66473-1`.
* W. Pohlers, *Proof Theory: The First Step into Impredicativity*, Universitext, Springer,
  Berlin, 2008, `doi:10.1007/978-3-540-69319-2`.
* W. Sierpiński, *Cardinal and Ordinal Numbers*, Monografie Matematyczne **34**, Państwowe
  Wydawnictwo Naukowe, Warsaw, 1958.
-/

open Order
open scoped Ordinal

universe u

namespace PaperLib.Ordinal

open _root_.Ordinal

/-! ### Exponential Towers and the First Epsilon Number $\varepsilon_0$ -/

section ExponentialTowersAndEpsilonZero

/-- The $m$-fold iterated base-$b$ exponential tower $b_m(\beta)$ on ordinals, defined recursively
on $m \in \mathbb{N}$ by $b_0(\beta) = \beta$ and $b_{m+1}(\beta) = b^{b_m(\beta)}$. -/
@[expose] public noncomputable def expTower (b : Ordinal.{u}) :
    ℕ → Ordinal.{u} → Ordinal.{u}
  | 0, β => β
  | m + 1, β => b ^ expTower b m β

/-- Unfolding identity for `PaperLib.Ordinal.expTower` via `Function.iterate`. -/
public lemma expTower_def (b : Ordinal.{u}) (m : ℕ) (β : Ordinal.{u}) :
    expTower b m β = (fun x : Ordinal.{u} ↦ b ^ x)^[m] β := by
  induction m generalizing β with
  | zero => rfl
  | succ m ih => rw [expTower, ih, Function.iterate_succ_apply']

/-- Height-$0$ base case of `PaperLib.Ordinal.expTower`: $b_0(\beta) = \beta$. -/
@[simp, grind =]
public theorem expTower_zero (b β : Ordinal.{u}) : expTower b 0 β = β := rfl

/-- Successor-height step of `PaperLib.Ordinal.expTower`: $b_{m+1}(\beta) = b^{b_m(\beta)}$. -/
@[simp, grind =]
public theorem expTower_succ (b : Ordinal.{u}) (m : ℕ) (β : Ordinal.{u}) :
    expTower b (m + 1) β = b ^ expTower b m β := rfl

/-- Height-$1$ evaluation of `PaperLib.Ordinal.expTower`: $b_1(\beta) = b^\beta$. -/
public theorem expTower_one (b β : Ordinal.{u}) : expTower b 1 β = b ^ β := rfl

/-- Height-$2$ evaluation of `PaperLib.Ordinal.expTower`: $b_2(\beta) = b^{b^\beta}$. -/
public theorem expTower_two (b β : Ordinal.{u}) : expTower b 2 β = b ^ b ^ β := rfl

/-- The finite-height base-$\omega$ exponential tower $\omega_m$, defined recursively on
$m \in \mathbb{N}$ by $\omega_0 = 1$ and $\omega_{m+1} = \omega^{\omega_m}$. -/
@[expose] public noncomputable def omegaTower : ℕ → Ordinal.{u}
  | 0 => 1
  | m + 1 => ω ^ omegaTower m

/-- Unfolding identity for `PaperLib.Ordinal.omegaTower` via `PaperLib.Ordinal.expTower`. -/
public lemma omegaTower_def (m : ℕ) : omegaTower.{u} m = expTower ω m 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [omegaTower, ih, expTower_succ]

/-- Height-$0$ base case of `PaperLib.Ordinal.omegaTower`: $\omega_0 = 1$. -/
@[simp, grind =]
public theorem omegaTower_zero : omegaTower.{u} 0 = 1 := rfl

/-- Successor-height step of `PaperLib.Ordinal.omegaTower`: $\omega_{m+1} = \omega^{\omega_m}$. -/
@[simp, grind =]
public theorem omegaTower_succ (m : ℕ) : omegaTower.{u} (m + 1) = ω ^ omegaTower.{u} m := rfl

/-- Height-$1$ evaluation of `PaperLib.Ordinal.omegaTower`: $\omega_1 = \omega$. -/
public theorem omegaTower_one : omegaTower.{u} 1 = ω := by
  simp [omegaTower]

/-- Height-$2$ evaluation of `PaperLib.Ordinal.omegaTower`: $\omega_2 = \omega^\omega$. -/
public theorem omegaTower_two : omegaTower.{u} 2 = ω ^ (ω : Ordinal.{u}) := by
  simp [omegaTower]

/-- Every positive-height exponential tower with positive base $b > 0$ satisfies
$1 \le b_{m+1}(\beta)$. -/
public theorem one_le_expTower_succ {b : Ordinal.{u}} (hb : 0 < b) (m : ℕ) (β : Ordinal.{u}) :
    1 ≤ expTower b (m + 1) β := by
  rw [expTower_succ]
  exact Order.one_le_iff_pos.mpr (opow_pos (expTower b m β) hb)

/-- Every positive-height exponential tower with positive base $b > 0$ is strictly positive:
$0 < b_{m+1}(\beta)$. -/
public theorem expTower_succ_pos {b : Ordinal.{u}} (hb : 0 < b) (m : ℕ) (β : Ordinal.{u}) :
    0 < expTower b (m + 1) β :=
  zero_lt_one.trans_le (one_le_expTower_succ hb m β)

/-- For every base $b > 1$ and height $m \in \mathbb{N}$, the exponential tower
$\beta \mapsto b_m(\beta)$ is strictly monotone. -/
public theorem strictMono_expTower {b : Ordinal.{u}} (hb : 1 < b) (m : ℕ) :
    StrictMono (expTower b m) := by
  induction m with
  | zero => exact strictMono_id
  | succ m ih => exact (isNormal_opow hb).strictMono.comp ih

/-- Strict order-cancellation equivalence for `PaperLib.Ordinal.expTower` when $1 < b$. -/
public theorem expTower_lt_expTower_iff {b : Ordinal.{u}} (hb : 1 < b) (m : ℕ)
    {α β : Ordinal.{u}} :
    expTower b m α < expTower b m β ↔ α < β :=
  (strictMono_expTower hb m).lt_iff_lt

/-- Weak order-cancellation equivalence for `PaperLib.Ordinal.expTower` when $1 < b$. -/
public theorem expTower_le_expTower_iff {b : Ordinal.{u}} (hb : 1 < b) (m : ℕ)
    {α β : Ordinal.{u}} :
    expTower b m α ≤ expTower b m β ↔ α ≤ β :=
  (strictMono_expTower hb m).le_iff_le

/-- Monotonicity of `PaperLib.Ordinal.expTower` in the base: if $b_1 \le b_2$ and $1 < b_2$, then
$(b_1)_m(\beta) \le (b_2)_m(\beta)$. -/
public theorem expTower_mono_left {b₁ b₂ : Ordinal.{u}} (hb : b₁ ≤ b₂) (hb₂ : 1 < b₂) (m : ℕ)
    (β : Ordinal.{u}) : expTower b₁ m β ≤ expTower b₂ m β := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [expTower_succ, expTower_succ]
    exact (opow_le_opow_left _ hb).trans ((opow_le_opow_iff_right hb₂).mpr ih)

/-- Iteration representation of the $\omega$-tower:
$\omega_m = (a \mapsto \omega^a)^{[m+1]}(0)$. -/
public theorem omegaTower_eq_iterate (m : ℕ) :
    omegaTower.{u} m = (fun a : Ordinal.{u} ↦ ω ^ a)^[m + 1] 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [omegaTower_succ, ih,
      ← Function.iterate_succ_apply' (fun a : Ordinal.{u} ↦ ω ^ a) (m + 1) 0]

/-- The $\omega$-tower sequence $m \mapsto \omega_m$ is strictly monotone. -/
public theorem strictMono_omegaTower : StrictMono omegaTower.{u} := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  induction m with
  | zero => simp [one_lt_omega0]
  | succ m ih =>
    rw [omegaTower_succ, omegaTower_succ]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr ih

/-- Strict order-cancellation equivalence for `PaperLib.Ordinal.omegaTower`. -/
@[simp, grind =]
public theorem omegaTower_lt_omegaTower_iff {m n : ℕ} :
    omegaTower.{u} m < omegaTower.{u} n ↔ m < n :=
  strictMono_omegaTower.lt_iff_lt

/-- Weak order-cancellation equivalence for `PaperLib.Ordinal.omegaTower`. -/
@[simp, grind =]
public theorem omegaTower_le_omegaTower_iff {m n : ℕ} :
    omegaTower.{u} m ≤ omegaTower.{u} n ↔ m ≤ n :=
  strictMono_omegaTower.le_iff_le

/-- Every finite-height $\omega$-tower lies strictly below $\varepsilon_0$:
$\omega_m < \varepsilon_0$. -/
public theorem omegaTower_lt_epsilon_zero (m : ℕ) : omegaTower.{u} m < ε₀ := by
  rw [omegaTower_eq_iterate]
  exact iterate_omega0_opow_lt_epsilon_zero (m + 1)

/-- Characterization of $\varepsilon_0$ as the supremum of the finite-height $\omega$-towers:
$\alpha < \varepsilon_0$ if and only if $\alpha < \omega_m$ for some $m \in \mathbb{N}$. -/
public theorem lt_epsilon_zero_iff_exists_lt_omegaTower {α : Ordinal.{u}} :
    α < ε₀ ↔ ∃ m : ℕ, α < omegaTower m := by
  rw [lt_epsilon_zero]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.trans_le ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨m + 1, by rwa [← omegaTower_eq_iterate]⟩⟩
  rw [omegaTower_eq_iterate, Function.iterate_succ_apply]
  exact Monotone.iterate (isNormal_opow one_lt_omega0).monotone n zero_le

/-- Closure of $[0, \varepsilon_0)$ under ordinal exponentiation with any base $b \le \omega$: if
$\alpha < \varepsilon_0$, then $b^\alpha < \varepsilon_0$. -/
public theorem opow_lt_epsilon_zero {b α : Ordinal.{u}} (hb : b ≤ ω) (hα : α < ε₀) :
    b ^ α < ε₀ := by
  calc b ^ α
      ≤ ω ^ α := opow_le_opow_left α hb
    _ < ω ^ ε₀ := (opow_lt_opow_iff_right one_lt_omega0).mpr hα
    _ = ε₀ := omega0_opow_epsilon 0

/-- Closure of $[0, \varepsilon_0)$ under base-$\omega$ exponentiation: if $\alpha < \varepsilon_0$,
then $\omega^\alpha < \varepsilon_0$. -/
public theorem omega0_opow_lt_epsilon_zero {α : Ordinal.{u}} (hα : α < ε₀) : ω ^ α < ε₀ :=
  opow_lt_epsilon_zero le_rfl hα

/-- Closure of $[0, \varepsilon_0)$ under arbitrary finite-height exponential towers with base
$b \le \omega$: if $\alpha < \varepsilon_0$, then $b_m(\alpha) < \varepsilon_0$. -/
public theorem expTower_lt_epsilon_zero {b α : Ordinal.{u}} (hb : b ≤ ω) (m : ℕ)
    (hα : α < ε₀) :
    expTower b m α < ε₀ := by
  induction m with
  | zero => exact hα
  | succ m ih => exact opow_lt_epsilon_zero hb ih

/-- Closure of $[0, \varepsilon_0)$ under the Hessenberg natural sum $\alpha \# \beta$. -/
public theorem nadd_lt_epsilon_zero {α β : Ordinal.{u}} (hα : α < ε₀) (hβ : β < ε₀) :
    nadd α β < ε₀ := by
  rw [← omega0_opow_epsilon 0] at hα hβ ⊢
  exact nadd_lt_omega0_opow hα hβ

/-- Closure of $[0, \varepsilon_0)$ under standard ordinal addition $\alpha + \beta$. -/
public theorem add_lt_epsilon_zero {α β : Ordinal.{u}} (hα : α < ε₀) (hβ : β < ε₀) :
    α + β < ε₀ :=
  (add_le_nadd α β).trans_lt (nadd_lt_epsilon_zero hα hβ)

/-- Closure of $[0, \varepsilon_0)$ under the Hessenberg natural product $\alpha \otimes \beta$. -/
public theorem nmul_lt_epsilon_zero {α β : Ordinal.{u}} (hα : α < ε₀) (hβ : β < ε₀) :
    nmul α β < ε₀ := by
  rw [← omega0_opow_epsilon 0, lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt] at hα hβ ⊢
  intro e he
  rw [cnfCoeff_nmul] at he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := mem_support_cnfMul he
  exact nadd_lt_epsilon_zero (hα e₁ he₁) (hβ e₂ he₂)

/-- Closure of $[0, \varepsilon_0)$ under standard ordinal multiplication $\alpha \cdot \beta$. -/
public theorem mul_lt_epsilon_zero {α β : Ordinal.{u}} (hα : α < ε₀) (hβ : β < ε₀) :
    α * β < ε₀ :=
  (mul_le_nmul α β).trans_lt (nmul_lt_epsilon_zero hα hβ)

/-- Closure of $[0, \varepsilon_0)$ under the finite-list Hessenberg natural sum `naddList`. -/
public theorem naddList_lt_epsilon_zero {αs : List Ordinal.{u}} (h : ∀ a ∈ αs, a < ε₀) :
    naddList αs < ε₀ := by
  induction αs with
  | nil => exact epsilon_pos 0
  | cons a αs ih =>
    rw [naddList_cons]
    exact nadd_lt_epsilon_zero (h a List.mem_cons_self)
      (ih fun β hβ ↦ h β (List.mem_cons_of_mem a hβ))

/-- Characterization of `naddList αs < ε₀`: the finite-list natural sum lies below $\varepsilon_0$
if and only if every member of `αs` lies below $\varepsilon_0$. -/
public theorem naddList_lt_epsilon_zero_iff {αs : List Ordinal.{u}} :
    naddList αs < ε₀ ↔ ∀ a ∈ αs, a < ε₀ :=
  ⟨fun h _ ha ↦ (le_naddList_of_mem ha).trans_lt h, naddList_lt_epsilon_zero⟩

end ExponentialTowersAndEpsilonZero

/-! ### Finite-Base Monomial Decompositions and Tower Absorption Bounds -/

section MonomialDecompositionsAndAbsorptionBounds

/-- For any finite base $b > 1$ and ordinal $\delta$, the ordinal power $b^\delta$ decomposes via
Euclidean division by $\omega$ as $\omega^{\delta / \omega} \cdot b^{\delta \bmod \omega}$. -/
public theorem natCast_opow_eq_omega0_opow_div_mul {b : ℕ} (hb : 1 < b) (δ : Ordinal.{u}) :
    (b : Ordinal.{u}) ^ δ = ω ^ (δ / ω) * (b : Ordinal.{u}) ^ (δ % ω) := by
  conv_lhs => rw [← div_add_mod δ ω]
  rw [opow_add, opow_mul, natCast_opow_omega0 hb]

/-- Single-monomial base-$\omega$ Cantor normal form decomposition of $b^\delta$ for any finite
base $b > 1$: writing $r = (\delta \bmod \omega).\mathrm{card}.\mathrm{toNat} \in \mathbb{N}$,
we have $b^\delta = \omega^{\delta / \omega} \cdot (b^r : \mathbb{N})$. -/
public theorem natCast_opow_eq_omega0_opow_mul {b : ℕ} (hb : 1 < b) (δ : Ordinal.{u}) :
    (b : Ordinal.{u}) ^ δ = ω ^ (δ / ω) * ((b ^ (δ % ω).card.toNat : ℕ) : Ordinal.{u}) := by
  obtain ⟨r, hr⟩ := lt_omega0.mp (mod_lt δ omega0_ne_zero)
  rw [natCast_opow_eq_omega0_opow_div_mul hb δ, hr, card_nat, Cardinal.toNat_natCast, opow_natCast]
  push_cast
  rfl

/-- For any finite base $b > 1$, the diagonal Hessenberg natural sum $b^\delta \# b^\delta$ equals
$b^\delta \cdot 2$. -/
public theorem nadd_self_natCast_opow {b : ℕ} (hb : 1 < b) (δ : Ordinal.{u}) :
    nadd ((b : Ordinal.{u}) ^ δ) ((b : Ordinal.{u}) ^ δ) = (b : Ordinal.{u}) ^ δ * 2 := by
  let r := (δ % ω).card.toNat
  calc nadd ((b : Ordinal.{u}) ^ δ) ((b : Ordinal.{u}) ^ δ)
      = nadd (ω ^ (δ / ω) * ((b ^ r : ℕ) : Ordinal.{u}))
          (ω ^ (δ / ω) * ((b ^ r : ℕ) : Ordinal.{u})) := by
            rw [← natCast_opow_eq_omega0_opow_mul hb δ]
    _ = ω ^ (δ / ω) * ((b ^ r + b ^ r : ℕ) : Ordinal.{u}) :=
          nadd_omega0_opow_mul_natCast (δ / ω) (b ^ r) (b ^ r)
    _ = ω ^ (δ / ω) * (((b ^ r) * 2 : ℕ) : Ordinal.{u}) := by rw [← mul_two]
    _ = (ω ^ (δ / ω) * ((b ^ r : ℕ) : Ordinal.{u})) * 2 := by
          push_cast
          rw [mul_assoc]
    _ = (b : Ordinal.{u}) ^ δ * 2 := by rw [natCast_opow_eq_omega0_opow_mul hb δ]

/-- On natural numbers, the Hessenberg natural product agrees with standard multiplication:
$(m : \mathrm{Ordinal}) \otimes (n : \mathrm{Ordinal}) = (m \cdot n : \mathbb{N})$. -/
@[simp, grind =]
public theorem natCast_nmul (m n : ℕ) :
    nmul (m : Ordinal.{u}) (n : Ordinal.{u}) = ((m * n : ℕ) : Ordinal.{u}) := by
  simpa using nmul_omega0_opow_mul_natCast (0 : Ordinal.{u}) 0 m n

/-- On pure $\omega$-powers, the Hessenberg natural product adds exponents via `Ordinal.nadd`:
$\omega^{e_1} \otimes \omega^{e_2} = \omega^{e_1 \# e_2}$. -/
@[simp, grind =]
public theorem omega0_opow_nmul_omega0_opow (e₁ e₂ : Ordinal.{u}) :
    nmul (ω ^ e₁) (ω ^ e₂) = ω ^ nadd e₁ e₂ := by
  simpa using nmul_omega0_opow_mul_natCast e₁ e₂ 1 1

/-- Finite-base doubling bound: for any $b > 1$, if $\gamma < \beta$, then
$b^\gamma + b^\gamma \le b^\beta$. -/
public theorem natCast_opow_add_self_le {b : ℕ} (hb : 1 < b) {γ β : Ordinal.{u}} (h : γ < β) :
    (b : Ordinal.{u}) ^ γ + (b : Ordinal.{u}) ^ γ ≤ (b : Ordinal.{u}) ^ β := by
  have hb1 : (1 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast hb
  have h2b : (2 : Ordinal.{u}) ≤ (b : Ordinal.{u}) := by exact_mod_cast hb
  calc (b : Ordinal.{u}) ^ γ + (b : Ordinal.{u}) ^ γ
      = (b : Ordinal.{u}) ^ γ * (1 + 1) := by rw [mul_add, mul_one]
    _ = (b : Ordinal.{u}) ^ γ * 2 := by rw [one_add_one_eq_two]
    _ ≤ (b : Ordinal.{u}) ^ γ * (b : Ordinal.{u}) := mul_le_mul_right h2b _
    _ = (b : Ordinal.{u}) ^ (γ + 1) := by rw [opow_add, opow_one]
    _ ≤ (b : Ordinal.{u}) ^ β :=
        (opow_le_opow_iff_right hb1).mpr (Order.add_one_le_iff.mpr h)

/-- Left-translated finite-base doubling bound: for any $b > 1$, if $\gamma < \beta$, then
$(\alpha + b^\gamma) + b^\gamma \le \alpha + b^\beta$. -/
public theorem add_natCast_opow_add_self_le {b : ℕ} (hb : 1 < b) (α : Ordinal.{u})
    {γ β : Ordinal.{u}} (h : γ < β) :
    (α + (b : Ordinal.{u}) ^ γ) + (b : Ordinal.{u}) ^ γ ≤ α + (b : Ordinal.{u}) ^ β := by
  rw [add_assoc]
  exact add_le_add_right (natCast_opow_add_self_le hb h) α

/-- Natural-sum finite-base doubling bound: for any $b > 1$, if $\gamma < \beta$, then
$b^\gamma \# b^\gamma \le b^\beta$. -/
public theorem nadd_self_natCast_opow_le {b : ℕ} (hb : 1 < b) {γ β : Ordinal.{u}} (h : γ < β) :
    nadd ((b : Ordinal.{u}) ^ γ) ((b : Ordinal.{u}) ^ γ) ≤ (b : Ordinal.{u}) ^ β := by
  calc nadd ((b : Ordinal.{u}) ^ γ) ((b : Ordinal.{u}) ^ γ)
      = (b : Ordinal.{u}) ^ γ * 2 := nadd_self_natCast_opow hb γ
    _ = (b : Ordinal.{u}) ^ γ * (1 + 1) := by rw [one_add_one_eq_two]
    _ = (b : Ordinal.{u}) ^ γ + (b : Ordinal.{u}) ^ γ := by rw [mul_add, mul_one]
    _ ≤ (b : Ordinal.{u}) ^ β := natCast_opow_add_self_le hb h

/-- Tower inflation bound: for any base $b > 1$ and height $m \in \mathbb{N}$,
$\beta \le b_m(\beta)$. -/
public theorem le_expTower {b : Ordinal.{u}} (hb : 1 < b) (m : ℕ) (β : Ordinal.{u}) :
    β ≤ expTower b m β := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (right_le_opow (expTower b m β) hb)

/-- Inner-step recursion for `PaperLib.Ordinal.expTower`: $b_{j+1}(\alpha) = b_j(b^\alpha)$. -/
public theorem expTower_succ_right (b : Ordinal.{u}) (j : ℕ) (α : Ordinal.{u}) :
    expTower b (j + 1) α = expTower b j (b ^ α) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [expTower_succ, ih, expTower_succ]

/-- Height-addition composition law for `PaperLib.Ordinal.expTower`:
$b_{j+k}(\beta) = b_j(b_k(\beta))$. -/
public theorem expTower_add (b : Ordinal.{u}) (j k : ℕ) (β : Ordinal.{u}) :
    expTower b (j + k) β = expTower b j (expTower b k β) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, expTower_succ, ih, expTower_succ]

/-- Two-step height decomposition: $b_{k+2}(\beta) = b_k(b_2(\beta))$. -/
public theorem expTower_add_two (b : Ordinal.{u}) (k : ℕ) (β : Ordinal.{u}) :
    expTower b (k + 2) β = expTower b k (expTower b 2 β) :=
  expTower_add b k 2 β

/-- Diagonal Hessenberg natural product of the height-$2$ finite-base tower: for every $b > 1$
and every ordinal $\gamma$, $b_2(\gamma) \otimes b_2(\gamma) = b^{b^\gamma \cdot 2}$. -/
public theorem nmul_self_expTower_two {b : ℕ} (hb : 1 < b) (γ : Ordinal.{u}) :
    nmul (expTower (b : Ordinal.{u}) 2 γ) (expTower (b : Ordinal.{u}) 2 γ) =
      (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) := by
  rcases lt_or_ge γ ω with hγ | hγ
  · obtain ⟨m, rfl⟩ := lt_omega0.mp hγ
    have hm : expTower (b : Ordinal.{u}) 2 (m : Ordinal.{u}) =
        ((b ^ b ^ m : ℕ) : Ordinal.{u}) := by
      have hbm : (b : Ordinal.{u}) ^ (m : Ordinal.{u}) = ((b ^ m : ℕ) : Ordinal.{u}) := by
        rw [opow_natCast]
        push_cast
        rfl
      rw [expTower_two, hbm, opow_natCast]
      push_cast
      rfl
    have hrhs : (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ (m : Ordinal.{u}) * 2) =
        ((b ^ (b ^ m * 2) : ℕ) : Ordinal.{u}) := by
      have h1 : (b : Ordinal.{u}) ^ (m : Ordinal.{u}) * 2 = ((b ^ m * 2 : ℕ) : Ordinal.{u}) := by
        rw [opow_natCast]
        push_cast
        rfl
      rw [h1, opow_natCast]
      push_cast
      rfl
    rw [hm, natCast_nmul, hrhs, Nat.pow_mul, Nat.pow_two]
  · let γ' := γ - ω
    have hγ_eq : γ = ω + γ' := (_root_.Ordinal.add_sub_cancel_of_le hγ).symm
    have hbω : (b : Ordinal.{u}) ^ (ω : Ordinal.{u}) = ω := natCast_opow_omega0 hb
    have hpow : (b : Ordinal.{u}) ^ γ = ω * (b : Ordinal.{u}) ^ γ' := by
      rw [hγ_eq, opow_add, hbω]
    have htower : expTower (b : Ordinal.{u}) 2 γ = ω ^ ((b : Ordinal.{u}) ^ γ') := by
      rw [expTower_two, hpow, opow_mul, hbω]
    calc nmul (expTower (b : Ordinal.{u}) 2 γ) (expTower (b : Ordinal.{u}) 2 γ)
        = nmul (ω ^ ((b : Ordinal.{u}) ^ γ')) (ω ^ ((b : Ordinal.{u}) ^ γ')) := by rw [htower]
      _ = ω ^ nadd ((b : Ordinal.{u}) ^ γ') ((b : Ordinal.{u}) ^ γ') :=
            omega0_opow_nmul_omega0_opow _ _
      _ = ω ^ ((b : Ordinal.{u}) ^ γ' * 2) := by rw [nadd_self_natCast_opow hb]
      _ = ((b : Ordinal.{u}) ^ (ω : Ordinal.{u})) ^ ((b : Ordinal.{u}) ^ γ' * 2) := by rw [hbω]
      _ = (b : Ordinal.{u}) ^ (ω * ((b : Ordinal.{u}) ^ γ' * 2)) :=
            (opow_mul (b : Ordinal.{u}) ω ((b : Ordinal.{u}) ^ γ' * 2)).symm
      _ = (b : Ordinal.{u}) ^ ((ω * (b : Ordinal.{u}) ^ γ') * 2) := by rw [mul_assoc]
      _ = (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) := by rw [hpow]

/-- Exponent doubling-plus-one bound for any finite base $b > 2$: if $\gamma < \beta$, then
$b^\gamma \cdot 2 + 1 \le b^\beta$. -/
public theorem natCast_opow_mul_two_add_one_le {b : ℕ} (hb : 2 < b) {γ β : Ordinal.{u}}
    (h : γ < β) :
    (b : Ordinal.{u}) ^ γ * 2 + 1 ≤ (b : Ordinal.{u}) ^ β := by
  have hb1 : (1 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast (by omega : 1 < b)
  have h3b : (3 : Ordinal.{u}) ≤ (b : Ordinal.{u}) := by exact_mod_cast hb
  have h1 : (1 : Ordinal.{u}) ≤ (b : Ordinal.{u}) ^ γ :=
    Order.one_le_iff_pos.mpr (opow_pos γ (zero_lt_one.trans hb1))
  calc (b : Ordinal.{u}) ^ γ * 2 + 1
      ≤ (b : Ordinal.{u}) ^ γ * 2 + (b : Ordinal.{u}) ^ γ := add_le_add_right h1 _
    _ = (b : Ordinal.{u}) ^ γ * (2 + 1) := by rw [mul_add, mul_one]
    _ = (b : Ordinal.{u}) ^ γ * 3 := by rw [two_add_one_eq_three]
    _ ≤ (b : Ordinal.{u}) ^ γ * (b : Ordinal.{u}) := mul_le_mul_right h3b _
    _ = (b : Ordinal.{u}) ^ (γ + 1) := by rw [opow_add, opow_one]
    _ ≤ (b : Ordinal.{u}) ^ β :=
        (opow_le_opow_iff_right hb1).mpr (Order.add_one_le_iff.mpr h)

/-- Strict diagonal natural-product absorption bound for any finite base $b > 2$: if
$\gamma < \beta$, then $b_2(\gamma) \otimes b_2(\gamma) < b_2(\beta)$. -/
public theorem nmul_self_expTower_two_lt {b : ℕ} (hb : 2 < b) {γ β : Ordinal.{u}}
    (h : γ < β) :
    nmul (expTower (b : Ordinal.{u}) 2 γ) (expTower (b : Ordinal.{u}) 2 γ) <
      expTower (b : Ordinal.{u}) 2 β := by
  have hb1 : (1 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast (by omega : 1 < b)
  rw [nmul_self_expTower_two (by omega), expTower_two]
  exact ((opow_lt_opow_iff_right hb1).mpr (lt_add_one _)).trans_le
    ((opow_le_opow_iff_right hb1).mpr (natCast_opow_mul_two_add_one_le hb h))

/-- Strict unscaled height-$2$ absorption bound for any finite base $b > 2$: if $\gamma < \beta$,
then $(1 \# b_2(\gamma)) \otimes b_2(\gamma) < b_2(\beta)$. -/
public theorem one_nadd_expTower_two_nmul_lt {b : ℕ} (hb : 2 < b) {γ β : Ordinal.{u}}
    (h : γ < β) :
    nmul (nadd 1 (expTower (b : Ordinal.{u}) 2 γ)) (expTower (b : Ordinal.{u}) 2 γ) <
      expTower (b : Ordinal.{u}) 2 β := by
  have hb1 : (1 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast (by omega : 1 < b)
  have h2b : (2 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast hb
  have h_le : (b : Ordinal.{u}) ^ γ ≤ (b : Ordinal.{u}) ^ γ * 2 :=
    le_mul_of_one_le_right' one_le_two
  have h_pow_le :
      expTower (b : Ordinal.{u}) 2 γ ≤ (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) :=
    (opow_le_opow_iff_right hb1).mpr h_le
  have h_pos : (0 : Ordinal.{u}) < (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) :=
    opow_pos _ (zero_lt_one.trans hb1)
  calc nmul (nadd 1 (expTower (b : Ordinal.{u}) 2 γ)) (expTower (b : Ordinal.{u}) 2 γ)
      = nadd (expTower (b : Ordinal.{u}) 2 γ)
          (nmul (expTower (b : Ordinal.{u}) 2 γ) (expTower (b : Ordinal.{u}) 2 γ)) := by
          rw [nadd_nmul, one_nmul]
    _ = nadd (expTower (b : Ordinal.{u}) 2 γ)
          ((b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2)) := by
          rw [nmul_self_expTower_two (by omega)]
    _ ≤ nadd ((b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2))
          ((b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2)) := nadd_le_nadd h_pow_le le_rfl
    _ = (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) * 2 :=
          nadd_self_natCast_opow (by omega) _
    _ < (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2) * (b : Ordinal.{u}) :=
          (isNormal_mul_right h_pos).strictMono h2b
    _ = (b : Ordinal.{u}) ^ ((b : Ordinal.{u}) ^ γ * 2 + 1) := by rw [opow_add, opow_one]
    _ ≤ expTower (b : Ordinal.{u}) 2 β :=
          (opow_le_opow_iff_right hb1).mpr (natCast_opow_mul_two_add_one_le hb h)

/-- Weak unscaled height-$2$ absorption bound for any finite base $b > 2$: if $\gamma < \beta$, then
$(1 \# b_2(\gamma)) \otimes b_2(\gamma) \le b_2(\beta)$. -/
public theorem one_nadd_expTower_two_nmul_le {b : ℕ} (hb : 2 < b) {γ β : Ordinal.{u}}
    (h : γ < β) :
    nmul (nadd 1 (expTower (b : Ordinal.{u}) 2 γ)) (expTower (b : Ordinal.{u}) 2 γ) ≤
      expTower (b : Ordinal.{u}) 2 β :=
  (one_nadd_expTower_two_nmul_lt hb h).le

private lemma nmul_nadd_nmul_eq (S t : Ordinal.{u}) :
    nmul (nadd S (nmul S t)) t = nmul S (nmul (nadd 1 t) t) := by
  symm
  rw [← nmul_assoc, nmul_nadd, nmul_one]

/-- Weak scaled height-$2$ absorption bound for any finite base $b > 2$: if $\gamma < \beta$, then
$(S \# (S \otimes b_2(\gamma))) \otimes b_2(\gamma) \le S \otimes b_2(\beta)$ for every ordinal
$S$. -/
public theorem nadd_nmul_expTower_two_nmul_le {b : ℕ} (hb : 2 < b) (S : Ordinal.{u})
    {γ β : Ordinal.{u}} (h : γ < β) :
    nmul (nadd S (nmul S (expTower (b : Ordinal.{u}) 2 γ))) (expTower (b : Ordinal.{u}) 2 γ) ≤
      nmul S (expTower (b : Ordinal.{u}) 2 β) := by
  rw [nmul_nadd_nmul_eq]
  exact nmul_le_nmul_left S (one_nadd_expTower_two_nmul_le hb h)

/-- Strict scaled height-$2$ absorption bound for any finite base $b > 2$: if $0 < S$ and
$\gamma < \beta$, then
$(S \# (S \otimes b_2(\gamma))) \otimes b_2(\gamma) < S \otimes b_2(\beta)$. -/
public theorem nadd_nmul_expTower_two_nmul_lt {b : ℕ} (hb : 2 < b) {S : Ordinal.{u}}
    (hS : 0 < S) {γ β : Ordinal.{u}} (h : γ < β) :
    nmul (nadd S (nmul S (expTower (b : Ordinal.{u}) 2 γ))) (expTower (b : Ordinal.{u}) 2 γ) <
      nmul S (expTower (b : Ordinal.{u}) 2 β) := by
  rw [nmul_nadd_nmul_eq]
  exact nmul_lt_nmul_of_pos_left hS (one_nadd_expTower_two_nmul_lt hb h)

private lemma le_nmul_expTower_two {b : ℕ} (hb : 0 < b) {S α₁ : Ordinal.{u}} (hα : α₁ ≤ S)
    (γ : Ordinal.{u}) :
    α₁ ≤ nmul S (expTower (b : Ordinal.{u}) 2 γ) := by
  have hb0 : (0 : Ordinal.{u}) < (b : Ordinal.{u}) := by exact_mod_cast hb
  calc α₁ ≤ S := hα
    _ = nmul S 1 := (nmul_one S).symm
    _ ≤ nmul S (expTower (b : Ordinal.{u}) 2 γ) :=
        nmul_le_nmul_left S (one_le_expTower_succ hb0 1 γ)

/-- Weak height-$2$ absorption bound for any finite base $b > 2$: if $\alpha_1 \le S$ and
$\gamma < \beta$, then $(S \# \alpha_1) \otimes b_2(\gamma) \le S \otimes b_2(\beta)$. -/
public theorem nadd_nmul_expTower_two_le {b : ℕ} (hb : 2 < b) {S α₁ : Ordinal.{u}}
    (hα : α₁ ≤ S) {γ β : Ordinal.{u}} (h : γ < β) :
    nmul (nadd S α₁) (expTower (b : Ordinal.{u}) 2 γ) ≤
      nmul S (expTower (b : Ordinal.{u}) 2 β) :=
  (nmul_le_nmul_right (expTower (b : Ordinal.{u}) 2 γ)
    (nadd_le_nadd le_rfl (le_nmul_expTower_two (by omega) hα γ))).trans
    (nadd_nmul_expTower_two_nmul_le hb S h)

/-- Strict height-$2$ absorption bound for any finite base $b > 2$: if $0 < S$, $\alpha_1 \le S$,
and $\gamma < \beta$, then $(S \# \alpha_1) \otimes b_2(\gamma) < S \otimes b_2(\beta)$. -/
public theorem nadd_nmul_expTower_two_lt {b : ℕ} (hb : 2 < b) {S α₁ : Ordinal.{u}}
    (hS : 0 < S) (hα : α₁ ≤ S) {γ β : Ordinal.{u}} (h : γ < β) :
    nmul (nadd S α₁) (expTower (b : Ordinal.{u}) 2 γ) <
      nmul S (expTower (b : Ordinal.{u}) 2 β) :=
  (nmul_le_nmul_right (expTower (b : Ordinal.{u}) 2 γ)
    (nadd_le_nadd le_rfl (le_nmul_expTower_two (by omega) hα γ))).trans_lt
    (nadd_nmul_expTower_two_nmul_lt hb hS h)

/-- Sharpness of `2 < b` in `PaperLib.Ordinal.nmul_self_expTower_two_lt`: at `b = 2`,
`2_2(0) ⊗ 2_2(0) = 4 = 2_2(1)`. -/
example :
    ¬ nmul (expTower (2 : Ordinal.{0}) 2 0) (expTower (2 : Ordinal.{0}) 2 0) <
      expTower (2 : Ordinal.{0}) 2 1 := by
  have h0 : expTower (2 : Ordinal.{0}) 2 0 = ((2 : ℕ) : Ordinal.{0}) := by simp
  have h1 : expTower (2 : Ordinal.{0}) 2 1 = ((4 : ℕ) : Ordinal.{0}) := by
    change ((2 : ℕ) : Ordinal.{0}) ^ (((2 : ℕ) : Ordinal.{0}) ^ (1 : Ordinal.{0})) =
      ((4 : ℕ) : Ordinal.{0})
    rw [opow_one, opow_natCast]
    exact_mod_cast (rfl : 2 ^ 2 = 4)
  rw [h0, h1, natCast_nmul]
  exact not_lt_of_ge (by exact_mod_cast (le_refl 4))

/-- General strict monotonicity of left natural-sum translation under natural multiplication: if
$0 < t$ and $\alpha_0 < \alpha_1$, then $(S \# \alpha_0) \otimes t < (S \# \alpha_1) \otimes t$. -/
public theorem nadd_nmul_lt_nadd_nmul_of_pos_right (S : Ordinal.{u}) {α₀ α₁ t : Ordinal.{u}}
    (ht : 0 < t) (h : α₀ < α₁) :
    nmul (nadd S α₀) t < nmul (nadd S α₁) t :=
  nmul_lt_nmul_of_pos_right ht (strictMono_nadd_right S h)

end MonomialDecompositionsAndAbsorptionBounds

/-! ### Gentzen's Jump Operator and Transfinite Induction up to $\omega_m$ -/

section GentzenJumpAndTransfiniteInduction

/-- Gentzen's jump operator $\mathsf{j}[P](\alpha)$ on ordinal predicates $P : \mathrm{Ordinal} \to
\mathrm{Prop}$, asserting that validity of $P$ below any ordinal $\beta$ extends to validity of $P$
below $\beta + \omega^\alpha$. -/
@[expose] public def gentzenJump (P : Ordinal.{u} → Prop) (α : Ordinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, (∀ γ < β, P γ) → ∀ γ < β + ω ^ α, P γ

/-- Unfolding characterization of `PaperLib.Ordinal.gentzenJump`. -/
public lemma gentzenJump_iff {P : Ordinal.{u} → Prop} {α : Ordinal.{u}} :
    gentzenJump P α ↔ ∀ β : Ordinal.{u}, (∀ γ < β, P γ) → ∀ γ < β + ω ^ α, P γ :=
  Iff.rfl

/-- Positive witness for `PaperLib.Ordinal.gentzenJump`: the constant true predicate satisfies
$\mathsf{j}[\top](\alpha)$ for every ordinal $\alpha$. -/
public theorem exists_gentzenJump (α : Ordinal.{u}) :
    ∃ P : Ordinal.{u} → Prop, gentzenJump P α :=
  ⟨fun _ ↦ True, fun _ _ _ _ ↦ trivial⟩

/-- Negative witness for `PaperLib.Ordinal.gentzenJump`: the constant false predicate fails
$\mathsf{j}[\bot](\alpha)$ for every ordinal $\alpha$ (witnessed at $\beta = 0$, $\gamma = 0$). -/
public theorem exists_not_gentzenJump (α : Ordinal.{u}) :
    ∃ P : Ordinal.{u} → Prop, ¬ gentzenJump P α := by
  refine ⟨fun _ ↦ False, fun h ↦ h 0 (fun _ hγ ↦ (not_lt_bot hγ).elim) 0 ?_⟩
  rw [zero_add]
  exact opow_pos α omega0_pos

/-- The $m$-fold iterated Gentzen jump $\mathsf{j}^m[P]$ on ordinal predicates, defined recursively
on $m \in \mathbb{N}$ by $\mathsf{j}^0[P] = P$ and $\mathsf{j}^{m+1}[P] =
\mathsf{j}[\mathsf{j}^m[P]]$. -/
@[expose] public def gentzenJumpIter : ℕ → (Ordinal.{u} → Prop) → Ordinal.{u} → Prop
  | 0, P => P
  | m + 1, P => gentzenJump (gentzenJumpIter m P)

/-- Zero-step base case of `PaperLib.Ordinal.gentzenJumpIter`: $\mathsf{j}^0[P] = P$. -/
@[simp, grind =]
public theorem gentzenJumpIter_zero (P : Ordinal.{u} → Prop) : gentzenJumpIter 0 P = P := rfl

/-- Successor-step unfolding of `PaperLib.Ordinal.gentzenJumpIter`:
$\mathsf{j}^{m+1}[P] = \mathsf{j}[\mathsf{j}^m[P]]$. -/
@[simp, grind =]
public theorem gentzenJumpIter_succ (m : ℕ) (P : Ordinal.{u} → Prop) :
    gentzenJumpIter (m + 1) P = gentzenJump (gentzenJumpIter m P) := rfl

/-- Representation of `PaperLib.Ordinal.gentzenJumpIter` via `Function.iterate`. -/
public theorem gentzenJumpIter_eq_iterate (m : ℕ) (P : Ordinal.{u} → Prop) :
    gentzenJumpIter m P = gentzenJump^[m] P := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih => rw [gentzenJumpIter_succ, ih, Function.iterate_succ_apply']

/-- Transfinite induction below $\omega$ via arithmetic strong induction: if $P$ is progressive,
then $P(\alpha)$ holds for every $\alpha < \omega$. -/
public theorem isProgressive_apply_of_lt_omega0 {P : Ordinal.{u} → Prop}
    (hP : Order.IsProgressive P) {α : Ordinal.{u}} (hα : α < ω) : P α := by
  obtain ⟨n, rfl⟩ := lt_omega0.mp hα
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine hP (n : Ordinal.{u}) fun y hy ↦ ?_
    obtain ⟨m, rfl⟩ := lt_omega0.mp (hy.trans (natCast_lt_omega0 n))
    exact ih m (Nat.cast_lt.mp hy) (natCast_lt_omega0 m)

/-- Finite multiple iteration of $\mathsf{j}[P](\alpha_0)$: if $\mathsf{j}[P](\alpha_0)$ and $P$
holds below $\beta$, then $P$ holds below $\beta + \omega^{\alpha_0} \cdot k$ for every
$k \in \mathbb{N}$. -/
public theorem gentzenJump_mul_natCast {P : Ordinal.{u} → Prop} {α₀ β : Ordinal.{u}}
    (hj : gentzenJump P α₀) (hβ : ∀ γ < β, P γ) (k : ℕ) :
    ∀ γ < β + ω ^ α₀ * (k : Ordinal.{u}), P γ := by
  induction k with
  | zero => simpa using hβ
  | succ k ih =>
    intro γ hγ
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc] at hγ
    exact hj (β + ω ^ α₀ * (k : Ordinal.{u})) ih γ hγ

/-- Bounding ordinals below $\omega^\alpha$ ($0 < \alpha$) by finite multiples of strictly lower
$\omega$-powers: if $0 < \alpha$ and $\delta < \omega^\alpha$, then there exist $\xi < \alpha$ and
$k \in \mathbb{N}$ such that $\delta < \omega^\xi \cdot k$. -/
public theorem exists_lt_omega0_opow_mul_natCast {α δ : Ordinal.{u}} (hα : 0 < α)
    (hδ : δ < ω ^ α) :
    ∃ ξ < α, ∃ k : ℕ, δ < ω ^ ξ * (k : Ordinal.{u}) := by
  let ξ := log ω δ
  have hξ : ξ < α := lt_log_of_lt_opow hα.ne' hδ
  have hlt_succ : δ < ω ^ ξ * ω := by
    simpa [opow_add, opow_one] using lt_opow_succ_log_self one_lt_omega0 δ
  have hdiv_lt : δ / ω ^ ξ < ω := by
    by_contra! hge
    have hle : ω ^ ξ * ω ≤ δ :=
      (mul_le_mul_right hge (ω ^ ξ)).trans (by
        conv_rhs => rw [← div_add_mod δ (ω ^ ξ)]
        exact le_self_add)
    exact hlt_succ.not_ge hle
  obtain ⟨k, hk⟩ := lt_omega0.mp hdiv_lt
  refine ⟨ξ, hξ, k + 1, ?_⟩
  calc δ = ω ^ ξ * (δ / ω ^ ξ) + δ % ω ^ ξ := (div_add_mod δ (ω ^ ξ)).symm
    _ < ω ^ ξ * (k : Ordinal.{u}) + ω ^ ξ := by
        rw [hk]
        exact (add_lt_add_iff_left _).mpr (mod_lt δ (opow_ne_zero ξ omega0_ne_zero))
    _ = ω ^ ξ * ((k + 1 : ℕ) : Ordinal.{u}) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- Gentzen's jump preserves progressiveness: if $P$ is progressive, then $\mathsf{j}[P]$ is
progressive. -/
public theorem isProgressive_gentzenJump {P : Ordinal.{u} → Prop} (hP : Order.IsProgressive P) :
    Order.IsProgressive (gentzenJump P) := by
  intro α ih β hβ γ hγ
  rcases lt_or_ge γ β with hγβ | hβγ
  · exact hβ γ hγβ
  · rcases eq_zero_or_pos α with rfl | hα
    · rw [opow_zero, Order.lt_add_one_iff] at hγ
      rcases hβγ.antisymm hγ with rfl
      exact hP β hβ
    · have hsub : γ - β < ω ^ α := sub_lt_of_lt_add hγ (opow_pos α omega0_pos)
      obtain ⟨ξ, hξ, k, hk⟩ := exists_lt_omega0_opow_mul_natCast hα hsub
      have hγ_lt : γ < β + ω ^ ξ * (k : Ordinal.{u}) := by
        rw [← _root_.Ordinal.add_sub_cancel_of_le hβγ]
        exact (add_lt_add_iff_left β).mpr hk
      exact gentzenJump_mul_natCast (ih ξ hξ) hβ k γ hγ_lt

/-- Every finite iterate $\mathsf{j}^m[P]$ of Gentzen's jump preserves progressiveness. -/
public theorem isProgressive_gentzenJumpIter (m : ℕ) {P : Ordinal.{u} → Prop}
    (hP : Order.IsProgressive P) : Order.IsProgressive (gentzenJumpIter m P) := by
  induction m with
  | zero => exact hP
  | succ m ih => exact isProgressive_gentzenJump ih

/-- Single step-down to monomial multiples: if $\mathsf{j}[P](\alpha)$ holds for all
$\alpha < \delta$, then $P(\gamma)$ holds for all $\gamma < \omega^\alpha \cdot k$ whenever
$\alpha < \delta$ and $k \in \mathbb{N}$. -/
public theorem forall_lt_omega0_opow_mul_of_forall_gentzenJump {P : Ordinal.{u} → Prop}
    {δ : Ordinal.{u}} (h : ∀ α < δ, gentzenJump P α) {α : Ordinal.{u}} (hα : α < δ) (k : ℕ) :
    ∀ γ < ω ^ α * (k : Ordinal.{u}), P γ := by
  simpa using gentzenJump_mul_natCast (h α hα) (fun _ hγ ↦ (not_lt_bot hγ).elim) k

/-- Single step-down along $\omega^\delta$ ($0 < \delta$): if $\mathsf{j}[P](\alpha)$ holds for all
$\alpha < \delta$, then $P(\gamma)$ holds for all $\gamma < \omega^\delta$. -/
public theorem forall_lt_omega0_opow_of_forall_gentzenJump {P : Ordinal.{u} → Prop}
    {δ : Ordinal.{u}} (hδ : 0 < δ) (h : ∀ α < δ, gentzenJump P α) :
    ∀ γ < ω ^ δ, P γ := by
  intro γ hγ
  obtain ⟨ξ, hξ, k, hk⟩ := exists_lt_omega0_opow_mul_natCast hδ hγ
  exact forall_lt_omega0_opow_mul_of_forall_gentzenJump h hξ k γ hk

/-- Step-down from $\mathsf{j}^{m+1}[P]$ below $\delta > 0$ to $\mathsf{j}^m[P]$ below
$\omega^\delta$. -/
public theorem forall_lt_omega0_opow_gentzenJumpIter (m : ℕ) {P : Ordinal.{u} → Prop}
    {δ : Ordinal.{u}} (hδ : 0 < δ) (h : ∀ α < δ, gentzenJumpIter (m + 1) P α) :
    ∀ γ < ω ^ δ, gentzenJumpIter m P γ :=
  forall_lt_omega0_opow_of_forall_gentzenJump hδ h

/-- Every finite-height $\omega$-tower is strictly positive: $0 < \omega_k$. -/
public theorem omegaTower_pos (k : ℕ) : 0 < omegaTower.{u} k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact opow_pos (omegaTower k) omega0_pos

/-- Every finite-height $\omega$-tower satisfies $1 \le \omega_k$. -/
public theorem one_le_omegaTower (k : ℕ) : 1 ≤ omegaTower.{u} k :=
  Order.one_le_iff_pos.mpr (omegaTower_pos k)

/-- Iterated step-down along $\omega$-towers: if $\mathsf{j}^m[P](\alpha)$ holds for all
$\alpha < \omega$, then for every $k \le m$ and $\gamma < \omega_{k+1}$ we have
$\mathsf{j}^{m-k}[P](\gamma)$. -/
public theorem gentzenJumpIter_of_lt_omegaTower_succ {m k : ℕ} (hk : k ≤ m)
    {P : Ordinal.{u} → Prop} (h : ∀ α < ω, gentzenJumpIter m P α) :
    ∀ γ < omegaTower (k + 1), gentzenJumpIter (m - k) P γ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h_eq : m - k = (m - (k + 1)) + 1 := by omega
    have ih' : ∀ α < omegaTower (k + 1), gentzenJumpIter ((m - (k + 1)) + 1) P α := by
      rw [← h_eq]
      exact ih (Nat.le_of_succ_le hk)
    rw [omegaTower_succ]
    exact forall_lt_omega0_opow_gentzenJumpIter (m - (k + 1)) (omegaTower_pos (k + 1)) ih'

/-- Complete $m$-step Gentzen reduction: if $\mathsf{j}^m[P](\alpha)$ holds for all
$\alpha < \omega$, then $P(\gamma)$ holds for all $\gamma < \omega_{m+1}$. -/
public theorem apply_of_lt_omegaTower_succ {m : ℕ} {P : Ordinal.{u} → Prop}
    (h : ∀ α < ω, gentzenJumpIter m P α) :
    ∀ γ < omegaTower (m + 1), P γ := by
  simpa using gentzenJumpIter_of_lt_omegaTower_succ (le_refl m) h

/-- Constructive Gentzen transfinite induction up to $\omega_m$ (direct form): for any progressive
predicate $P$ and $\gamma < \omega_m$, $P(\gamma)$ holds. -/
public theorem apply_of_isProgressive_of_lt_omegaTower' {m : ℕ} {P : Ordinal.{u} → Prop}
    (hP : Order.IsProgressive P) {γ : Ordinal.{u}} (hγ : γ < omegaTower m) : P γ := by
  cases m with
  | zero =>
    rw [omegaTower_zero, Order.lt_one_iff] at hγ
    subst hγ
    exact hP 0 fun _ hy ↦ (not_lt_bot hy).elim
  | succ m =>
    exact apply_of_lt_omegaTower_succ
      (fun α hα ↦ isProgressive_apply_of_lt_omega0 (isProgressive_gentzenJumpIter m hP) hα) γ hγ

/-- Constructive Gentzen transfinite induction up to $\omega_m$: for every $m \in \mathbb{N}$ and
every progressive predicate $P$, if $\beta < \omega_m$, then $\forall x < \beta,\; P(x)$. -/
public theorem apply_of_isProgressive_of_lt_omegaTower {m : ℕ} {P : Ordinal.{u} → Prop}
    (hP : Order.IsProgressive P) {β : Ordinal.{u}} (hβ : β < omegaTower m) {x : Ordinal.{u}}
    (hx : x < β) : P x :=
  apply_of_isProgressive_of_lt_omegaTower' hP (hx.trans hβ)

end GentzenJumpAndTransfiniteInduction

/-! ### Exact $\omega$-Tower Evaluations at $\omega^2$ -/

section OmegaTowerExponentialIdentities

/-- Every $\omega$-tower of height $k \ge 1$ satisfies $\omega \le \omega_k$. -/
public theorem omega0_le_omegaTower {k : ℕ} (hk : 1 ≤ k) : ω ≤ omegaTower.{u} k := by
  simpa using strictMono_omegaTower.monotone hk

/-- Additive absorption on $\omega_k$: for every $k \ge 1$, $1 + \omega_k = \omega_k$. -/
public theorem one_add_omegaTower {k : ℕ} (hk : 1 ≤ k) :
    1 + omegaTower.{u} k = omegaTower.{u} k :=
  add_of_omega0_opow_le (b := 1) (by simp) (by simpa using omega0_le_omegaTower hk)

/-- Multiplicative absorption on $\omega_{k+1}$: for every $k \ge 1$,
$\omega \cdot \omega_{k+1} = \omega_{k+1}$. -/
public theorem omega0_mul_omegaTower_succ {k : ℕ} (hk : 1 ≤ k) :
    ω * omegaTower.{u} (k + 1) = omegaTower.{u} (k + 1) := by
  calc ω * omegaTower.{u} (k + 1)
      = ω ^ (1 : Ordinal.{u}) * ω ^ omegaTower.{u} k := by rw [opow_one, omegaTower_succ]
    _ = ω ^ (1 + omegaTower.{u} k) := (opow_add ω 1 (omegaTower k)).symm
    _ = omegaTower.{u} (k + 1) := by rw [one_add_omegaTower hk, omegaTower_succ]

/-- Finite-base exponentiation of $\omega_{k+1}$: for every $b > 1$ and $k \ge 1$,
$b^{\omega_{k+1}} = \omega_{k+2}$. -/
public theorem natCast_opow_omegaTower_succ {b : ℕ} (hb : 1 < b) {k : ℕ} (hk : 1 ≤ k) :
    (b : Ordinal.{u}) ^ omegaTower.{u} (k + 1) = omegaTower.{u} (k + 2) := by
  calc (b : Ordinal.{u}) ^ omegaTower.{u} (k + 1)
      = (b : Ordinal.{u}) ^ (ω * omegaTower.{u} (k + 1)) := by
          rw [omega0_mul_omegaTower_succ hk]
    _ = ((b : Ordinal.{u}) ^ ω) ^ omegaTower.{u} (k + 1) := opow_mul _ ω _
    _ = ω ^ omegaTower.{u} (k + 1) := by rw [natCast_opow_omega0 hb]
    _ = omegaTower.{u} (k + 2) := rfl

/-- Finite-base exponentiation at $\omega^2$: for every $b > 1$, $b^{\omega^2} = \omega_2$. -/
public theorem natCast_opow_omega0_sq {b : ℕ} (hb : 1 < b) :
    (b : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) = omegaTower.{u} 2 := by
  have hsq : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) = ω * ω := by
    rw [← one_add_one_eq_two, opow_add, opow_one]
  rw [hsq, opow_mul, natCast_opow_omega0 hb, omegaTower_two]

/-- Exact $\omega$-tower evaluation of $b_{k+1}(\omega^2)$ for any finite base $b > 1$:
$b_{k+1}(\omega^2) = \omega_{k+2}$. -/
public theorem expTower_natCast_succ_omega0_sq {b : ℕ} (hb : 1 < b) (k : ℕ) :
    expTower (b : Ordinal.{u}) (k + 1) ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) =
      omegaTower.{u} (k + 2) := by
  induction k with
  | zero => exact natCast_opow_omega0_sq hb
  | succ k ih =>
    rw [expTower_succ, ih]
    exact natCast_opow_omegaTower_succ hb (Nat.succ_le_succ (Nat.zero_le k))

/-- Exact $\omega$-tower evaluation of $b_m(\omega^2)$ for any finite base $b > 1$ and positive
height $m \ge 1$: $b_m(\omega^2) = \omega_{m+1}$. -/
public theorem expTower_natCast_of_pos_omega0_sq {b : ℕ} (hb : 1 < b) {m : ℕ} (hm : 1 ≤ m) :
    expTower (b : Ordinal.{u}) m ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) =
      omegaTower.{u} (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_iff_zero_lt.mpr hm)
  exact expTower_natCast_succ_omega0_sq hb k

/-- Mixed-base $\omega$-tower evaluation at $\omega^2$: for any finite bases $b_1, b_2 > 1$ and
height $k \in \mathbb{N}$, $b_1^{(b_2)_k(\omega^2)} = \omega_{k+2}$. -/
public theorem natCast_opow_expTower_natCast_omega0_sq {b₁ b₂ : ℕ} (hb₁ : 1 < b₁) (hb₂ : 1 < b₂)
    (k : ℕ) :
    (b₁ : Ordinal.{u}) ^ expTower (b₂ : Ordinal.{u}) k ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) =
      omegaTower.{u} (k + 2) := by
  cases k with
  | zero => exact natCast_opow_omega0_sq hb₁
  | succ k =>
    rw [expTower_natCast_succ_omega0_sq hb₂ k]
    exact natCast_opow_omegaTower_succ hb₁ (Nat.succ_le_succ (Nat.zero_le k))

end OmegaTowerExponentialIdentities

end PaperLib.Ordinal
