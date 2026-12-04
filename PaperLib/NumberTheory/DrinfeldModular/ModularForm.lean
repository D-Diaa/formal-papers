module

public import PaperLib.NumberTheory.DrinfeldModular.AnalyticModule

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Drinfeld Modular Forms, Uniformizer $t$, Variants $t_n$, and Division Functions

Building on `PaperLib.NumberTheory.DrinfeldModular.AnalyticModule`, this module defines the
canonical analytic objects on the Drinfeld period domain $\Omega^r$:

* Basic modular forms: `eisensteinForm` ($E_k$), `paraEisensteinForm` ($\alpha_i$),
  `basicCoeffForm` ($g_i$), `discriminantForm` ($\Delta = g_r$), `drinfeldPolyOmega` ($\phi_a$),
  `drinfeldLeadingCoeff` ($\Delta_n$), and `recipTorsionForm` ($S_n$).
* Uniformizer and variants: `uniformizer`
  ($t(\boldsymbol{\omega}) = (e^{\Lambda_{\boldsymbol{\omega}'}}(\omega_1))^{-1}$),
  `uniformizerVariant`
  ($t_n(\boldsymbol{\omega}) = (e^{\Lambda_{\boldsymbol{\omega}'}}(n \omega_1))^{-1}$),
  the reciprocal torsion identity `uniformizerVariant_eq_div_recipTorsionForm`, and the
  $t$-expansion `eisensteinForm_tExpansion` of Eisenstein series.
* Division functions: `divisionFunc` ($d_{\mathbf{u}}(\boldsymbol{\omega})$) and the product
  expansion `recipTorsionForm_eq_prod_divisionFunc`.
* Modular forms: `IsWeakModularForm`, `IsDrinfeldModularForm`, proving modularity of
  $E_k$, $\alpha_i$, $g_i$, $\Delta$, and the upper-block transformation law of $t$.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped NNReal Pointwise PowerSeries Topology

namespace DrinfeldModular

/-! ### 1. Basic Modular Forms, Uniformizer $t$, Variants $t_n$, and $S_n$ -/

section ModularObjects

variable {F : Type*} [Field F] [Finite F]

/-- The Eisenstein series $E_k(\boldsymbol{\omega})$ on $\Omega^r$. -/
def eisensteinForm {r : ℕ} (k : ℕ) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  eisensteinSum ((periodLattice ω.1).restrictScalars F) k

theorem eisensteinForm_def {r : ℕ} (k : ℕ) (ω : DrinfeldOmega F r) :
    eisensteinForm k ω = eisensteinSum ((periodLattice ω.1).restrictScalars F) k := rfl

/-- The para-Eisenstein series $\alpha_i(\boldsymbol{\omega})$ on $\Omega^r$. -/
def paraEisensteinForm {r : ℕ} (i : ℕ) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  expCoeff ((periodLattice ω.1).restrictScalars F) i

theorem paraEisensteinForm_def {r : ℕ} (i : ℕ) (ω : DrinfeldOmega F r) :
    paraEisensteinForm i ω = expCoeff ((periodLattice ω.1).restrictScalars F) i := rfl

/-- The basic coefficient form $g_i(\boldsymbol{\omega})$ on $\Omega^r$ ($1 \le i \le r$,
0-indexed as `i : Fin r`). -/
def basicCoeffForm {r : ℕ} (i : Fin r) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  basicCoeffLattice (isDiscreteSubspace_periodLattice_omega ω)
    (isRankLattice_periodLattice ω.toPsi) i

/-- The discriminant form $\Delta(\boldsymbol{\omega}) = g_r(\boldsymbol{\omega})$ on $\Omega^r$
for $r \ge 1$. -/
def discriminantForm {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  basicCoeffForm ⟨r - 1, by omega⟩ ω

theorem discriminantForm_ne_zero {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) :
    discriminantForm hr ω ≠ 0 :=
  discriminantLattice_ne_zero hr _ _

/-- The operator polynomial $\phi_a^{\boldsymbol{\omega}}(X)$ of the analytic Drinfeld module
attached to $\boldsymbol{\omega} \in \Omega^r$. -/
def drinfeldPolyOmega {r : ℕ} (a : F[X]) (ω : DrinfeldOmega F r) : (RatFunc.InftyComplex F)[X] :=
  analyticDrinfeldPoly (isDiscreteSubspace_periodLattice_omega ω)
    (isRankLattice_periodLattice ω.toPsi) a

/-- Leading coefficient $\Delta_n(\boldsymbol{\omega})$ of $\phi_n^{\boldsymbol{\omega}}$. -/
def drinfeldLeadingCoeff {r : ℕ} (n : F[X]) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  (drinfeldPolyOmega n ω).leadingCoeff

theorem drinfeldLeadingCoeff_ne_zero {r : ℕ} {n : F[X]} (hn : n ≠ 0) (ω : DrinfeldOmega F r) :
    drinfeldLeadingCoeff n ω ≠ 0 :=
  leadingCoeff_analyticDrinfeldPoly_ne_zero _ _ hn

/-- The reciprocal torsion polynomial $S_n(\boldsymbol{\omega}, X) \in C_\infty[X]$ for
$\boldsymbol{\omega} \in \Omega^r$ and $n \in F[X]$. -/
def recipTorsionForm {r : ℕ} (n : F[X]) (ω : DrinfeldOmega F r) : (RatFunc.InftyComplex F)[X] :=
  recipTorsionPoly F (fun i ↦ basicCoeffForm i ω) n

/-- The uniformizer $t(\boldsymbol{\omega}) = (e^{\Lambda_{\boldsymbol{\omega}'}}(\omega_1))^{-1}$
on $\Omega^r$ for $r \ge 1$. -/
def uniformizer {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) : RatFunc.InftyComplex F :=
  (latticeExp ((periodLattice (tailOmega ω).1).restrictScalars F) (ω.1 ⟨0, hr⟩))⁻¹

theorem uniformizer_def {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) :
    uniformizer hr ω =
      (latticeExp ((periodLattice (tailOmega ω).1).restrictScalars F) (ω.1 ⟨0, hr⟩))⁻¹ := rfl

/-- The $n$-th variant
$t_n(\boldsymbol{\omega}) = (e^{\Lambda_{\boldsymbol{\omega}'}}(n \omega_1))^{-1}$
of the uniformizer on $\Omega^r$ ($r \ge 1$, $n \in F[X]$). -/
def uniformizerVariant {r : ℕ} (hr : 1 ≤ r) (n : F[X]) (ω : DrinfeldOmega F r) :
    RatFunc.InftyComplex F :=
  (latticeExp ((periodLattice (tailOmega ω).1).restrictScalars F) (n • ω.1 ⟨0, hr⟩))⁻¹

@[simp]
theorem uniformizerVariant_one {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) :
    uniformizerVariant hr 1 ω = uniformizer hr ω := by
  simp [uniformizerVariant, uniformizer]

@[simp]
theorem drinfeldPolyOmega_zero {r : ℕ} (ω : DrinfeldOmega F r) :
    drinfeldPolyOmega 0 ω = 0 :=
  analyticDrinfeldPoly_zero _ _

@[simp]
theorem drinfeldPolyOmega_C {r : ℕ} (c : F) (ω : DrinfeldOmega F r) :
    drinfeldPolyOmega (Polynomial.C c) ω = Polynomial.C (algebraMap F _ c) * Polynomial.X :=
  analyticDrinfeldPoly_C _ _ c

@[simp]
theorem drinfeldPolyOmega_one {r : ℕ} (ω : DrinfeldOmega F r) :
    drinfeldPolyOmega 1 ω = Polynomial.X := by
  rw [← Polynomial.C_1, drinfeldPolyOmega_C, map_one, map_one, one_mul]

/-- Helper: split a sum over `Fin r` ($r \ge 1$) into index `0` plus a sum over `Fin (r - 1)`. -/
private lemma sum_fin_split_zero {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 1 ≤ r)
    (f : Fin r → M) :
    ∑ j : Fin r, f j = f ⟨0, hr⟩ + ∑ j : Fin (r - 1), f ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

/-- For $n \ne 0$, $n \cdot \omega_1 \notin \Lambda_{\boldsymbol{\omega}'}$. -/
theorem smul_first_notMem_tail_periodLattice {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r)
    {n : F[X]} (hn : n ≠ 0) :
    n • ω.1 ⟨0, hr⟩ ∉ periodLattice (tailOmega ω).1 := by
  intro hmem
  rw [mem_periodLattice_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hli := ω.2.1
  rw [Fintype.linearIndependent_iff] at hli
  let g : Fin r → RatFunc.InftyField F := fun j ↦
    if h : j.1 = 0 then algebraMap F[X] (RatFunc.InftyField F) n
    else -(algebraMap F[X] (RatFunc.InftyField F) (c ⟨j.1 - 1, by omega⟩))
  have hsum : ∑ j : Fin r, g j • ω.1 j = 0 := by
    rw [sum_fin_split_zero hr]
    have h0 : g ⟨0, hr⟩ • ω.1 ⟨0, hr⟩ = n • ω.1 ⟨0, hr⟩ := by simp [g, algebraMap_smul]
    have htail : ∑ j : Fin (r - 1), g ⟨j.1 + 1, by omega⟩ • ω.1 ⟨j.1 + 1, by omega⟩ =
        -(∑ j : Fin (r - 1), c j • (tailOmega ω).1 j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [g, neg_smul, algebraMap_smul, tailOmega_val]
    rw [h0, htail, hc, add_neg_cancel]
  have hg0 := hli g hsum ⟨0, hr⟩
  simp only [g, ↓reduceDIte] at hg0
  exact hn (algebraMap_polynomial_inftyField_injective (by simpa using hg0))

/-- $t(\boldsymbol{\omega}) \ne 0$ for all $\boldsymbol{\omega} \in \Omega^r$ ($r \ge 1$). -/
theorem uniformizer_ne_zero {r : ℕ} (hr : 1 ≤ r) (ω : DrinfeldOmega F r) :
    uniformizer hr ω ≠ 0 := by
  have hnot := smul_first_notMem_tail_periodLattice hr ω one_ne_zero
  rw [one_smul] at hnot
  have hez : latticeExp ((periodLattice (tailOmega ω).1).restrictScalars F) (ω.1 ⟨0, hr⟩) ≠ 0 :=
    ((isDiscreteSubspace_periodLattice_omega (tailOmega ω)).latticeExp_eq_zero_iff _).not.mpr hnot
  exact inv_ne_zero hez

/-- Uniformizer variant identity via reciprocal torsion polynomials: for $r \ge 2$ and nonzero
$n \in F[X]$,
$$t_n(\boldsymbol{\omega}) =
  (\Delta_n'(\boldsymbol{\omega}'))^{-1} t(\boldsymbol{\omega})^{q^{(r-1)\deg n}} /
  S_n(\boldsymbol{\omega}', t(\boldsymbol{\omega})).$$ -/
theorem uniformizerVariant_eq_div_recipTorsionForm {r : ℕ} (hr : 2 ≤ r)
    {n : F[X]} (hn : n ≠ 0) (ω : DrinfeldOmega F r) :
    uniformizerVariant (by omega : 1 ≤ r) n ω =
      (drinfeldLeadingCoeff n (tailOmega ω))⁻¹ *
        uniformizer (by omega : 1 ≤ r) ω ^ (Nat.card F ^ ((r - 1) * n.natDegree)) /
        (recipTorsionForm n (tailOmega ω)).eval (uniformizer (by omega : 1 ≤ r) ω) := by
  have hhr : 1 ≤ r := by omega
  have hr' : 1 ≤ r - 1 := by omega
  let ω' := tailOmega ω
  have ht_ne : uniformizer hhr ω ≠ 0 := uniformizer_ne_zero hhr ω
  have hdisc_ne : basicCoeffForm ⟨(r - 1) - 1, by omega⟩ ω' ≠ 0 := discriminantForm_ne_zero hr' ω'
  have hphi_eq : drinfeldPolyOmega n ω' = drinfeldPoly F (fun i ↦ basicCoeffForm i ω') n :=
    analyticDrinfeldPoly_eq_drinfeldPoly
      (isDiscreteSubspace_periodLattice_omega ω') (isRankLattice_periodLattice ω'.toPsi) n
  have heval_phi : (drinfeldPoly F (fun i ↦ basicCoeffForm i ω') n).eval (uniformizer hhr ω)⁻¹ =
      latticeExp ((periodLattice ω'.1).restrictScalars F) (n • ω.1 ⟨0, hhr⟩) := by
    rw [← hphi_eq]
    have hinv : (uniformizer hhr ω)⁻¹ =
        latticeExp ((periodLattice ω'.1).restrictScalars F) (ω.1 ⟨0, hhr⟩) := by
      simp [uniformizer, ω']
    rw [hinv]
    exact eval_analyticDrinfeldPoly_latticeExp _ _ n (ω.1 ⟨0, hhr⟩)
  have hinv_form := inv_eval_drinfeldPoly_inv hr' (fun i ↦ basicCoeffForm i ω')
    hdisc_ne hn ht_ne
  rw [heval_phi] at hinv_form
  have hlc : drinfeldLeadingCoeff n ω' =
      (drinfeldPoly F (fun i ↦ basicCoeffForm i ω') n).leadingCoeff := by
    rw [drinfeldLeadingCoeff, hphi_eq]
  rw [hlc]
  exact hinv_form

/-- Helper: finite-field unit scaling invariance of `recipPowerSum` when `(q - 1) ∣ k`. -/
private lemma recipPowerSum_scale_unit {r : ℕ} (hr : 1 ≤ r) {k : ℕ}
    (hdiv : Nat.card F - 1 ∣ k) (ω : DrinfeldOmega F r) (c : Fˣ) (a₀ : F[X]) :
    recipPowerSum ((periodLattice (tailOmega ω).1).restrictScalars F) k
        ((Polynomial.C c.1 * a₀) • ω.1 ⟨0, hr⟩) =
      recipPowerSum ((periodLattice (tailOmega ω).1).restrictScalars F) k (a₀ • ω.1 ⟨0, hr⟩) := by
  let Λ' := periodLattice (tailOmega ω).1
  have hc_pow : (algebraMap F (RatFunc.InftyComplex F) c.1) ^ k = 1 := by
    obtain ⟨m, rfl⟩ := hdiv
    rw [pow_mul, ← map_pow]
    classical
    let _ := Fintype.ofFinite F
    have hcard : Fintype.card Fˣ = Nat.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    have h1 : c ^ (Nat.card F - 1) = 1 := by rw [← hcard]; exact pow_card_eq_one
    have h2 : c.1 ^ (Nat.card F - 1) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
    rw [h2, map_one, one_pow]
  let ec : (Λ'.restrictScalars F) ≃ (Λ'.restrictScalars F) :=
    { toFun := fun y ↦ ⟨c.1 • y.1, (Λ'.restrictScalars F).smul_mem c.1 y.2⟩
      invFun := fun y ↦ ⟨(c⁻¹ : Fˣ).1 • y.1, (Λ'.restrictScalars F).smul_mem _ y.2⟩
      left_inv := fun y ↦ Subtype.ext (by simp [smul_smul])
      right_inv := fun y ↦ Subtype.ext (by simp [smul_smul]) }
  rw [recipPowerSum_def, recipPowerSum_def, ← Equiv.tsum_eq ec]
  refine tsum_congr fun y ↦ ?_
  have hsm : (Polynomial.C c.1 * a₀) • ω.1 ⟨0, hr⟩ =
      algebraMap F (RatFunc.InftyComplex F) c.1 * (a₀ • ω.1 ⟨0, hr⟩) := by
    rw [mul_smul, Polynomial.C_eq_algebraMap, algebraMap_smul, Algebra.smul_def]
  have hy : (ec y).1 = algebraMap F (RatFunc.InftyComplex F) c.1 * y.1 :=
    Algebra.smul_def c.1 y.1
  rw [hsm, hy, ← mul_sub, mul_inv, mul_pow, inv_pow, hc_pow, inv_one, one_mul]

/-- Helper: factorization equivalence `Fˣ × {a : F[X] // a.Monic} ≃ {a : F[X] // a ≠ 0}`. -/
private def nonzeroPolyFactorEquiv :
    Fˣ × {a : F[X] // a.Monic} ≃ {a : F[X] // a ≠ 0} where
  toFun p := ⟨Polynomial.C p.1.1 * p.2.1,
    mul_ne_zero (Polynomial.C_ne_zero.mpr p.1.ne_zero) p.2.2.ne_zero⟩
  invFun a := ⟨Units.mk0 a.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr a.2),
    ⟨Polynomial.C a.1.leadingCoeff⁻¹ * a.1,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
        (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr a.2))⟩⟩
  left_inv := fun ⟨c, ⟨a₀, ha₀⟩⟩ ↦ by
    have hlc : (Polynomial.C c.1 * a₀).leadingCoeff = c.1 := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ha₀.leadingCoeff, mul_one]
    ext
    · exact hlc
    · dsimp only
      rw [hlc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ c.ne_zero, map_one, one_mul]
  right_inv := fun ⟨a, ha⟩ ↦ by
    ext; dsimp only [Units.val_mk0]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha),
      map_one, one_mul]

/-- Helper: decompose a nonzero element of $\Lambda_{\boldsymbol{\omega}}$ uniquely as either
a nonzero element of $\Lambda_{\boldsymbol{\omega}'}$ or $a \omega_1 - y$ with
$a \in F[X] \setminus \{0\}$ and $y \in \Lambda_{\boldsymbol{\omega}'}$. -/
private def periodLatticeSplitEquiv {r : ℕ} (hr : 2 ≤ r) (ω : DrinfeldOmega F r) :
    {l : ((periodLattice (tailOmega ω).1).restrictScalars F) // l.1 ≠ 0} ⊕
      ({a : F[X] // a ≠ 0} × ((periodLattice (tailOmega ω).1).restrictScalars F)) ≃
    {l : ((periodLattice ω.1).restrictScalars F) // l.1 ≠ 0} := by
  classical
  have hhr : 1 ≤ r := by omega
  have huniq : ∀ (a₁ a₂ : F[X]) (y₁ y₂ : RatFunc.InftyComplex F),
      y₁ ∈ periodLattice (tailOmega ω).1 → y₂ ∈ periodLattice (tailOmega ω).1 →
      a₁ • ω.1 ⟨0, hhr⟩ + y₁ = a₂ • ω.1 ⟨0, hhr⟩ + y₂ → a₁ = a₂ ∧ y₁ = y₂ := by
    intro a₁ a₂ y₁ y₂ hy₁ hy₂ heq
    have hsub : (a₁ - a₂) • ω.1 ⟨0, hhr⟩ = y₂ - y₁ := by rw [sub_smul]; linear_combination heq
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      exact smul_first_notMem_tail_periodLattice hhr ω (sub_ne_zero.mpr hne)
        (hsub ▸ (periodLattice (tailOmega ω).1).sub_mem hy₂ hy₁)
    subst ha_eq; exact ⟨rfl, by linear_combination heq⟩
  have hmem_decomp : ∀ x : RatFunc.InftyComplex F, x ∈ periodLattice ω.1 ↔
      ∃ a : F[X], ∃ y ∈ periodLattice (tailOmega ω).1, x = a • ω.1 ⟨0, hhr⟩ + y := by
    intro x
    rw [mem_periodLattice_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c ⟨0, hhr⟩, ∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ • (tailOmega ω).1 j,
        mem_periodLattice_iff.mpr ⟨fun j ↦ c ⟨j.1 + 1, by omega⟩, rfl⟩, ?_⟩
      rw [sum_fin_split_zero hhr]; rfl
    · rintro ⟨a, y, hy, rfl⟩
      rw [mem_periodLattice_iff] at hy
      obtain ⟨c', rfl⟩ := hy
      refine ⟨fun j ↦ if h : j.1 = 0 then a else c' ⟨j.1 - 1, by omega⟩, ?_⟩
      rw [sum_fin_split_zero hhr]
      simp [tailOmega_val]
  refine Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl y => ⟨⟨y.1.1, (hmem_decomp _).mpr ⟨0, y.1.1, y.1.2, by simp⟩⟩, y.2⟩
      | Sum.inr p => ⟨⟨p.1.1 • ω.1 ⟨0, hhr⟩ - p.2.1,
          (hmem_decomp _).mpr ⟨p.1.1, -p.2.1, (periodLattice (tailOmega ω).1).neg_mem p.2.2,
            by rw [sub_eq_add_neg]⟩⟩,
          fun h0 ↦ smul_first_notMem_tail_periodLattice hhr ω p.1.2 (sub_eq_zero.mp h0 ▸ p.2.2)⟩)
    ⟨?_, ?_⟩
  · intro s₁ s₂ heq
    have hval := congrArg (fun x ↦ x.1.1) heq
    cases s₁ with
    | inl y₁ =>
      cases s₂ with
      | inl y₂ => exact congrArg Sum.inl (Subtype.ext (Subtype.ext hval))
      | inr p₂ =>
        exfalso
        have hmem : p₂.1.1 • ω.1 ⟨0, hhr⟩ ∈ periodLattice (tailOmega ω).1 := by
          have : p₂.1.1 • ω.1 ⟨0, hhr⟩ = y₁.1.1 + p₂.2.1 := by linear_combination -hval
          rw [this]; exact (periodLattice (tailOmega ω).1).add_mem y₁.1.2 p₂.2.2
        exact smul_first_notMem_tail_periodLattice hhr ω p₂.1.2 hmem
    | inr p₁ =>
      cases s₂ with
      | inl y₂ =>
        exfalso
        have hmem : p₁.1.1 • ω.1 ⟨0, hhr⟩ ∈ periodLattice (tailOmega ω).1 := by
          have : p₁.1.1 • ω.1 ⟨0, hhr⟩ = y₂.1.1 + p₁.2.1 := by linear_combination hval
          rw [this]; exact (periodLattice (tailOmega ω).1).add_mem y₂.1.2 p₁.2.2
        exact smul_first_notMem_tail_periodLattice hhr ω p₁.1.2 hmem
      | inr p₂ =>
        dsimp only at hval
        rw [sub_eq_add_neg, sub_eq_add_neg] at hval
        obtain ⟨ha, hy⟩ := huniq p₁.1.1 p₂.1.1 (-p₁.2.1) (-p₂.2.1)
          ((periodLattice (tailOmega ω).1).neg_mem p₁.2.2)
          ((periodLattice (tailOmega ω).1).neg_mem p₂.2.2) hval
        exact congrArg Sum.inr (Prod.ext (Subtype.ext ha) (Subtype.ext (neg_inj.mp hy)))
  · intro ⟨⟨x, hxΛ⟩, hx0⟩
    obtain ⟨a, y, hy, rfl⟩ := (hmem_decomp x).mp hxΛ
    by_cases ha : a = 0
    · subst ha
      have hy0 : y ≠ 0 := by simpa using hx0
      exact ⟨Sum.inl ⟨⟨y, hy⟩, hy0⟩, Subtype.ext (Subtype.ext (by simp))⟩
    · exact ⟨Sum.inr ⟨⟨a, ha⟩, ⟨-y, (periodLattice (tailOmega ω).1).neg_mem hy⟩⟩,
        Subtype.ext (Subtype.ext (by simp))⟩

private lemma periodLatticeSplitEquiv_inl {r : ℕ} (hr : 2 ≤ r) (ω : DrinfeldOmega F r)
    (y : {l : ((periodLattice (tailOmega ω).1).restrictScalars F) // l.1 ≠ 0}) :
    (periodLatticeSplitEquiv hr ω (Sum.inl y)).1.1 = y.1.1 := rfl

private lemma periodLatticeSplitEquiv_inr {r : ℕ} (hr : 2 ≤ r) (ω : DrinfeldOmega F r)
    (p : {a : F[X] // a ≠ 0} × ((periodLattice (tailOmega ω).1).restrictScalars F)) :
    (periodLatticeSplitEquiv hr ω (Sum.inr p)).1.1 = p.1.1 • ω.1 ⟨0, by omega⟩ - p.2.1 := rfl

/-- Generic tsum split along a bijection `A ⊕ (I × Y) ≃ C`: keeps typechecking instant. -/
private lemma tsum_split_sum_prod {α β ι γ : Type*} {G : Type*} [AddCommGroup G]
    [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G] [T2Space G]
    (e : α ⊕ (ι × β) ≃ γ) (f : γ → G) (hf : Summable f)
    (g : α → G) (hg : ∀ a, f (e (Sum.inl a)) = g a)
    (h : ι → β → G) (hh : ∀ i b, f (e (Sum.inr (i, b))) = h i b) :
    Summable (fun i ↦ ∑' b, h i b) ∧
    (∑' c, f c) = (∑' a, g a) + ∑' i, ∑' b, h i b := by
  have hf_sum : Summable (fun s ↦ f (e s)) := hf.comp_injective e.injective
  have hg_sum : Summable g := (hf_sum.comp_injective Sum.inl_injective).congr hg
  have hh_sum : Summable (fun p : ι × β ↦ h p.1 p.2) :=
    (hf_sum.comp_injective Sum.inr_injective).congr fun ⟨i, b⟩ ↦ hh i b
  have hinner : ∀ i : ι, Summable (fun b ↦ h i b) :=
    fun i ↦ hh_sum.comp_injective (Prod.mk_right_injective i)
  have hhas_i : HasSum (fun i ↦ ∑' b, h i b) (∑' p : ι × β, h p.1 p.2) :=
    hh_sum.hasSum.prod_fiberwise fun i ↦ (hinner i).hasSum
  have hhas_sum : HasSum (fun s ↦ f (e s)) ((∑' a, g a) + ∑' p : ι × β, h p.1 p.2) :=
    (HasSum.sum (f := fun s ↦ f (e s))
      (hg_sum.hasSum.congr_fun fun a ↦ hg a)
      (hh_sum.hasSum.congr_fun fun ⟨i, b⟩ ↦ hh i b))
  refine ⟨hhas_i.summable, ?_⟩
  rw [← Equiv.tsum_eq e, hhas_sum.tsum_eq, hhas_i.tsum_eq]

/-- Helper: split $E_k(\boldsymbol{\omega})$ into $E_k(\boldsymbol{\omega}')$ plus the sum of
reciprocal power sums over nonzero $a \in F[X]$. -/
private lemma eisensteinForm_split_recipPowerSum {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    (ω : DrinfeldOmega F r) :
    Summable (fun a : {a : F[X] // a ≠ 0} ↦
      recipPowerSum ((periodLattice (tailOmega ω).1).restrictScalars F) k
        (a.1 • ω.1 ⟨0, by omega⟩)) ∧
    eisensteinForm k ω = eisensteinForm k (tailOmega ω) +
      ∑' a : {a : F[X] // a ≠ 0},
        recipPowerSum ((periodLattice (tailOmega ω).1).restrictScalars F) k
          (a.1 • ω.1 ⟨0, by omega⟩) := by
  have hhr : 1 ≤ r := by omega
  have hsum_all : Summable
      (fun x : {l : ((periodLattice ω.1).restrictScalars F) // l.1 ≠ 0} ↦ (x.1.1)⁻¹ ^ k) :=
    (isDiscreteSubspace_periodLattice_omega ω).summable_eisensteinSum
      (Nat.pos_of_ne_zero (by omega))
  obtain ⟨hsum_a, heq⟩ := tsum_split_sum_prod (periodLatticeSplitEquiv hr ω)
    (fun x ↦ (x.1.1)⁻¹ ^ k) hsum_all
    (fun y ↦ (y.1.1)⁻¹ ^ k) (fun y ↦ by rw [periodLatticeSplitEquiv_inl])
    (fun a y ↦ (a.1 • ω.1 ⟨0, hhr⟩ - y.1)⁻¹ ^ k) (fun a y ↦ by rw [periodLatticeSplitEquiv_inr])
  refine ⟨hsum_a.congr fun a ↦ (recipPowerSum_def _ k _).symm, ?_⟩
  rw [eisensteinForm_def, eisensteinForm_def, eisensteinSum_of_pos _ (by omega),
    eisensteinSum_of_pos _ (by omega), heq]
  simp_rw [recipPowerSum_def]

/-- $t$-expansion of Eisenstein series via Goss polynomials: for $r \ge 2$ and $k \ge 1$ with
$(q - 1) \mid k$,
$$E_k(\boldsymbol{\omega}) = E_k(\boldsymbol{\omega}') -
  \sum_{a \in A\text{ monic}} G_{k, \Lambda_{\boldsymbol{\omega}'}}(t_a(\boldsymbol{\omega})).$$ -/
theorem eisensteinForm_tExpansion {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    (hdiv : Nat.card F - 1 ∣ k) (ω : DrinfeldOmega F r) :
    eisensteinForm k ω =
      eisensteinForm k (tailOmega ω) -
        ∑' a : {a : F[X] // a.Monic},
          (gossPoly ((periodLattice (tailOmega ω).1).restrictScalars F) k).eval
            (uniformizerVariant (by omega : 1 ≤ r) a.1 ω) := by
  have hhr : 1 ≤ r := by omega
  let ω' := tailOmega ω
  let Λ' := periodLattice ω'.1
  have hΛ'd := isDiscreteSubspace_periodLattice_omega ω'
  have hGoss : ∀ a : F[X], a ≠ 0 →
      (gossPoly (Λ'.restrictScalars F) k).eval (uniformizerVariant hhr a ω) =
        recipPowerSum (Λ'.restrictScalars F) k (a • ω.1 ⟨0, hhr⟩) := fun a ha ↦ by
    have hnot : a • ω.1 ⟨0, hhr⟩ ∉ Λ'.restrictScalars F :=
      smul_first_notMem_tail_periodLattice hhr ω ha
    have hs1 := hΛ'd.recipPowerSum_one_eq_inv_latticeExp hnot
    rw [← hΛ'd.eval_gossPoly_inv_latticeExp hnot hk, hs1]; rfl
  obtain ⟨hsum_a, hsplit_E⟩ := eisensteinForm_split_recipPowerSum hr hk ω
  rw [hsplit_E]
  let efac := nonzeroPolyFactorEquiv (F := F)
  rw [← Equiv.tsum_eq efac]
  have hsum_fac : Summable (fun p : Fˣ × {a : F[X] // a.Monic} ↦
      recipPowerSum (Λ'.restrictScalars F) k ((efac p).1 • ω.1 ⟨0, hhr⟩)) :=
    hsum_a.comp_injective efac.injective
  rw [hsum_fac.tsum_prod' (fun c ↦ hsum_fac.comp_injective (Prod.mk_right_injective c))]
  have hinner : ∀ c : Fˣ,
      (∑' a₀ : {a : F[X] // a.Monic},
          recipPowerSum (Λ'.restrictScalars F) k ((efac (c, a₀)).1 • ω.1 ⟨0, hhr⟩)) =
        ∑' a₀ : {a : F[X] // a.Monic},
          (gossPoly (Λ'.restrictScalars F) k).eval (uniformizerVariant hhr a₀.1 ω) := fun c ↦
    tsum_congr fun a₀ ↦ by
      change recipPowerSum (Λ'.restrictScalars F) k ((Polynomial.C c.1 * a₀.1) • ω.1 ⟨0, hhr⟩) = _
      rw [recipPowerSum_scale_unit hhr hdiv ω c a₀.1, hGoss a₀.1 a₀.2.ne_zero]
  simp_rw [hinner]
  classical
  let _ := Fintype.ofFinite F
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_cast : (Fintype.card Fˣ : RatFunc.InftyComplex F) = -1 := by
    have hF : (Fintype.card F : F) = 0 := FiniteField.cast_card_eq_zero F
    have h1 : (Fintype.card Fˣ : F) + 1 = 0 := by
      rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_add_cancel, hF]
    have h2 : (Fintype.card Fˣ : F) = -1 := eq_neg_of_add_eq_zero_left h1
    rw [← map_natCast (algebraMap F (RatFunc.InftyComplex F)), h2, map_neg, map_one]
  rw [hcard_cast, neg_one_mul, ← sub_eq_add_neg]

/-- The division function $d_{\mathbf{u}}(\boldsymbol{\omega}) =
e^{\Lambda_{\boldsymbol{\omega}}}(\mathbf{u}\cdot\boldsymbol{\omega})$ on $\Omega^r$. -/
def divisionFunc {r : ℕ} (u : Fin r → RatFunc.InftyField F) (ω : DrinfeldOmega F r) :
    RatFunc.InftyComplex F :=
  latticeExp ((periodLattice ω.1).restrictScalars F) (∑ i : Fin r, u i • ω.1 i)

theorem divisionFunc_def {r : ℕ} (u : Fin r → RatFunc.InftyField F) (ω : DrinfeldOmega F r) :
    divisionFunc u ω =
      latticeExp ((periodLattice ω.1).restrictScalars F) (∑ i : Fin r, u i • ω.1 i) := rfl

/-- Periodicity of $d_{\mathbf{u}}$ under $\mathbf{u} \mapsto \mathbf{u} + \mathbf{a}$ for
$\mathbf{a} \in A^r$. -/
theorem divisionFunc_add_poly {r : ℕ} (u : Fin r → RatFunc.InftyField F) (a : Fin r → F[X])
    (ω : DrinfeldOmega F r) :
    divisionFunc (fun i ↦ u i + algebraMap F[X] (RatFunc.InftyField F) (a i)) ω =
      divisionFunc u ω := by
  simp only [divisionFunc, add_smul, Finset.sum_add_distrib]
  have hmem : ∑ i : Fin r, (algebraMap F[X] (RatFunc.InftyField F) (a i)) • ω.1 i ∈
      (periodLattice ω.1).restrictScalars F := by
    rw [Submodule.restrictScalars_mem, mem_periodLattice_iff]
    exact ⟨a, Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul _ _ _).symm⟩
  exact (isDiscreteSubspace_periodLattice_omega ω).latticeExp_add_mem _ hmem

end ModularObjects

/-- Canonical finite set of nonzero remainder representatives in $(A / n A)^r$. -/
abbrev NonzeroPolyRem (F : Type*) [Semiring F] (r : ℕ) (n : F[X]) :=
  {x : Fin r → F[X] // (∀ i, x i = 0 ∨ (x i).natDegree < n.natDegree) ∧ x ≠ 0}

section ModularObjects

variable {F : Type*} [Field F] [Finite F]

theorem finite_nonzeroPolyRem (r : ℕ) (n : F[X]) : Finite (NonzeroPolyRem F r n) := by
  have hfin_one : Finite {p : F[X] // p = 0 ∨ p.natDegree < n.natDegree} := by
    let f : {p : F[X] // p = 0 ∨ p.natDegree < n.natDegree} → (Fin n.natDegree → F) :=
      fun p j ↦ p.1.coeff j
    refine Finite.of_injective f fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦
      Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_))
    by_cases hk : k < n.natDegree
    · exact congrFun heq ⟨k, hk⟩
    · have h1 : p₁.coeff k = 0 := by
        rcases hp₁ with rfl | hlt
        · simp
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : p₂.coeff k = 0 := by
        rcases hp₂ with rfl | hlt
        · simp
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2]
  let g : NonzeroPolyRem F r n → (Fin r → {p : F[X] // p = 0 ∨ p.natDegree < n.natDegree}) :=
    fun x i ↦ ⟨x.1 i, x.2.1 i⟩
  exact Finite.of_injective g fun x y h ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

/-- Product expansion over division points: for $r \ge 1$ and nonzero $n \in F[X]$, the reciprocal
torsion polynomial $S_n(\boldsymbol{\omega}, X)$ factors over the $n$-division points
$d_{\mathbf{u}}(\boldsymbol{\omega})$. -/
theorem recipTorsionForm_eq_prod_divisionFunc {r : ℕ} (hr : 1 ≤ r)
    {n : F[X]} (hn : n ≠ 0) (ω : DrinfeldOmega F r) [Fintype (NonzeroPolyRem F r n)] :
    recipTorsionForm n ω =
      ∏ x : NonzeroPolyRem F r n, (1 - C (divisionFunc
        (fun i ↦ (algebraMap F[X] (RatFunc.InftyField F) n)⁻¹ *
          algebraMap F[X] (RatFunc.InftyField F) (x.1 i)) ω) * X) := by
  classical
  have hdisc := discriminantForm_ne_zero hr ω
  let hΛd := isDiscreteSubspace_periodLattice_omega ω
  let hΛr := isRankLattice_periodLattice ω.toPsi
  let _ := finite_latticeDivisionSubspace hΛd hΛr hn
  let W := latticeDivisionSubspace hΛd n
  have hphi_eq : analyticDrinfeldPoly hΛd hΛr n = drinfeldPoly F (fun i ↦ basicCoeffForm i ω) n :=
    analyticDrinfeldPoly_eq_drinfeldPoly hΛd hΛr n
  have htors_eq : drinfeldTorsion F (fun i ↦ basicCoeffForm i ω) n = W := by
    ext y
    have hmem : y ∈ drinfeldTorsion F (fun i ↦ basicCoeffForm i ω) n ↔
        (drinfeldPoly F (fun i ↦ basicCoeffForm i ω) n).eval y = 0 := by
      simp [drinfeldTorsion_def]
    rw [hmem, ← hphi_eq, analyticDrinfeldPoly_of_ne_zero hΛd hΛr hn, eval_mul, eval_C,
      eval_finiteExpPoly, mul_eq_zero_iff_left (algebraMap_polynomial_inftyComplex_ne_zero hn),
      (isDiscreteSubspace_of_finite W).latticeExp_eq_zero_iff]
  have hfin_tors : Finite (drinfeldTorsion F (fun i ↦ basicCoeffForm i ω) n) := by
    rw [htors_eq]; exact Module.finite_of_finite F
  let _ : Fintype (drinfeldTorsion F (fun i ↦ basicCoeffForm i ω) n) := Fintype.ofFinite _
  have hprod := recipTorsionPoly_eq_prod hr (fun i ↦ basicCoeffForm i ω) hdisc
    (algebraMap_polynomial_inftyComplex_ne_zero hn)
  let nK : RatFunc.InftyField F := algebraMap F[X] (RatFunc.InftyField F) n
  have hnK : nK ≠ 0 := algebraMap_polynomial_inftyField_ne_zero hn
  let φ : NonzeroPolyRem F r n → {y : RatFunc.InftyComplex F // y ∈ W ∧ y ≠ 0} := fun x ↦
    ⟨divisionFunc (fun i ↦ nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x.1 i)) ω,
      by
        rw [mem_latticeDivisionSubspace_iff]
        refine ⟨∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x.1 i)) • ω.1 i, ?_, rfl⟩
        rw [mem_inv_algebraMap_smul_iff hn, mem_periodLattice_iff]
        refine ⟨x.1, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← algebraMap_smul (RatFunc.InftyField F) n, smul_smul, ← mul_assoc,
          mul_inv_cancel₀ hnK, one_mul, algebraMap_smul],
      by
        intro h0
        have hmem := (hΛd.latticeExp_eq_zero_iff _).mp h0
        rw [Submodule.restrictScalars_mem, mem_periodLattice_iff] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hli := ω.2.1
        rw [Fintype.linearIndependent_iff] at hli
        have hcomb : ∑ i : Fin r, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x.1 i) -
            algebraMap F[X] (RatFunc.InftyField F) (c i)) • ω.1 i = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, algebraMap_smul]
          exact sub_eq_zero.mpr hc.symm
        apply x.2.2
        funext i
        have hi := hli _ hcomb i
        have hmul := congrArg (nK * ·) (sub_eq_zero.mp hi)
        rw [← mul_assoc, mul_inv_cancel₀ hnK, one_mul, ← map_mul] at hmul
        have hxi_eq : x.1 i = n * c i := algebraMap_polynomial_inftyField_injective hmul
        rcases x.2.1 i with hx0 | hlt
        · exact hx0
        · by_contra hne
          have hc0 : c i ≠ 0 := fun h ↦ hne (by simp [hxi_eq, h])
          have hdeg : (x.1 i).natDegree = n.natDegree + (c i).natDegree := by
            rw [hxi_eq, Polynomial.natDegree_mul hn hc0]
          omega⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ heq
    have hval := congrArg Subtype.val heq
    have hsub0 : latticeExp ((periodLattice ω.1).restrictScalars F)
        (∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x₁.1 i - x₂.1 i)) • ω.1 i) = 0 := by
      have hlin : ∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x₁.1 i - x₂.1 i)) • ω.1 i =
          (∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x₁.1 i)) • ω.1 i) -
          (∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x₂.1 i)) • ω.1 i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, mul_sub, sub_smul]
      rw [hlin, hΛd.latticeExp_sub, sub_eq_zero]; exact hval
    have hmem := (hΛd.latticeExp_eq_zero_iff _).mp hsub0
    rw [Submodule.restrictScalars_mem, mem_periodLattice_iff] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hli := ω.2.1
    rw [Fintype.linearIndependent_iff] at hli
    have hcomb : ∑ i : Fin r, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x₁.1 i - x₂.1 i) -
        algebraMap F[X] (RatFunc.InftyField F) (c i)) • ω.1 i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, algebraMap_smul]
      exact sub_eq_zero.mpr hc.symm
    refine Subtype.ext (funext fun i ↦ sub_eq_zero.mp ?_)
    have hi := hli _ hcomb i
    have hmul := congrArg (nK * ·) (sub_eq_zero.mp hi)
    rw [← mul_assoc, mul_inv_cancel₀ hnK, one_mul, ← map_mul] at hmul
    have hdiff : x₁.1 i - x₂.1 i = n * c i := algebraMap_polynomial_inftyField_injective hmul
    by_contra hne
    have hc0 : c i ≠ 0 := fun h ↦ hne (by simp [hdiff, h])
    have hdeg_ge : n.natDegree ≤ (x₁.1 i - x₂.1 i).natDegree := by
      rw [hdiff, Polynomial.natDegree_mul hn hc0]; omega
    have hdeg_lt : (x₁.1 i - x₂.1 i).natDegree < n.natDegree := by
      rcases x₁.2.1 i with h1 | h1 <;> rcases x₂.2.1 i with h2 | h2
      · exact absurd (by simp [h1, h2]) hne
      · simpa [h1] using h2
      · simpa [h2] using h1
      · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
    omega
  have hφ_surj : Function.Surjective φ := by
    intro ⟨y, hyW, hy0⟩
    rw [mem_latticeDivisionSubspace_iff] at hyW
    obtain ⟨z, hz, rfl⟩ := hyW
    rw [mem_inv_algebraMap_smul_iff hn, mem_periodLattice_iff] at hz
    obtain ⟨a, ha⟩ := hz
    let x : Fin r → F[X] := fun i ↦ a i % n
    have hx_deg : ∀ i, x i = 0 ∨ (x i).natDegree < n.natDegree := fun i ↦ by
      by_cases h0 : a i % n = 0
      · exact Or.inl h0
      · right
        have hlt := Polynomial.degree_mod_lt (a i) hn
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hn] at hlt
        exact_mod_cast hlt
    have hz_eq : z = ∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (a i)) • ω.1 i := by
      have hmul : algebraMap F[X] (RatFunc.InftyComplex F) n * z =
          algebraMap F[X] (RatFunc.InftyComplex F) n *
            ∑ i, (nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (a i)) • ω.1 i := by
        rw [← Algebra.smul_def, ← ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Algebra.smul_def, ← algebraMap_smul (RatFunc.InftyField F) n, smul_smul,
          ← mul_assoc, mul_inv_cancel₀ hnK, one_mul, algebraMap_smul]
      exact mul_left_cancel₀ (algebraMap_polynomial_inftyComplex_ne_zero hn) hmul
    have hexp_eq : latticeExp ((periodLattice ω.1).restrictScalars F) z =
        divisionFunc (fun i ↦ nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x i)) ω := by
      have ha_split : ∀ i, nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (a i) =
          nK⁻¹ * algebraMap F[X] (RatFunc.InftyField F) (x i) +
            algebraMap F[X] (RatFunc.InftyField F) (a i / n) := fun i ↦ by
        have hdiv : a i = n * (a i / n) + x i := (EuclideanDomain.div_add_mod (a i) n).symm
        conv_lhs => rw [hdiv]
        rw [map_add, map_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hnK, one_mul, add_comm]
      rw [hz_eq]; simp_rw [ha_split]; exact divisionFunc_add_poly _ (fun i ↦ a i / n) ω
    have hx_ne : x ≠ 0 := fun hx0 ↦ hy0 (by rw [hexp_eq, hx0]; simp [divisionFunc, latticeExp_zero])
    exact ⟨⟨x, hx_deg, hx_ne⟩, Subtype.ext hexp_eq.symm⟩
  let e : NonzeroPolyRem F r n ≃ {y : RatFunc.InftyComplex F // y ∈ W ∧ y ≠ 0} :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  rw [recipTorsionForm, hprod]
  symm
  refine Finset.prod_bij (fun x _ ↦ ⟨(e x).1, htors_eq.symm ▸ (e x).2.1⟩) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨fun h ↦ (e x).2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h
    have hval : (e x₁).1 = (e x₂).1 := congrArg (fun u : drinfeldTorsion F _ n ↦ u.1) h
    exact e.injective (Subtype.ext hval)
  · intro u hu
    have hu0 : u.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
    have huW : u.1 ∈ W := htors_eq ▸ u.2
    exact ⟨e.symm ⟨u.1, huW, hu0⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
  · intro x _; rfl

end ModularObjects

/-! ### 2. Weak Modular Forms, Drinfeld Modular Forms, and Transformation Laws -/

section ModularForms

variable {F : Type*} [Field F] [Finite F]

/-- Helper: rewrite `Submodule.map (LinearMap.mulLeft F[X] c) Λ` as pointwise `c • Λ`. -/
private lemma map_mulLeft_eq_smul (c : RatFunc.InftyComplex F)
    (Λ : Submodule F[X] (RatFunc.InftyComplex F)) :
    Submodule.map (LinearMap.mulLeft F[X] c) Λ = c • Λ := by
  ext x
  simp [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists]

/-- A function $f : \Omega^r \to C_\infty$ is a **weak modular form** of weight $k \in \mathbb{N}$
and type $\ell \in \mathrm{ZMod}\,(q - 1)$ if for every $\gamma \in \mathrm{GL}_r(A)$ and
$\boldsymbol{\omega} \in \Omega^r$,
$$f(\gamma \boldsymbol{\omega}) = \mathrm{aut}(\gamma, \boldsymbol{\omega})^k
  (\det \gamma)^{-\ell} f(\boldsymbol{\omega}).$$ -/
def IsWeakModularForm (r : ℕ) (k : ℕ) (ℓ : ZMod (Nat.card F - 1))
    (f : DrinfeldOmega F r → RatFunc.InftyComplex F) : Prop :=
  ∀ (γ : GL (Fin r) F[X]) (ω : DrinfeldOmega F r),
    f (actOmega (glAToKInfty F r γ) ω) =
      autFactor (glAToKInfty F r γ).1 ω ^ k *
        ((algebraMap F[X] (RatFunc.InftyComplex F) (Matrix.det γ.1)) ^ ℓ.val)⁻¹ * f ω

theorem isWeakModularForm_def {r k : ℕ} {ℓ : ZMod (Nat.card F - 1)}
    {f : DrinfeldOmega F r → RatFunc.InftyComplex F} :
    IsWeakModularForm r k ℓ f ↔
      ∀ (γ : GL (Fin r) F[X]) (ω : DrinfeldOmega F r),
        f (actOmega (glAToKInfty F r γ) ω) =
          autFactor (glAToKInfty F r γ).1 ω ^ k *
            ((algebraMap F[X] (RatFunc.InftyComplex F) (Matrix.det γ.1)) ^ ℓ.val)⁻¹ * f ω :=
  Iff.rfl

/-- A weak modular form $f$ on $\Omega^r$ is a **Drinfeld modular form** if it is bounded on
the fundamental domain $\mathbf{F}^r$. -/
def IsDrinfeldModularForm (r : ℕ) (k : ℕ) (ℓ : ZMod (Nat.card F - 1))
    (f : DrinfeldOmega F r → RatFunc.InftyComplex F) : Prop :=
  IsWeakModularForm r k ℓ f ∧ ∃ B : ℝ, ∀ ω ∈ FundamentalDomain F r, ‖f ω‖ ≤ B

theorem isDrinfeldModularForm_def {r k : ℕ} {ℓ : ZMod (Nat.card F - 1)}
    {f : DrinfeldOmega F r → RatFunc.InftyComplex F} :
    IsDrinfeldModularForm r k ℓ f ↔
      IsWeakModularForm r k ℓ f ∧ ∃ B : ℝ, ∀ ω ∈ FundamentalDomain F r, ‖f ω‖ ≤ B :=
  Iff.rfl

/-- Every Eisenstein series $E_k$ is a weak modular form of weight $k$ and type $0$. -/
theorem isWeakModularForm_eisensteinForm {r : ℕ} (k : ℕ) :
    IsWeakModularForm r k 0 (eisensteinForm (F := F) k) := by
  intro γ ω
  simp only [ZMod.val_zero, pow_zero, inv_one, mul_one, eisensteinForm_def]
  cases k with
  | zero => simp [eisensteinSum_zero]
  | succ m =>
    have hlat : periodLattice (actOmega (glAToKInfty F r γ) ω).1 =
        (autFactor (glAToKInfty F r γ).1 ω)⁻¹ • periodLattice ω.1 :=
      (periodLattice_actOmega γ ω).trans (map_mulLeft_eq_smul _ _)
    have haut_ne : autFactor (glAToKInfty F r γ).1 ω ≠ 0 :=
      autFactor_ne_zero (glAToKInfty F r γ) ω.2.1
    rw [hlat, restrictScalars_smul_eq,
      eisensteinSum_scale ((periodLattice ω.1).restrictScalars F) (inv_ne_zero haut_ne)
        (Nat.succ_pos m),
      inv_inv]

/-- Every para-Eisenstein series $\alpha_i$ is a weak modular form of weight $q^i - 1$
and type $0$. -/
theorem isWeakModularForm_paraEisensteinForm {r : ℕ} (i : ℕ) :
    IsWeakModularForm r (Nat.card F ^ i - 1) 0 (paraEisensteinForm (F := F) i) := by
  intro γ ω
  simp only [ZMod.val_zero, pow_zero, inv_one, mul_one, paraEisensteinForm_def]
  have hlat : periodLattice (actOmega (glAToKInfty F r γ) ω).1 =
      (autFactor (glAToKInfty F r γ).1 ω)⁻¹ • periodLattice ω.1 :=
    (periodLattice_actOmega γ ω).trans (map_mulLeft_eq_smul _ _)
  have haut_ne : autFactor (glAToKInfty F r γ).1 ω ≠ 0 :=
    autFactor_ne_zero (glAToKInfty F r γ) ω.2.1
  have hscale := (isDiscreteSubspace_periodLattice_omega ω).expCoeff_scale (inv_ne_zero haut_ne) i
  rw [hlat, restrictScalars_smul_eq]
  have hmul := congrArg (autFactor (glAToKInfty F r γ).1 ω ^ (Nat.card F ^ i - 1) * ·) hscale
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ haut_ne, one_pow, one_mul] at hmul
  exact hmul

/-- Every basic coefficient form $g_i$ is a weak modular form of weight $q^{i+1} - 1$
and type $0$. -/
theorem isWeakModularForm_basicCoeffForm {r : ℕ} (i : Fin r) :
    IsWeakModularForm r (Nat.card F ^ ((i : ℕ) + 1) - 1) 0 (basicCoeffForm (F := F) i) := by
  intro γ ω
  simp only [ZMod.val_zero, pow_zero, inv_one, mul_one]
  let c := (autFactor (glAToKInfty F r γ).1 ω)⁻¹
  have haut_ne : autFactor (glAToKInfty F r γ).1 ω ≠ 0 :=
    autFactor_ne_zero (glAToKInfty F r γ) ω.2.1
  have hc : c ≠ 0 := inv_ne_zero haut_ne
  have hlat : periodLattice (actOmega (glAToKInfty F r γ) ω).1 = c • periodLattice ω.1 :=
    (periodLattice_actOmega γ ω).trans (map_mulLeft_eq_smul _ _)
  have hcd : IsDiscreteSubspace ((c • periodLattice ω.1).restrictScalars F) :=
    hlat ▸ isDiscreteSubspace_periodLattice_omega (actOmega (glAToKInfty F r γ) ω)
  have hcr : IsRankLattice F[X] r (c • periodLattice ω.1) :=
    hlat ▸ isRankLattice_periodLattice (actOmega (glAToKInfty F r γ) ω).toPsi
  have hscale := basicCoeffLattice_scale (isDiscreteSubspace_periodLattice_omega ω)
    (isRankLattice_periodLattice ω.toPsi) hc hcd hcr i
  have heq_val : basicCoeffForm i (actOmega (glAToKInfty F r γ) ω) =
      basicCoeffLattice hcd hcr i := by
    have hgen : ∀ (Λ₁ Λ₂ : Submodule F[X] (RatFunc.InftyComplex F))
        (hd₁ : IsDiscreteSubspace (Λ₁.restrictScalars F)) (hr₁ : IsRankLattice F[X] r Λ₁)
        (hd₂ : IsDiscreteSubspace (Λ₂.restrictScalars F)) (hr₂ : IsRankLattice F[X] r Λ₂),
        Λ₁ = Λ₂ → basicCoeffLattice hd₁ hr₁ i = basicCoeffLattice hd₂ hr₂ i := by
      rintro Λ₁ _ hd₁ hr₁ hd₂ hr₂ rfl; rfl
    exact hgen _ _ _ _ _ _ hlat
  rw [heq_val]
  have hmul := congrArg
    (autFactor (glAToKInfty F r γ).1 ω ^ (Nat.card F ^ ((i : ℕ) + 1) - 1) * ·) hscale
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ haut_ne, one_pow, one_mul] at hmul
  exact hmul

/-- The discriminant $\Delta = g_r$ is a weak modular form of weight $q^r - 1$ and type $0$. -/
theorem isWeakModularForm_discriminantForm {r : ℕ} (hr : 1 ≤ r) :
    IsWeakModularForm r (Nat.card F ^ r - 1) 0 (discriminantForm (F := F) hr) := by
  have h := isWeakModularForm_basicCoeffForm (F := F) (r := r) ⟨r - 1, by omega⟩
  rwa [Nat.sub_add_cancel hr] at h

/-- Upper-block transformation law of the uniformizer $t$ under $\mathrm{GL}_r(F[X])$. -/
theorem uniformizer_actOmega_of_upperBlock {r : ℕ} (hr : 2 ≤ r) (γ : GL (Fin r) F[X])
    (hupper : ∀ j : Fin r, j.1 ≠ 0 → γ.1 j ⟨0, by omega⟩ = 0) (ω : DrinfeldOmega F r) :
    uniformizer (by omega : 1 ≤ r) (actOmega (glAToKInfty F r γ) ω) =
      (algebraMap F[X] (RatFunc.InftyComplex F) (γ.1 ⟨0, by omega⟩ ⟨0, by omega⟩))⁻¹ *
        autFactor (glAToKInfty F r γ).1 ω * uniformizer (by omega : 1 ≤ r) ω := by
  have hhr : 1 ≤ r := by omega
  let ω' := tailOmega ω
  let γω := actOmega (glAToKInfty F r γ) ω
  let aut := autFactor (glAToKInfty F r γ).1 ω
  have haut_ne : aut ≠ 0 := autFactor_ne_zero (glAToKInfty F r γ) ω.2.1
  let G : Matrix (Fin r) (Fin r) F[X] := γ.1
  let Ginv : Matrix (Fin r) (Fin r) F[X] := γ.2
  have hupperG : ∀ j : Fin r, j.1 ≠ 0 → G j ⟨0, hhr⟩ = 0 := hupper
  have hinv_upper : ∀ j : Fin r, j.1 ≠ 0 → Ginv j ⟨0, hhr⟩ = 0 := by
    let B : Matrix (Fin (r - 1)) (Fin (r - 1)) F[X] :=
      fun j k ↦ G ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
    let B' : Matrix (Fin (r - 1)) (Fin (r - 1)) F[X] :=
      fun j k ↦ Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
    have hBB' : B * B' = 1 := by
      refine Matrix.ext fun j k ↦ ?_
      have hjk := congrFun (congrFun γ.val_inv ⟨j.1 + 1, by omega⟩) ⟨k.1 + 1, by omega⟩
      simp only [Matrix.mul_apply, Matrix.one_apply] at hjk
      rw [sum_fin_split_zero hhr, hupper ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero _), zero_mul,
        zero_add] at hjk
      have hiff : (⟨j.1 + 1, by omega⟩ : Fin r) = ⟨k.1 + 1, by omega⟩ ↔ j = k := by
        simp [Fin.ext_iff]
      rw [Matrix.mul_apply, Matrix.one_apply]
      change ∑ j_1 : Fin (r - 1), γ.1 ⟨j.1 + 1, by omega⟩ ⟨j_1.1 + 1, by omega⟩ *
        γ.2 ⟨j_1.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ = if j = k then 1 else 0
      rw [hjk]
      by_cases h : j = k <;> simp [h, hiff]
    have hB'B : B' * B = 1 := by
      have hdet : IsUnit B.det := isUnit_iff_exists_inv.mpr
        ⟨B'.det, by rw [← Matrix.det_mul, hBB', Matrix.det_one]⟩
      have hB' : B' = B⁻¹ := by
        calc B' = 1 * B' := (one_mul _).symm
          _ = (B⁻¹ * B) * B' := by rw [Matrix.nonsing_inv_mul B hdet]
          _ = B⁻¹ * (B * B') := by rw [mul_assoc]
          _ = B⁻¹ := by rw [hBB', mul_one]
      rw [hB', Matrix.nonsing_inv_mul B hdet]
    let v : Fin (r - 1) → F[X] := fun k ↦ Ginv ⟨k.1 + 1, by omega⟩ ⟨0, hhr⟩
    have hBv : B.mulVec v = 0 := by
      funext j
      have hj0 := congrFun (congrFun γ.val_inv ⟨j.1 + 1, by omega⟩) ⟨0, hhr⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Nat.succ_ne_zero,
        ↓reduceIte] at hj0
      rw [sum_fin_split_zero hhr, hupper ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero _), zero_mul,
        zero_add] at hj0
      exact hj0
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) F[X]).mulVec v := (Matrix.one_mulVec v).symm
        _ = (B' * B).mulVec v := by rw [hB'B]
        _ = B'.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec v B' B).symm
        _ = 0 := by rw [hBv, Matrix.mulVec_zero]
    intro j hj
    have hidx : (⟨(j.1 - 1) + 1, by omega⟩ : Fin r) = j := by
      apply Fin.ext; dsimp only; omega
    have hvj := congrFun hv0 ⟨j.1 - 1, by omega⟩
    dsimp only [v, Pi.zero_apply] at hvj
    rwa [hidx] at hvj
  have htail_entry : ∀ k : Fin (r - 1),
      (tailOmega γω).1 k =
        aut⁻¹ * ∑ t : Fin (r - 1), G ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩ • ω'.1 t := by
    intro k
    change γω.1 ⟨k.1 + 1, by omega⟩ = _
    rw [actOmega_val_of_pos (by omega) (glAToKInfty F r γ) ω]
    congr 1
    rw [sum_fin_split_zero hhr, glAToKInfty_apply,
      hupper ⟨k.1 + 1, by omega⟩ (Nat.succ_ne_zero _), map_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [glAToKInfty_apply,
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F) (RatFunc.InftyComplex F)]
    exact (Algebra.smul_def _ _).symm
  have htail_lat : periodLattice (tailOmega γω).1 = aut⁻¹ • periodLattice ω'.1 := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hx
      rw [mem_periodLattice_iff] at hx
      obtain ⟨c, rfl⟩ := hx
      refine ⟨∑ j : Fin (r - 1),
          (∑ k : Fin (r - 1), c k * G ⟨k.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) • ω'.1 j,
        mem_periodLattice_iff.mpr ⟨_, rfl⟩, ?_⟩
      rw [smul_eq_mul, Finset.mul_sum]
      have hterm : ∀ k : Fin (r - 1), c k • (tailOmega γω).1 k =
          aut⁻¹ * ∑ j : Fin (r - 1),
            (c k * G ⟨k.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) • ω'.1 j := by
        intro k
        rw [htail_entry k, Algebra.smul_def, mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul, ← Algebra.smul_def]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul ..
    · rintro ⟨y, hy, rfl⟩
      rw [mem_periodLattice_iff] at hy
      obtain ⟨c, rfl⟩ := hy
      rw [mem_periodLattice_iff]
      refine ⟨fun k ↦ ∑ j : Fin (r - 1), c j * Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩, ?_⟩
      simp_rw [htail_entry]
      rw [smul_eq_mul, Finset.mul_sum]
      have hB'B_entry : ∀ j t : Fin (r - 1),
          ∑ k : Fin (r - 1), Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ *
            G ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩ = if j = t then 1 else 0 := by
        intro j t
        have hjt := congrFun (congrFun γ.inv_val ⟨j.1 + 1, by omega⟩) ⟨t.1 + 1, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply] at hjt
        rw [sum_fin_split_zero hhr] at hjt
        have hinv0 : γ.2 ⟨j.1 + 1, by omega⟩ ⟨0, hhr⟩ = 0 :=
          hinv_upper ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero _)
        rw [hinv0, zero_mul, zero_add] at hjt
        change ∑ k : Fin (r - 1), γ.2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ *
            γ.1 ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩ = _
        rw [hjt]
        have hiff : (⟨j.1 + 1, by omega⟩ : Fin r) = ⟨t.1 + 1, by omega⟩ ↔ j = t := by
          simp [Fin.ext_iff]
        by_cases h : j = t <;> simp [h, hiff]
      calc ∑ k : Fin (r - 1),
            (∑ j : Fin (r - 1), c j * Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) •
              (aut⁻¹ * ∑ t : Fin (r - 1), G ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩ • ω'.1 t)
          = aut⁻¹ * ∑ k : Fin (r - 1), ∑ j : Fin (r - 1), ∑ t : Fin (r - 1),
              (c j * (Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ *
                G ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩)) • ω'.1 t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, Finset.sum_smul]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, mul_assoc]
        _ = aut⁻¹ * ∑ j : Fin (r - 1), ∑ t : Fin (r - 1),
              (c j * ∑ k : Fin (r - 1), Ginv ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ *
                G ⟨k.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩) • ω'.1 t := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum, Finset.sum_smul]
        _ = ∑ j : Fin (r - 1), aut⁻¹ * (c j • ω'.1 j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            simp_rw [hB'B_entry]
            rw [Finset.sum_eq_single j]
            · simp
            · intro t _ htj; simp [Ne.symm htj]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hγ00_const : ∃ c : F, c ≠ 0 ∧ G ⟨0, hhr⟩ ⟨0, hhr⟩ = Polynomial.C c := by
    have h00 := congrFun (congrFun γ.inv_val ⟨0, hhr⟩) ⟨0, hhr⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at h00
    rw [sum_fin_split_zero hhr] at h00
    have htail0 : ∑ j : Fin (r - 1), Ginv ⟨0, hhr⟩ ⟨j.1 + 1, by omega⟩ *
        G ⟨j.1 + 1, by omega⟩ ⟨0, hhr⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hupperG ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero _), mul_zero]
    change Ginv ⟨0, hhr⟩ ⟨0, hhr⟩ * G ⟨0, hhr⟩ ⟨0, hhr⟩ +
      ∑ j : Fin (r - 1), Ginv ⟨0, hhr⟩ ⟨j.1 + 1, by omega⟩ *
        G ⟨j.1 + 1, by omega⟩ ⟨0, hhr⟩ = 1 at h00
    rw [htail0, add_zero, mul_comm] at h00
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h00⟩)
    exact ⟨c, hc.1.ne_zero, hc.2.symm⟩
  obtain ⟨c, _, hγ00⟩ := hγ00_const
  have hfirst : γω.1 ⟨0, hhr⟩ = aut⁻¹ * (c • ω.1 ⟨0, hhr⟩ +
      ∑ j : Fin (r - 1), G ⟨0, hhr⟩ ⟨j.1 + 1, by omega⟩ • ω'.1 j) := by
    rw [actOmega_val_of_pos (by omega) (glAToKInfty F r γ) ω]
    congr 1
    rw [sum_fin_split_zero hhr]
    congr 1
    · rw [glAToKInfty_apply,
        ← IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F) (RatFunc.InftyComplex F),
        show γ.1 ⟨0, hhr⟩ ⟨0, hhr⟩ = Polynomial.C c from hγ00, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply F F[X] (RatFunc.InftyComplex F)]
      exact (Algebra.smul_def _ _).symm
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [glAToKInfty_apply,
        ← IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F) (RatFunc.InftyComplex F)]
      exact (Algebra.smul_def _ _).symm
  rw [uniformizer_def, uniformizer_def, htail_lat, restrictScalars_smul_eq, hfirst,
    latticeExp_scale _ (inv_ne_zero haut_ne)]
  have hy_mem : ∑ j : Fin (r - 1), G ⟨0, hhr⟩ ⟨j.1 + 1, by omega⟩ • ω'.1 j ∈
      (periodLattice ω'.1).restrictScalars F :=
    mem_periodLattice_iff.mpr ⟨fun j ↦ G ⟨0, hhr⟩ ⟨j.1 + 1, by omega⟩, rfl⟩
  rw [(isDiscreteSubspace_periodLattice_omega ω').latticeExp_add_mem _ hy_mem,
    (isDiscreteSubspace_periodLattice_omega ω').latticeExp_smul c,
    show γ.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = Polynomial.C c from hγ00, Algebra.smul_def]
  have hc_eq : algebraMap F (RatFunc.InftyComplex F) c =
      algebraMap F[X] (RatFunc.InftyComplex F) (Polynomial.C c) :=
    IsScalarTower.algebraMap_apply F F[X] (RatFunc.InftyComplex F) c
  rw [hc_eq, mul_inv, mul_inv, inv_inv]
  change (aut * ((algebraMap F[X] (RatFunc.InftyComplex F) (Polynomial.C c))⁻¹ *
    (latticeExp ((periodLattice ω'.1).restrictScalars F) (ω.1 ⟨0, hhr⟩))⁻¹)) =
    (algebraMap F[X] (RatFunc.InftyComplex F) (Polynomial.C c))⁻¹ * aut *
    (latticeExp ((periodLattice ω'.1).restrictScalars F) (ω.1 ⟨0, hhr⟩))⁻¹
  ring

end ModularForms

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Positive witness: over $\mathbb{F}_2$ in rank $2$, there exists $\boldsymbol{\omega} \in
\mathbf{F}^2$ with $\Delta(\boldsymbol{\omega}) \ne 0$ and $t(\boldsymbol{\omega}) \ne 0$. -/
theorem witness_discriminant_and_uniformizer_ne_zero_zmod2 :
    ∃ ω : DrinfeldOmega (ZMod 2) 2,
      ω ∈ FundamentalDomain (ZMod 2) 2 ∧
      discriminantForm (by omega : 1 ≤ 2) ω ≠ 0 ∧
      uniformizer (by omega : 1 ≤ 2) ω ≠ 0 := by
  obtain ⟨ω, _, hF⟩ := witness_distinguishedDomain_zmod2
  exact ⟨ω, hF, discriminantForm_ne_zero (by omega) ω, uniformizer_ne_zero (by omega) ω⟩

/-- Negative witness: the nonzero constant function `1` on $\Omega^2(\mathbb{F}_2)$ is NOT a
weak modular form of weight $1$ and type $0$. -/
theorem witness_not_isWeakModularForm_const_one_zmod2 :
    ¬ IsWeakModularForm (F := ZMod 2) 2 1 0 (fun _ ↦ 1) := by
  intro h
  obtain ⟨ω, hdist, _⟩ := witness_distinguishedDomain_zmod2
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hMM : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  let γ : GL (Fin 2) (ZMod 2)[X] := ⟨M, M, hMM, hMM⟩
  have h1 := h γ ω
  simp only [ZMod.val_zero, pow_zero, inv_one, mul_one, pow_one] at h1
  have haut : autFactor (glAToKInfty (ZMod 2) 2 γ).1 ω = ω.1 0 := by
    rw [autFactor_def, dite_eq_left (by omega : 0 < 2), Fin.sum_univ_two]
    have hlast : lastIdx (by omega : 0 < 2) = 1 := rfl
    have h10 : (glAToKInfty (ZMod 2) 2 γ).1 (lastIdx (by omega)) 0 = 1 := by
      rw [hlast]; simp [glAToKInfty_apply, γ, M]
    have h11 : (glAToKInfty (ZMod 2) 2 γ).1 (lastIdx (by omega)) 1 = 0 := by
      rw [hlast]; simp [glAToKInfty_apply, γ, M]
    rw [h10, h11, map_one, one_mul, map_zero, zero_mul, add_zero]
  rw [haut] at h1
  have hnorm := congrArg norm h1
  have hω0 : ‖ω.1 0‖ = (2 : ℝ) := by
    have := hdist.2 0
    simpa [Nat.card_eq_fintype_card] using this
  rw [norm_one, hω0] at hnorm
  norm_num at hnorm

end Witnesses

end DrinfeldModular
