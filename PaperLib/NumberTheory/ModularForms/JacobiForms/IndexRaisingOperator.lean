module

public import Mathlib.NumberTheory.Divisors
public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index-Raising Operators $V_\ell$ and Hecke Algebra Relations for Jacobi Forms

This module formalizes Chapter I, §4 (Theorems 4.1, 4.2, and 4.3) of M. Eichler and D. Zagier,
*The Theory of Jacobi Forms* (1985):

1. **Upper-triangular Hecke cosets** (`JacobiForm.heckeCosets`): $\mathcal{M}_\ell$ with
   membership criterion `0 < a ∧ 0 < d ∧ a * d = ℓ ∧ b < d` and cardinality $\sum_{d \mid \ell} d$.
2. **Analytic index-raising operator $V_\ell$** (`JacobiForm.upperTriangAct`,
   `JacobiForm.indexRaiseAnalytic`): $\mathbb{H}$-preservation, $\mathbb{C}$-linearity, elliptic
   holomorphicity, $\tau$-periodicity, and index-$m\ell$ elliptic law (Theorem 4.1).
3. **Fourier expansion and discriminant preservation** (`JacobiForm.indexRaiseCoeff`,
   `JacobiForm.ellipticScaleCoeff`, `JacobiForm.sum_range_exp_div`,
   `JacobiForm.isWeakJacobiExpansion_indexRaiseAnalytic`): cyclic character orthogonality,
   compatibility with `TauCeti.IsWeakJacobiExpansion` (Theorem 4.2), and discriminant bounds.
4. **Hecke algebra relations** (`JacobiForm.indexRaiseCoeff_comp_prime`,
   `JacobiForm.indexRaiseCoeff_comp_prime_self`, `JacobiForm.indexRaiseCoeff_comp_eq_sum_gcd`,
   `JacobiForm.indexRaiseCoeff_comp_of_coprime`, `JacobiForm.indexRaiseCoeff_comm`): prime and
   prime-square recurrences $V_p \circ V_p = V_{p^2} + p^{k-1} U_p$ with sharpness at $p = 2$,
   general $\gcd(\ell_1, \ell_2)$ composition (Theorem 4.3), coprime multiplicativity, and
   commutativity.
-/

@[expose] public noncomputable section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators ModularForm Real

namespace JacobiForm

/-! ### 1. Upper-Triangular Hecke Cosets $\mathcal{M}_\ell$ and Divisor-Sum Cardinality -/

/-- If $a \in \mathrm{divisors}(\ell)$, then the complementary divisor $\ell / a$ is positive
(`\label{prop:index-raise-hecke-cosets-card}`). -/
theorem div_pos_of_mem_divisors {ℓ a : ℕ} (ha : a ∈ Nat.divisors ℓ) : 0 < ℓ / a := by
  obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp ha
  refine Nat.pos_iff_ne_zero.mpr fun h0 ↦ hℓ0 ?_
  have hmul := Nat.mul_div_cancel' hdvd
  rw [h0, mul_zero] at hmul
  exact hmul.symm

/-- Standard upper-triangular Hecke coset representatives $\mathcal{M}_\ell$ of determinant $\ell$:
triples $(a, b, d) \in \mathbb{N}^3$ with $a \in \mathrm{divisors}(\ell)$, $d = \ell / a$, and
$0 \le b < d$ (`\label{def:index-raise-hecke-cosets}`). -/
def heckeCosets (ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Nat.divisors ℓ).biUnion fun a ↦ (Finset.range (ℓ / a)).image fun b ↦ (a, b, ℓ / a)

/-- At $\ell = 0$, the Hecke coset finset is empty
(`\label{prop:index-raise-hecke-cosets-card}`). -/
@[simp]
theorem heckeCosets_zero : heckeCosets 0 = ∅ := by simp [heckeCosets]

/-- At $\ell = 1$, the unique upper-triangular Hecke coset representative is $(1, 0, 1)$
(`\label{prop:index-raise-hecke-cosets-card}`). -/
@[simp]
theorem heckeCosets_one : heckeCosets 1 = {(1, 0, 1)} := by simp [heckeCosets]

/-- Arithmetic characterization of membership in `heckeCosets ℓ` valid for all $\ell \in \mathbb{N}$
(`\label{prop:index-raise-hecke-cosets-card}`). -/
theorem mem_heckeCosets_iff {ℓ a b d : ℕ} :
    (a, b, d) ∈ heckeCosets ℓ ↔ 0 < a ∧ 0 < d ∧ a * d = ℓ ∧ b < d := by
  simp only [heckeCosets, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl, rfl⟩
    exact ⟨Nat.pos_of_mem_divisors ha', div_pos_of_mem_divisors ha',
      Nat.mul_div_cancel' (Nat.mem_divisors.mp ha').1, hb'⟩
  · rintro ⟨ha, hd, rfl, hb⟩
    refine ⟨a, Nat.mem_divisors.mpr ⟨⟨d, rfl⟩, (Nat.mul_pos ha hd).ne'⟩, b, ?_, rfl, rfl,
      Nat.mul_div_right d ha⟩
    rwa [Nat.mul_div_right d ha]

/-- For every prime $p$, $\mathcal{M}_p$ decomposes into the $p$ shear cosets $(1, b, p)$
($0 \le b < p$) together with $(p, 0, 1)$ (`\label{prop:index-raise-hecke-cosets-card}`). -/
theorem heckeCosets_prime {p : ℕ} (hp : p.Prime) :
    heckeCosets p = (Finset.range p).image (fun b ↦ (1, b, p)) ∪ {(p, 0, 1)} := by
  simp [heckeCosets, hp.divisors, Nat.div_self hp.pos]

/-- The cardinality of `heckeCosets ℓ` equals the divisor sum
$\sigma_1(\ell) = \sum_{d \mid \ell} d$ (`\label{prop:index-raise-hecke-cosets-card}`). -/
theorem card_heckeCosets (ℓ : ℕ) :
    (heckeCosets ℓ).card = ∑ d ∈ Nat.divisors ℓ, d := by
  rw [heckeCosets, Finset.card_biUnion]
  · have hcard : ∀ a ∈ Nat.divisors ℓ,
        ((Finset.range (ℓ / a)).image fun b ↦ (a, b, ℓ / a)).card = ℓ / a := fun a _ ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1,
        Finset.card_range]
    rw [Finset.sum_congr rfl hcard]
    refine Finset.sum_bij (fun a _ ↦ ℓ / a) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro a ha
      obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp ha
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hℓ0⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨hdvd₁, hℓ0⟩ := Nat.mem_divisors.mp ha₁
      obtain ⟨hdvd₂, _⟩ := Nat.mem_divisors.mp ha₂
      rw [← Nat.div_div_self hdvd₁ hℓ0, ← Nat.div_div_self hdvd₂ hℓ0, heq]
    · intro d hd
      obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp hd
      exact ⟨ℓ / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hℓ0⟩,
        Nat.div_div_self hdvd hℓ0⟩
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

/-! ### 2. Analytic Index-Raising Operator $V_\ell$ and Elliptic Law (Theorem 4.1) -/

/-- Positivity of $\mathrm{Im}((a \tau + b)/d)$ on $\mathbb{H}$ for $a, d > 0$
(`\label{def:index-raise-analytic}`). -/
theorem upperTriangAct_im_pos {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    0 < (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ)).im := by
  rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
    add_zero]
  exact div_pos (mul_pos (Nat.cast_pos.mpr ha) τ.im_pos) (Nat.cast_pos.mpr hd)

/-- Upper-triangular fractional linear action $\tau \mapsto (a \tau + b) / d$ on the upper
half-plane $\mathbb{H}$ for $a, d > 0$ (`\label{def:index-raise-analytic}`). -/
def upperTriangAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ), upperTriangAct_im_pos b ha hd τ⟩

/-- Complex coercion of `upperTriangAct` (`\label{def:index-raise-analytic}`). -/
@[simp]
theorem coe_upperTriangAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    ((upperTriangAct a b d ha hd τ : ℍ) : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) := rfl

/-- Imaginary part of `upperTriangAct` (`\label{def:index-raise-analytic}`). -/
@[simp]
theorem upperTriangAct_im (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (upperTriangAct a b d ha hd τ).im = (a : ℝ) * τ.im / (d : ℝ) := by
  change (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ)).im = (a : ℝ) * τ.im / (d : ℝ)
  rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
  simp [Complex.add_im, Complex.mul_im]

/-- Identity law for `upperTriangAct` at $(1, 0, 1)$ (`\label{def:index-raise-analytic}`). -/
@[simp]
theorem upperTriangAct_one (τ : ℍ) :
    upperTriangAct 1 0 1 Nat.one_pos Nat.one_pos τ = τ := by
  ext
  simp

/-- Composition of `upperTriangAct` mirrors upper-triangular matrix multiplication
(`\label{def:index-raise-analytic}`). -/
theorem upperTriangAct_comp (a₁ b₁ d₁ a₂ b₂ d₂ : ℕ)
    (ha₁ : 0 < a₁) (hd₁ : 0 < d₁) (ha₂ : 0 < a₂) (hd₂ : 0 < d₂) (τ : ℍ) :
    upperTriangAct a₁ b₁ d₁ ha₁ hd₁ (upperTriangAct a₂ b₂ d₂ ha₂ hd₂ τ) =
      upperTriangAct (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂)
        (Nat.mul_pos ha₁ ha₂) (Nat.mul_pos hd₁ hd₂) τ := by
  ext
  simp only [coe_upperTriangAct, Nat.cast_mul, Nat.cast_add]
  have hd₁_ne : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hd₂_ne : (d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  field_simp [hd₁_ne, hd₂_ne]
  ring

/-- Eichler–Zagier weight-$k$ analytic index-raising operator $V_\ell$ on functions
$\varphi : \mathbb{H} \to \mathbb{C} \to \mathbb{C}$ (Chapter I, §4, eq. (2);
`\label{def:index-raise-analytic}`). At $\ell = 0$, emptiness of `heckeCosets 0` yields `0`. -/
def indexRaiseAnalytic (k : ℤ) (ℓ : ℕ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) : ℂ :=
  (ℓ : ℂ) ^ (k - 1) *
    ∑ x ∈ (heckeCosets ℓ).attach,
      (x.1.2.2 : ℂ) ^ (-k) *
        φ (upperTriangAct x.1.1 x.1.2.1 x.1.2.2
            (mem_heckeCosets_iff.mp x.2).1 (mem_heckeCosets_iff.mp x.2).2.1 τ)
          ((x.1.1 : ℂ) * z)

/-- At $\ell = 0$, `indexRaiseAnalytic k 0 φ = 0` (`\label{def:index-raise-analytic}`). -/
@[simp]
theorem indexRaiseAnalytic_zero_left (k : ℤ) (φ : ℍ → ℂ → ℂ) :
    indexRaiseAnalytic k 0 φ = 0 := by
  ext τ z
  rw [indexRaiseAnalytic]
  have hsum : ∑ x ∈ (heckeCosets 0).attach,
      (x.1.2.2 : ℂ) ^ (-k) *
        φ (upperTriangAct x.1.1 x.1.2.1 x.1.2.2
            (mem_heckeCosets_iff.mp x.2).1 (mem_heckeCosets_iff.mp x.2).2.1 τ)
          ((x.1.1 : ℂ) * z) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ False.elim (by simpa using x.2)
  rw [hsum, mul_zero]
  rfl

/-- Normalization $V_1 \varphi = \varphi$ (`\label{thm:index-raise-elliptic}`). -/
@[simp]
theorem indexRaiseAnalytic_one (k : ℤ) (φ : ℍ → ℂ → ℂ) :
    indexRaiseAnalytic k 1 φ = φ := by
  ext τ z
  rw [indexRaiseAnalytic]
  let x₀ : {x // x ∈ heckeCosets 1} := ⟨(1, 0, 1), by simp⟩
  have hone : (heckeCosets 1).attach = {x₀} := by
    ext x
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    have hx1 : x.1 = (1, 0, 1) := by simpa using x.2
    exact Subtype.ext hx1
  rw [hone, Finset.sum_singleton]
  simp [x₀]

/-- Applying `indexRaiseAnalytic` to the zero function yields zero
(`\label{thm:index-raise-elliptic}`). -/
@[simp]
theorem indexRaiseAnalytic_zero_right (k : ℤ) (ℓ : ℕ) :
    indexRaiseAnalytic k ℓ 0 = 0 := by
  ext τ z
  simp [indexRaiseAnalytic]

/-- Additivity of `indexRaiseAnalytic` (`\label{thm:index-raise-elliptic}`). -/
theorem indexRaiseAnalytic_add (k : ℤ) (ℓ : ℕ) (φ ψ : ℍ → ℂ → ℂ) :
    indexRaiseAnalytic k ℓ (φ + ψ) = indexRaiseAnalytic k ℓ φ + indexRaiseAnalytic k ℓ ψ := by
  ext τ z
  simp only [indexRaiseAnalytic, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Complex scalar linearity of `indexRaiseAnalytic` (`\label{thm:index-raise-elliptic}`). -/
theorem indexRaiseAnalytic_smul (k : ℤ) (ℓ : ℕ) (α : ℂ) (φ : ℍ → ℂ → ℂ) :
    indexRaiseAnalytic k ℓ (α • φ) = α • indexRaiseAnalytic k ℓ φ := by
  ext τ z
  simp only [indexRaiseAnalytic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `indexRaiseAnalytic` preserves complex differentiability in the elliptic variable
$z \in \mathbb{C}$ (`\label{thm:index-raise-elliptic}`). -/
theorem differentiable_indexRaiseAnalytic (k : ℤ) (ℓ : ℕ) {φ : ℍ → ℂ → ℂ}
    (hφ : ∀ τ : ℍ, Differentiable ℂ (φ τ)) (τ : ℍ) :
    Differentiable ℂ (indexRaiseAnalytic k ℓ φ τ) := by
  unfold indexRaiseAnalytic
  refine Differentiable.const_mul (Differentiable.fun_sum fun x _ ↦ ?_) _
  exact Differentiable.const_mul ((hφ _).comp (differentiable_id.const_mul _)) _

/-- Double-sum expansion of `indexRaiseAnalytic` over $a \in \mathrm{divisors}(\ell)$ and
$b \in \{0, \dots, \ell / a - 1\}$ (`\label{def:index-raise-analytic}`). -/
theorem indexRaiseAnalytic_eq_sum_divisors (k : ℤ) (ℓ : ℕ)
    (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    indexRaiseAnalytic k ℓ φ τ z =
      (ℓ : ℂ) ^ (k - 1) *
        ∑ a ∈ (Nat.divisors ℓ).attach,
          ((ℓ / a.1 : ℕ) : ℂ) ^ (-k) *
            ∑ b ∈ Finset.range (ℓ / a.1),
              φ (upperTriangAct a.1 b (ℓ / a.1)
                  (Nat.pos_of_mem_divisors a.2) (div_pos_of_mem_divisors a.2) τ)
                ((a.1 : ℂ) * z) := by
  unfold indexRaiseAnalytic
  congr 1
  let g : ℕ × ℕ × ℕ → ℂ := fun x ↦
    if hx : x ∈ heckeCosets ℓ then
      (x.2.2 : ℂ) ^ (-k) *
        φ (upperTriangAct x.1 x.2.1 x.2.2
            (mem_heckeCosets_iff.mp hx).1 (mem_heckeCosets_iff.mp hx).2.1 τ)
          ((x.1 : ℂ) * z)
    else 0
  have h_eq_g : ∀ x ∈ (heckeCosets ℓ).attach,
      (x.1.2.2 : ℂ) ^ (-k) *
        φ (upperTriangAct x.1.1 x.1.2.1 x.1.2.2
            (mem_heckeCosets_iff.mp x.2).1 (mem_heckeCosets_iff.mp x.2).2.1 τ)
          ((x.1.1 : ℂ) * z) = g x.1 := fun x _ ↦ by
    simp only [g, x.2, ↓reduceDIte]
  rw [Finset.sum_congr rfl h_eq_g, Finset.sum_attach (heckeCosets ℓ) g, heckeCosets,
    Finset.sum_biUnion]
  · rw [← Finset.sum_attach (Nat.divisors ℓ)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hmem : (a.1, b, ℓ / a.1) ∈ heckeCosets ℓ :=
      Finset.mem_biUnion.mpr ⟨a.1, a.2, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    simp only [g, hmem, ↓reduceDIte]
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

private lemma tau_add_nat_im_pos (τ : ℍ) (q : ℕ) : 0 < ((τ : ℂ) + (q : ℂ)).im := by
  simpa using τ.im_pos

private lemma phi_add_nat_of_periodic {φ : ℍ → ℂ → ℂ}
    (hper : ∀ (τ : ℍ) (z : ℂ), φ ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ z = φ τ z)
    (τ : ℍ) (z : ℂ) (q : ℕ) :
    φ ⟨(τ : ℂ) + (q : ℂ), tau_add_nat_im_pos τ q⟩ z = φ τ z := by
  induction q with
  | zero =>
    congr 1
    ext
    simp
  | succ q ih =>
    let τq : ℍ := ⟨(τ : ℂ) + (q : ℂ), tau_add_nat_im_pos τ q⟩
    have hstep : (⟨(τ : ℂ) + ((q + 1 : ℕ) : ℂ), tau_add_nat_im_pos τ (q + 1)⟩ : ℍ) =
        ⟨(τq : ℂ) + 1, by simpa using τq.im_pos⟩ := by
      ext
      simp [τq, add_assoc]
    rw [hstep, hper τq z, ih]

/-- If $\varphi$ is $1$-periodic in $\tau$, then `indexRaiseAnalytic k ℓ φ` is $1$-periodic in
$\tau$ (`\label{thm:index-raise-elliptic}`). -/
theorem indexRaiseAnalytic_periodic_tau (k : ℤ) (ℓ : ℕ) {φ : ℍ → ℂ → ℂ}
    (hper : ∀ (τ : ℍ) (z : ℂ), φ ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ z = φ τ z)
    (τ : ℍ) (z : ℂ) :
    indexRaiseAnalytic k ℓ φ ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ z =
      indexRaiseAnalytic k ℓ φ τ z := by
  rw [indexRaiseAnalytic_eq_sum_divisors, indexRaiseAnalytic_eq_sum_divisors]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  set d : ℕ := ℓ / a.1
  have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors a.2
  have hd_pos : 0 < d := div_pos_of_mem_divisors a.2
  have hlt_ad : a.1 % d < d := Nat.mod_lt a.1 hd_pos
  have hda : d * (a.1 / d + 1) = a.1 + d - a.1 % d := by
    have h1 := Nat.div_add_mod a.1 d
    have h2 : d * (a.1 / d + 1) = d * (a.1 / d) + d := by ring
    omega
  refine Finset.sum_bij (fun b _ ↦ (b + a.1) % d) ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
  · intro b₁ hb₁ b₂ hb₂ heq
    have hm : ((b₁ + a.1) % d + (d - a.1 % d)) % d = ((b₂ + a.1) % d + (d - a.1 % d)) % d := by
      rw [heq]
    have hmod : ∀ b < d, ((b + a.1) % d + (d - a.1 % d)) % d = b := fun b hb ↦ by
      have hdiv : d * (a.1 / d + 1) + b = (b + a.1) + (d - a.1 % d) := by omega
      rw [Nat.mod_add_mod, ← hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rwa [hmod b₁ (Finset.mem_range.mp hb₁), hmod b₂ (Finset.mem_range.mp hb₂)] at hm
  · intro r hr
    refine ⟨(r + (d - a.1 % d)) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
    have hdiv : d * (a.1 / d + 1) + r = r + (d - a.1 % d) + a.1 := by omega
    rw [Nat.mod_add_mod, ← hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
  · intro b _
    set q : ℕ := (b + a.1) / d
    set rb : ℕ := (b + a.1) % d
    let τ_rb : ℍ := upperTriangAct a.1 rb d ha_pos hd_pos τ
    have htau_eq : upperTriangAct a.1 b d ha_pos hd_pos ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ =
        ⟨(τ_rb : ℂ) + (q : ℂ), tau_add_nat_im_pos τ_rb q⟩ := by
      ext
      simp only [coe_upperTriangAct, τ_rb]
      have hdivC : (d : ℂ) * (q : ℂ) + (rb : ℂ) = (b : ℂ) + (a.1 : ℂ) := by
        exact_mod_cast Nat.div_add_mod (b + a.1) d
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_ne]
      linear_combination -hdivC
    rw [htau_eq]
    exact phi_add_nat_of_periodic hper τ_rb ((a.1 : ℂ) * z) q

/-- **Eichler–Zagier Theorem 4.1 (Elliptic Transformation Law for $V_\ell$)**: if $\varphi$
satisfies the index-$m$ elliptic transformation law, then for every $\ell \in \mathbb{N}$,
`indexRaiseAnalytic k ℓ φ` satisfies the index-$(m \ell)$ elliptic transformation law
(`\label{thm:index-raise-elliptic}`). -/
theorem indexRaiseAnalytic_elliptic (k : ℤ) (m ℓ : ℕ) {φ : ℍ → ℂ → ℂ}
    (hell : ∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
      φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z)
    (lam mu : ℤ) (τ : ℍ) (z : ℂ) :
    indexRaiseAnalytic k ℓ φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m * ℓ : ℕ) : ℂ) *
        ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        indexRaiseAnalytic k ℓ φ τ z := by
  unfold indexRaiseAnalytic
  set E : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m * ℓ : ℕ) : ℂ) *
    ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))
  rw [← mul_assoc, mul_comm E, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨_, hd, had, _⟩ := mem_heckeCosets_iff.mp x.2
  set a : ℕ := x.1.1
  set b : ℕ := x.1.2.1
  set d : ℕ := x.1.2.2
  let τ' : ℍ := upperTriangAct a b d
    (mem_heckeCosets_iff.mp x.2).1 (mem_heckeCosets_iff.mp x.2).2.1 τ
  let lam' : ℤ := (d : ℤ) * lam
  let mu' : ℤ := (a : ℤ) * mu - (b : ℤ) * lam
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hadC : (a : ℂ) * (d : ℂ) = (ℓ : ℂ) := by exact_mod_cast had
  have harg : (a : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      (a : ℂ) * z + (lam' : ℂ) * (τ' : ℂ) + (mu' : ℂ) := by
    simp only [τ', coe_upperTriangAct, lam', mu', Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    field_simp [hd_ne]
    ring
  have hexp_eq : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((lam' : ℂ) ^ 2 * (τ' : ℂ) + 2 * (lam' : ℂ) * ((a : ℂ) * z))) = E := by
    have hsplit : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((lam' : ℂ) ^ 2 * (τ' : ℂ) + 2 * (lam' : ℂ) * ((a : ℂ) * z)) =
        -2 * (Real.pi : ℂ) * Complex.I * ((m * ℓ : ℕ) : ℂ) *
          ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
        ((-(m : ℤ) * (d : ℤ) * (b : ℤ) * lam ^ 2 : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
      simp only [τ', coe_upperTriangAct, lam', Nat.cast_mul, Int.cast_mul, Int.cast_neg,
        Int.cast_pow, Int.cast_natCast]
      rw [← hadC]
      field_simp [hd_ne]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change (d : ℂ) ^ (-k) * φ τ' ((a : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))) =
    E * ((d : ℂ) ^ (-k) * φ τ' ((a : ℂ) * z))
  rw [harg, hell lam' mu' τ' ((a : ℂ) * z), hexp_eq]
  ring

/-! ### 3. Eichler–Zagier Theorem 4.2 (Fourier Expansion & Discriminant Preservation) -/

/-- Weight-$k$ Fourier-coefficient index-raising operator $V_\ell^{\mathrm{coeff}}$
(Eichler–Zagier, Chapter I, §4, Theorem 4.2; `\label{def:index-raise-coeff}`):
$$(V_\ell^{\mathrm{coeff}} c)(n, r) =
  \sum_{a \mid (\ell, n, r)} a^{k - 1}\,c(n \ell / a^2, r / a).$$ -/
def indexRaiseCoeff (k : ℤ) (ℓ : ℕ) (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) : ℂ :=
  ∑ a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ n ∧ (a : ℤ) ∣ r),
    (a : ℂ) ^ (k - 1) * c ((n * ℓ) / (a ^ 2)) (r / (a : ℤ))

/-- Fourier-coefficient elliptic-scaling operator $U_\ell^{\mathrm{coeff}}$ corresponding to
$(U_\ell \varphi)(\tau, z) = \varphi(\tau, \ell z)$ (`\label{def:index-raise-coeff}`). -/
def ellipticScaleCoeff (ℓ : ℕ) (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) : ℂ :=
  if (ℓ : ℤ) ∣ r then c n (r / (ℓ : ℤ)) else 0

/-- At $\ell = 0$, `indexRaiseCoeff k 0 c = 0` (`\label{def:index-raise-coeff}`). -/
@[simp]
theorem indexRaiseCoeff_zero_left (k : ℤ) (c : ℕ → ℤ → ℂ) : indexRaiseCoeff k 0 c = 0 := by
  ext n r
  simp [indexRaiseCoeff]

/-- Normalization $V_1^{\mathrm{coeff}} c = c$ (`\label{thm:index-raise-hecke-algebra}`). -/
@[simp]
theorem indexRaiseCoeff_one (k : ℤ) (c : ℕ → ℤ → ℂ) : indexRaiseCoeff k 1 c = c := by
  ext n r
  simp [indexRaiseCoeff, Finset.filter_singleton]

/-- Applying `indexRaiseCoeff` to zero yields zero (`\label{def:index-raise-coeff}`). -/
@[simp]
theorem indexRaiseCoeff_zero_right (k : ℤ) (ℓ : ℕ) : indexRaiseCoeff k ℓ 0 = 0 := by
  ext n r
  simp [indexRaiseCoeff]

/-- Additivity of `indexRaiseCoeff` (`\label{def:index-raise-coeff}`). -/
theorem indexRaiseCoeff_add (k : ℤ) (ℓ : ℕ) (c₁ c₂ : ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ (c₁ + c₂) = indexRaiseCoeff k ℓ c₁ + indexRaiseCoeff k ℓ c₂ := by
  ext n r
  simp only [indexRaiseCoeff, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Complex scalar linearity of `indexRaiseCoeff` (`\label{def:index-raise-coeff}`). -/
theorem indexRaiseCoeff_smul (k : ℤ) (ℓ : ℕ) (α : ℂ) (c : ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ (α • c) = α • indexRaiseCoeff k ℓ c := by
  ext n r
  simp only [indexRaiseCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalization $U_1^{\mathrm{coeff}} c = c$ (`\label{thm:index-raise-hecke-algebra}`). -/
@[simp]
theorem ellipticScaleCoeff_one (c : ℕ → ℤ → ℂ) : ellipticScaleCoeff 1 c = c := by
  ext n r
  simp [ellipticScaleCoeff]

/-- Applying `ellipticScaleCoeff` to zero yields zero (`\label{def:index-raise-coeff}`). -/
@[simp]
theorem ellipticScaleCoeff_zero_right (ℓ : ℕ) : ellipticScaleCoeff ℓ 0 = 0 := by
  ext n r
  simp [ellipticScaleCoeff]

private lemma indexRaise_disc_identities {ℓ n a : ℕ} {r : ℤ}
    (ha_div : a ∈ Nat.divisors ℓ) (han : a ∣ n) (har : (a : ℤ) ∣ r) :
    (0 : ℤ) < (a : ℤ) ^ 2 ∧
      (((n * ℓ) / (a ^ 2) : ℕ) : ℤ) * (a : ℤ) ^ 2 = (n : ℤ) * (ℓ : ℤ) ∧
      (r / (a : ℤ)) ^ 2 * (a : ℤ) ^ 2 = r ^ 2 := by
  have ha2_dvd : a ^ 2 ∣ n * ℓ := sq a ▸ mul_dvd_mul han (Nat.mem_divisors.mp ha_div).1
  refine ⟨sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors ha_div)), ?_, ?_⟩
  · exact_mod_cast Nat.div_mul_cancel ha2_dvd
  · rw [← mul_pow, Int.ediv_mul_cancel har]

/-- **Holomorphic Jacobi discriminant preservation**: if $c(n, r) = 0$ whenever $4 n m < r^2$,
then $(V_\ell^{\mathrm{coeff}} c)(n, r) = 0$ whenever $4 n (m \ell) < r^2$
(`\label{thm:index-raise-fourier}`). -/
theorem indexRaiseCoeff_eq_zero_of_lt_sq (k : ℤ) (m ℓ : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0)
    (n : ℕ) (r : ℤ) (hdisc : 4 * (n : ℤ) * ((m * ℓ : ℕ) : ℤ) < r ^ 2) :
    indexRaiseCoeff k ℓ c n r = 0 := by
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  obtain ⟨ha_div, han, har⟩ := Finset.mem_filter.mp ha
  obtain ⟨haZ_pos, hmul_n, hmul_r⟩ := indexRaise_disc_identities ha_div han har
  have hlt : 4 * (((n * ℓ) / (a ^ 2) : ℕ) : ℤ) * (m : ℤ) < (r / (a : ℤ)) ^ 2 := by
    push_cast at hdisc
    nlinarith
  rw [hc _ _ hlt, mul_zero]

/-- **Cusp Jacobi discriminant preservation**: if $c(n, r) = 0$ whenever $4 n m \le r^2$,
then $(V_\ell^{\mathrm{coeff}} c)(n, r) = 0$ whenever $4 n (m \ell) \le r^2$
(`\label{thm:index-raise-fourier}`). -/
theorem indexRaiseCoeff_eq_zero_of_le_sq (k : ℤ) (m ℓ : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2 → c n r = 0)
    (n : ℕ) (r : ℤ) (hdisc : 4 * (n : ℤ) * ((m * ℓ : ℕ) : ℤ) ≤ r ^ 2) :
    indexRaiseCoeff k ℓ c n r = 0 := by
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  obtain ⟨ha_div, han, har⟩ := Finset.mem_filter.mp ha
  obtain ⟨haZ_pos, hmul_n, hmul_r⟩ := indexRaise_disc_identities ha_div han har
  have hle : 4 * (((n * ℓ) / (a ^ 2) : ℕ) : ℤ) * (m : ℤ) ≤ (r / (a : ℤ)) ^ 2 := by
    push_cast at hdisc
    nlinarith
  rw [hc _ _ hle, mul_zero]

private lemma sub_one_mul_geom_sum_complex (ζ : ℂ) (d : ℕ) :
    (ζ - 1) * (∑ b ∈ Finset.range d, ζ ^ b) = ζ ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Finite cyclic character orthogonality** (`\label{lem:index-raise-char-orth}`):
$\sum_{b = 0}^{d - 1} e^{2\pi i n' b / d} = d$ if $d \mid n'$ and $0$ otherwise. -/
theorem sum_range_exp_div (d : ℕ) (hd : 0 < d) (n' : ℕ) :
    ∑ b ∈ Finset.range d,
        Complex.exp (2 * Real.pi * Complex.I * ((n' * b : ℕ) : ℂ) / (d : ℂ)) =
      if d ∣ n' then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n' : ℂ) / (d : ℂ))
  have hterm : ∀ b : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((n' * b : ℕ) : ℂ) / (d : ℂ)) = ζ ^ b := fun b ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hdvd : d ∣ n'
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      simp only [ζ, Nat.cast_mul]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (q : ℂ)) / (d : ℂ) =
          ((q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast
        field_simp [hd_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have heqC : (2 * (Real.pi : ℂ) * Complex.I) * (n' : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (d : ℂ)) := by
        have hm' := congrArg (· * (d : ℂ)) hm
        rw [div_mul_cancel₀ _ hd_ne] at hm'
        linear_combination hm'
      have hnZ : (n' : ℤ) = m * (d : ℤ) := by exact_mod_cast mul_left_cancel₀ h2pi_ne heqC
      exact hdvd (Int.ofNat_dvd.mp ⟨m, by linarith⟩)
    have hζd : ζ ^ d = 1 := by
      rw [← Complex.exp_nat_mul, show (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (n' : ℂ) / (d : ℂ))
          = ((n' : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast
        field_simp [hd_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I n'
    have hprod := sub_one_mul_geom_sum_complex ζ d
    rw [hζd, sub_self] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Analytic Fourier expansion of the elliptic scaling operator $\varphi(\tau, \ell z)$ for
$\ell > 0$ (`\label{thm:index-raise-fourier}`). -/
theorem isWeakJacobiExpansion_ellipticScaleCoeff {ℓ : ℕ} (hℓ : 0 < ℓ)
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    TauCeti.IsWeakJacobiExpansion (fun τ z ↦ φ τ ((ℓ : ℂ) * z)) (ellipticScaleCoeff ℓ c) := by
  rw [TauCeti.isWeakJacobiExpansion_iff] at hc ⊢
  obtain ⟨f, hf, hq⟩ := hc
  refine ⟨fun n z ↦ f n ((ℓ : ℂ) * z), fun n z ↦ ?_, fun τ z ↦ hq τ ((ℓ : ℂ) * z)⟩
  have hℓZ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  refine ((mul_right_injective₀ hℓZ_ne).hasSum_iff ?_).mp ?_
  · intro r hr
    have hndvd : ¬ ((ℓ : ℤ) ∣ r) := fun ⟨r₀, hr₀⟩ ↦ hr ⟨r₀, hr₀.symm⟩
    simp [ellipticScaleCoeff, hndvd]
  · refine (hf n ((ℓ : ℂ) * z)).congr_fun fun r₀ ↦ ?_
    simp only [Function.comp, ellipticScaleCoeff, dvd_mul_right, ↓reduceIte,
      Int.mul_ediv_cancel_left _ hℓZ_ne]
    congr 1
    congr 1
    push_cast
    ring

/-- **Eichler–Zagier Theorem 4.2 (Analytic Fourier Expansion of $V_\ell$)**: if $\varphi$ admits a
convergent weak Jacobi Fourier expansion with coefficients $c$, then for every
$\ell \in \mathbb{N}$, `indexRaiseAnalytic k ℓ φ` admits a convergent weak Jacobi Fourier
expansion with coefficients `indexRaiseCoeff k ℓ c` (`\label{thm:index-raise-fourier}`). -/
theorem isWeakJacobiExpansion_indexRaiseAnalytic (k : ℤ) (ℓ : ℕ)
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    TauCeti.IsWeakJacobiExpansion (indexRaiseAnalytic k ℓ φ) (indexRaiseCoeff k ℓ c) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    rw [indexRaiseAnalytic_zero_left, indexRaiseCoeff_zero_left, TauCeti.isWeakJacobiExpansion_iff]
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ by simp [hasSum_zero], fun _ _ ↦ by simp [hasSum_zero]⟩
  rw [TauCeti.isWeakJacobiExpansion_iff] at hc ⊢
  obtain ⟨f, hf, hq⟩ := hc
  let fStar : ℕ → ℂ → ℂ := fun N z ↦
    ∑ a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ N),
      (a : ℂ) ^ (k - 1) * f ((N * ℓ) / (a ^ 2)) ((a : ℂ) * z)
  refine ⟨fStar, fun N z ↦ ?_, fun τ z ↦ ?_⟩
  · have hsum_a : ∀ a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ N),
        HasSum (fun r : ℤ ↦
          (if (a : ℤ) ∣ r then (a : ℂ) ^ (k - 1) * c ((N * ℓ) / (a ^ 2)) (r / (a : ℤ)) else 0) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * z))
          ((a : ℂ) ^ (k - 1) * f ((N * ℓ) / (a ^ 2)) ((a : ℂ) * z)) := by
      intro a ha
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1
      have haZ_ne : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      refine ((mul_right_injective₀ haZ_ne).hasSum_iff ?_).mp ?_
      · intro r hr
        have hndvd : ¬ ((a : ℤ) ∣ r) := fun ⟨r₀, hr₀⟩ ↦ hr ⟨r₀, hr₀.symm⟩
        simp [hndvd]
      · refine ((hf ((N * ℓ) / (a ^ 2)) ((a : ℂ) * z)).mul_left
          ((a : ℂ) ^ (k - 1))).congr_fun fun r₀ ↦ ?_
        simp only [Function.comp, dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ haZ_ne]
        rw [mul_assoc]
        congr 1
        congr 1
        congr 1
        push_cast
        ring
    refine (hasSum_sum hsum_a).congr_fun fun r ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [indexRaiseCoeff, Finset.filter_filter, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
  · rw [indexRaiseAnalytic_eq_sum_divisors]
    have hsum_div : ∀ a ∈ (Nat.divisors ℓ).attach,
        HasSum (fun N : ℕ ↦
          (if a.1 ∣ N then (a.1 : ℂ) ^ (k - 1) * f ((N * ℓ) / (a.1 ^ 2)) ((a.1 : ℂ) * z) else 0) *
            Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ N)
          ((ℓ : ℂ) ^ (k - 1) * (((ℓ / a.1 : ℕ) : ℂ) ^ (-k) *
            ∑ b ∈ Finset.range (ℓ / a.1),
              φ (upperTriangAct a.1 b (ℓ / a.1)
                  (Nat.pos_of_mem_divisors a.2) (div_pos_of_mem_divisors a.2) τ)
                ((a.1 : ℂ) * z))) := by
      intro a _
      have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors a.2
      set d : ℕ := ℓ / a.1
      have had : a.1 * d = ℓ := Nat.mul_div_cancel' (Nat.mem_divisors.mp a.2).1
      have hd_pos : 0 < d := div_pos_of_mem_divisors a.2
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hb_sum : HasSum (fun n' : ℕ ↦
          ∑ b ∈ Finset.range d,
            f n' ((a.1 : ℂ) * z) * Function.Periodic.qParam (1 : ℝ)
              ((upperTriangAct a.1 b d ha_pos hd_pos τ : ℍ) : ℂ) ^ n')
          (∑ b ∈ Finset.range d,
            φ (upperTriangAct a.1 b d ha_pos hd_pos τ) ((a.1 : ℂ) * z)) :=
        hasSum_sum fun b _ ↦ hq (upperTriangAct a.1 b d ha_pos hd_pos τ) ((a.1 : ℂ) * z)
      have hb_orth : ∀ n' : ℕ,
          (if d ∣ n' then
            (d : ℂ) * f n' ((a.1 : ℂ) * z) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n' * a.1 : ℕ) : ℂ) * (τ : ℂ) / (d : ℂ))
          else 0) =
          ∑ b ∈ Finset.range d, f n' ((a.1 : ℂ) * z) * Function.Periodic.qParam (1 : ℝ)
              ((upperTriangAct a.1 b d ha_pos hd_pos τ : ℍ) : ℂ) ^ n' := fun n' ↦ by
        symm
        have hfactor : (∑ b ∈ Finset.range d, f n' ((a.1 : ℂ) * z) *
            Function.Periodic.qParam (1 : ℝ)
              ((upperTriangAct a.1 b d ha_pos hd_pos τ : ℍ) : ℂ) ^ n') =
            (f n' ((a.1 : ℂ) * z) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((n' * a.1 : ℕ) : ℂ) * (τ : ℂ) / (d : ℂ))) *
            ∑ b ∈ Finset.range d,
              Complex.exp (2 * Real.pi * Complex.I * ((n' * b : ℕ) : ℂ) / (d : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hq_b : Function.Periodic.qParam (1 : ℝ)
              ((upperTriangAct a.1 b d ha_pos hd_pos τ : ℍ) : ℂ) ^ n' =
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((n' * a.1 : ℕ) : ℂ) * (τ : ℂ) / (d : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n' * b : ℕ) : ℂ) / (d : ℂ)) := by
            simp only [Function.Periodic.qParam, coe_upperTriangAct, Complex.ofReal_one, div_one]
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1
            push_cast
            field_simp [hd_ne]
          rw [hq_b]
          ring
        rw [hfactor, sum_range_exp_div d hd_pos n']
        split_ifs
        · ring
        · ring
      have hb_sum' := (hb_sum.congr_fun hb_orth).mul_left ((ℓ : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k))
      rw [← mul_assoc]
      have hinj_d : Function.Injective (fun m' : ℕ ↦ d * m') := fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_left hd_pos h
      have hm_sum : HasSum (fun m' : ℕ ↦
          (a.1 : ℂ) ^ (k - 1) * f (d * m') ((a.1 : ℂ) * z) *
            Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ (a.1 * m'))
          ((ℓ : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k) *
            ∑ b ∈ Finset.range d, φ (upperTriangAct a.1 b d ha_pos hd_pos τ) ((a.1 : ℂ) * z)) := by
        refine ((hinj_d.hasSum_iff ?_).mpr hb_sum').congr_fun fun m' ↦ ?_
        · intro n' hn'
          have hndvd : ¬ (d ∣ n') := fun ⟨m', hm'⟩ ↦ hn' ⟨m', hm'.symm⟩
          simp [hndvd]
        · simp only [Function.comp, dvd_mul_right, ↓reduceIte]
          have hzpow : (ℓ : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k) * (d : ℂ) = (a.1 : ℂ) ^ (k - 1) := by
            have hadC : (ℓ : ℂ) = (a.1 : ℂ) * (d : ℂ) := by exact_mod_cast had.symm
            rw [hadC, mul_zpow]
            have hdz : (d : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k) * (d : ℂ) = 1 := by
              calc (d : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k) * (d : ℂ)
                  = (d : ℂ) ^ ((k - 1) + (-k)) * (d : ℂ) ^ (1 : ℤ) := by
                      rw [← zpow_add₀ hd_ne, zpow_one]
                _ = (d : ℂ) ^ ((k - 1) + (-k) + 1) := by rw [← zpow_add₀ hd_ne]
                _ = 1 := by rw [show (k - 1) + (-k) + 1 = (0 : ℤ) by omega, zpow_zero]
            linear_combination (a.1 : ℂ) ^ (k - 1) * hdz
          have hq_pow : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((d * m') * a.1 : ℕ) : ℂ) * (τ : ℂ) / (d : ℂ)) =
              Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ (a.1 * m') := by
            simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
            rw [← Complex.exp_nat_mul]
            congr 1
            push_cast
            field_simp [hd_ne]
          rw [hq_pow]
          linear_combination -f (d * m') ((a.1 : ℂ) * z) *
            Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ (a.1 * m') * hzpow
      have hinj_a : Function.Injective (fun m' : ℕ ↦ a.1 * m') := fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_left ha_pos h
      refine (hinj_a.hasSum_iff ?_).mp (hm_sum.congr_fun fun m' ↦ ?_)
      · intro N hN
        have hndvd : ¬ (a.1 ∣ N) := fun ⟨m', hm'⟩ ↦ hN ⟨m', hm'.symm⟩
        simp [hndvd]
      · simp only [Function.comp, dvd_mul_right, ↓reduceIte]
        have hmul_idx : a.1 * m' * ℓ = (a.1 ^ 2) * (d * m') :=
          calc a.1 * m' * ℓ = a.1 * m' * (a.1 * d) := congrArg (a.1 * m' * ·) had.symm
            _ = (a.1 ^ 2) * (d * m') := by ring
        rw [hmul_idx, Nat.mul_div_right (d * m') (pow_pos ha_pos 2)]
    have htot := hasSum_sum hsum_div
    rw [← Finset.mul_sum] at htot
    refine htot.congr_fun fun N ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [fStar]
    rw [Finset.sum_attach (Nat.divisors ℓ) fun a ↦
      if a ∣ N then (a : ℂ) ^ (k - 1) * f ((N * ℓ) / (a ^ 2)) ((a : ℂ) * z) else 0]
    rw [Finset.sum_filter]

/-- Corollary of `isWeakJacobiExpansion_indexRaiseAnalytic` for finite-support exponentially
bounded Jacobi series (`TauCeti.HasJacobiSeries`; `\label{thm:index-raise-fourier}`). -/
theorem isWeakJacobiExpansion_indexRaiseAnalytic_of_hasJacobiSeries (k : ℤ) (ℓ : ℕ)
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hc : TauCeti.HasJacobiSeries φ c) :
    TauCeti.IsWeakJacobiExpansion (indexRaiseAnalytic k ℓ φ) (indexRaiseCoeff k ℓ c) :=
  isWeakJacobiExpansion_indexRaiseAnalytic k ℓ hc.isWeakJacobiExpansion

/-! ### 4. Eichler–Zagier Theorem 4.3 (Hecke Algebra Multiplicativity & Recurrence) -/

private lemma int_dvd_and_ediv_dvd_iff {a b : ℕ} (ha : 0 < a) (r : ℤ) :
    ((a : ℤ) ∣ r ∧ (b : ℤ) ∣ (r / (a : ℤ))) ↔ ((a * b : ℕ) : ℤ) ∣ r := by
  have haZ_ne : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  constructor
  · rintro ⟨har, q, hq⟩
    refine ⟨q, ?_⟩
    have hmul := Int.mul_ediv_cancel' har
    push_cast
    rw [mul_assoc, ← hq, hmul]
  · rintro ⟨q, rfl⟩
    push_cast
    refine ⟨⟨(b : ℤ) * q, by ring⟩, ?_⟩
    rw [mul_assoc, Int.mul_ediv_cancel_left _ haZ_ne]
    exact dvd_mul_right (b : ℤ) q

/-- Semigroup multiplicativity $U_{\ell_1}^{\mathrm{coeff}} \circ U_{\ell_2}^{\mathrm{coeff}} =
U_{\ell_1 \ell_2}^{\mathrm{coeff}}$ for all $\ell_1, \ell_2 \in \mathbb{N}$
(`\label{thm:index-raise-hecke-algebra}`). -/
theorem ellipticScaleCoeff_comp (ℓ₁ ℓ₂ : ℕ) (c : ℕ → ℤ → ℂ) :
    ellipticScaleCoeff ℓ₁ (ellipticScaleCoeff ℓ₂ c) = ellipticScaleCoeff (ℓ₁ * ℓ₂) c := by
  ext n r
  by_cases h₁ : ℓ₁ = 0
  · subst h₁
    by_cases hr : r = 0
    · subst hr
      simp [ellipticScaleCoeff]
    · simp [ellipticScaleCoeff, hr]
  · have h₁_pos : 0 < ℓ₁ := Nat.pos_of_ne_zero h₁
    simp only [ellipticScaleCoeff]
    by_cases hprod : ((ℓ₁ * ℓ₂ : ℕ) : ℤ) ∣ r
    · obtain ⟨hd₁, hd₂⟩ := (int_dvd_and_ediv_dvd_iff h₁_pos r).mpr hprod
      simp only [hd₁, hd₂, hprod, ↓reduceIte]
      rw [Int.ediv_ediv_of_nonneg (Nat.cast_nonneg ℓ₁), ← Nat.cast_mul]
    · simp only [hprod, ↓reduceIte]
      by_cases hd₁ : (ℓ₁ : ℤ) ∣ r
      · have hd₂ : ¬ ((ℓ₂ : ℤ) ∣ (r / (ℓ₁ : ℤ))) := fun h2 ↦
          hprod ((int_dvd_and_ediv_dvd_iff h₁_pos r).mp ⟨hd₁, h2⟩)
        simp [hd₁, hd₂]
      · simp [hd₁]

/-- Commutation $V_{\ell_1}^{\mathrm{coeff}} \circ U_{\ell_2}^{\mathrm{coeff}} =
U_{\ell_2}^{\mathrm{coeff}} \circ V_{\ell_1}^{\mathrm{coeff}}$ for all
$\ell_1, \ell_2 \in \mathbb{N}$ (`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_ellipticScaleCoeff_comm (k : ℤ) (ℓ₁ ℓ₂ : ℕ) (c : ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ₁ (ellipticScaleCoeff ℓ₂ c) =
      ellipticScaleCoeff ℓ₂ (indexRaiseCoeff k ℓ₁ c) := by
  ext n r
  by_cases h₂ : ℓ₂ = 0
  · subst h₂
    by_cases hr : r = 0
    · subst hr
      simp [indexRaiseCoeff, ellipticScaleCoeff]
    · simp only [indexRaiseCoeff, ellipticScaleCoeff, Nat.cast_zero, zero_dvd_iff, hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      obtain ⟨_, _, har⟩ := Finset.mem_filter.mp ha
      have hq_ne : r / (a : ℤ) ≠ 0 := fun hq0 ↦ hr (by
        have hmul := Int.mul_ediv_cancel' har
        rw [hq0, mul_zero] at hmul
        exact hmul.symm)
      simp [hq_ne]
  · have h₂_pos : 0 < ℓ₂ := Nat.pos_of_ne_zero h₂
    by_cases hd₂ : (ℓ₂ : ℤ) ∣ r
    · simp only [ellipticScaleCoeff, hd₂, ↓reduceIte, indexRaiseCoeff]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      simp only [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun a _ ↦ ?_
      · ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha_div, ⟨han, har⟩, hℓa⟩
          have hprod : ((ℓ₂ * a : ℕ) : ℤ) ∣ r := mul_comm ℓ₂ a ▸
            (int_dvd_and_ediv_dvd_iff (Nat.pos_of_mem_divisors ha_div) r).mp ⟨har, hℓa⟩
          exact ⟨ha_div, han, ((int_dvd_and_ediv_dvd_iff h₂_pos r).mpr hprod).2⟩
        · rintro ⟨ha_div, han, har'⟩
          have hprod : ((a * ℓ₂ : ℕ) : ℤ) ∣ r :=
            mul_comm a ℓ₂ ▸ (int_dvd_and_ediv_dvd_iff h₂_pos r).mp ⟨hd₂, har'⟩
          obtain ⟨har, hℓa⟩ :=
            (int_dvd_and_ediv_dvd_iff (Nat.pos_of_mem_divisors ha_div) r).mpr hprod
          exact ⟨ha_div, ⟨han, har⟩, hℓa⟩
      · congr 2
        rw [Int.ediv_ediv_of_nonneg (Nat.cast_nonneg a),
          Int.ediv_ediv_of_nonneg (Nat.cast_nonneg ℓ₂), mul_comm (a : ℤ) (ℓ₂ : ℤ)]
    · simp only [ellipticScaleCoeff, hd₂, ↓reduceIte, indexRaiseCoeff]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      obtain ⟨ha_div, _, har⟩ := Finset.mem_filter.mp ha
      have hnot : ¬ ((ℓ₂ : ℤ) ∣ (r / (a : ℤ))) := fun hℓa ↦ by
        have hprod := (int_dvd_and_ediv_dvd_iff (Nat.pos_of_mem_divisors ha_div) r).mp ⟨har, hℓa⟩
        rw [Nat.cast_mul] at hprod
        exact hd₂ (dvd_of_mul_left_dvd hprod)
      simp [hnot]

/-- **Prime recurrence for `indexRaiseCoeff`** (Eichler–Zagier, Theorem 4.3): for every prime $p$
and every $\ell \in \mathbb{N}$,
$V_p^{\mathrm{coeff}} \circ V_\ell^{\mathrm{coeff}} = V_{p \ell}^{\mathrm{coeff}} +
[p \mid \ell]\,p^{k - 1} U_p^{\mathrm{coeff}} \circ V_{\ell / p}^{\mathrm{coeff}}$
(`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comp_prime (k : ℤ) {p : ℕ} (hp : p.Prime) (ℓ : ℕ)
    (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k p (indexRaiseCoeff k ℓ c) n r =
      indexRaiseCoeff k (p * ℓ) c n r +
        if p ∣ ℓ then
          (p : ℂ) ^ (k - 1) * ellipticScaleCoeff p (indexRaiseCoeff k (ℓ / p) c) n r
        else 0 := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    simp
  have hp_pos : 0 < p := hp.pos
  have houter : indexRaiseCoeff k p (indexRaiseCoeff k ℓ c) n r =
      indexRaiseCoeff k ℓ c (n * p) r +
        if p ∣ n ∧ (p : ℤ) ∣ r then
          (p : ℂ) ^ (k - 1) * indexRaiseCoeff k ℓ c (n / p) (r / (p : ℤ))
        else 0 := by
    simp only [indexRaiseCoeff, hp.divisors, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_one, one_dvd, and_self, ↓reduceIte]
    have hnot_mem : 1 ∉ (if p ∣ n ∧ (p : ℤ) ∣ r then ({p} : Finset ℕ) else ∅) := by
      split_ifs
      · simp [hp.ne_one.symm]
      · simp
    rw [Finset.sum_insert hnot_mem]
    simp only [Nat.cast_one, one_zpow, one_mul, one_pow, Nat.div_one, Int.ediv_one]
    congr 1
    split_ifs with hpr
    · rw [Finset.sum_singleton]
      obtain ⟨n₀, rfl⟩ := hpr.1
      rw [show (p * n₀) * p = (p ^ 2) * n₀ by ring,
        Nat.mul_div_right n₀ (pow_pos hp_pos 2), Nat.mul_div_right n₀ hp_pos]
    · simp
  rw [houter]
  have hsplit_a1 : indexRaiseCoeff k ℓ c (n * p) r =
      (∑ d ∈ (Nat.divisors (p * ℓ)).filter (fun d ↦ ¬ (p ∣ d) ∧ d ∣ n ∧ (d : ℤ) ∣ r),
        (d : ℂ) ^ (k - 1) * c ((n * (p * ℓ)) / (d ^ 2)) (r / (d : ℤ))) +
      if p ∣ ℓ then
        (p : ℂ) ^ (k - 1) * ellipticScaleCoeff p (indexRaiseCoeff k (ℓ / p) c) n r
      else 0 := by
    unfold indexRaiseCoeff
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Nat.divisors ℓ).filter (fun a ↦ a ∣ n * p ∧ (a : ℤ) ∣ r)) (fun a ↦ ¬ (p ∣ a))]
    congr 1
    · simp only [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun d _ ↦ ?_
      · ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdℓ, _⟩, ⟨hdnp, hdr⟩, hnpd⟩
          have hdn : d ∣ n := (hp.coprime_iff_not_dvd.mpr hnpd).symm.dvd_of_dvd_mul_right hdnp
          exact ⟨⟨dvd_mul_of_dvd_right hdℓ p, mul_ne_zero hp.ne_zero hℓ0⟩, hnpd, hdn, hdr⟩
        · rintro ⟨⟨hdpℓ, _⟩, hnpd, hdn, hdr⟩
          have hdℓ : d ∣ ℓ := (hp.coprime_iff_not_dvd.mpr hnpd).symm.dvd_of_dvd_mul_left hdpℓ
          exact ⟨⟨hdℓ, hℓ0⟩, ⟨dvd_mul_of_dvd_left hdn p, hdr⟩, hnpd⟩
      · rw [show (n * p) * ℓ = n * (p * ℓ) by ring]
    · simp only [not_not, Finset.filter_filter]
      by_cases hpℓ : p ∣ ℓ
      · simp only [hpℓ, ↓reduceIte]
        obtain ⟨ℓ₀, hℓ_eq⟩ := hpℓ
        have hℓ₀_ne : ℓ₀ ≠ 0 := fun h0 ↦ hℓ0 (by rw [hℓ_eq, h0, mul_zero])
        rw [show ℓ / p = ℓ₀ by rw [hℓ_eq, Nat.mul_div_right ℓ₀ hp_pos]]
        by_cases hpr : (p : ℤ) ∣ r
        · simp only [ellipticScaleCoeff, hpr, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun a _ ↦ a / p) ?_ ?_ ?_ ?_
          · intro a ha
            obtain ⟨ha_div, ⟨hanp, har⟩, b, rfl⟩ := Finset.mem_filter.mp ha
            rw [Nat.mul_div_right b hp_pos]
            have ha_dvd : p * b ∣ p * ℓ₀ := hℓ_eq ▸ (Nat.mem_divisors.mp ha_div).1
            rw [mul_comm n p] at hanp
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp ha_dvd, hℓ₀_ne⟩,
                (mul_dvd_mul_iff_left hp.ne_zero).mp hanp,
                ((int_dvd_and_ediv_dvd_iff hp_pos r).mpr har).2⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha₁).2.2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp ha₂).2.2, heq]
          · intro b hb
            obtain ⟨hb_div, hbn, hbr'⟩ := Finset.mem_filter.mp hb
            refine ⟨p * b, Finset.mem_filter.mpr ⟨?_, ⟨?_, ?_⟩, dvd_mul_right p b⟩,
              Nat.mul_div_right b hp_pos⟩
            · exact Nat.mem_divisors.mpr
                ⟨hℓ_eq ▸ mul_dvd_mul_left p (Nat.mem_divisors.mp hb_div).1, hℓ0⟩
            · exact mul_comm n p ▸ mul_dvd_mul_left p hbn
            · exact (int_dvd_and_ediv_dvd_iff hp_pos r).mp ⟨hpr, hbr'⟩
          · intro a ha
            obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp ha).2.2
            rw [Nat.mul_div_right b hp_pos, hℓ_eq,
              show (n * p) * (p * ℓ₀) = (p ^ 2) * (n * ℓ₀) by ring, mul_pow,
              Nat.mul_div_mul_left _ _ (pow_pos hp_pos 2),
              Int.ediv_ediv_of_nonneg (Nat.cast_nonneg p), ← Nat.cast_mul, ← mul_assoc,
              ← mul_zpow, ← Nat.cast_mul]
        · simp only [ellipticScaleCoeff, hpr, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          obtain ⟨_, ⟨_, har⟩, hpa⟩ := Finset.mem_filter.mp ha
          exact (hpr (dvd_trans (Int.ofNat_dvd.mpr hpa) har)).elim
      · simp only [hpℓ, ↓reduceIte]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        obtain ⟨ha_div, _, hpa⟩ := Finset.mem_filter.mp ha
        exact (hpℓ (dvd_trans hpa (Nat.mem_divisors.mp ha_div).1)).elim
  have hsplit_ap : (if p ∣ n ∧ (p : ℤ) ∣ r then
        (p : ℂ) ^ (k - 1) * indexRaiseCoeff k ℓ c (n / p) (r / (p : ℤ))
      else (0 : ℂ)) =
      ∑ d ∈ (Nat.divisors (p * ℓ)).filter (fun d ↦ p ∣ d ∧ d ∣ n ∧ (d : ℤ) ∣ r),
        (d : ℂ) ^ (k - 1) * c ((n * (p * ℓ)) / (d ^ 2)) (r / (d : ℤ)) := by
    split_ifs with hpr
    · unfold indexRaiseCoeff
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ p * a) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha_div, han', har'⟩ := Finset.mem_filter.mp ha
        obtain ⟨n₀, hn₀⟩ := hpr.1
        rw [hn₀, Nat.mul_div_right n₀ hp_pos] at han'
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr
            ⟨mul_dvd_mul_left p (Nat.mem_divisors.mp ha_div).1, mul_ne_zero hp.ne_zero hℓ0⟩,
            dvd_mul_right p a, hn₀ ▸ mul_dvd_mul_left p han',
            (int_dvd_and_ediv_dvd_iff hp_pos r).mp ⟨hpr.2, har'⟩⟩
      · intro _ _ _ _ heq
        exact Nat.eq_of_mul_eq_mul_left hp_pos heq
      · intro d hd
        obtain ⟨hd_div, ⟨a, rfl⟩, hdn, hdr⟩ := Finset.mem_filter.mp hd
        obtain ⟨n₀, hn₀⟩ := hpr.1
        rw [hn₀] at hdn
        refine ⟨a, Finset.mem_filter.mpr ⟨?_, ?_,
          ((int_dvd_and_ediv_dvd_iff hp_pos r).mpr hdr).2⟩, rfl⟩
        · exact Nat.mem_divisors.mpr
            ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp (Nat.mem_divisors.mp hd_div).1, hℓ0⟩
        · rw [hn₀, Nat.mul_div_right n₀ hp_pos]
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdn
      · intro a _
        obtain ⟨n₀, hn₀⟩ := hpr.1
        rw [hn₀, Nat.mul_div_right n₀ hp_pos,
          show (p * n₀) * (p * ℓ) = (p ^ 2) * (n₀ * ℓ) by ring, mul_pow,
          Nat.mul_div_mul_left _ _ (pow_pos hp_pos 2),
          Int.ediv_ediv_of_nonneg (Nat.cast_nonneg p), ← Nat.cast_mul, ← mul_assoc, ← mul_zpow,
          ← Nat.cast_mul]
    · symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      obtain ⟨_, hpd, hdn, hdr⟩ := Finset.mem_filter.mp hd
      exact (hpr ⟨dvd_trans hpd hdn, dvd_trans (Int.ofNat_dvd.mpr hpd) hdr⟩).elim
  rw [hsplit_a1, hsplit_ap]
  have hcomb : (∑ d ∈ (Nat.divisors (p * ℓ)).filter (fun d ↦ ¬ (p ∣ d) ∧ d ∣ n ∧ (d : ℤ) ∣ r),
        (d : ℂ) ^ (k - 1) * c ((n * (p * ℓ)) / (d ^ 2)) (r / (d : ℤ))) +
      (∑ d ∈ (Nat.divisors (p * ℓ)).filter (fun d ↦ p ∣ d ∧ d ∣ n ∧ (d : ℤ) ∣ r),
        (d : ℂ) ^ (k - 1) * c ((n * (p * ℓ)) / (d ^ 2)) (r / (d : ℤ))) =
      indexRaiseCoeff k (p * ℓ) c n r := by
    unfold indexRaiseCoeff
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Nat.divisors (p * ℓ)).filter (fun d ↦ d ∣ n ∧ (d : ℤ) ∣ r)) (fun d ↦ p ∣ d), add_comm]
    congr 1
    · simp only [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter]
      tauto
    · simp only [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter]
      tauto
  linear_combination hcomb

/-- **Prime-square composition identity** $V_p^{\mathrm{coeff}} \circ V_p^{\mathrm{coeff}} =
V_{p^2}^{\mathrm{coeff}} + p^{k - 1} U_p^{\mathrm{coeff}}$ (Eichler–Zagier, Theorem 4.3;
`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comp_prime_self (k : ℤ) {p : ℕ} (hp : p.Prime)
    (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k p (indexRaiseCoeff k p c) n r =
      indexRaiseCoeff k (p ^ 2) c n r + (p : ℂ) ^ (k - 1) * ellipticScaleCoeff p c n r := by
  rw [indexRaiseCoeff_comp_prime k hp p c n r, sq]
  simp [Nat.div_self hp.pos]

/-- Conditional-form expansion of `indexRaiseCoeff_comp_prime_self` with explicit
$(p : \mathbb{Z}) \mid r$ branch (`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comp_prime_self_ite (k : ℤ) {p : ℕ} (hp : p.Prime)
    (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k p (indexRaiseCoeff k p c) n r =
      indexRaiseCoeff k (p ^ 2) c n r +
        if (p : ℤ) ∣ r then (p : ℂ) ^ (k - 1) * c n (r / (p : ℤ)) else 0 := by
  rw [indexRaiseCoeff_comp_prime_self k hp c n r, ellipticScaleCoeff]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- **Sharpness of the prime-square Hecke relation**: at $p = 2$, the
$2^{k - 1} U_2^{\mathrm{coeff}}$ term does not vanish, so
$V_2^{\mathrm{coeff}} \circ V_2^{\mathrm{coeff}} \neq V_4^{\mathrm{coeff}}$ at $(n, r) = (1, 0)$
for $c = \delta_{(1, 0)}$ (`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_two_comp_self_ne_four (k : ℤ) :
    let c₀ : ℕ → ℤ → ℂ := fun n r ↦ if n = 1 ∧ r = 0 then 1 else 0
    indexRaiseCoeff k 2 (indexRaiseCoeff k 2 c₀) 1 0 ≠ indexRaiseCoeff k 4 c₀ 1 0 := by
  intro c₀ h_eq
  have hstep := indexRaiseCoeff_comp_prime_self_ite k Nat.prime_two c₀ 1 0
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hstep
  simp only [dvd_zero, ↓reduceIte, Int.zero_ediv] at hstep
  have hc0 : c₀ 1 0 = 1 := by simp [c₀]
  rw [hc0, mul_one] at hstep
  have hpow_zero : (2 : ℂ) ^ (k - 1) = 0 := by linear_combination h_eq - hstep
  exact zpow_ne_zero (k - 1) (by norm_num : (2 : ℂ) ≠ 0) hpow_zero

private lemma indexRaiseCoeff_sum (k : ℤ) (ℓ : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ (∑ i ∈ s, g i) = ∑ i ∈ s, indexRaiseCoeff k ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, indexRaiseCoeff_add, ih, Finset.sum_insert his]

/-- **Eichler–Zagier Theorem 4.3 (General Hecke Composition Formula)**: for all positive integers
$\ell_1, \ell_2 > 0$,
$$V_{\ell_1}^{\mathrm{coeff}} \circ V_{\ell_2}^{\mathrm{coeff}} =
  \sum_{d \mid \gcd(\ell_1, \ell_2)} d^{k - 1}\,U_d^{\mathrm{coeff}} \circ
  V_{(\ell_1 \ell_2) / d^2}^{\mathrm{coeff}}$$
(`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comp_eq_sum_gcd (k : ℤ) {ℓ₁ ℓ₂ : ℕ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂)
    (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k ℓ₁ (indexRaiseCoeff k ℓ₂ c) n r =
      ∑ d ∈ Nat.divisors (Nat.gcd ℓ₁ ℓ₂),
        (d : ℂ) ^ (k - 1) *
          ellipticScaleCoeff d (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / (d ^ 2)) c) n r := by
  induction ℓ₁ using Nat.strong_induction_on generalizing ℓ₂ c n r with
  | ind ℓ₁ ih =>
    by_cases h1 : ℓ₁ = 1
    · subst h1
      simp
    set p : ℕ := Nat.minFac ℓ₁
    have hp : p.Prime := Nat.minFac_prime h1
    have hp_dvd : p ∣ ℓ₁ := Nat.minFac_dvd ℓ₁
    set m : ℕ := ℓ₁ / p
    have hpm : p * m = ℓ₁ := Nat.mul_div_cancel' hp_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd h₁ hp_dvd) hp.pos
    have hm_lt : m < ℓ₁ := Nat.div_lt_self h₁ hp.one_lt
    have hrec : indexRaiseCoeff k ℓ₁ (indexRaiseCoeff k ℓ₂ c) n r =
        indexRaiseCoeff k p (indexRaiseCoeff k m (indexRaiseCoeff k ℓ₂ c)) n r -
          if p ∣ m then
            (p : ℂ) ^ (k - 1) *
              ellipticScaleCoeff p (indexRaiseCoeff k (m / p) (indexRaiseCoeff k ℓ₂ c)) n r
          else 0 := by
      have hpr := indexRaiseCoeff_comp_prime k hp m (indexRaiseCoeff k ℓ₂ c) n r
      rw [hpm] at hpr
      linear_combination -hpr
    rw [hrec]
    have h_ih_m : indexRaiseCoeff k m (indexRaiseCoeff k ℓ₂ c) =
        ∑ d ∈ Nat.divisors (Nat.gcd m ℓ₂),
          (d : ℂ) ^ (k - 1) •
            ellipticScaleCoeff d (indexRaiseCoeff k ((m * ℓ₂) / (d ^ 2)) c) := by
      ext n' r'
      rw [ih m hm_lt hm_pos h₂ c n' r', Finset.sum_apply, Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul]
    rw [h_ih_m, indexRaiseCoeff_sum, Finset.sum_apply, Finset.sum_apply]
    have hexp_d : ∀ d ∈ Nat.divisors (Nat.gcd m ℓ₂),
        indexRaiseCoeff k p
          ((d : ℂ) ^ (k - 1) •
            ellipticScaleCoeff d (indexRaiseCoeff k ((m * ℓ₂) / (d ^ 2)) c)) n r =
        (d : ℂ) ^ (k - 1) *
          ellipticScaleCoeff d (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / (d ^ 2)) c) n r +
        if p ∣ (m * ℓ₂) / (d ^ 2) then
          ((p * d : ℕ) : ℂ) ^ (k - 1) *
            ellipticScaleCoeff (p * d)
              (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / ((p * d) ^ 2)) c) n r
        else 0 := by
      intro d hd
      have hd_gcd : d ∣ Nat.gcd m ℓ₂ := (Nat.mem_divisors.mp hd).1
      have hd2_dvd : d ^ 2 ∣ m * ℓ₂ :=
        sq d ▸ mul_dvd_mul (dvd_trans hd_gcd (Nat.gcd_dvd_left _ _))
          (dvd_trans hd_gcd (Nat.gcd_dvd_right _ _))
      set L : ℕ := (m * ℓ₂) / (d ^ 2)
      rw [indexRaiseCoeff_smul, indexRaiseCoeff_ellipticScaleCoeff_comm]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hp_L : indexRaiseCoeff k p (indexRaiseCoeff k L c) =
          indexRaiseCoeff k (p * L) c +
            if p ∣ L then (p : ℂ) ^ (k - 1) • ellipticScaleCoeff p (indexRaiseCoeff k (L / p) c)
            else 0 := by
        ext n' r'
        rw [indexRaiseCoeff_comp_prime k hp L c n' r']
        split_ifs
        · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · simp
      have hU_split : ellipticScaleCoeff d (indexRaiseCoeff k p (indexRaiseCoeff k L c)) n r =
          ellipticScaleCoeff d (indexRaiseCoeff k (p * L) c) n r +
            if p ∣ L then
              (p : ℂ) ^ (k - 1) * ellipticScaleCoeff (p * d) (indexRaiseCoeff k (L / p) c) n r
            else 0 := by
        have hcomp : ellipticScaleCoeff d (ellipticScaleCoeff p (indexRaiseCoeff k (L / p) c)) n r =
            ellipticScaleCoeff (p * d) (indexRaiseCoeff k (L / p) c) n r := by
          rw [ellipticScaleCoeff_comp, mul_comm d p]
        by_cases hpL : p ∣ L
        · simp only [hp_L, hpL, ↓reduceIte, ← hcomp]
          simp only [ellipticScaleCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs
          · rfl
          · ring
          · ring
        · simp [hp_L, hpL, ellipticScaleCoeff]
      have hpL_eq : p * L = (ℓ₁ * ℓ₂) / (d ^ 2) := by
        rw [mul_comm p L, Nat.div_mul_right_comm hd2_dvd, ← hpm, mul_right_comm, mul_comm m p]
      have hLp_eq : L / p = (ℓ₁ * ℓ₂) / ((p * d) ^ 2) := by
        rw [Nat.div_div_eq_div_mul, ← hpm, show (p * m) * ℓ₂ = p * (m * ℓ₂) by ring,
          show (p * d) ^ 2 = p * (d ^ 2 * p) by ring, Nat.mul_div_mul_left _ _ hp.pos]
      rw [hU_split, hpL_eq, hLp_eq, mul_add]
      congr 1
      split_ifs
      · rw [← mul_assoc, mul_comm ((d : ℂ) ^ (k - 1)) ((p : ℂ) ^ (k - 1)), ← mul_zpow,
          ← Nat.cast_mul]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hexp_d, Finset.sum_add_distrib]
    have hsec_split := (Finset.sum_filter_add_sum_filter_not (Nat.divisors (Nat.gcd m ℓ₂))
      (fun d ↦ p * d ∣ m) (fun d ↦
        if p ∣ (m * ℓ₂) / (d ^ 2) then
          ((p * d : ℕ) : ℂ) ^ (k - 1) *
            ellipticScaleCoeff (p * d)
              (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / ((p * d) ^ 2)) c) n r
        else 0)).symm
    have hcancel : (∑ d ∈ (Nat.divisors (Nat.gcd m ℓ₂)).filter (fun d ↦ p * d ∣ m),
          if p ∣ (m * ℓ₂) / (d ^ 2) then
            ((p * d : ℕ) : ℂ) ^ (k - 1) *
              ellipticScaleCoeff (p * d)
                (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / ((p * d) ^ 2)) c) n r
          else 0) =
        if p ∣ m then
          (p : ℂ) ^ (k - 1) *
            ellipticScaleCoeff p (indexRaiseCoeff k (m / p) (indexRaiseCoeff k ℓ₂ c)) n r
        else 0 := by
      by_cases hpm_dvd : p ∣ m
      · simp only [hpm_dvd, ↓reduceIte]
        have hmp_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hpm_dvd) hp.pos
        have hmp_lt : m / p < ℓ₁ := lt_trans (Nat.div_lt_self hm_pos hp.one_lt) hm_lt
        have h_ih_mp : indexRaiseCoeff k (m / p) (indexRaiseCoeff k ℓ₂ c) =
            ∑ d ∈ Nat.divisors (Nat.gcd (m / p) ℓ₂),
              (d : ℂ) ^ (k - 1) •
                ellipticScaleCoeff d (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c) := by
          ext n' r'
          rw [ih (m / p) hmp_lt hmp_pos h₂ c n' r', Finset.sum_apply, Finset.sum_apply]
          simp [Pi.smul_apply, smul_eq_mul]
        have hset_eq : (Nat.divisors (Nat.gcd m ℓ₂)).filter (fun d ↦ p * d ∣ m) =
            Nat.divisors (Nat.gcd (m / p) ℓ₂) := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          refine ⟨fun ⟨⟨⟨_, hdℓ₂⟩, _⟩, hpdm⟩ ↦ ⟨⟨?_, hdℓ₂⟩, (Nat.gcd_pos_of_pos_right _ h₂).ne'⟩,
            fun ⟨⟨hdmp, hdℓ₂⟩, _⟩ ↦ ⟨⟨⟨?_, hdℓ₂⟩, (Nat.gcd_pos_of_pos_right _ h₂).ne'⟩, ?_⟩⟩
          · rw [← Nat.mul_div_cancel' hpm_dvd] at hpdm
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpdm
          · exact dvd_trans hdmp ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpm_dvd]⟩
          · rw [← Nat.mul_div_cancel' hpm_dvd]
            exact mul_dvd_mul_left p hdmp
        rw [hset_eq, h_ih_mp]
        have hRHS : (p : ℂ) ^ (k - 1) * ellipticScaleCoeff p
            (∑ d ∈ Nat.divisors (Nat.gcd (m / p) ℓ₂),
              (d : ℂ) ^ (k - 1) •
                ellipticScaleCoeff d (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c)) n r =
            ∑ d ∈ Nat.divisors (Nat.gcd (m / p) ℓ₂),
              ((p * d : ℕ) : ℂ) ^ (k - 1) *
                ellipticScaleCoeff (p * d)
                  (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c) n r := by
          rw [ellipticScaleCoeff]
          split_ifs with hpr
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have hcomp : ellipticScaleCoeff d
                (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c) n (r / (p : ℤ)) =
                ellipticScaleCoeff (p * d)
                  (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c) n r := by
              have hc' := congrFun (congrFun
                (ellipticScaleCoeff_comp p d
                  (indexRaiseCoeff k (((m / p) * ℓ₂) / (d ^ 2)) c)) n) r
              simpa [ellipticScaleCoeff, hpr] using hc'
            rw [hcomp, ← mul_assoc, ← mul_zpow, ← Nat.cast_mul]
          · rw [mul_zero]
            symm
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            have hndvd : ¬ (((p * d : ℕ) : ℤ) ∣ r) := fun hd ↦ by
              rw [Nat.cast_mul] at hd
              exact hpr (dvd_of_mul_right_dvd hd)
            simp only [ellipticScaleCoeff, hndvd, ↓reduceIte, mul_zero]
        rw [hRHS]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        obtain ⟨hdmp, hdℓ₂⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
        obtain ⟨m₀, hm₀⟩ := id hpm_dvd
        have hmp₀ : m / p = m₀ := by rw [hm₀, Nat.mul_div_right m₀ hp.pos]
        have hd2_mp : d ^ 2 ∣ m₀ * ℓ₂ := by
          rw [← hmp₀]
          exact sq d ▸ mul_dvd_mul hdmp hdℓ₂
        have hp_L_dvd : p ∣ (m * ℓ₂) / (d ^ 2) := by
          rw [hm₀, mul_assoc, mul_comm p, ← Nat.div_mul_right_comm hd2_mp]
          exact dvd_mul_left p _
        have hidx : (ℓ₁ * ℓ₂) / ((p * d) ^ 2) = ((m / p) * ℓ₂) / (d ^ 2) := by
          rw [← hpm, hmp₀, hm₀, show (p * (p * m₀)) * ℓ₂ = (p ^ 2) * (m₀ * ℓ₂) by ring,
            mul_pow, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
        simp only [hp_L_dvd, ↓reduceIte, hidx]
      · simp only [hpm_dvd, ↓reduceIte]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        exact (hpm_dvd (dvd_of_mul_right_dvd (Finset.mem_filter.mp hd).2)).elim
    have hnew : (∑ d ∈ (Nat.divisors (Nat.gcd m ℓ₂)).filter (fun d ↦ ¬ (p * d ∣ m)),
          if p ∣ (m * ℓ₂) / (d ^ 2) then
            ((p * d : ℕ) : ℂ) ^ (k - 1) *
              ellipticScaleCoeff (p * d)
                (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / ((p * d) ^ 2)) c) n r
          else 0) =
        ∑ D ∈ (Nat.divisors (Nat.gcd ℓ₁ ℓ₂)).filter (fun D ↦ ¬ (D ∣ m)),
          (D : ℂ) ^ (k - 1) *
            ellipticScaleCoeff D (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / (D ^ 2)) c) n r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ ↦ p * d) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro d hd
        obtain ⟨hd1, hp_L⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd_div, hnpdm⟩ := Finset.mem_filter.mp hd1
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
        obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd_div).1
        rw [hq₁, hq₂, show (d * q₁) * (d * q₂) = (d ^ 2) * (q₁ * q₂) by ring,
          Nat.mul_div_right _ (pow_pos hd_pos 2)] at hp_L
        have hnpq₁ : ¬ (p ∣ q₁) := fun hpq₁ ↦
          hnpdm (hq₁ ▸ mul_comm p d ▸ mul_dvd_mul_left d hpq₁)
        have hpq₂ : p ∣ q₂ := (hp.coprime_iff_not_dvd.mpr hnpq₁).dvd_of_dvd_mul_left hp_L
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ?_ ?_,
          (Nat.gcd_pos_of_pos_right ℓ₁ h₂).ne'⟩, hnpdm⟩
        · rw [← hpm, hq₁]
          exact mul_dvd_mul_left p (dvd_mul_right d q₁)
        · rw [hq₂, mul_comm p d]
          exact mul_dvd_mul_left d hpq₂
      · intro _ _ _ _ heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro D hD
        obtain ⟨hD_div, hnDm⟩ := Finset.mem_filter.mp hD
        obtain ⟨hDℓ₁, hDℓ₂⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hD_div).1
        have hpD : p ∣ D := by
          by_contra hnpD
          rw [← hpm] at hDℓ₁
          exact hnDm ((hp.coprime_iff_not_dvd.mpr hnpD).symm.dvd_of_dvd_mul_left hDℓ₁)
        obtain ⟨d, rfl⟩ := hpD
        rw [← hpm] at hDℓ₁
        have hdm : d ∣ m := (mul_dvd_mul_iff_left hp.ne_zero).mp hDℓ₁
        have hdℓ₂ : d ∣ ℓ₂ := dvd_of_mul_left_dvd hDℓ₂
        obtain ⟨q₁, hq₁⟩ := id hdm
        obtain ⟨q₂, hq₂⟩ := id hDℓ₂
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
        have hp_L : p ∣ (m * ℓ₂) / (d ^ 2) := by
          rw [hq₁, hq₂, show (d * q₁) * ((p * d) * q₂) = (d ^ 2) * (p * (q₁ * q₂)) by ring,
            Nat.mul_div_right _ (pow_pos hd_pos 2)]
          exact dvd_mul_right p _
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdm hdℓ₂, (Nat.gcd_pos_of_pos_right m h₂).ne'⟩,
            hnDm⟩, hp_L⟩, rfl⟩
    have hold : Nat.divisors (Nat.gcd m ℓ₂) =
        (Nat.divisors (Nat.gcd ℓ₁ ℓ₂)).filter (fun D ↦ D ∣ m) := by
      ext D
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      refine ⟨fun ⟨⟨hDm, hDℓ₂⟩, _⟩ ↦ ⟨⟨⟨?_, hDℓ₂⟩, (Nat.gcd_pos_of_pos_right ℓ₁ h₂).ne'⟩, hDm⟩,
        fun ⟨⟨⟨_, hDℓ₂⟩, _⟩, hDm⟩ ↦ ⟨⟨hDm, hDℓ₂⟩, (Nat.gcd_pos_of_pos_right m h₂).ne'⟩⟩
      rw [← hpm]
      exact dvd_mul_of_dvd_right hDm p
    rw [hsec_split, hcancel, hnew, hold]
    have hpart := Finset.sum_filter_add_sum_filter_not (Nat.divisors (Nat.gcd ℓ₁ ℓ₂))
      (fun D ↦ D ∣ m) (fun D ↦ (D : ℂ) ^ (k - 1) *
        ellipticScaleCoeff D (indexRaiseCoeff k ((ℓ₁ * ℓ₂) / (D ^ 2)) c) n r)
    linear_combination hpart

/-- **Coprime multiplicativity of `indexRaiseCoeff`** (Eichler–Zagier, Theorem 4.3): if
$\gcd(\ell_1, \ell_2) = 1$, then $V_{\ell_1}^{\mathrm{coeff}} \circ V_{\ell_2}^{\mathrm{coeff}} =
V_{\ell_1 \ell_2}^{\mathrm{coeff}}$ (`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comp_of_coprime (k : ℤ) {ℓ₁ ℓ₂ : ℕ} (hcop : Nat.Coprime ℓ₁ ℓ₂)
    (c : ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ₁ (indexRaiseCoeff k ℓ₂ c) = indexRaiseCoeff k (ℓ₁ * ℓ₂) c := by
  rcases eq_or_ne ℓ₁ 0 with rfl | h₁0
  · simp
  rcases eq_or_ne ℓ₂ 0 with rfl | h₂0
  · rw [Nat.coprime_zero_right] at hcop
    subst hcop
    simp
  ext n r
  rw [indexRaiseCoeff_comp_eq_sum_gcd k (Nat.pos_of_ne_zero h₁0) (Nat.pos_of_ne_zero h₂0),
    hcop.gcd_eq_one]
  simp

/-- **Commutativity of all index-raising operators**:
$V_{\ell_1}^{\mathrm{coeff}} \circ V_{\ell_2}^{\mathrm{coeff}} =
V_{\ell_2}^{\mathrm{coeff}} \circ V_{\ell_1}^{\mathrm{coeff}}$ for all
$\ell_1, \ell_2 \in \mathbb{N}$ (`\label{thm:index-raise-hecke-algebra}`). -/
theorem indexRaiseCoeff_comm (k : ℤ) (ℓ₁ ℓ₂ : ℕ) (c : ℕ → ℤ → ℂ) :
    indexRaiseCoeff k ℓ₁ (indexRaiseCoeff k ℓ₂ c) =
      indexRaiseCoeff k ℓ₂ (indexRaiseCoeff k ℓ₁ c) := by
  rcases eq_or_ne ℓ₁ 0 with rfl | h₁
  · simp
  rcases eq_or_ne ℓ₂ 0 with rfl | h₂
  · simp
  ext n r
  rw [indexRaiseCoeff_comp_eq_sum_gcd k (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂),
    indexRaiseCoeff_comp_eq_sum_gcd k (Nat.pos_of_ne_zero h₂) (Nat.pos_of_ne_zero h₁),
    Nat.gcd_comm ℓ₁ ℓ₂, mul_comm ℓ₁ ℓ₂]

end JacobiForm

end
