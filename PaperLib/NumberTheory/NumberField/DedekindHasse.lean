module

public import PaperLib.RingTheory.EuclideanDomain.Filtration
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

/-!
# Multiplicative Dedekind–Hasse Norms and Principal Ideal Domains

This module develops Dedekind–Hasse functions and multiplicative Dedekind–Hasse norms on commutative
rings, characterizes principal ideal domains and class-number-one number fields via two-multiplier
reduction, and separates Dedekind–Hasse domains from Euclidean domains via Motzkin's filtration and
$\mathbb{Q}(\sqrt{-19})$.

## Main declarations

- `Ring.IsDedekindHasseFunction`, `Ring.IsMulDedekindHasseNorm`: Dedekind–Hasse functions and
  multiplicative Dedekind–Hasse norms on commutative rings.
- `EuclideanDomain.zeroShift`: shifted map promoting any Euclidean function to Dedekind–Hasse.
- `Ring.IsDedekindHasseFunction.isPrincipalIdealRing`: Dedekind–Hasse sufficiency for PIRs.
- `UniqueFactorizationMonoid.factorPowNorm`: factor-count norm on unique factorization domains.
- `IsDedekindDomain.tfae_isPrincipalIdealRing_isDedekindHasse`: PID characterization on Dedekind
  domains.
- `NumberField.tfae_isMulDedekindHasseNorm_natAbs_norm`: canonical norm characterization of
  $h_K = 1$ on $\mathcal{O}_K$.
- `EuclideanDomain.exists_mem_motzkinSet_two_not_mem_one_of_not_isField`: Motzkin stage-$2$
  universal side-divisor existence on nontrivial non-fields.
- `QuadraticAlgebra.isMulDedekindHasseNorm_norm_neg_nineteen`,
  `QuadraticAlgebra.not_exists_isEuclideanFunction_neg_nineteen`: separation via
  $\mathbb{Q}(\sqrt{-19})$.
- `QuadraticAlgebra.not_exists_isDedekindHasseFunction_neg_five`: negative witness on
  $\mathcal{O}_{\mathbb{Q}(\sqrt{-5})}$.
-/

@[expose] public section

open scoped NumberField

namespace Ring

section Defs

variable {R : Type*} [CommRing R]

/-- A function $\varphi : R \to \mathbb{N}$ on a commutative ring $R$ is a **Dedekind–Hasse
function** if $\varphi(a) = 0 \iff a = 0$ for all $a \in R$ and, for all $a, b \in R$ with
$b \ne 0$, either $b \mid a$ or there exist $s, t \in R$ with
$0 < \varphi(s a + t b) < \varphi(b)$. -/
def IsDedekindHasseFunction (φ : R → ℕ) : Prop :=
  (∀ a : R, φ a = 0 ↔ a = 0) ∧
    ∀ a b : R, b ≠ 0 → b ∣ a ∨ ∃ s t : R, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b

/-- Definitional equality for `Ring.IsDedekindHasseFunction`. -/
lemma isDedekindHasseFunction_def (φ : R → ℕ) :
    IsDedekindHasseFunction φ =
      ((∀ a : R, φ a = 0 ↔ a = 0) ∧
        ∀ a b : R, b ≠ 0 → b ∣ a ∨ ∃ s t : R, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b) :=
  rfl

/-- Unfolding equivalence characterizing `Ring.IsDedekindHasseFunction`. -/
@[simp, grind =]
theorem isDedekindHasseFunction_iff {φ : R → ℕ} :
    IsDedekindHasseFunction φ ↔
      (∀ a : R, φ a = 0 ↔ a = 0) ∧
        ∀ a b : R, b ≠ 0 → b ∣ a ∨ ∃ s t : R, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b :=
  Iff.rfl

/-- A Dedekind–Hasse function vanishes on an element $a \in R$ if and only if $a = 0$. -/
theorem IsDedekindHasseFunction.eq_zero_iff {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    (a : R) : φ a = 0 ↔ a = 0 := hφ.1 a

/-- A Dedekind–Hasse function is nonzero on an element $a \in R$ if and only if $a \ne 0$. -/
theorem IsDedekindHasseFunction.ne_zero_iff {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {a : R} : φ a ≠ 0 ↔ a ≠ 0 := (hφ.eq_zero_iff a).not

/-- Every Dedekind–Hasse function maps $0 \in R$ to $0 \in \mathbb{N}$. -/
theorem IsDedekindHasseFunction.map_zero {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ) :
    φ 0 = 0 := (hφ.eq_zero_iff 0).mpr rfl

/-- Every Dedekind–Hasse function is strictly positive on nonzero elements of $R$. -/
theorem IsDedekindHasseFunction.pos_of_ne_zero {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {a : R} (ha : a ≠ 0) : 0 < φ a := Nat.pos_of_ne_zero (hφ.ne_zero_iff.mpr ha)

/-- A Dedekind–Hasse function is strictly positive on $a \in R$ if and only if $a \ne 0$. -/
theorem IsDedekindHasseFunction.pos_iff_ne_zero {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {a : R} : 0 < φ a ↔ a ≠ 0 := Nat.pos_iff_ne_zero.trans hφ.ne_zero_iff

/-- Two-multiplier reduction dichotomy for a Dedekind–Hasse function $\varphi$. -/
theorem IsDedekindHasseFunction.dvd_or_exists_lt {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    (a : R) {b : R} (hb : b ≠ 0) :
    b ∣ a ∨ ∃ s t : R, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b := hφ.2 a b hb

/-- Two-multiplier norm reduction when $b \nmid a$ for a Dedekind–Hasse function $\varphi$. -/
theorem IsDedekindHasseFunction.exists_lt_of_not_dvd {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {a b : R} (hb : b ≠ 0) (hndvd : ¬ b ∣ a) :
    ∃ s t : R, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b :=
  (hφ.dvd_or_exists_lt a hb).resolve_left hndvd

/-- A function $\varphi : R \to \mathbb{N}$ on a commutative ring $R$ is a **multiplicative
Dedekind–Hasse norm** if it is a Dedekind–Hasse function satisfying $\varphi(1) = 1$ and
$\varphi(a b) = \varphi(a)\varphi(b)$ for all $a, b \in R$. -/
def IsMulDedekindHasseNorm (φ : R → ℕ) : Prop :=
  IsDedekindHasseFunction φ ∧ φ 1 = 1 ∧ ∀ a b : R, φ (a * b) = φ a * φ b

/-- Definitional equality for `Ring.IsMulDedekindHasseNorm`. -/
lemma isMulDedekindHasseNorm_def (φ : R → ℕ) :
    IsMulDedekindHasseNorm φ =
      (IsDedekindHasseFunction φ ∧ φ 1 = 1 ∧ ∀ a b : R, φ (a * b) = φ a * φ b) := rfl

/-- Unfolding equivalence characterizing `Ring.IsMulDedekindHasseNorm`. -/
@[simp, grind =]
theorem isMulDedekindHasseNorm_iff {φ : R → ℕ} :
    IsMulDedekindHasseNorm φ ↔
      IsDedekindHasseFunction φ ∧ φ 1 = 1 ∧ ∀ a b : R, φ (a * b) = φ a * φ b := Iff.rfl

/-- Every multiplicative Dedekind–Hasse norm is a Dedekind–Hasse function. -/
theorem IsMulDedekindHasseNorm.toIsDedekindHasseFunction {φ : R → ℕ}
    (hφ : IsMulDedekindHasseNorm φ) : IsDedekindHasseFunction φ := hφ.1

/-- A multiplicative Dedekind–Hasse norm vanishes on $a \in R$ if and only if $a = 0$. -/
theorem IsMulDedekindHasseNorm.eq_zero_iff {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) (a : R) :
    φ a = 0 ↔ a = 0 := hφ.toIsDedekindHasseFunction.eq_zero_iff a

/-- Every multiplicative Dedekind–Hasse norm maps $0 \in R$ to $0 \in \mathbb{N}$. -/
theorem IsMulDedekindHasseNorm.map_zero {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) : φ 0 = 0 :=
  hφ.toIsDedekindHasseFunction.map_zero

/-- Every multiplicative Dedekind–Hasse norm is strictly positive away from $0$. -/
theorem IsMulDedekindHasseNorm.pos_of_ne_zero {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ)
    {a : R} (ha : a ≠ 0) : 0 < φ a := hφ.toIsDedekindHasseFunction.pos_of_ne_zero ha

/-- Every multiplicative Dedekind–Hasse norm maps $1 \in R$ to $1 \in \mathbb{N}$. -/
theorem IsMulDedekindHasseNorm.map_one {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) : φ 1 = 1 :=
  hφ.2.1

/-- Every multiplicative Dedekind–Hasse norm is completely multiplicative on $R$. -/
theorem IsMulDedekindHasseNorm.map_mul {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) (a b : R) :
    φ (a * b) = φ a * φ b := hφ.2.2 a b

/-- Bundled `MonoidWithZeroHom` $R \to^{*_0} \mathbb{N}$ associated to a multiplicative
Dedekind–Hasse norm $\varphi : R \to \mathbb{N}$. -/
def IsMulDedekindHasseNorm.toMonoidWithZeroHom {φ : R → ℕ}
    (hφ : IsMulDedekindHasseNorm φ) : R →*₀ ℕ where
  toFun := φ
  map_zero' := hφ.map_zero
  map_one' := hφ.map_one
  map_mul' := hφ.map_mul

/-- Definitional equality for `Ring.IsMulDedekindHasseNorm.toMonoidWithZeroHom`. -/
lemma IsMulDedekindHasseNorm.toMonoidWithZeroHom_def {φ : R → ℕ}
    (hφ : IsMulDedekindHasseNorm φ) :
    hφ.toMonoidWithZeroHom =
      { toFun := φ, map_zero' := hφ.map_zero, map_one' := hφ.map_one, map_mul' := hφ.map_mul } :=
  rfl

/-- Coercing `IsMulDedekindHasseNorm.toMonoidWithZeroHom` recovers the underlying function. -/
@[simp, grind =]
theorem IsMulDedekindHasseNorm.coe_toMonoidWithZeroHom {φ : R → ℕ}
    (hφ : IsMulDedekindHasseNorm φ) : ⇑hφ.toMonoidWithZeroHom = φ := rfl

/-- Evaluation of `Ring.IsMulDedekindHasseNorm.toMonoidWithZeroHom` on an element $a \in R$. -/
theorem IsMulDedekindHasseNorm.toMonoidWithZeroHom_apply {φ : R → ℕ}
    (hφ : IsMulDedekindHasseNorm φ) (a : R) : hφ.toMonoidWithZeroHom a = φ a := rfl

/-- Power multiplicativity $\varphi(a^n) = \varphi(a)^n$ of a multiplicative Dedekind–Hasse norm. -/
theorem IsMulDedekindHasseNorm.map_pow {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) (a : R)
    (n : ℕ) : φ (a ^ n) = φ a ^ n := _root_.map_pow hφ.toMonoidWithZeroHom a n

end Defs

end Ring

namespace EuclideanDomain

section ZeroShift

variable {R : Type*} [CommRing R]

/-- Zero-shifted modification $\tilde{f} : R \to \mathbb{N}$ of a function $f : R \to \mathbb{N}$,
mapping $0 \mapsto 0$ and $a \mapsto f(a) + 1$ for $a \ne 0$. -/
noncomputable def zeroShift (f : R → ℕ) (a : R) : ℕ := by
  classical exact if a = 0 then 0 else f a + 1

/-- Definitional equality for `EuclideanDomain.zeroShift`. -/
lemma zeroShift_def (f : R → ℕ) (a : R) :
    zeroShift f a = by classical exact if a = 0 then 0 else f a + 1 := rfl

/-- `EuclideanDomain.zeroShift` vanishes at $0$. -/
@[simp, grind =]
theorem zeroShift_zero (f : R → ℕ) : zeroShift f (0 : R) = 0 := by simp [zeroShift_def]

/-- Evaluation of `EuclideanDomain.zeroShift` away from zero. -/
theorem zeroShift_of_ne_zero (f : R → ℕ) {a : R} (ha : a ≠ 0) : zeroShift f a = f a + 1 := by
  simp [zeroShift_def, ha]

/-- `EuclideanDomain.zeroShift f` vanishes on $a \in R$ if and only if $a = 0$. -/
@[simp, grind =]
theorem zeroShift_eq_zero_iff (f : R → ℕ) {a : R} : zeroShift f a = 0 ↔ a = 0 := by
  classical
  rw [zeroShift_def]
  split_ifs with h <;> simp [h]

/-- `EuclideanDomain.zeroShift` is strictly positive on nonzero elements. -/
theorem zeroShift_pos_of_ne_zero (f : R → ℕ) {a : R} (ha : a ≠ 0) : 0 < zeroShift f a := by
  rw [zeroShift_of_ne_zero f ha]
  exact Nat.succ_pos (f a)

/-- For any Euclidean function $f : R \to \mathbb{N}$ on a commutative ring $R$, the shifted
function `EuclideanDomain.zeroShift f` is a Dedekind–Hasse function on $R$. -/
theorem IsEuclideanFunction.isDedekindHasseFunction_zeroShift {f : R → ℕ}
    (hf : IsEuclideanFunction f) : Ring.IsDedekindHasseFunction (zeroShift f) := by
  refine ⟨fun _ ↦ zeroShift_eq_zero_iff f, fun a b hb ↦ ?_⟩
  by_cases hdvd : b ∣ a
  · exact Or.inl hdvd
  · obtain ⟨q, r, hqr, rfl | hlt⟩ := hf.exists_div_mod a hb
    · exact (hdvd ⟨q, by rw [hqr, add_zero, mul_comm]⟩).elim
    · have hr0 : r ≠ 0 := fun h0 ↦ hdvd ⟨q, by rw [hqr, h0, add_zero, mul_comm]⟩
      have hcomb : 1 * a + -q * b = r := by rw [hqr]; ring
      refine Or.inr ⟨1, -q, ?_, ?_⟩
      · rw [hcomb]; exact zeroShift_pos_of_ne_zero f hr0
      · rw [hcomb, zeroShift_of_ne_zero f hr0, zeroShift_of_ne_zero f hb]
        exact Nat.add_lt_add_right hlt 1

/-- Any Euclidean function $f : R \to \mathbb{N}$ on a commutative ring $R$ that vanishes only at
$0$ is directly a Dedekind–Hasse function on $R$. -/
theorem IsEuclideanFunction.isDedekindHasseFunction {f : R → ℕ} (hf : IsEuclideanFunction f)
    (hf0 : ∀ a : R, f a = 0 ↔ a = 0) : Ring.IsDedekindHasseFunction f := by
  refine ⟨hf0, fun a b hb ↦ ?_⟩
  by_cases hdvd : b ∣ a
  · exact Or.inl hdvd
  · obtain ⟨q, r, hqr, rfl | hlt⟩ := hf.exists_div_mod a hb
    · exact (hdvd ⟨q, by rw [hqr, add_zero, mul_comm]⟩).elim
    · have hr0 : r ≠ 0 := fun h0 ↦ hdvd ⟨q, by rw [hqr, h0, add_zero, mul_comm]⟩
      have hcomb : 1 * a + -q * b = r := by rw [hqr]; ring
      exact Or.inr ⟨1, -q, hcomb ▸ Nat.pos_of_ne_zero ((hf0 r).not.mpr hr0), hcomb ▸ hlt⟩

/-- Every commutative ring admitting a Euclidean function admits a Dedekind–Hasse function. -/
theorem exists_isDedekindHasseFunction_of_exists_isEuclideanFunction
    (h : ∃ f : R → ℕ, IsEuclideanFunction f) : ∃ φ : R → ℕ, Ring.IsDedekindHasseFunction φ :=
  let ⟨f, hf⟩ := h
  ⟨zeroShift f, hf.isDedekindHasseFunction_zeroShift⟩

end ZeroShift

end EuclideanDomain

namespace Ring

section Permanence

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Pulling back a Dedekind–Hasse function $\varphi : S \to \mathbb{N}$ along a ring isomorphism
$\sigma : R \simeq_{+\star} S$ yields a Dedekind–Hasse function on $R$. -/
theorem IsDedekindHasseFunction.comp_ringEquiv {φ : S → ℕ} (hφ : IsDedekindHasseFunction φ)
    (σ : R ≃+* S) : IsDedekindHasseFunction (φ ∘ σ) := by
  refine ⟨fun a ↦ ?_, fun a b hb ↦ ?_⟩
  · simp only [Function.comp_apply, hφ.eq_zero_iff]
    exact map_eq_zero_iff σ σ.injective
  · have hσb : σ b ≠ 0 := fun h0 ↦ hb ((map_eq_zero_iff σ σ.injective).mp h0)
    rcases hφ.dvd_or_exists_lt (σ a) hσb with ⟨q, hq⟩ | ⟨s, t, hpos, hlt⟩
    · refine Or.inl ⟨σ.symm q, σ.injective ?_⟩
      simp only [map_mul, σ.apply_symm_apply, hq]
    · refine Or.inr ⟨σ.symm s, σ.symm t, ?_, ?_⟩
      · simpa only [Function.comp_apply, map_add, map_mul, σ.apply_symm_apply] using hpos
      · simpa only [Function.comp_apply, map_add, map_mul, σ.apply_symm_apply] using hlt

/-- Precomposing $\varphi : S \to \mathbb{N}$ with a ring isomorphism $\sigma : R \simeq_{+\star}
S$ yields a Dedekind–Hasse function on $R$ if and only if $\varphi$ is a Dedekind–Hasse function on
$S$. -/
theorem isDedekindHasseFunction_comp_ringEquiv_iff (σ : R ≃+* S) {φ : S → ℕ} :
    IsDedekindHasseFunction (φ ∘ σ) ↔ IsDedekindHasseFunction φ := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.comp_ringEquiv σ⟩
  have hfun : (φ ∘ σ) ∘ σ.symm = φ := by ext x; simp
  exact hfun ▸ h.comp_ringEquiv σ.symm

/-- Pulling back a multiplicative Dedekind–Hasse norm $\varphi : S \to \mathbb{N}$ along a ring
isomorphism $\sigma : R \simeq_{+\star} S$ yields a multiplicative Dedekind–Hasse norm on $R$. -/
theorem IsMulDedekindHasseNorm.comp_ringEquiv {φ : S → ℕ} (hφ : IsMulDedekindHasseNorm φ)
    (σ : R ≃+* S) : IsMulDedekindHasseNorm (φ ∘ σ) :=
  ⟨hφ.toIsDedekindHasseFunction.comp_ringEquiv σ,
    by simp only [Function.comp_apply, _root_.map_one, hφ.map_one],
    fun a b ↦ by simp only [Function.comp_apply, _root_.map_mul, hφ.map_mul]⟩

/-- Precomposing $\varphi : S \to \mathbb{N}$ with a ring isomorphism $\sigma : R \simeq_{+\star}
S$ yields a multiplicative Dedekind–Hasse norm on $R$ if and only if $\varphi$ is a multiplicative
Dedekind–Hasse norm on $S$. -/
theorem isMulDedekindHasseNorm_comp_ringEquiv_iff (σ : R ≃+* S) {φ : S → ℕ} :
    IsMulDedekindHasseNorm (φ ∘ σ) ↔ IsMulDedekindHasseNorm φ := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.comp_ringEquiv σ⟩
  have hfun : (φ ∘ σ) ∘ σ.symm = φ := by ext x; simp
  exact hfun ▸ h.comp_ringEquiv σ.symm

/-- Post-composing a Dedekind–Hasse function $\varphi : R \to \mathbb{N}$ with a strictly monotone
function $g : \mathbb{N} \to \mathbb{N}$ satisfying $g(0) = 0$ yields a Dedekind–Hasse function on
$R$. -/
theorem IsDedekindHasseFunction.strictMono_comp {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {g : ℕ → ℕ} (hg0 : g 0 = 0) (hg : StrictMono g) : IsDedekindHasseFunction (g ∘ φ) := by
  refine ⟨fun a ↦ ?_, fun a b hb ↦ ?_⟩
  · simp only [Function.comp_apply]
    exact ⟨fun h ↦ (hφ.eq_zero_iff a).mp (hg.injective (h.trans hg0.symm)),
      fun h ↦ by rw [h, hφ.map_zero, hg0]⟩
  · rcases hφ.dvd_or_exists_lt a hb with hdvd | ⟨s, t, hpos, hlt⟩
    · exact Or.inl hdvd
    · exact Or.inr ⟨s, t, hg0 ▸ hg hpos, hg hlt⟩

/-- Raising a Dedekind–Hasse function $\varphi : R \to \mathbb{N}$ to any positive power $k > 0$
yields a Dedekind–Hasse function on $R$. -/
theorem IsDedekindHasseFunction.pow {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ) {k : ℕ}
    (hk : 0 < k) : IsDedekindHasseFunction (fun a ↦ φ a ^ k) :=
  hφ.strictMono_comp (by simp [hk.ne']) (Nat.pow_left_strictMono hk.ne')

/-- Raising a multiplicative Dedekind–Hasse norm $\varphi : R \to \mathbb{N}$ to any positive power
$k > 0$ yields a multiplicative Dedekind–Hasse norm on $R$. -/
theorem IsMulDedekindHasseNorm.pow {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) {k : ℕ}
    (hk : 0 < k) : IsMulDedekindHasseNorm (fun a ↦ φ a ^ k) :=
  ⟨hφ.toIsDedekindHasseFunction.pow hk,
    by simp only [hφ.map_one, one_pow],
    fun a b ↦ by simp only [hφ.map_mul, mul_pow]⟩

end Permanence

section Units

variable {R : Type*} [CommRing R]

/-- Any multiplicative map $\varphi : R \to \mathbb{N}$ satisfying $\varphi(1) = 1$ sends every
unit $u \in R^\times$ to $1$. -/
theorem apply_eq_one_of_isUnit {φ : R → ℕ} (h1 : φ 1 = 1) (hmul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {u : R} (hu : IsUnit u) : φ u = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hprod : φ u * φ v = 1 := by rw [← hmul, hv, h1]
  exact Nat.eq_one_of_mul_eq_one_right hprod

/-- If $\varphi : R \to \mathbb{N}$ is a Dedekind–Hasse function on $R$, any element $u \in R$ with
$\varphi(u) = 1$ is a unit of $R$. -/
theorem IsDedekindHasseFunction.isUnit_of_eq_one {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    {u : R} (hu : φ u = 1) : IsUnit u := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, hφ.map_zero] at hu; exact zero_ne_one hu
  rcases hφ.dvd_or_exists_lt 1 hu0 with hdvd | ⟨s, t, hpos, hlt⟩
  · exact isUnit_of_dvd_one hdvd
  · rw [hu] at hlt; omega

/-- For a Dedekind–Hasse function $\varphi : R \to \mathbb{N}$ satisfying $\varphi(1) = 1$ and
$\varphi(a b) = \varphi(a)\varphi(b)$, an element $u \in R$ is a unit if and only if
$\varphi(u) = 1$. -/
theorem IsDedekindHasseFunction.isUnit_iff_eq_one {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ)
    (h1 : φ 1 = 1) (hmul : ∀ a b : R, φ (a * b) = φ a * φ b) {u : R} :
    IsUnit u ↔ φ u = 1 :=
  ⟨apply_eq_one_of_isUnit h1 hmul, hφ.isUnit_of_eq_one⟩

/-- Every multiplicative Dedekind–Hasse norm evaluates to $1$ on units of $R$. -/
theorem IsMulDedekindHasseNorm.eq_one_of_isUnit {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ)
    {u : R} (hu : IsUnit u) : φ u = 1 :=
  apply_eq_one_of_isUnit hφ.map_one hφ.map_mul hu

/-- Unit characterization for a multiplicative Dedekind–Hasse norm $\varphi : R \to \mathbb{N}$:
$u \in R^\times \iff \varphi(u) = 1$. -/
theorem IsMulDedekindHasseNorm.isUnit_iff {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) {u : R} :
    IsUnit u ↔ φ u = 1 :=
  hφ.toIsDedekindHasseFunction.isUnit_iff_eq_one hφ.map_one hφ.map_mul

end Units

end Ring

namespace RingEquiv

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Isomorphic commutative rings simultaneously admit or fail a Dedekind–Hasse function. -/
theorem exists_isDedekindHasseFunction_iff (σ : R ≃+* S) :
    (∃ φ : R → ℕ, Ring.IsDedekindHasseFunction φ) ↔
      ∃ ψ : S → ℕ, Ring.IsDedekindHasseFunction ψ :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ σ.symm, hφ.comp_ringEquiv σ.symm⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ σ, hψ.comp_ringEquiv σ⟩⟩

/-- Isomorphic commutative rings simultaneously admit or fail to admit a multiplicative
Dedekind–Hasse norm. -/
theorem exists_isMulDedekindHasseNorm_iff (σ : R ≃+* S) :
    (∃ φ : R → ℕ, Ring.IsMulDedekindHasseNorm φ) ↔
      ∃ ψ : S → ℕ, Ring.IsMulDedekindHasseNorm ψ :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ σ.symm, hφ.comp_ringEquiv σ.symm⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ σ, hψ.comp_ringEquiv σ⟩⟩

end RingEquiv

namespace Ring

section Sufficiency

variable {R : Type*} [CommRing R]

/-- **Dedekind–Hasse Principal Ideal Criterion (Sufficiency)**: every commutative ring $R$
admitting a Dedekind–Hasse function $\varphi : R \to \mathbb{N}$ is a principal ideal ring. -/
theorem IsDedekindHasseFunction.isPrincipalIdealRing {φ : R → ℕ} (hφ : IsDedekindHasseFunction φ) :
    IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x₀, hx₀I, hx₀ne⟩ := hI
    have hne : {n : ℕ | ∃ b ∈ I, b ≠ 0 ∧ φ b = n}.Nonempty := ⟨φ x₀, x₀, hx₀I, hx₀ne, rfl⟩
    obtain ⟨b, hbI, hbne, hφb⟩ := Nat.sInf_mem hne
    have hle_b : Submodule.span R ({b} : Set R) ≤ I :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbI)
    refine ⟨b, le_antisymm (fun a ha ↦ ?_) hle_b⟩
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    by_contra hndvd
    obtain ⟨s, t, hpos, hlt⟩ := hφ.exists_lt_of_not_dvd hbne hndvd
    have hcI : s * a + t * b ∈ I := I.add_mem (I.mul_mem_left s ha) (I.mul_mem_left t hbI)
    have hc0 : s * a + t * b ≠ 0 := hφ.pos_iff_ne_zero.mp hpos
    have hle : φ b ≤ φ (s * a + t * b) :=
      hφb.trans_le (Nat.sInf_le ⟨s * a + t * b, hcI, hc0, rfl⟩)
    exact not_lt_of_ge hle hlt
  · push Not at hI
    refine ⟨0, ?_⟩
    rw [Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.mpr rfl]
    exact eq_bot_iff.mpr fun a ha ↦ hI a ha

/-- A commutative ring admitting a Dedekind–Hasse function $\varphi$ satisfying
$\varphi(a b) = \varphi(a)\varphi(b)$ has no nonzero zero divisors. -/
theorem IsDedekindHasseFunction.noZeroDivisors_of_map_mul {φ : R → ℕ}
    (hφ : IsDedekindHasseFunction φ) (hmul : ∀ a b : R, φ (a * b) = φ a * φ b) :
    NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h0 : φ a * φ b = 0 := by rw [← hmul, hab, hφ.map_zero]
    exact (mul_eq_zero.mp h0).imp (hφ.eq_zero_iff a).mp (hφ.eq_zero_iff b).mp

/-- Every nontrivial commutative ring admitting a Dedekind–Hasse function satisfying
$\varphi(a b) = \varphi(a)\varphi(b)$ is an integral domain. -/
theorem IsDedekindHasseFunction.isDomain_of_map_mul [Nontrivial R] {φ : R → ℕ}
    (hφ : IsDedekindHasseFunction φ) (hmul : ∀ a b : R, φ (a * b) = φ a * φ b) : IsDomain R :=
  have := hφ.noZeroDivisors_of_map_mul hmul
  NoZeroDivisors.to_isDomain R

/-- Every commutative ring admitting a multiplicative Dedekind–Hasse norm is nontrivial, since
$\varphi(0) = 0 \ne 1 = \varphi(1)$. -/
theorem IsMulDedekindHasseNorm.nontrivial {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) :
    Nontrivial R :=
  ⟨⟨1, 0, fun h10 ↦ by
    have h := congrArg φ h10
    rw [hφ.map_one, hφ.map_zero] at h
    exact one_ne_zero h⟩⟩

/-- Every commutative ring admitting a multiplicative Dedekind–Hasse norm has no zero divisors. -/
theorem IsMulDedekindHasseNorm.noZeroDivisors {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) :
    NoZeroDivisors R :=
  hφ.toIsDedekindHasseFunction.noZeroDivisors_of_map_mul hφ.map_mul

/-- Every commutative ring admitting a multiplicative Dedekind–Hasse norm is an integral domain. -/
theorem IsMulDedekindHasseNorm.isDomain {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) : IsDomain R :=
  have := hφ.nontrivial
  have := hφ.noZeroDivisors
  NoZeroDivisors.to_isDomain R

/-- Every commutative ring admitting a multiplicative Dedekind–Hasse norm is a principal ideal
ring. -/
theorem IsMulDedekindHasseNorm.isPrincipalIdealRing {φ : R → ℕ} (hφ : IsMulDedekindHasseNorm φ) :
    IsPrincipalIdealRing R :=
  hφ.toIsDedekindHasseFunction.isPrincipalIdealRing

end Sufficiency

end Ring

namespace UniqueFactorizationMonoid

section FactorPowNorm

/-- Multiplicative factor-length norm on a unique factorization monoid with zero $R$, defined by
$\varphi(0) = 0$ and $\varphi(a) = 2^{\ell(a)}$ for $a \ne 0$, where $\ell(a)$ is the number of
irreducible factors of $a$ counted with multiplicity. -/
noncomputable def factorPowNorm (R : Type*) [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (a : R) : ℕ := by
  classical exact if a = 0 then 0 else 2 ^ (UniqueFactorizationMonoid.factors a).card

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- Definitional equality for `UniqueFactorizationMonoid.factorPowNorm`. -/
lemma factorPowNorm_def (a : R) :
    factorPowNorm R a =
      by classical exact if a = 0 then 0 else 2 ^ (UniqueFactorizationMonoid.factors a).card :=
  rfl

/-- `UniqueFactorizationMonoid.factorPowNorm` vanishes at $0$. -/
@[simp, grind =]
theorem factorPowNorm_zero : factorPowNorm R (0 : R) = 0 := by simp [factorPowNorm_def]

/-- Evaluation of `UniqueFactorizationMonoid.factorPowNorm` away from zero. -/
theorem factorPowNorm_of_ne_zero {a : R} (ha : a ≠ 0) :
    factorPowNorm R a = 2 ^ (UniqueFactorizationMonoid.factors a).card := by
  simp [factorPowNorm_def, ha]

/-- `UniqueFactorizationMonoid.factorPowNorm` vanishes on $a \in R$ if and only if $a = 0$. -/
@[simp, grind =]
theorem factorPowNorm_eq_zero_iff {a : R} : factorPowNorm R a = 0 ↔ a = 0 := by
  classical
  rw [factorPowNorm_def]
  split_ifs with h
  · simp [h]
  · exact ⟨fun h0 ↦ absurd h0 (by positivity), fun ha ↦ (h ha).elim⟩

/-- On a nontrivial unique factorization monoid with zero $R$, `factorPowNorm R 1 = 1`. -/
@[simp]
theorem factorPowNorm_one [Nontrivial R] : factorPowNorm R (1 : R) = 1 := by
  rw [factorPowNorm_of_ne_zero one_ne_zero,
    (UniqueFactorizationMonoid.factors_eq_zero one_ne_zero).mpr isUnit_one, Multiset.card_zero,
    pow_zero]

/-- Complete multiplicativity of `UniqueFactorizationMonoid.factorPowNorm` on a unique
factorization monoid with zero without zero divisors. -/
theorem factorPowNorm_mul [NoZeroDivisors R] (a b : R) :
    factorPowNorm R (a * b) = factorPowNorm R a * factorPowNorm R b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [factorPowNorm_of_ne_zero (mul_ne_zero ha hb), factorPowNorm_of_ne_zero ha,
    factorPowNorm_of_ne_zero hb,
    Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul ha hb),
    Multiset.card_add, pow_add]

/-- Every nonzero non-unit in a UFM has `factorPowNorm` strictly greater than $1$. -/
theorem one_lt_factorPowNorm_of_ne_zero_of_not_isUnit {c : R} (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) :
    1 < factorPowNorm R c := by
  rw [factorPowNorm_of_ne_zero hc0]
  have hfac : UniqueFactorizationMonoid.factors c ≠ 0 :=
    mt (UniqueFactorizationMonoid.factors_eq_zero hc0).mp hcu
  exact Nat.one_lt_two_pow (Multiset.card_pos.mpr hfac).ne'

end FactorPowNorm

end UniqueFactorizationMonoid

namespace Ring

section PIDCharacterization

/-- General multiplicative Dedekind–Hasse criterion on a principal ideal domain: any multiplicative
map $\varphi : R \to \mathbb{N}$ vanishing only at $0$, sending $1 \mapsto 1$, and satisfying
$\varphi(c) > 1$ for every nonzero non-unit $c \in R$ is a multiplicative Dedekind–Hasse norm. -/
theorem isMulDedekindHasseNorm_of_one_lt_of_not_isUnit {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {φ : R → ℕ} (h0 : ∀ a : R, φ a = 0 ↔ a = 0) (h1 : φ 1 = 1)
    (hmul : ∀ a b : R, φ (a * b) = φ a * φ b)
    (hgt : ∀ c : R, c ≠ 0 → ¬ IsUnit c → 1 < φ c) : IsMulDedekindHasseNorm φ := by
  refine ⟨⟨h0, fun a b hb ↦ ?_⟩, h1, hmul⟩
  by_cases hdvd : b ∣ a
  · exact Or.inl hdvd
  · obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))
    rw [Ideal.submodule_span_eq] at hd
    have ha_mem : a ∈ Ideal.span ({d} : Set R) := hd ▸ Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span ({d} : Set R) := hd ▸ Ideal.subset_span (by simp)
    have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := hd.symm ▸ Ideal.subset_span (by simp)
    have hda : d ∣ a := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb_mem
    have hdc0 : d ≠ 0 ∧ c ≠ 0 := mul_ne_zero_iff.mp hb
    have hcu : ¬ IsUnit c := fun ⟨u, hu⟩ ↦
      hdvd (hu ▸ dvd_trans ⟨↑u⁻¹, by simp [mul_assoc]⟩ hda)
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hd_mem
    have hd_pos : 0 < φ d := Nat.pos_of_ne_zero ((h0 d).not.mpr hdc0.1)
    refine Or.inr ⟨s, t, ?_, ?_⟩
    · rwa [hst]
    · rw [hst, hmul]; exact lt_mul_of_one_lt_right hd_pos (hgt c hdc0.2 hcu)

/-- On any principal ideal domain $R$, `UniqueFactorizationMonoid.factorPowNorm R` is a
multiplicative Dedekind–Hasse norm. -/
theorem isMulDedekindHasseNorm_factorPowNorm (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    IsMulDedekindHasseNorm (UniqueFactorizationMonoid.factorPowNorm R) :=
  isMulDedekindHasseNorm_of_one_lt_of_not_isUnit
    (fun _ ↦ UniqueFactorizationMonoid.factorPowNorm_eq_zero_iff)
    UniqueFactorizationMonoid.factorPowNorm_one UniqueFactorizationMonoid.factorPowNorm_mul
    fun _ ↦ UniqueFactorizationMonoid.one_lt_factorPowNorm_of_ne_zero_of_not_isUnit

/-- A commutative ring $R$ admits a multiplicative Dedekind–Hasse norm if and only if $R$ is a
principal ideal domain (`IsDomain R ∧ IsPrincipalIdealRing R`). -/
theorem exists_isMulDedekindHasseNorm_iff_isDomain_and_isPrincipalIdealRing {R : Type*}
    [CommRing R] :
    (∃ φ : R → ℕ, IsMulDedekindHasseNorm φ) ↔ IsDomain R ∧ IsPrincipalIdealRing R :=
  ⟨fun ⟨_, hφ⟩ ↦ ⟨hφ.isDomain, hφ.isPrincipalIdealRing⟩,
    fun ⟨_, _⟩ ↦ ⟨UniqueFactorizationMonoid.factorPowNorm R,
      isMulDedekindHasseNorm_factorPowNorm R⟩⟩

/-- On an integral domain $R$, the following three conditions are equivalent:
1. $R$ is a principal ideal domain (`IsPrincipalIdealRing R`);
2. $R$ admits a multiplicative Dedekind–Hasse norm;
3. $R$ admits a Dedekind–Hasse function. -/
theorem tfae_isPrincipalIdealRing_isDedekindHasse (R : Type*) [CommRing R] [IsDomain R] :
    [IsPrincipalIdealRing R,
      ∃ φ : R → ℕ, IsMulDedekindHasseNorm φ,
      ∃ φ : R → ℕ, IsDedekindHasseFunction φ].TFAE := by
  tfae_have 1 → 2 := fun _ ↦
    ⟨UniqueFactorizationMonoid.factorPowNorm R, isMulDedekindHasseNorm_factorPowNorm R⟩
  tfae_have 2 → 3 := fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.toIsDedekindHasseFunction⟩
  tfae_have 3 → 1 := fun ⟨_, hφ⟩ ↦ hφ.isPrincipalIdealRing
  tfae_finish

/-- An integral domain $R$ is a principal ideal domain if and only if it admits a multiplicative
Dedekind–Hasse norm. -/
theorem isPrincipalIdealRing_iff_exists_isMulDedekindHasseNorm {R : Type*} [CommRing R]
    [IsDomain R] :
    IsPrincipalIdealRing R ↔ ∃ φ : R → ℕ, IsMulDedekindHasseNorm φ :=
  (tfae_isPrincipalIdealRing_isDedekindHasse R).out 1 2

/-- An integral domain $R$ is a principal ideal domain if and only if it admits a Dedekind–Hasse
function. -/
theorem isPrincipalIdealRing_iff_exists_isDedekindHasseFunction {R : Type*} [CommRing R]
    [IsDomain R] :
    IsPrincipalIdealRing R ↔ ∃ φ : R → ℕ, IsDedekindHasseFunction φ :=
  (tfae_isPrincipalIdealRing_isDedekindHasse R).out 1 3

/-- On an integral domain $R$, admitting a multiplicative Dedekind–Hasse norm is equivalent to
admitting a Dedekind–Hasse function. -/
theorem exists_isMulDedekindHasseNorm_iff_exists_isDedekindHasseFunction {R : Type*} [CommRing R]
    [IsDomain R] :
    (∃ φ : R → ℕ, IsMulDedekindHasseNorm φ) ↔ ∃ φ : R → ℕ, IsDedekindHasseFunction φ :=
  (tfae_isPrincipalIdealRing_isDedekindHasse R).out 2 3

end PIDCharacterization

end Ring

namespace IsDedekindDomain

/-- **Dedekind–Hasse Equivalence on Dedekind Domains**: for a Dedekind domain $R$, the following
three conditions are equivalent:
1. $R$ is a principal ideal domain (`IsPrincipalIdealRing R`);
2. $R$ admits a multiplicative Dedekind–Hasse norm;
3. $R$ admits a Dedekind–Hasse function. -/
theorem tfae_isPrincipalIdealRing_isDedekindHasse (R : Type*) [CommRing R]
    [IsDedekindDomain R] :
    [IsPrincipalIdealRing R,
      ∃ φ : R → ℕ, Ring.IsMulDedekindHasseNorm φ,
      ∃ φ : R → ℕ, Ring.IsDedekindHasseFunction φ].TFAE :=
  Ring.tfae_isPrincipalIdealRing_isDedekindHasse R

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A Dedekind domain $R$ is a principal ideal domain if and only if it admits a multiplicative
Dedekind–Hasse norm. -/
theorem isPrincipalIdealRing_iff_exists_isMulDedekindHasseNorm :
    IsPrincipalIdealRing R ↔ ∃ φ : R → ℕ, Ring.IsMulDedekindHasseNorm φ :=
  Ring.isPrincipalIdealRing_iff_exists_isMulDedekindHasseNorm

/-- A Dedekind domain $R$ is a principal ideal domain if and only if it admits a Dedekind–Hasse
function. -/
theorem isPrincipalIdealRing_iff_exists_isDedekindHasseFunction :
    IsPrincipalIdealRing R ↔ ∃ φ : R → ℕ, Ring.IsDedekindHasseFunction φ :=
  Ring.isPrincipalIdealRing_iff_exists_isDedekindHasseFunction

/-- On a Dedekind domain $R$, admitting a multiplicative Dedekind–Hasse norm is equivalent to
admitting a Dedekind–Hasse function. -/
theorem exists_isMulDedekindHasseNorm_iff_exists_isDedekindHasseFunction :
    (∃ φ : R → ℕ, Ring.IsMulDedekindHasseNorm φ) ↔ ∃ φ : R → ℕ, Ring.IsDedekindHasseFunction φ :=
  Ring.exists_isMulDedekindHasseNorm_iff_exists_isDedekindHasseFunction

end IsDedekindDomain

namespace NumberField

section CanonicalNorm

variable {K : Type*} [Field K] [NumberField K]

private lemma natAbs_norm_eq_one_iff_isUnit {α : 𝓞 K} :
    (Algebra.norm ℤ α).natAbs = 1 ↔ IsUnit α := by
  refine ⟨fun h1 ↦ ?_,
    Ring.apply_eq_one_of_isUnit (φ := fun x : 𝓞 K ↦ (Algebra.norm ℤ x).natAbs)
      (by rw [map_one, Int.natAbs_one]) (fun a b ↦ by rw [map_mul, Int.natAbs_mul])⟩
  have hdvd := NumberField.RingOfIntegers.dvd_natAbs_norm α
  rw [h1, Nat.cast_one] at hdvd
  exact isUnit_of_dvd_one hdvd

private lemma one_lt_natAbs_norm_of_ne_zero_of_not_isUnit {γ : 𝓞 K} (hγ0 : γ ≠ 0)
    (hγu : ¬ IsUnit γ) : 1 < (Algebra.norm ℤ γ).natAbs := by
  have hpos : 0 < (Algebra.norm ℤ γ).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hγ0)
  have hne1 : (Algebra.norm ℤ γ).natAbs ≠ 1 := mt natAbs_norm_eq_one_iff_isUnit.mp hγu
  omega

variable (K) in
/-- **Canonical Norm Dedekind–Hasse Criterion on Rings of Integers**: for any number field $K$, the
following four conditions are equivalent:
1. the absolute integer norm $\alpha \mapsto \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha)
   \rvert$ is a multiplicative Dedekind–Hasse norm on $\mathcal{O}_K$;
2. the absolute integer norm is a Dedekind–Hasse function on $\mathcal{O}_K$;
3. the class number $h_K$ equals $1$;
4. $\mathcal{O}_K$ is a principal ideal domain (`IsPrincipalIdealRing (𝓞 K)`). -/
theorem tfae_isMulDedekindHasseNorm_natAbs_norm :
    [Ring.IsMulDedekindHasseNorm (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs),
      Ring.IsDedekindHasseFunction (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs),
      NumberField.classNumber K = 1,
      IsPrincipalIdealRing (𝓞 K)].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.toIsDedekindHasseFunction
  tfae_have 2 → 4 := fun h ↦ h.isPrincipalIdealRing
  tfae_have 4 ↔ 3 := NumberField.classNumber_eq_one_iff.symm
  tfae_have 4 → 1 := fun _ ↦
    Ring.isMulDedekindHasseNorm_of_one_lt_of_not_isUnit
      (fun _ ↦ Int.natAbs_eq_zero.trans Algebra.norm_eq_zero_iff)
      (by rw [map_one, Int.natAbs_one])
      (fun α β ↦ by rw [map_mul, Int.natAbs_mul])
      fun _ ↦ one_lt_natAbs_norm_of_ne_zero_of_not_isUnit
  tfae_finish

/-- On the ring of integers $\mathcal{O}_K$ of a number field $K$, the absolute norm
$\alpha \mapsto \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha) \rvert$ is a multiplicative
Dedekind–Hasse norm if and only if $h_K = 1$. -/
theorem isMulDedekindHasseNorm_natAbs_norm_iff_classNumber_eq_one :
    Ring.IsMulDedekindHasseNorm (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) ↔
      NumberField.classNumber K = 1 :=
  (tfae_isMulDedekindHasseNorm_natAbs_norm K).out 1 3

/-- On the ring of integers $\mathcal{O}_K$ of a number field $K$, the absolute norm
$\alpha \mapsto \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha) \rvert$ is a multiplicative
Dedekind–Hasse norm if and only if $\mathcal{O}_K$ is a principal ideal domain. -/
theorem isMulDedekindHasseNorm_natAbs_norm_iff_isPrincipalIdealRing :
    Ring.IsMulDedekindHasseNorm (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) ↔
      IsPrincipalIdealRing (𝓞 K) :=
  (tfae_isMulDedekindHasseNorm_natAbs_norm K).out 1 4

/-- On the ring of integers $\mathcal{O}_K$ of a number field $K$, the absolute norm
$\alpha \mapsto \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha) \rvert$ is a Dedekind–Hasse
function if and only if $h_K = 1$. -/
theorem isDedekindHasseFunction_natAbs_norm_iff_classNumber_eq_one :
    Ring.IsDedekindHasseFunction (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) ↔
      NumberField.classNumber K = 1 :=
  (tfae_isMulDedekindHasseNorm_natAbs_norm K).out 2 3

/-- On the ring of integers $\mathcal{O}_K$ of a number field $K$, the absolute norm
$\alpha \mapsto \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha) \rvert$ is a Dedekind–Hasse
function if and only if $\mathcal{O}_K$ is a principal ideal domain. -/
theorem isDedekindHasseFunction_natAbs_norm_iff_isPrincipalIdealRing :
    Ring.IsDedekindHasseFunction (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) ↔
      IsPrincipalIdealRing (𝓞 K) :=
  (tfae_isMulDedekindHasseNorm_natAbs_norm K).out 2 4

end CanonicalNorm

end NumberField

namespace EuclideanDomain

section MotzkinObstruction

variable {R : Type*} [CommRing R]

/-- On a nontrivial commutative ring $R$, the first Motzkin stage `motzkinSet R 1` equals the whole
ring if and only if $R$ is a field. -/
theorem motzkinSet_one_eq_univ_iff_isField [Nontrivial R] :
    motzkinSet R 1 = Set.univ ↔ IsField R := by
  constructor
  · intro huniv
    refine { exists_pair_ne := exists_pair_ne R, mul_comm := mul_comm, mul_inv_cancel := ?_ }
    intro a ha
    have hmem : a ∈ motzkinSet R 1 := huniv ▸ Set.mem_univ a
    exact isUnit_iff_exists_inv.mp ((mem_motzkinSet_one_iff_isUnit ha).mp hmem)
  · intro hf
    refine Set.eq_univ_iff_forall.mpr fun a ↦ mem_motzkinSet_one_iff.mpr ?_
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel ha))

/-- **Motzkin's Universal Side-Divisor Lemma**: if $R$ is a nontrivial commutative ring that is not
a field and admits a Euclidean function, then there exists an element
$b \in \mathrm{motzkinSet}\, R\, 2 \setminus \mathrm{motzkinSet}\, R\, 1$ (a nonzero non-unit modulo
which every element of $R$ is congruent to $0$ or a unit). -/
theorem exists_mem_motzkinSet_two_not_mem_one_of_not_isField [Nontrivial R] (hnf : ¬ IsField R)
    (heuc : ∃ f : R → ℕ, IsEuclideanFunction f) :
    ∃ b : R, b ∈ motzkinSet R 2 ∧ b ∉ motzkinSet R 1 := by
  by_contra hnone
  push Not at hnone
  have hsub : ∀ n : ℕ, motzkinSet R n ⊆ motzkinSet R 1 := by
    intro n
    induction n with
    | zero => exact motzkinSet_mono R (Nat.zero_le 1)
    | succ m ih =>
      intro b hb
      rw [mem_motzkinSet_succ_iff] at hb
      have hb2 : b ∈ motzkinSet R 2 := by
        rw [mem_motzkinSet_succ_iff]
        rcases hb with rfl | hdiv
        · exact Or.inl rfl
        · exact Or.inr fun a ↦ let ⟨q, r, hr, ha⟩ := hdiv a; ⟨q, r, ih hr, ha⟩
      exact hnone b hb2
  have hall := exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet.mp heuc
  have huniv : motzkinSet R 1 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ let ⟨n, hn⟩ := hall x; hsub n hn
  exact hnf (motzkinSet_one_eq_univ_iff_isField.mp huniv)

/-- If $b \ne 0$ lies in `motzkinSet R 2` and $R^\times$ is finite, every residue class in
$R / (b)$ is represented by $0$ or a unit of $R$, so $\lvert R / (b) \rvert \le \lvert R^\times
\rvert + 1$. -/
theorem natCard_quotient_span_le_succ_card_units_of_mem_motzkinSet_two [Finite Rˣ] {b : R}
    (hb2 : b ∈ motzkinSet R 2) (hb0 : b ≠ 0) :
    Nat.card (R ⧸ Ideal.span ({b} : Set R)) ≤ Nat.card Rˣ + 1 := by
  let π : R →+* R ⧸ Ideal.span ({b} : Set R) := Ideal.Quotient.mk (Ideal.span ({b} : Set R))
  let cover : Option Rˣ → R ⧸ Ideal.span ({b} : Set R) := fun o ↦
    match o with
    | none => 0
    | some u => π (u : R)
  have hsurj : Function.Surjective cover := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, r, hr1, ha⟩ := (mem_motzkinSet_succ_iff.mp hb2).resolve_left hb0 a
    have hπb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b)
    have hπa : π a = π r := by rw [ha, map_add, map_mul, hπb, mul_zero, zero_add]
    rcases mem_motzkinSet_one_iff.mp hr1 with rfl | ⟨u, rfl⟩
    · exact ⟨none, (map_zero π).symm.trans hπa.symm⟩
    · exact ⟨some u, hπa.symm⟩
  have hcard : Nat.card (Option Rˣ) = Nat.card Rˣ + 1 := by
    let _ := Fintype.ofFinite Rˣ
    simp [Nat.card_eq_fintype_card]
  exact hcard ▸ Nat.card_le_card_of_surjective cover hsurj

end MotzkinObstruction

end EuclideanDomain

namespace NumberField

/-- If the ring of integers $\mathcal{O}_K$ of a number field $K$ has finitely many units and
admits a Euclidean function, then $\mathcal{O}_K$ contains a nonzero non-unit $b$ satisfying
$2 \le \lvert \mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(b) \rvert \le \lvert \mathcal{O}_K^\times
\rvert + 1$. -/
theorem exists_natAbs_norm_le_succ_card_units_of_exists_isEuclideanFunction {K : Type*} [Field K]
    [NumberField K] [Finite (𝓞 K)ˣ]
    (heuc : ∃ f : 𝓞 K → ℕ, EuclideanDomain.IsEuclideanFunction f) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ ¬ IsUnit b ∧ 2 ≤ (Algebra.norm ℤ b).natAbs ∧
      (Algebra.norm ℤ b).natAbs ≤ Nat.card (𝓞 K)ˣ + 1 := by
  obtain ⟨b, hb2, hb1⟩ :=
    EuclideanDomain.exists_mem_motzkinSet_two_not_mem_one_of_not_isField
      (RingOfIntegers.not_isField K) heuc
  rw [EuclideanDomain.mem_motzkinSet_one_iff, not_or] at hb1
  obtain ⟨hb0, hbu⟩ := hb1
  have hgt : 1 < (Algebra.norm ℤ b).natAbs := one_lt_natAbs_norm_of_ne_zero_of_not_isUnit hb0 hbu
  have hnorm_card : (Algebra.norm ℤ b).natAbs = Nat.card (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) := by
    rw [← Ideal.absNorm_span_singleton b,
      Ideal.absNorm_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp hb0), Submodule.cardQuot_apply]
  refine ⟨b, hb0, hbu, hgt, hnorm_card ▸ ?_⟩
  exact EuclideanDomain.natCard_quotient_span_le_succ_card_units_of_mem_motzkinSet_two hb2 hb0

end NumberField

namespace QuadraticAlgebra

/-- `-19` is not a square in `ℤ`. -/
scoped instance instFactNotIsSquareNegNineteenInt : Fact (¬ IsSquare (-19 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- `-19` is not a square in `ℚ`, making `QuadraticAlgebra ℚ (-19) 0` a number field. -/
scoped instance instFactNotIsSquareNegNineteenRat : Fact (¬ IsSquare (-19 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- `-5` is not a square in `ℚ`, making `QuadraticAlgebra ℚ (-5) 0` a number field. -/
scoped instance instFactNotIsSquareNegFiveRat : Fact (¬ IsSquare (-5 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- The field discriminant of $\mathbb{Q}(\sqrt{-19})$ (`QuadraticAlgebra ℚ (-19) 0`) is $-19$. -/
theorem discr_neg_nineteen : NumberField.discr (QuadraticAlgebra ℚ (-19) 0) = -19 := by
  have hsf : Squarefree (-19 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  exact discr_eq_of_mod_four_eq_one (d := -19) hsf (by decide)

/-- The class number of $\mathbb{Q}(\sqrt{-19})$ (`QuadraticAlgebra ℚ (-19) 0`) is $1$. -/
theorem classNumber_neg_nineteen : NumberField.classNumber (QuadraticAlgebra ℚ (-19) 0) = 1 :=
  TauCeti.classNumber_eq_one_of_mem_heegnerNumbers (d := 19) (by simp)

/-- The ring of integers $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_ringOfIntegers_neg_nineteen :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)) :=
  NumberField.classNumber_eq_one_iff.mp classNumber_neg_nineteen

/-- On $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$, the absolute integer norm
$\alpha \mapsto \lvert \mathrm{N}(\alpha) \rvert$ is a multiplicative Dedekind–Hasse norm. -/
theorem isMulDedekindHasseNorm_norm_neg_nineteen :
    Ring.IsMulDedekindHasseNorm
      (fun α : 𝓞 (QuadraticAlgebra ℚ (-19) 0) ↦ (Algebra.norm ℤ α).natAbs) :=
  NumberField.isMulDedekindHasseNorm_natAbs_norm_iff_classNumber_eq_one.mpr
    classNumber_neg_nineteen

private lemma sq_add_nineteen_mul_sq_ne {A B k : ℤ} (hk : k = 8 ∨ k = 12) :
    A ^ 2 + 19 * B ^ 2 ≠ k := by
  intro h
  have hB : B = 0 := by rcases hk with rfl | rfl <;> nlinarith [sq_nonneg A, sq_nonneg B]
  rw [hB] at h
  have hlo : -3 ≤ A := by rcases hk with rfl | rfl <;> nlinarith
  have hhi : A ≤ 3 := by rcases hk with rfl | rfl <;> nlinarith
  interval_cases A <;> omega

/-- No algebraic integer in $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ has absolute norm $2$ or $3$,
since $4\,\mathrm{N}(\alpha) = A^2 + 19 B^2$ omits $8$ and $12$ for all $A, B \in \mathbb{Z}$. -/
theorem natAbs_norm_ne_two_and_ne_three_neg_nineteen (α : 𝓞 (QuadraticAlgebra ℚ (-19) 0)) :
    (Algebra.norm ℤ α).natAbs ≠ 2 ∧ (Algebra.norm ℤ α).natAbs ≠ 3 := by
  have hsf : Squarefree (-19 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  obtain ⟨A, B, hAB⟩ := NumberField.exists_sq_sub_mul_sq_eq_four_mul_norm
    (minpoly_integralSqrt_omega (d := -19)) (adjoin_integralSqrt_omega (d := -19)) hsf α
  change A ^ 2 - -19 * B ^ 2 = 4 * Algebra.norm ℤ α at hAB
  have hAB' : A ^ 2 + 19 * B ^ 2 = 4 * Algebra.norm ℤ α := by omega
  have hn : 0 ≤ Algebra.norm ℤ α := by
    have h4 : 0 ≤ 4 * Algebra.norm ℤ α := by rw [← hAB']; positivity
    omega
  have hnat : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg hn
  exact ⟨fun h2 ↦ sq_add_nineteen_mul_sq_ne (A := A) (B := B) (Or.inl rfl) (by omega),
    fun h3 ↦ sq_add_nineteen_mul_sq_ne (A := A) (B := B) (Or.inr rfl) (by omega)⟩

/-- **Non-Euclideanity of $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$**: although
$\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a principal ideal domain whose absolute norm is a
multiplicative Dedekind–Hasse norm, it admits no Euclidean function
$f : \mathcal{O}_{\mathbb{Q}(\sqrt{-19})} \to \mathbb{N}$ whatsoever. -/
theorem not_exists_isEuclideanFunction_neg_nineteen :
    ¬ ∃ f : 𝓞 (QuadraticAlgebra ℚ (-19) 0) → ℕ, EuclideanDomain.IsEuclideanFunction f := by
  intro heuc
  have htc : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-19) 0) :=
    isTotallyComplex_iff.mpr (by norm_num)
  have hfr : Module.finrank ℚ (QuadraticAlgebra ℚ (-19) 0) = 2 :=
    NumberField.finrank_rat_eq_two (minpoly_integralSqrt_omega (d := -19))
      (adjoin_integralSqrt_omega (d := -19))
  have hcard : Nat.card (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ = 2 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hfr, discr_neg_nineteen]
    decide
  have hfin : Finite (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  obtain ⟨b, -, -, hge2, hle⟩ :=
    NumberField.exists_natAbs_norm_le_succ_card_units_of_exists_isEuclideanFunction heuc
  rw [hcard] at hle
  obtain ⟨hne2, hne3⟩ := natAbs_norm_ne_two_and_ne_three_neg_nineteen b
  omega

/-- **Negative Dedekind–Hasse Witness on $\mathcal{O}_{\mathbb{Q}(\sqrt{-5})}$**: since $h = 2$,
$\mathcal{O}_{\mathbb{Q}(\sqrt{-5})}$ admits no Dedekind–Hasse function. -/
theorem not_exists_isDedekindHasseFunction_neg_five :
    ¬ ∃ φ : 𝓞 (QuadraticAlgebra ℚ (-5) 0) → ℕ, Ring.IsDedekindHasseFunction φ := by
  rintro ⟨φ, hφ⟩
  have h1 : NumberField.classNumber (QuadraticAlgebra ℚ (-5) 0) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr hφ.isPrincipalIdealRing
  have h2 : NumberField.classNumber (QuadraticAlgebra ℚ (-5) 0) = 2 :=
    TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  omega

/-- The absolute norm on $\mathcal{O}_{\mathbb{Q}(\sqrt{-5})}$ is not a Dedekind–Hasse
function. -/
theorem not_isDedekindHasseFunction_norm_neg_five :
    ¬ Ring.IsDedekindHasseFunction
      (fun α : 𝓞 (QuadraticAlgebra ℚ (-5) 0) ↦ (Algebra.norm ℤ α).natAbs) := fun h ↦
  not_exists_isDedekindHasseFunction_neg_five ⟨_, h⟩

/-- The absolute norm on $\mathcal{O}_{\mathbb{Q}(\sqrt{-5})}$ is not a multiplicative
Dedekind–Hasse norm. -/
theorem not_isMulDedekindHasseNorm_norm_neg_five :
    ¬ Ring.IsMulDedekindHasseNorm
      (fun α : 𝓞 (QuadraticAlgebra ℚ (-5) 0) ↦ (Algebra.norm ℤ α).natAbs) := fun h ↦
  not_isDedekindHasseFunction_norm_neg_five h.toIsDedekindHasseFunction

end QuadraticAlgebra

namespace Ring

/-- Concrete nontrivial positive witness: `Int.natAbs` on $\mathbb{Z}$. -/
theorem isMulDedekindHasseNorm_int_natAbs : IsMulDedekindHasseNorm (Int.natAbs : ℤ → ℕ) :=
  ⟨EuclideanDomain.isEuclideanFunction_int_natAbs.isDedekindHasseFunction
      (fun _ ↦ Int.natAbs_eq_zero),
    Int.natAbs_one, Int.natAbs_mul⟩

/-- Concrete nontrivial positive witness: `Int.natAbs` is a Dedekind–Hasse function on
$\mathbb{Z}$. -/
theorem isDedekindHasseFunction_int_natAbs : IsDedekindHasseFunction (Int.natAbs : ℤ → ℕ) :=
  isMulDedekindHasseNorm_int_natAbs.toIsDedekindHasseFunction

open scoped QuadraticAlgebra in
/-- Concrete separation witness: $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a Dedekind PID admitting
a multiplicative Dedekind–Hasse norm yet no Euclidean function. -/
theorem exists_isMulDedekindHasseNorm_and_not_exists_isEuclideanFunction :
    IsDedekindDomain (𝓞 (QuadraticAlgebra ℚ (-19) 0)) ∧
      IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)) ∧
      (∃ φ : 𝓞 (QuadraticAlgebra ℚ (-19) 0) → ℕ, IsMulDedekindHasseNorm φ) ∧
      ¬ ∃ f : 𝓞 (QuadraticAlgebra ℚ (-19) 0) → ℕ, EuclideanDomain.IsEuclideanFunction f :=
  ⟨inferInstance, QuadraticAlgebra.isPrincipalIdealRing_ringOfIntegers_neg_nineteen,
    ⟨_, QuadraticAlgebra.isMulDedekindHasseNorm_norm_neg_nineteen⟩,
    QuadraticAlgebra.not_exists_isEuclideanFunction_neg_nineteen⟩

end Ring
