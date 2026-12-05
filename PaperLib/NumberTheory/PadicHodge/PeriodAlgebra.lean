module

public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tilting Perfection Sequences, Polynomial $B_{\mathrm{st}}$, and Filtration Windows

Under standard Lean axioms, algebraic and combinatorial infrastructure for $p$-adic Hodge theory:
(1) $p$-power
tilting perfection sequences, Frobenius shift, valuation readout, and integrality; (2) polynomial
$B_{\mathrm{st}} = B[X]$ with Frobenius `polyFrob` ($X \mapsto p X$), monodromy `polyMonodromy`
($-d/dX$), commutation $N \circ \varphi = p \cdot (\varphi \circ N)$, kernel/fixed-point theorems
under $\mathbb{N}$-torsion-freeness, evaluation embeddings `bstEmbedding`, and principal $t$-adic
filtrations `principalPowerFiltration` with Galois scaling invariance; (3) filtration-window
equivalence and Hodge–Tate weight sign convention extending
`PaperLib.NumberTheory.ModularityLifting.HodgeFiltration`; and (4) ordered weight level sets,
layer-cake identities, antitone telescoping in $\mathbb{N}$, and Abel summation by parts.
-/

@[expose] public section

open scoped Polynomial

/-! ### 1. Tilting perfection sequences -/

namespace PadicHodge

section TiltingMonoid
variable {R : Type*} [Monoid R]

/-- A **$p$-tilting perfection sequence** $x : \mathbb{N} \to R$ satisfies $x(n + 1)^p = x(n)$
for every $n \in \mathbb{N}$. -/
def IsTiltingSequence (p : ℕ) (x : ℕ → R) : Prop := ∀ n : ℕ, (x (n + 1)) ^ p = x n

theorem isTiltingSequence_def (p : ℕ) (x : ℕ → R) :
    IsTiltingSequence p x = ∀ n : ℕ, (x (n + 1)) ^ p = x n := rfl

@[simp, grind =]
theorem isTiltingSequence_iff {p : ℕ} {x : ℕ → R} :
    IsTiltingSequence p x ↔ ∀ n : ℕ, (x (n + 1)) ^ p = x n := Iff.rfl

/-- Iterated $p$-power compatibility along a tilting sequence: $x(n + k)^{p^k} = x(n)$. -/
theorem IsTiltingSequence.pow_add {p : ℕ} {x : ℕ → R} (hx : IsTiltingSequence p x) (n : ℕ) :
    ∀ k : ℕ, (x (n + k)) ^ (p ^ k) = x n
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', pow_mul, show n + (k + 1) = (n + k) + 1 by omega, hx (n + k)]
    exact hx.pow_add n k

/-- The constant sequence $1$ is a $p$-tilting sequence for every $p \in \mathbb{N}$. -/
theorem isTiltingSequence_one (p : ℕ) : IsTiltingSequence p (fun _ : ℕ ↦ (1 : R)) :=
  fun _ ↦ one_pow p

/-- The **Frobenius $p$-power shift** on sequences $x : \mathbb{N} \to R$: $n \mapsto x(n)^p$. -/
def tiltingFrob (p : ℕ) (x : ℕ → R) : ℕ → R := fun n ↦ (x n) ^ p

theorem tiltingFrob_def (p : ℕ) (x : ℕ → R) : tiltingFrob p x = fun n ↦ (x n) ^ p := rfl

@[simp, grind =]
theorem tiltingFrob_apply (p : ℕ) (x : ℕ → R) (n : ℕ) : tiltingFrob p x n = (x n) ^ p := rfl

/-- On a $p$-tilting sequence, `tiltingFrob p x (n + 1)` recovers $x(n)$. -/
theorem IsTiltingSequence.tiltingFrob_succ {p : ℕ} {x : ℕ → R} (hx : IsTiltingSequence p x)
    (n : ℕ) : tiltingFrob p x (n + 1) = x n := hx n

/-- The Frobenius shift of a $p$-tilting sequence is again a $p$-tilting sequence. -/
theorem IsTiltingSequence.tiltingFrob {p : ℕ} {x : ℕ → R} (hx : IsTiltingSequence p x) :
    IsTiltingSequence p (tiltingFrob p x) := fun n ↦ by
  rw [tiltingFrob_apply, tiltingFrob_apply, hx n]

end TiltingMonoid

/-- Over a commutative monoid, the pointwise product of two $p$-tilting sequences is a
$p$-tilting sequence. -/
theorem IsTiltingSequence.mul {R : Type*} [CommMonoid R] {p : ℕ} {x y : ℕ → R}
    (hx : IsTiltingSequence p x) (hy : IsTiltingSequence p y) :
    IsTiltingSequence p (fun n ↦ x n * y n) := fun n ↦ by rw [mul_pow, hx n, hy n]

section TiltingValuation
variable {R Γ : Type*}

/-- Valuation readout $v(x(0))$ of a sequence $x : \mathbb{N} \to R$ along $v : R \to \Gamma$. -/
def tiltingValuation (v : R → Γ) (x : ℕ → R) : Γ := v (x 0)

theorem tiltingValuation_def (v : R → Γ) (x : ℕ → R) : tiltingValuation v x = v (x 0) := rfl

@[simp, grind =]
theorem tiltingValuation_apply (v : R → Γ) (x : ℕ → R) : tiltingValuation v x = v (x 0) := rfl

/-- A sequence $x : \mathbb{N} \to R$ is **integral** for $v : R \to \Gamma$ if $0 \le v(x(0))$. -/
def IsIntegralTiltingSequence [LE Γ] [Zero Γ] (v : R → Γ) (x : ℕ → R) : Prop :=
  0 ≤ tiltingValuation v x

theorem isIntegralTiltingSequence_def [LE Γ] [Zero Γ] (v : R → Γ) (x : ℕ → R) :
    IsIntegralTiltingSequence v x = (0 ≤ tiltingValuation v x) := rfl

@[simp, grind =]
theorem isIntegralTiltingSequence_iff [LE Γ] [Zero Γ] {v : R → Γ} {x : ℕ → R} :
    IsIntegralTiltingSequence v x ↔ 0 ≤ v (x 0) := Iff.rfl

end TiltingValuation

/-- Positive witness on $\mathbb{Q}$: the constant sequence $-1$ is a $3$-tilting sequence. -/
theorem exists_isTiltingSequence_rat : ∃ x : ℕ → ℚ, x 0 = -1 ∧ IsTiltingSequence 3 x :=
  ⟨fun _ ↦ (-1 : ℚ), rfl, fun _ ↦ by norm_num⟩

/-- Negative witness on $\mathbb{Q}$: the constant sequence $2$ is not a $2$-tilting sequence. -/
theorem exists_not_isTiltingSequence_rat : ∃ x : ℕ → ℚ, ¬ IsTiltingSequence 2 x :=
  ⟨fun _ ↦ (2 : ℚ), fun h ↦ by have h0 := h 0; norm_num at h0⟩

/-- Positive witness on $\mathbb{Z}$: the constant sequence $1$ is an integral $2$-tilting
sequence. -/
theorem exists_isIntegralTiltingSequence_int :
    ∃ x : ℕ → ℤ, IsTiltingSequence 2 x ∧ IsIntegralTiltingSequence id x :=
  ⟨fun _ ↦ (1 : ℤ), isTiltingSequence_one 2, by simp⟩

/-- Negative witness on $\mathbb{Z}$: the constant sequence $-1$ is a $3$-tilting sequence that is
not integral for `id`. -/
theorem exists_not_isIntegralTiltingSequence_int :
    ∃ x : ℕ → ℤ, IsTiltingSequence 3 x ∧ ¬ IsIntegralTiltingSequence id x :=
  ⟨fun _ ↦ (-1 : ℤ), fun _ ↦ by norm_num, by simp⟩

/-! ### 2. Polynomial $B_{\mathrm{st}} = B[X]$ Frobenius–monodromy algebra -/

section PolynomialBst
variable {B : Type*} [CommRing B]

/-- The **Frobenius endomorphism** on $B[X]$ induced by $\varphi_B : B \to B$ and $p \in B$,
sending $c \mapsto \varphi_B(c)$ and $X \mapsto p X$. -/
noncomputable def polyFrob (φB : B →+* B) (p : B) : B[X] →+* B[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp φB) (Polynomial.C p * Polynomial.X)

theorem polyFrob_def (φB : B →+* B) (p : B) : polyFrob φB p =
    Polynomial.eval₂RingHom (Polynomial.C.comp φB) (Polynomial.C p * Polynomial.X) := rfl

@[simp, grind =]
theorem polyFrob_C (φB : B →+* B) (p c : B) :
    polyFrob φB p (Polynomial.C c) = Polynomial.C (φB c) := Polynomial.eval₂_C _ _

@[simp, grind =]
theorem polyFrob_X (φB : B →+* B) (p : B) :
    polyFrob φB p Polynomial.X = Polynomial.C p * Polynomial.X := Polynomial.eval₂_X _ _

/-- Action of `polyFrob` on powers $X^n$. -/
@[grind =]
theorem polyFrob_X_pow (φB : B →+* B) (p : B) (n : ℕ) :
    polyFrob φB p (Polynomial.X ^ n) = Polynomial.C (p ^ n) * Polynomial.X ^ n := by
  rw [map_pow, polyFrob_X, mul_pow, map_pow]

/-- Coefficient formula: `(polyFrob φB p P).coeff n = φB (P.coeff n) * p ^ n`. -/
theorem polyFrob_coeff (φB : B →+* B) (p : B) (P : B[X]) (n : ℕ) :
    (polyFrob φB p P).coeff n = φB (P.coeff n) * p ^ n := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg, Polynomial.coeff_add, map_add,
      add_mul]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polyFrob_C, polyFrob_X_pow, ← mul_assoc,
      ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    split_ifs with h <;> simp [h]

variable (B) in
/-- The **monodromy derivation** $N = -d/dX : B[X] \to_B B[X]$ on $B[X]$. -/
noncomputable def polyMonodromy : B[X] →ₗ[B] B[X] := -(Polynomial.derivative : B[X] →ₗ[B] B[X])

theorem polyMonodromy_def : polyMonodromy B = -(Polynomial.derivative : B[X] →ₗ[B] B[X]) := rfl

@[simp, grind =]
theorem polyMonodromy_C (c : B) : polyMonodromy B (Polynomial.C c) = 0 := by
  rw [polyMonodromy_def, LinearMap.neg_apply, Polynomial.derivative_C, neg_zero]

@[simp, grind =]
theorem polyMonodromy_X : polyMonodromy B Polynomial.X = -1 := by
  rw [polyMonodromy_def, LinearMap.neg_apply, Polynomial.derivative_X]

@[simp, grind =]
theorem polyMonodromy_X_pow (n : ℕ) :
    polyMonodromy B (Polynomial.X ^ n) = -(Polynomial.C (n : B) * Polynomial.X ^ (n - 1)) := by
  rw [polyMonodromy_def, LinearMap.neg_apply, Polynomial.derivative_X_pow]

/-- Leibniz rule for `polyMonodromy`: $N(PQ) = N(P)Q + P N(Q)$. -/
@[simp, grind =]
theorem polyMonodromy_mul (P Q : B[X]) :
    polyMonodromy B (P * Q) = polyMonodromy B P * Q + P * polyMonodromy B Q := by
  rw [polyMonodromy_def, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    Polynomial.derivative_mul]; ring

/-- Coefficient formula: `(polyMonodromy B P).coeff n = -(P.coeff (n + 1) * (n + 1 : B))`. -/
theorem polyMonodromy_coeff (P : B[X]) (n : ℕ) :
    (polyMonodromy B P).coeff n = -(P.coeff (n + 1) * (n + 1 : B)) := by
  rw [polyMonodromy_def, LinearMap.neg_apply, Polynomial.coeff_neg, Polynomial.coeff_derivative]

/-- **Fundamental Frobenius–monodromy commutation**: over any commutative ring $B$,
$N(\varphi(P)) = p \cdot \varphi(N(P))$ for all $P \in B[X]$. -/
theorem polyMonodromy_polyFrob (φB : B →+* B) (p : B) (P : B[X]) :
    polyMonodromy B (polyFrob φB p P) = Polynomial.C p * polyFrob φB p (polyMonodromy B P) := by
  ext n
  rw [polyMonodromy_coeff, polyFrob_coeff, Polynomial.coeff_C_mul, polyFrob_coeff,
    polyMonodromy_coeff]
  have hmap : φB (-(P.coeff (n + 1) * ((n : B) + 1))) =
      -(φB (P.coeff (n + 1)) * ((n : B) + 1)) := by simp
  rw [hmap, pow_succ]; ring

/-- Over an $\mathbb{N}$-torsion-free commutative ring $B$, `polyMonodromy B P = 0` iff $P$ is
constant. -/
theorem polyMonodromy_eq_zero_iff [NoZeroSMulDivisors ℕ B] {P : B[X]} :
    polyMonodromy B P = 0 ↔ ∃ c : B, P = Polynomial.C c := by
  refine ⟨fun hP ↦ ⟨P.coeff 0, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ polyMonodromy_C c⟩
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_C_succ]
    have hcoeff : (polyMonodromy B P).coeff n = 0 := by rw [hP, Polynomial.coeff_zero]
    rw [polyMonodromy_coeff, neg_eq_zero] at hcoeff
    have hsmul : (n + 1 : ℕ) • P.coeff (n + 1) = 0 := by
      rw [nsmul_eq_mul, mul_comm]; simpa [Nat.cast_add, Nat.cast_one] using hcoeff
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.succ_ne_zero n)

/-- Over an $\mathbb{N}$-torsion-free commutative ring $B$, joint invariants of `polyFrob` and
`polyMonodromy` are precisely constant polynomials $C(c)$ with $\varphi_B(c) = c$. -/
theorem bst_fixed_iff [NoZeroSMulDivisors ℕ B] {φB : B →+* B} {p : B} {P : B[X]} :
    (polyFrob φB p P = P ∧ polyMonodromy B P = 0) ↔ ∃ c : B, φB c = c ∧ P = Polynomial.C c := by
  refine ⟨fun ⟨hfix, hmon⟩ ↦ ?_, fun ⟨c, hc, hP⟩ ↦ hP ▸ ⟨by rw [polyFrob_C, hc], polyMonodromy_C c⟩⟩
  obtain ⟨c, rfl⟩ := polyMonodromy_eq_zero_iff.mp hmon
  exact ⟨c, Polynomial.C_injective (by simpa using hfix), rfl⟩

/-- Sharpness witness for torsion-freeness: over $\mathbb{Z}/2\mathbb{Z}$, $N(X^2) = 0$ even though
$X^2$ is not constant. -/
theorem polyMonodromy_zmod_two_counterexample :
    polyMonodromy (ZMod 2) (Polynomial.X ^ 2) = 0 ∧
      ¬ ∃ c : ZMod 2, (Polynomial.X ^ 2 : (ZMod 2)[X]) = Polynomial.C c := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [polyMonodromy_X_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero, zero_mul, neg_zero]
  · have h := congr_arg (fun q : (ZMod 2)[X] ↦ q.coeff 2) hc
    simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C_succ] at h
    exact absurd h (by decide)

end PolynomialBst

section BstEmbedding
variable {B R : Type*} [CommRing B] [CommSemiring R]

/-- Evaluation homomorphism `B[X] →+* R` sending constants via $i : B \to R$ and
$X \mapsto \mathrm{logP}$. -/
noncomputable def bstEmbedding (i : B →+* R) (logP : R) : B[X] →+* R :=
  Polynomial.eval₂RingHom i logP

theorem bstEmbedding_def (i : B →+* R) (logP : R) :
    bstEmbedding i logP = Polynomial.eval₂RingHom i logP := rfl

@[simp, grind =]
theorem bstEmbedding_C (i : B →+* R) (logP : R) (c : B) :
    bstEmbedding i logP (Polynomial.C c) = i c := Polynomial.eval₂_C _ _

@[simp, grind =]
theorem bstEmbedding_X (i : B →+* R) (logP : R) :
    bstEmbedding i logP Polynomial.X = logP := Polynomial.eval₂_X _ _

/-- Frobenius equivariance of `bstEmbedding`: if $\varphi_R \circ i = i \circ \varphi_B$ and
$\varphi_R(\mathrm{logP}) = i(p) \cdot \mathrm{logP}$, then
$\varphi_R(\mathrm{bstEmbedding}(P)) = \mathrm{bstEmbedding}(\varphi(P))$. -/
theorem bstEmbedding_comp_polyFrob (i : B →+* R) (logP : R) (φB : B →+* B) (φR : R →+* R)
    (p : B) (hi : ∀ b : B, φR (i b) = i (φB b)) (hlog : φR logP = i p * logP) (P : B[X]) :
    φR (bstEmbedding i logP P) = bstEmbedding i logP (polyFrob φB p P) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, bstEmbedding_C,
      bstEmbedding_X, polyFrob_C, polyFrob_X, hi, hlog, mul_pow]

end BstEmbedding

section PrincipalPowerFiltration
variable {K : Type*} [Ring K]

/-- The **principal $t$-adic filtration** on $K$ relative to a subring $A \subseteq K$ and unit
$t \in K^\times$: $\mathrm{Fil}^j K = \mathrm{span}_A \{t^j\}$. -/
def principalPowerFiltration (A : Subring K) (t : Kˣ) (j : ℤ) : Submodule A K :=
  Submodule.span A {((t ^ j : Kˣ) : K)}

theorem principalPowerFiltration_def (A : Subring K) (t : Kˣ) (j : ℤ) :
    principalPowerFiltration A t j = Submodule.span A {((t ^ j : Kˣ) : K)} := rfl

@[simp, grind =]
theorem mem_principalPowerFiltration_iff (A : Subring K) (t : Kˣ) (j : ℤ) {x : K} :
    x ∈ principalPowerFiltration A t j ↔ ∃ a : A, (a : K) * ((t ^ j : Kˣ) : K) = x := by
  rw [principalPowerFiltration_def, Submodule.mem_span_singleton]; rfl

theorem mem_principalPowerFiltration_zero_iff (A : Subring K) (t : Kˣ) {x : K} :
    x ∈ principalPowerFiltration A t 0 ↔ x ∈ A := by
  simp only [mem_principalPowerFiltration_iff, zpow_zero, Units.val_one, mul_one,
    Subtype.exists, exists_prop, exists_eq_right]

/-- When $t \in A$, `principalPowerFiltration A t` is antitone. -/
theorem principalPowerFiltration_antitone {A : Subring K} {t : Kˣ} (ht : (t : K) ∈ A) :
    Antitone (principalPowerFiltration A t) := by
  intro i j hij
  rw [principalPowerFiltration_def, Submodule.span_singleton_le_iff_mem,
    mem_principalPowerFiltration_iff]
  lift j - i to ℕ using sub_nonneg.mpr hij with d hd
  refine ⟨⟨(t : K) ^ d, Subring.pow_mem A ht d⟩, ?_⟩
  rw [show (t ^ j : Kˣ) = t ^ (d : ℤ) * t ^ i by rw [← zpow_add, hd, sub_add_cancel],
    Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]

end PrincipalPowerFiltration

section PrincipalPowerFiltrationComm
variable {K : Type*} [CommRing K]

/-- Multiplicative compatibility:
$\mathrm{Fil}^i \cdot \mathrm{Fil}^j \subseteq \mathrm{Fil}^{i+j}$. -/
theorem principalPowerFiltration_mul {A : Subring K} {t : Kˣ} {i j : ℤ} {x y : K}
    (hx : x ∈ principalPowerFiltration A t i) (hy : y ∈ principalPowerFiltration A t j) :
    x * y ∈ principalPowerFiltration A t (i + j) := by
  obtain ⟨a, rfl⟩ := (mem_principalPowerFiltration_iff A t i).mp hx
  obtain ⟨b, rfl⟩ := (mem_principalPowerFiltration_iff A t j).mp hy
  exact (mem_principalPowerFiltration_iff A t (i + j)).mpr
    ⟨a * b, by rw [Subring.coe_mul, zpow_add, Units.val_mul]; ring⟩

private lemma smul_zpow_of_scale {G : Type*} [Monoid G] [MulSemiringAction G K]
    (A : Subring K) (t : Kˣ) (g : G) (u : Aˣ) (ht : g • (t : K) = u • (t : K)) (j : ℤ) :
    g • ((t ^ j : Kˣ) : K) = (((u ^ j : Aˣ) : A) : K) * ((t ^ j : Kˣ) : K) := by
  let f : K →+* K := MulSemiringAction.toRingHom G K g
  have hu : Units.map f.toMonoidHom t = Units.map A.subtype.toMonoidHom u * t := by ext; exact ht
  exact congr_arg Units.val (by rw [map_zpow, hu, mul_zpow, ← map_zpow] :
    Units.map f.toMonoidHom (t ^ j) = Units.map A.subtype.toMonoidHom (u ^ j) * t ^ j)

/-- **Galois scaling invariance** (forward): if $g$ acts on $K$ by ring endomorphisms preserving
$A$ and $g \cdot t = u \cdot t$ with $u \in A^\times$, then $g$ preserves
`principalPowerFiltration A t j`. -/
theorem smul_mem_principalPowerFiltration {G : Type*} [Monoid G] [MulSemiringAction G K]
    {A : Subring K} {t : Kˣ} {g : G} (hA : ∀ a ∈ A, g • a ∈ A) (u : Aˣ)
    (ht : g • (t : K) = u • (t : K)) {j : ℤ} {x : K}
    (hx : x ∈ principalPowerFiltration A t j) : g • x ∈ principalPowerFiltration A t j := by
  obtain ⟨a, rfl⟩ := (mem_principalPowerFiltration_iff A t j).mp hx
  rw [mem_principalPowerFiltration_iff, smul_mul', smul_zpow_of_scale A t g u ht j, ← mul_assoc]
  exact ⟨⟨g • (a : K), hA a.1 a.2⟩ * ((u ^ j : Aˣ) : A), rfl⟩

/-- **Galois scaling invariance** (equivalence): when a group $G$ acts on $K$ by ring
automorphisms preserving $A$ and $g \cdot t = u \cdot t$ with $u \in A^\times$, membership in
`principalPowerFiltration A t j` is invariant under $g$. -/
theorem smul_mem_principalPowerFiltration_iff {G : Type*} [Group G] [MulSemiringAction G K]
    {A : Subring K} {t : Kˣ} {g : G} (hA : ∀ (h : G) {a : K}, a ∈ A → h • a ∈ A)
    (u : Aˣ) (ht : g • (t : K) = u • (t : K)) {j : ℤ} {x : K} :
    g • x ∈ principalPowerFiltration A t j ↔ x ∈ principalPowerFiltration A t j := by
  refine ⟨fun hgx ↦ ?_, smul_mem_principalPowerFiltration (fun a ha ↦ hA g ha) u ht⟩
  have hmul : (((u⁻¹ : Aˣ) : A) : K) * (((u : Aˣ) : A) : K) = 1 := by
    exact_mod_cast congr_arg Subtype.val u.inv_val
  have hc : (g⁻¹ • (((u⁻¹ : Aˣ) : A) : K)) * (g⁻¹ • (((u : Aˣ) : A) : K)) = 1 := by
    rw [← smul_mul', hmul, smul_one]
  let v : Aˣ := ⟨⟨g⁻¹ • (((u⁻¹ : Aˣ) : A) : K), hA g⁻¹ ((u⁻¹ : Aˣ) : A).2⟩,
    ⟨g⁻¹ • (((u : Aˣ) : A) : K), hA g⁻¹ ((u : Aˣ) : A).2⟩,
    Subtype.ext hc, Subtype.ext (by rw [mul_comm]; exact hc)⟩
  have hgt_inv : g⁻¹ • (t : K) = v • (t : K) := by
    have h1 : (t : K) = (g⁻¹ • (((u : Aˣ) : A) : K)) * (g⁻¹ • (t : K)) :=
      (inv_smul_smul g (t : K)).symm.trans ((congr_arg (g⁻¹ • ·) ht).trans (smul_mul' _ _ _))
    calc g⁻¹ • (t : K) = 1 * (g⁻¹ • (t : K)) := (one_mul _).symm
      _ = (g⁻¹ • (((u⁻¹ : Aˣ) : A) : K)) * ((g⁻¹ • (((u : Aˣ) : A) : K)) * (g⁻¹ • (t : K))) := by
          rw [← mul_assoc, hc]
      _ = v • (t : K) := by rw [← h1]; rfl
  simpa using smul_mem_principalPowerFiltration (fun a ha ↦ hA g⁻¹ ha) v hgt_inv hgx

end PrincipalPowerFiltrationComm

/-- Concrete witness on $\mathbb{Q}[X]$: commutation, nonzero monodromy on $X$, and joint
invariant constant polynomial $5$. -/
theorem polyMonodromy_polyFrob_rat_witness :
    let P : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X
    polyMonodromy ℚ (polyFrob (RingHom.id ℚ) 2 P) =
      Polynomial.C 2 * polyFrob (RingHom.id ℚ) 2 (polyMonodromy ℚ P) ∧
      polyMonodromy ℚ Polynomial.X ≠ 0 ∧
      (polyFrob (RingHom.id ℚ) 2 (Polynomial.C 5) = Polynomial.C 5 ∧
        polyMonodromy ℚ (Polynomial.C 5) = 0) :=
  ⟨polyMonodromy_polyFrob (RingHom.id ℚ) 2 _, by simp, by simp, polyMonodromy_C 5⟩

/-- Concrete witness on $\mathbb{Q}$ with $A = \mathbb{Z} \hookrightarrow \mathbb{Q}$ and $t = 2$:
the filtration is antitone, $4 \in \mathrm{Fil}^2$, and $1 \notin \mathrm{Fil}^1$. -/
theorem principalPowerFiltration_rat_witness :
    let A : Subring ℚ := (Int.castRingHom ℚ).range
    let t : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    Antitone (principalPowerFiltration A t) ∧
      (4 : ℚ) ∈ principalPowerFiltration A t 2 ∧ (1 : ℚ) ∉ principalPowerFiltration A t 1 := by
  intro A t
  refine ⟨principalPowerFiltration_antitone (⟨2, by simp [t]⟩ : (t : ℚ) ∈ A),
    (mem_principalPowerFiltration_iff A t 2).mpr ⟨1, by norm_num [t]⟩, ?_⟩
  rw [mem_principalPowerFiltration_iff]
  rintro ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩
  simp only [zpow_one, Units.val_mk0, eq_intCast, t] at hn
  have : n * 2 = 1 := by exact_mod_cast (by push_cast; exact hn : ((n * 2 : ℤ) : ℚ) = (1 : ℚ))
  omega

section PolynomialBstGalois
variable {B : Type*} [CommRing B]

/-- Additive-shift ring endomorphism on $B[X]$ extending $g : B \to+* B$ by $X \mapsto X + c$. -/
noncomputable def polyShiftAct (g : B →+* B) (c : B) : B[X] →+* B[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp g) (Polynomial.X + Polynomial.C c)

theorem polyShiftAct_def (g : B →+* B) (c : B) : polyShiftAct g c =
    Polynomial.eval₂RingHom (Polynomial.C.comp g) (Polynomial.X + Polynomial.C c) := rfl

@[simp, grind =] theorem polyShiftAct_C (g : B →+* B) (c b : B) :
    polyShiftAct g c (Polynomial.C b) = Polynomial.C (g b) := Polynomial.eval₂_C _ _

@[simp, grind =] theorem polyShiftAct_X (g : B →+* B) (c : B) :
    polyShiftAct g c Polynomial.X = Polynomial.X + Polynomial.C c := Polynomial.eval₂_X _ _

@[simp, grind =] theorem polyShiftAct_id : polyShiftAct (RingHom.id B) 0 = RingHom.id B[X] := by
  apply Polynomial.ringHom_ext <;> simp

/-- Composing two additive shifts yields the twisted cocycle sum `c₁ + g₁ c₂`. -/
theorem polyShiftAct_comp (g₁ g₂ : B →+* B) (c₁ c₂ : B) :
    (polyShiftAct g₁ c₁).comp (polyShiftAct g₂ c₂) = polyShiftAct (g₁.comp g₂) (c₁ + g₁ c₂) := by
  apply Polynomial.ringHom_ext <;> simp [map_add, add_assoc]

/-- The additive shift $X \mapsto X + c$ commutes with `polyMonodromy` ($N = -d/dX$). -/
theorem polyMonodromy_polyShiftAct (g : B →+* B) (c : B) (P : B[X]) :
    polyMonodromy B (polyShiftAct g c P) = polyShiftAct g c (polyMonodromy B P) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add f₁ f₂ hf₁ hf₂ => rw [map_add, map_add, map_add, map_add, hf₁, hf₂]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, polyMonodromy_mul, polyMonodromy_mul, ih, polyShiftAct_X]
    simp [polyMonodromy_X, polyMonodromy_C]

/-- Frobenius–Galois commutation on $B[X]$ under $\varphi_B g = g \varphi_B$, $g(p) = p$,
$\varphi_B(c) = p c$. -/
theorem polyFrob_polyShiftAct (φB g : B →+* B) (p c : B)
    (hcomm : ∀ b : B, φB (g b) = g (φB b)) (hp : g p = p) (hc : φB c = p * c) (P : B[X]) :
    polyFrob φB p (polyShiftAct g c P) = polyShiftAct g c (polyFrob φB p P) :=
  RingHom.congr_fun (show (polyFrob φB p).comp (polyShiftAct g c) =
      (polyShiftAct g c).comp (polyFrob φB p) by
    apply Polynomial.ringHom_ext
    · intro b; simp [hcomm b]
    · simp only [RingHom.comp_apply, polyShiftAct_X, map_add, polyFrob_X, polyFrob_C, map_mul,
        polyShiftAct_C, hp, hc]
      rw [mul_add, ← map_mul]) P

/-- Equivariance of `bstEmbedding` when $g_R \circ i = i \circ g$ and
$g_R(\log_p) = \log_p + i(c)$. -/
theorem bstEmbedding_polyShiftAct {R : Type*} [CommSemiring R] (i : B →+* R) (logP : R)
    (g : B →+* B) (gR : R →+* R) (c : B) (hi : ∀ b : B, gR (i b) = i (g b))
    (hlog : gR logP = logP + i c) (P : B[X]) :
    gR (bstEmbedding i logP P) = bstEmbedding i logP (polyShiftAct g c P) :=
  RingHom.congr_fun (show gR.comp (bstEmbedding i logP) =
    (bstEmbedding i logP).comp (polyShiftAct g c) by
      apply Polynomial.ringHom_ext <;> simp [hi, hlog]) P

/-- Any additive $1$-cocycle `c : G → B` for `galB : G →* (B ≃+* B)` satisfies `c 1 = 0`. -/
theorem cocycle_one {G : Type*} [Group G] (galB : G →* (B ≃+* B)) {c : G → B}
    (hc : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + galB g₁ (c g₂)) : c 1 = 0 := by
  have h := hc 1 1; rw [mul_one, map_one, RingAut.one_apply] at h
  exact (add_left_cancel (by rw [add_zero]; exact h : c 1 + 0 = c 1 + c 1)).symm

/-- Bundled group action by ring automorphisms on $B[X]$ via `galB` and $1$-cocycle `c`. -/
noncomputable def polyShiftEquiv {G : Type*} [Group G] (galB : G →* (B ≃+* B)) (c : G → B)
    (hc : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + galB g₁ (c g₂)) : G →* (B[X] ≃+* B[X]) :=
  have hmul : ∀ g₁ g₂, (galB (g₁ * g₂)).toRingHom =
      (galB g₁).toRingHom.comp (galB g₂).toRingHom := fun g₁ g₂ ↦ by
    ext b; change galB (g₁ * g₂) b = galB g₁ (galB g₂ b); rw [map_mul, RingAut.mul_apply]
  have hcancel : ∀ {a b : G}, a * b = 1 → ∀ P : B[X],
      polyShiftAct (galB a).toRingHom (c a) (polyShiftAct (galB b).toRingHom (c b) P) = P :=
    fun {a b} hab P ↦ by
      have hcomp := polyShiftAct_comp (galB a).toRingHom (galB b).toRingHom (c a) (c b)
      rw [← hmul a b, hab, map_one, show c a + (galB a).toRingHom (c b) = 0 by
        change c a + galB a (c b) = 0; rw [← hc a b, hab, cocycle_one galB hc]] at hcomp
      exact (RingHom.congr_fun hcomp P).trans (RingHom.congr_fun polyShiftAct_id P)
  { toFun := fun g ↦
      { toFun := polyShiftAct (galB g).toRingHom (c g)
        invFun := polyShiftAct (galB g⁻¹).toRingHom (c g⁻¹)
        left_inv := hcancel (inv_mul_cancel g), right_inv := hcancel (mul_inv_cancel g)
        map_mul' := (polyShiftAct _ _).map_mul, map_add' := (polyShiftAct _ _).map_add }
    map_one' := RingEquiv.ext fun P ↦ by
      change polyShiftAct (galB 1).toRingHom (c 1) P = P
      rw [map_one, cocycle_one galB hc]; exact RingHom.congr_fun polyShiftAct_id P
    map_mul' := fun g₁ g₂ ↦ RingEquiv.ext fun P ↦ by
      change polyShiftAct (galB (g₁ * g₂)).toRingHom (c (g₁ * g₂)) P =
        polyShiftAct (galB g₁).toRingHom (c g₁) (polyShiftAct (galB g₂).toRingHom (c g₂) P)
      rw [hmul g₁ g₂, hc g₁ g₂]; exact (RingHom.congr_fun (polyShiftAct_comp _ _ _ _) P).symm }

@[simp, grind =] theorem polyShiftEquiv_apply {G : Type*} [Group G] (galB : G →* (B ≃+* B))
    (c : G → B) (hc : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + galB g₁ (c g₂)) (g : G) (P : B[X]) :
    polyShiftEquiv galB c hc g P = polyShiftAct (galB g).toRingHom (c g) P := rfl

end PolynomialBstGalois

/-- Nontrivial Kummer-cocycle witness on $B = \mathbb{Q}[t]$ with $\varphi_B(t) = 2 t$ and
$G = \mathrm{Multiplicative}\,\mathbb{Z}$ acting on $B[X]$ via $n \cdot X = X + n t$. -/
theorem kummerCocycle_witness :
    let φB : ℚ[X] →+* ℚ[X] := polyFrob (RingHom.id ℚ) (2 : ℚ)
    let galB : Multiplicative ℤ →* (ℚ[X] ≃+* ℚ[X]) := 1
    let c : Multiplicative ℤ → ℚ[X] := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℚ[X]) * Polynomial.X
    let hc : ∀ g₁ g₂, c (g₁ * g₂) = c g₁ + galB g₁ (c g₂) := fun g₁ g₂ ↦ by
      simp [c, galB, Int.cast_add, add_mul]
    let act := polyShiftEquiv galB c hc
    (∀ g P, polyMonodromy ℚ[X] (act g P) = act g (polyMonodromy ℚ[X] P)) ∧
      (∀ g P, polyFrob φB (Polynomial.C 2) (act g P) =
        act g (polyFrob φB (Polynomial.C 2) P)) ∧
      act (Multiplicative.ofAdd (1 : ℤ)) Polynomial.X ≠ Polynomial.X := by
  intro φB galB c hc act
  refine ⟨fun g P ↦ polyMonodromy_polyShiftAct (galB g).toRingHom (c g) P,
    fun g P ↦ polyFrob_polyShiftAct φB (galB g).toRingHom (Polynomial.C 2) (c g)
      (fun _ ↦ rfl) rfl (by
        change φB (((Multiplicative.toAdd g : ℤ) : ℚ[X]) * Polynomial.X) = _
        rw [map_mul, map_intCast, polyFrob_X]; ring) P, fun h ↦ ?_⟩
  have h0 := congrArg (fun q : ℚ[X][X] ↦ q.coeff 0) h
  simp [act, c] at h0

end PadicHodge

/-! ### 3. Filtration-window equivalence and Hodge–Tate weight sign convention -/

namespace Submodule

section GradedJumpSemiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An integer $j \in \mathbb{Z}$ is a **graded jump** of $F : \mathbb{Z} \to
\mathrm{Submodule}\,R\,M$ if $F(j) \neq F(j + 1)$. -/
def HasGradedJump (F : ℤ → Submodule R M) (j : ℤ) : Prop := F j ≠ F (j + 1)

theorem hasGradedJump_def (F : ℤ → Submodule R M) (j : ℤ) :
    HasGradedJump F j = (F j ≠ F (j + 1)) := rfl

@[simp, grind =]
theorem hasGradedJump_iff {F : ℤ → Submodule R M} {j : ℤ} :
    HasGradedJump F j ↔ F j ≠ F (j + 1) := Iff.rfl

/-- On a nontrivial module, `stepZFiltration R M k` has a unique graded jump at $j = k$. -/
theorem hasGradedJump_stepZFiltration_iff [Nontrivial M] (k j : ℤ) :
    HasGradedJump (stepZFiltration R M k) j ↔ j = k := by
  rw [hasGradedJump_iff, stepZFiltration_apply, stepZFiltration_apply]
  constructor
  · intro h; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [le_of_lt hlt, ↓reduceIte, show j + 1 ≤ k by omega] at h; exact h rfl
    · simp only [show ¬ j ≤ k by omega, ↓reduceIte, show ¬ j + 1 ≤ k by omega] at h; exact h rfl
  · rintro rfl; simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega]
    exact top_ne_bot (α := Submodule R M)

/-- An integer $j \in \mathbb{Z}$ is a **Hodge–Tate weight** of $F$ under the arithmetic
convention if $F(-j) \neq F(-j + 1)$. -/
def IsHodgeTateWeight (F : ℤ → Submodule R M) (j : ℤ) : Prop := F (-j) ≠ F (-j + 1)

theorem isHodgeTateWeight_def (F : ℤ → Submodule R M) (j : ℤ) :
    IsHodgeTateWeight F j = (F (-j) ≠ F (-j + 1)) := rfl

@[simp, grind =]
theorem isHodgeTateWeight_iff {F : ℤ → Submodule R M} {j : ℤ} :
    IsHodgeTateWeight F j ↔ F (-j) ≠ F (-j + 1) := Iff.rfl

/-- $j$ is a Hodge–Tate weight of $F$ iff $-j$ is a graded jump of $F$. -/
theorem isHodgeTateWeight_iff_hasGradedJump_neg {F : ℤ → Submodule R M} {j : ℤ} :
    IsHodgeTateWeight F j ↔ HasGradedJump F (-j) := Iff.rfl

/-- On a nontrivial module, `stepZFiltration R M k` has a unique Hodge–Tate weight at $j = -k$. -/
theorem isHodgeTateWeight_stepZFiltration_iff [Nontrivial M] (k j : ℤ) :
    IsHodgeTateWeight (stepZFiltration R M k) j ↔ j = -k := by
  rw [isHodgeTateWeight_iff_hasGradedJump_neg, hasGradedJump_stepZFiltration_iff]; omega

private lemma eq_of_no_jump_Ico {F : ℤ → Submodule R M} {x y : ℤ} (hxy : x ≤ y)
    (h : ∀ j : ℤ, x ≤ j → j < y → F j = F (j + 1)) : F x = F y := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, y = x + (d : ℤ) := ⟨(y - x).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (by omega) fun j hj1 _ ↦ h j hj1 (by omega),
      show x + ((d + 1 : ℕ) : ℤ) = (x + (d : ℤ)) + 1 by omega]
    exact h (x + (d : ℤ)) (by omega) (by omega)

/-- **Filtration-window equivalence (general antitone form)**: for any antitone filtration
$F : \mathbb{Z} \to \mathrm{Submodule}\,R\,M$ with $F(lo) = \top$ and $F(hi) = \bot$, and any
$a, b \in \mathbb{Z}$ (with no ordering restriction on $a, b$), $F(a) = \top \wedge F(b) = \bot$
iff every graded jump lies in $[a, b)$. -/
theorem antitone_window_iff_hasGradedJump {F : ℤ → Submodule R M} (hF : Antitone F)
    {lo hi : ℤ} (hlo : F lo = ⊤) (hhi : F hi = ⊥) (a b : ℤ) :
    (F a = ⊤ ∧ F b = ⊥) ↔ ∀ j : ℤ, HasGradedJump F j → a ≤ j ∧ j < b := by
  constructor
  · rintro ⟨ha, hb⟩ j hj; rw [hasGradedJump_iff] at hj
    refine ⟨?_, ?_⟩ <;> by_contra hbad
    · have ht1 : F (j + 1) = ⊤ := top_unique (ha ▸ hF (by omega))
      exact hj ((top_unique (ht1 ▸ hF (by omega))).trans ht1.symm)
    · have hb1 : F j = ⊥ := bot_unique (hb ▸ hF (by omega))
      exact hj (hb1.trans (bot_unique (hb1 ▸ hF (by omega))).symm)
  · intro h; refine ⟨?_, ?_⟩
    · rcases le_or_gt a lo with hle | hlt
      · exact top_unique (hlo ▸ hF hle)
      · exact (eq_of_no_jump_Ico (le_of_lt hlt) fun j _ _ ↦ by
          by_contra hne; have := (h j hne).1; omega).symm.trans hlo
    · rcases le_or_gt hi b with hle | hlt
      · exact bot_unique (hhi ▸ hF hle)
      · exact (eq_of_no_jump_Ico (le_of_lt hlt) fun j _ _ ↦ by
          by_contra hne; have := (h j hne).2; omega).trans hhi

/-- **Filtration-window equivalence (explicit stabilization form)**: for an exhaustive separated
decreasing filtration with two-sided stabilization, $F(a) = \top \wedge F(b) = \bot$ iff all graded
jumps lie in $[a, b)$. -/
theorem isExhaustiveSeparatedDecreasing_window_iff_hasGradedJump_of_stabilization
    {F : ℤ → Submodule R M} (hF : IsExhaustiveSeparatedDecreasing F)
    (hstab : ∃ lo hi : ℤ, F lo = ⊤ ∧ F hi = ⊥) (a b : ℤ) :
    (F a = ⊤ ∧ F b = ⊥) ↔ ∀ j : ℤ, HasGradedJump F j → a ≤ j ∧ j < b :=
  let ⟨_, _, hlo, hhi⟩ := hstab; antitone_window_iff_hasGradedJump hF.antitone hlo hhi a b

/-- **Hodge–Tate weight window equivalence (explicit stabilization form)**:
$F(0) = \top \wedge F(k) = \bot$ iff every Hodge–Tate weight lies in $[-(k - 1), 0]$. -/
theorem isExhaustiveSeparatedDecreasing_window_iff_isHodgeTateWeight_of_stabilization
    {F : ℤ → Submodule R M} (hF : IsExhaustiveSeparatedDecreasing F)
    (hstab : ∃ lo hi : ℤ, F lo = ⊤ ∧ F hi = ⊥) (k : ℤ) :
    (F 0 = ⊤ ∧ F k = ⊥) ↔ ∀ j : ℤ, IsHodgeTateWeight F j → -(k - 1) ≤ j ∧ j ≤ 0 := by
  rw [isExhaustiveSeparatedDecreasing_window_iff_hasGradedJump_of_stabilization hF hstab 0 k]
  refine ⟨fun h j hj ↦ by have := h (-j) hj; omega, fun h j hj ↦ ?_⟩
  have := h (-j) (by rw [isHodgeTateWeight_iff_hasGradedJump_neg, neg_neg]; exact hj); omega

end GradedJumpSemiring

/-- The **Hodge–Tate multiplicity** of weight $j \in \mathbb{Z}$, equal to `zGradedDim F (-j)`. -/
noncomputable def hodgeTateMultiplicity {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (j : ℤ) : ℕ := Submodule.zGradedDim F (-j)

theorem hodgeTateMultiplicity_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (j : ℤ) : hodgeTateMultiplicity F j = Submodule.zGradedDim F (-j) := rfl

section GradedJumpFiniteDimensional
variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [FiniteDimensional R M]

/-- On a finite-dimensional space over a division ring, when $F(j + 1) \le F(j)$, the $j$-th graded
dimension is positive iff $j$ is a graded jump. -/
theorem zGradedDim_pos_iff_hasGradedJump {F : ℤ → Submodule R M} {j : ℤ}
    (hle : F (j + 1) ≤ F j) : 0 < zGradedDim F j ↔ HasGradedJump F j := by
  have hadd := finrank_succ_add_zGradedDim hle
  rw [hasGradedJump_iff]
  refine ⟨fun _ heq ↦ by rw [heq] at hadd; omega, fun hne ↦ ?_⟩
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne.symm); omega

/-- When $F(-j + 1) \le F(-j)$, the Hodge–Tate multiplicity of weight $j$ is positive iff $j$ is a
Hodge–Tate weight. -/
theorem hodgeTateMultiplicity_pos_iff_isHodgeTateWeight {F : ℤ → Submodule R M} {j : ℤ}
    (hle : F (-j + 1) ≤ F (-j)) : 0 < hodgeTateMultiplicity F j ↔ IsHodgeTateWeight F j :=
  zGradedDim_pos_iff_hasGradedJump hle

/-- **Filtration-window equivalence (finite-dimensional vector space)**: an exhaustive separated
decreasing filtration satisfies $F(a) = \top \wedge F(b) = \bot$ iff all graded jumps lie in
$[a, b)$. -/
theorem isExhaustiveSeparatedDecreasing_window_iff_hasGradedJump {F : ℤ → Submodule R M}
    (hF : IsExhaustiveSeparatedDecreasing F) (a b : ℤ) :
    (F a = ⊤ ∧ F b = ⊥) ↔ ∀ j : ℤ, HasGradedJump F j → a ≤ j ∧ j < b := by
  obtain ⟨N, _, htop, hbot⟩ := hF.exists_stabilization
  exact antitone_window_iff_hasGradedJump hF.antitone (htop (-N) le_rfl) (hbot (N + 1) le_rfl) a b

/-- **Hodge–Tate weight window equivalence (finite-dimensional vector space)**: an exhaustive
separated decreasing filtration satisfies $F(0) = \top \wedge F(k) = \bot$ iff all Hodge–Tate
weights lie in $[-(k - 1), 0]$. -/
theorem isExhaustiveSeparatedDecreasing_window_iff_isHodgeTateWeight {F : ℤ → Submodule R M}
    (hF : IsExhaustiveSeparatedDecreasing F) (k : ℤ) :
    (F 0 = ⊤ ∧ F k = ⊥) ↔ ∀ j : ℤ, IsHodgeTateWeight F j → -(k - 1) ≤ j ∧ j ≤ 0 := by
  obtain ⟨N, _, htop, hbot⟩ := hF.exists_stabilization
  exact isExhaustiveSeparatedDecreasing_window_iff_isHodgeTateWeight_of_stabilization hF
    ⟨-N, N + 1, htop (-N) le_rfl, hbot (N + 1) le_rfl⟩ k

end GradedJumpFiniteDimensional

/-- **Sign-convention separation witness** on $\mathbb{Q}$: `stepZFiltration ℚ ℚ 1` satisfies
$F(0) = \top$ and $F(2) = \bot$, has graded jump $1$ (not $0$), Hodge–Tate weight $-1$ (not $1$),
and $-1 \notin [0, 2)$. -/
theorem stepZFiltration_one_rat_sign_convention :
    let F := stepZFiltration ℚ ℚ 1
    F 0 = ⊤ ∧ F 2 = ⊥ ∧ HasGradedJump F 1 ∧ ¬ HasGradedJump F 0 ∧
      IsHodgeTateWeight F (-1) ∧ ¬ IsHodgeTateWeight F 1 ∧ ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < 2) :=
  ⟨stepZFiltration_of_le (by omega), stepZFiltration_of_gt (by omega),
    (hasGradedJump_stepZFiltration_iff (R := ℚ) (M := ℚ) 1 1).mpr rfl,
    by rw [hasGradedJump_stepZFiltration_iff]; omega,
    (isHodgeTateWeight_stepZFiltration_iff (R := ℚ) (M := ℚ) 1 (-1)).mpr rfl,
    by rw [isHodgeTateWeight_stepZFiltration_iff]; omega, by omega⟩

end Submodule

/-! ### 4. Ordered weight level sets and Abel telescoping -/

namespace PadicHodge

section WeightLevelSets
variable {m : ℕ}

/-- The **weight level set** $\{i \in \mathrm{Fin}\,m \mid w \le k(i)\}$. -/
def weightLevelSet (k : Fin m → ℕ) (w : ℕ) : Finset (Fin m) := Finset.univ.filter fun i ↦ w ≤ k i

theorem weightLevelSet_def (k : Fin m → ℕ) (w : ℕ) :
    weightLevelSet k w = Finset.univ.filter (fun i ↦ w ≤ k i) := rfl

@[simp, grind =]
theorem mem_weightLevelSet_iff (k : Fin m → ℕ) (w : ℕ) {i : Fin m} :
    i ∈ weightLevelSet k w ↔ w ≤ k i := by simp [weightLevelSet_def]

@[simp]
theorem weightLevelSet_zero (k : Fin m → ℕ) : weightLevelSet k 0 = Finset.univ := by ext i; simp

/-- The weight level sets $w \mapsto \mathrm{weightLevelSet}\,k\,w$ form an antitone family. -/
theorem weightLevelSet_antitone (k : Fin m → ℕ) : Antitone (weightLevelSet k) :=
  fun _ _ huv _ hi ↦
    (mem_weightLevelSet_iff _ _).mpr (huv.trans ((mem_weightLevelSet_iff _ _).mp hi))

/-- Above the maximum weight, `weightLevelSet k w` is empty. -/
theorem weightLevelSet_eq_empty_of_sup_lt {k : Fin m → ℕ} {w : ℕ} (hw : Finset.univ.sup k < w) :
    weightLevelSet k w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
  have := Finset.le_sup (f := k) (Finset.mem_univ i); rw [mem_weightLevelSet_iff] at hi; omega

/-- The finset of indices of strictly positive weight: $\{i \in \mathrm{Fin}\,m \mid 0 < k(i)\}$. -/
def posWeightFinset (k : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < k i

theorem posWeightFinset_def (k : Fin m → ℕ) :
    posWeightFinset k = Finset.univ.filter (fun i ↦ 0 < k i) := rfl

@[simp, grind =]
theorem mem_posWeightFinset_iff (k : Fin m → ℕ) {i : Fin m} :
    i ∈ posWeightFinset k ↔ 0 < k i := by simp [posWeightFinset_def]

/-- The positive-weight finset coincides with `weightLevelSet k 1`. -/
theorem posWeightFinset_eq_weightLevelSet_one (k : Fin m → ℕ) :
    posWeightFinset k = weightLevelSet k 1 := by
  ext i; simp only [mem_posWeightFinset_iff, mem_weightLevelSet_iff]; omega

end WeightLevelSets

section LayerCakeAndAbel

private lemma card_inter_sub_of_subset {α : Type*} [DecidableEq α] {S A B : Finset α}
    (hBA : B ⊆ A) : (S ∩ A).card - (S ∩ B).card = (S ∩ (A \ B)).card := by
  have hsub : S ∩ B ⊆ S ∩ A := Finset.inter_subset_inter_left hBA
  rw [← Finset.inter_eq_left.mpr hsub, ← Finset.card_sdiff]
  congr 1; ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto

private lemma mul_card_filter_eq_sum {α : Type*} (k : α → ℕ) (S : Finset α) (w : ℕ) :
    w * (S.filter fun i ↦ k i = w).card = ∑ i ∈ S.filter (fun i ↦ k i = w), k i := by
  rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- **Layer-cake identity**: if $k(i) \le B$ for all $i \in S$, then
$\sum_{i \in S} k(i) = \sum_{w = 1}^{B} |\{i \in S \mid w \le k(i)\}|$. -/
theorem sum_weights_filter_eq_sum_Icc_card_filter {α : Type*} (k : α → ℕ) (S : Finset α) (B : ℕ)
    (hB : ∀ i ∈ S, k i ≤ B) :
    ∑ i ∈ S, k i = ∑ w ∈ Finset.Icc 1 B, (S.filter fun i ↦ w ≤ k i).card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.card_filter,
    show (Finset.Icc 1 B).filter (fun w ↦ w ≤ k i) = Finset.Icc 1 (k i) by
      ext w; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hB i hi; omega,
    Nat.card_Icc]; omega

/-- Specialization of the layer-cake identity to `Finset.univ` and `B = Finset.univ.sup k`. -/
theorem sum_weights_eq_sum_Icc_card_weightLevelSet {m : ℕ} (k : Fin m → ℕ) :
    ∑ i : Fin m, k i = ∑ w ∈ Finset.Icc 1 (Finset.univ.sup k), (weightLevelSet k w).card := by
  simpa [weightLevelSet_def] using
    sum_weights_filter_eq_sum_Icc_card_filter k Finset.univ (Finset.univ.sup k)
      (fun i _ ↦ Finset.le_sup (f := k) (Finset.mem_univ i))

/-- **Antitone telescoping in $\mathbb{N}$**: for antitone $a : \mathbb{N} \to \mathbb{N}$,
$\sum_{i = 0}^{n - 1} (a(i) - a(i + 1)) = a(0) - a(n)$. -/
theorem sum_range_sub_of_antitone {a : ℕ → ℕ} (ha : Antitone a) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : a n ≤ a 0 := ha (Nat.zero_le n); have : a (n + 1) ≤ a n := ha (Nat.le_succ n); omega

/-- **Abel summation by parts** over any ring $R$:
$\sum_{i = 0}^{n - 1} a_i (b_i - b_{i + 1}) = (a_0 b_0 - a_n b_n) +
\sum_{i = 0}^{n - 1} (a_{i + 1} - a_i) b_{i + 1}$. -/
theorem sum_mul_sub_eq_add_sum_sub {R : Type*} [Ring R] (a b : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i * (b i - b (i + 1)) =
      (a 0 * b 0 - a n * b n) + ∑ i ∈ Finset.range n, (a (i + 1) - a i) * b (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; simp only [mul_sub, sub_mul]; abel

private lemma sum_mul_sub_eq_sum_prev_diff {R : Type*} [Ring R] (a b : ℕ → R) {t : ℕ}
    (hbt : b t = 0) :
    ∑ r ∈ Finset.range t, a r * (b r - b (r + 1)) =
      ∑ r ∈ Finset.range t, (if r = 0 then a 0 else a r - a (r - 1)) * b r := by
  rw [sum_mul_sub_eq_add_sum_sub, hbt, mul_zero, sub_zero]
  cases t with
  | zero => simp [hbt]
  | succ t' =>
    rw [Finset.sum_range_succ (fun r ↦ (a (r + 1) - a r) * b (r + 1)) t', hbt, mul_zero, add_zero,
      Finset.sum_range_succ' (fun r ↦ (if r = 0 then a 0 else a r - a (r - 1)) * b r) t']
    simp [add_comm]

/-- Cardinality of the layer difference between consecutive weight level sets intersected with $S$.
-/
theorem card_inter_weightLevelSet_sub_succ {m : ℕ} (k : Fin m → ℕ) (S : Finset (Fin m)) (w : ℕ) :
    (S ∩ weightLevelSet k w).card - (S ∩ weightLevelSet k (w + 1)).card =
      (S.filter fun i ↦ k i = w).card := by
  rw [card_inter_sub_of_subset (weightLevelSet_antitone k (Nat.le_succ w))]
  congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]; omega

/-- Weighted level-set difference sum on $S \subseteq \mathrm{Fin}\,m$: summing
$w \cdot (|S \cap L_w| - |S \cap L_{w+1}|)$ over $0 \le w \le B$ equals
$\sum_{i \in S,\; k(i) \le B} k(i)$. -/
theorem sum_weight_level_inter_diff_eq_sum_filter {m : ℕ} (k : Fin m → ℕ) (S : Finset (Fin m))
    (B : ℕ) :
    ∑ w ∈ Finset.range (B + 1),
        w * ((S ∩ weightLevelSet k w).card - (S ∩ weightLevelSet k (w + 1)).card) =
      ∑ i ∈ S.filter (fun i ↦ k i ≤ B), k i := by
  simp_rw [card_inter_weightLevelSet_sub_succ, mul_card_filter_eq_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := Finset.range (B + 1))
    (s := S.filter fun i ↦ k i ≤ B)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))]
  refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hwb : w ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  ext i; simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.symm ▸ hwb⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- Cast version of `sum_weight_level_inter_diff_eq_sum_filter` in any ring $R$. -/
theorem sum_weight_level_inter_diff_eq_sum_filter_cast {R : Type*} [Ring R] {m : ℕ}
    (k : Fin m → ℕ) (S : Finset (Fin m)) (B : ℕ) :
    ∑ w ∈ Finset.range (B + 1),
        (w : R) * (((S ∩ weightLevelSet k w).card : R) -
          ((S ∩ weightLevelSet k (w + 1)).card : R)) =
      ∑ i ∈ S.filter (fun i ↦ k i ≤ B), (k i : R) := by
  have hcast : ∀ w : ℕ,
      (((S ∩ weightLevelSet k w).card : R) - ((S ∩ weightLevelSet k (w + 1)).card : R)) =
        (((S ∩ weightLevelSet k w).card - (S ∩ weightLevelSet k (w + 1)).card : ℕ) : R) :=
    fun w ↦ (Nat.cast_sub (Finset.card_le_card
      (Finset.inter_subset_inter_left (weightLevelSet_antitone k (Nat.le_succ w))))).symm
  simp_rw [hcast, ← Nat.cast_mul, ← Nat.cast_sum, sum_weight_level_inter_diff_eq_sum_filter k S B]

/-- Full-domain weighted level-set difference sum: when $k(i) \le B$ for all $i$,
$\sum_{w = 0}^{B} w \cdot (|L_w| - |L_{w+1}|) = \sum_i k(i)$. -/
theorem sum_weight_level_diff_eq_sum {m : ℕ} (k : Fin m → ℕ) (B : ℕ) (hB : ∀ i : Fin m, k i ≤ B) :
    ∑ w ∈ Finset.range (B + 1),
        w * ((weightLevelSet k w).card - (weightLevelSet k (w + 1)).card) =
      ∑ i : Fin m, k i := by
  have hflt : Finset.univ.filter (fun i : Fin m ↦ k i ≤ B) = Finset.univ := by ext i; simp [hB i]
  simpa [hflt] using sum_weight_level_inter_diff_eq_sum_filter k Finset.univ B

end LayerCakeAndAbel

section OrderedWeights
variable {m : ℕ}

/-- The strictly increasing list of distinct weights occurring in $k : \mathrm{Fin}\,m \to
\mathbb{N}$. -/
def orderedWeights (k : Fin m → ℕ) : List ℕ := (Finset.univ.image k).sort

theorem orderedWeights_def (k : Fin m → ℕ) : orderedWeights k = (Finset.univ.image k).sort := rfl

theorem orderedWeights_nodup (k : Fin m → ℕ) : (orderedWeights k).Nodup := Finset.sort_nodup _ _

theorem orderedWeights_sortedLT (k : Fin m → ℕ) : (orderedWeights k).SortedLT :=
  Finset.sortedLT_sort _

@[simp, grind =]
theorem mem_orderedWeights_iff (k : Fin m → ℕ) {w : ℕ} :
    w ∈ orderedWeights k ↔ ∃ i : Fin m, k i = w := by
  rw [orderedWeights_def, Finset.mem_sort, Finset.mem_image]; simp

theorem orderedWeights_length (k : Fin m → ℕ) :
    (orderedWeights k).length = (Finset.univ.image k).card := Finset.length_sort _

/-- The $r$-th distinct weight of $k$ in strictly increasing order. -/
def orderedWeightAt (k : Fin m → ℕ) (r : Fin (orderedWeights k).length) : ℕ := (orderedWeights k)[r]

theorem orderedWeightAt_def (k : Fin m → ℕ) (r : Fin (orderedWeights k).length) :
    orderedWeightAt k r = (orderedWeights k)[r] := rfl

/-- The indexing map `orderedWeightAt k` is strictly monotone. -/
theorem strictMono_orderedWeightAt (k : Fin m → ℕ) : StrictMono (orderedWeightAt k) :=
  fun _ _ hrs ↦ (orderedWeights_sortedLT k).pairwise.rel_get_of_lt hrs

/-- The **level-set sequence** indexed by distinct ordered weights of $k$, padded by $\emptyset$
beyond `(orderedWeights k).length`. -/
def levelSetSeq (k : Fin m → ℕ) (r : ℕ) : Finset (Fin m) :=
  if h : r < (orderedWeights k).length then weightLevelSet k (orderedWeights k)[r] else ∅

theorem levelSetSeq_def (k : Fin m → ℕ) (r : ℕ) : levelSetSeq k r =
    if h : r < (orderedWeights k).length then weightLevelSet k (orderedWeights k)[r] else ∅ := rfl

theorem levelSetSeq_of_lt (k : Fin m → ℕ) {r : ℕ} (hr : r < (orderedWeights k).length) :
    levelSetSeq k r = weightLevelSet k (orderedWeights k)[r] := by simp [levelSetSeq_def, hr]

theorem levelSetSeq_of_ge (k : Fin m → ℕ) {r : ℕ} (hr : (orderedWeights k).length ≤ r) :
    levelSetSeq k r = ∅ := by simp [levelSetSeq_def, not_lt.mpr hr]

/-- The level-set sequence `levelSetSeq k` is antitone. -/
theorem levelSetSeq_antitone (k : Fin m → ℕ) : Antitone (levelSetSeq k) := by
  intro r s hrs
  by_cases hs : s < (orderedWeights k).length
  · have hr : r < (orderedWeights k).length := lt_of_le_of_lt hrs hs
    rw [levelSetSeq_of_lt k hr, levelSetSeq_of_lt k hs]
    exact weightLevelSet_antitone k
      ((strictMono_orderedWeightAt k).monotone (show (⟨r, hr⟩ : Fin _) ≤ ⟨s, hs⟩ from hrs))
  · rw [levelSetSeq_of_ge k (not_lt.mp hs)]; exact Finset.empty_subset _

/-- Every consecutive difference of `levelSetSeq k` isolates the fiber of weight
`(orderedWeights k)[r]`. -/
theorem levelSetSeq_sdiff_succ (k : Fin m → ℕ) {r : ℕ} (hr : r < (orderedWeights k).length) :
    levelSetSeq k r \ levelSetSeq k (r + 1) =
      Finset.univ.filter fun i ↦ k i = (orderedWeights k)[r] := by
  have hlt : ∀ {a b : ℕ} (ha : a < (orderedWeights k).length)
      (hb : b < (orderedWeights k).length), a < b →
      (orderedWeights k)[a] < (orderedWeights k)[b] := fun {a b} ha hb hab ↦
    strictMono_orderedWeightAt k (show (⟨a, ha⟩ : Fin _) < ⟨b, hb⟩ from hab)
  ext i
  obtain ⟨s, hs, hsi⟩ := List.mem_iff_getElem.mp ((mem_orderedWeights_iff k).mpr ⟨i, rfl⟩)
  rw [Finset.mem_sdiff, levelSetSeq_of_lt k hr, mem_weightLevelSet_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hge_of : (orderedWeights k)[r] ≤ k i → r ≤ s := fun hge ↦
    not_lt.mp fun h ↦ by have := hlt hs hr h; omega
  by_cases hr1 : r + 1 < (orderedWeights k).length
  · rw [levelSetSeq_of_lt k hr1, mem_weightLevelSet_iff]
    refine ⟨fun ⟨hge, hnot⟩ ↦ ?_,
      fun hki ↦ ⟨hki.symm.le, by have := hlt hr hr1 (by omega); omega⟩⟩
    have hslt : s < r + 1 := not_le.mp fun h ↦ hnot (hsi ▸ (strictMono_orderedWeightAt k).monotone
      (show (⟨r + 1, hr1⟩ : Fin _) ≤ ⟨s, hs⟩ from h))
    exact (show s = r by have := hge_of hge; omega) ▸ hsi.symm
  · rw [levelSetSeq_of_ge k (not_lt.mp hr1)]
    simp only [Finset.notMem_empty, not_false_eq_true, and_true]
    exact ⟨fun hge ↦ (show s = r by have := hge_of hge; omega) ▸ hsi.symm, fun hki ↦ hki.symm.le⟩

/-- Weighted difference identity over the distinct ordered weights of $k$ for any subset $S$. -/
theorem ordered_weight_diff_sum (k : Fin m → ℕ) (S : Finset (Fin m)) :
    ∑ r : Fin (orderedWeights k).length, orderedWeightAt k r *
        ((S ∩ levelSetSeq k r).card - (S ∩ levelSetSeq k (r + 1)).card) = ∑ i ∈ S, k i := by
  have hcard : ∀ r : Fin (orderedWeights k).length,
      (S ∩ levelSetSeq k r).card - (S ∩ levelSetSeq k (r + 1)).card =
        (S.filter fun i ↦ k i = orderedWeightAt k r).card := fun r ↦ by
    rw [card_inter_sub_of_subset (levelSetSeq_antitone k (Nat.le_succ r)),
      levelSetSeq_sdiff_succ k r.2]
    congr 1; ext i; rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
    simp [orderedWeightAt_def]
  simp_rw [hcard, mul_card_filter_eq_sum]
  have himg : ∀ i ∈ S, k i ∈ Finset.univ.image (orderedWeightAt k) := fun i _ ↦ by
    obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.mp ((mem_orderedWeights_iff k).mpr ⟨i, rfl⟩)
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, hri⟩
  rw [← Finset.sum_image (f := fun w ↦ ∑ i ∈ S.filter (fun i ↦ k i = w), k i)
    (fun _ _ _ _ hrs ↦ (strictMono_orderedWeightAt k).injective hrs)]
  exact Finset.sum_fiberwise_of_maps_to himg k

/-- **Abel telescope sum over ordered weight level sets**: for any $S \subseteq \mathrm{Fin}\,m$,
$\sum_{r = 0}^{t - 1} (w_r - w_{r - 1}) \cdot |S \cap L_r| = \sum_{i \in S} k(i)$ ($w_{-1} = 0$). -/
theorem ordered_weight_telescope_sum (k : Fin m → ℕ) (S : Finset (Fin m)) :
    ∑ r : Fin (orderedWeights k).length,
        (orderedWeightAt k r - if h : 0 < r.1 then orderedWeightAt k ⟨r.1 - 1, by omega⟩ else 0) *
          (S ∩ levelSetSeq k r).card = ∑ i ∈ S, k i := by
  let t := (orderedWeights k).length
  let a : ℕ → ℤ := fun r ↦ if h : r < t then (orderedWeightAt k ⟨r, h⟩ : ℤ) else 0
  let b : ℕ → ℤ := fun r ↦ ((S ∩ levelSetSeq k r).card : ℤ)
  have hbt : b t = 0 := by simp [b, levelSetSeq_of_ge k (le_refl t)]
  have hdiff : ∑ r ∈ Finset.range t, a r * (b r - b (r + 1)) = ((∑ i ∈ S, k i : ℕ) : ℤ) := by
    rw [← ordered_weight_diff_sum k S, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (n := t) (fun r ↦ a r * (b r - b (r + 1)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hle : (S ∩ levelSetSeq k (r + 1)).card ≤ (S ∩ levelSetSeq k r).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left (levelSetSeq_antitone k (Nat.le_succ r)))
    simp [a, b, r.2, Nat.cast_sub hle]
  have hcast : ((∑ r : Fin t,
        (orderedWeightAt k r - if h : 0 < r.1 then orderedWeightAt k ⟨r.1 - 1, by omega⟩ else 0) *
          (S ∩ levelSetSeq k r).card : ℕ) : ℤ) =
      ∑ r ∈ Finset.range t, (if r = 0 then a 0 else a r - a (r - 1)) * b r := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_mul]; congr 1
    by_cases hr0 : r.1 = 0
    · have h0 : 0 < t := hr0 ▸ r.2
      have hr_eq : r = ⟨0, h0⟩ := Fin.ext hr0; subst hr_eq; simp [a, h0]
    · have hlt1 : r.1 - 1 < t := by omega
      have hle : orderedWeightAt k ⟨r.1 - 1, hlt1⟩ ≤ orderedWeightAt k r :=
        (strictMono_orderedWeightAt k).monotone (Nat.sub_le r.1 1)
      simp [a, hr0, Nat.pos_of_ne_zero hr0, r.2, hlt1, Nat.cast_sub hle]
  exact Int.ofNat.inj (hcast.trans ((sum_mul_sub_eq_sum_prev_diff a b hbt).symm.trans hdiff))

/-- Full-domain Abel telescope sum over the distinct ordered weights of $k$. -/
theorem ordered_weight_telescope_sum_univ (k : Fin m → ℕ) :
    ∑ r : Fin (orderedWeights k).length,
        (orderedWeightAt k r - if h : 0 < r.1 then orderedWeightAt k ⟨r.1 - 1, by omega⟩ else 0) *
          (levelSetSeq k r).card = ∑ i : Fin m, k i := by
  simpa using ordered_weight_telescope_sum k Finset.univ

end OrderedWeights

/-- Concrete witness on $k = ![2, 2, 5, 8]$: $2, 5, 8 \in \mathrm{orderedWeights}\,k$,
$3 \notin \mathrm{orderedWeights}\,k$, and the total weight sum is $17$. -/
theorem orderedWeights_witness :
    let k : Fin 4 → ℕ := ![2, 2, 5, 8]
    2 ∈ orderedWeights k ∧ 5 ∈ orderedWeights k ∧ 8 ∈ orderedWeights k ∧
      3 ∉ orderedWeights k ∧ (∑ i : Fin 4, k i) = 17 := by
  intro k
  refine ⟨(mem_orderedWeights_iff k).mpr ⟨0, rfl⟩, (mem_orderedWeights_iff k).mpr ⟨2, rfl⟩,
    (mem_orderedWeights_iff k).mpr ⟨3, rfl⟩, ?_, by decide⟩
  rw [mem_orderedWeights_iff]; rintro ⟨i, hi⟩; fin_cases i <;> simp [k] at hi

end PadicHodge
