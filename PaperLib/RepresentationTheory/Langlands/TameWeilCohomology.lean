module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tame Weil Cohomology, Euler–Poincaré Vanishing, and Steinberg Acyclicity

This module develops the explicit two-step cochain complex computing the cohomology of a tame
local Weil group presentation $\langle \sigma, \tau \mid \sigma^{-1} \tau \sigma = \tau^q \rangle$
acting on a $k$-module $V$, together with its Euler–Poincaré characteristic vanishing, a
cohomological-dimension-$2$ spectral-sequence nonvanishing criterion, and the total acyclicity of
the tame Steinberg extension $0 \to \mathbf{1}(1) \to E_q \to \mathbf{1} \to 0$.

## Main declarations

* `Representation.IsTameWeilPair`, `Representation.tameNormOp`,
  `Representation.IsTameWeilPair.square_comm`: tame Weil pair relation, norm operator, and
  fundamental square commutativity.
* `Representation.tameWeilD0`, `Representation.tameWeilD1`,
  `Representation.IsTameWeilPair.d1_comp_d0_eq_zero`, `Representation.tameWeilH0`,
  `Representation.tameWeilH1`, `Representation.tameWeilH2`, `Representation.tameWeilH0Equiv`,
  `Representation.tameWeilH1Equiv`, `Representation.tameWeilH2Equiv`: two-step cochain complex,
  cohomology modules, and equivariant linear-equivalence functoriality.
* `Representation.IsTameWeilPair.finrank_tameWeilH1_eq_add`,
  `Representation.IsTameWeilPair.eulerChar_tameWeil_eq_zero`,
  `Representation.IsTameWeilPair.nontrivial_tameWeilH1_of_nontrivial_H0_or_H2`: Euler–Poincaré
  characteristic vanishing and $H^1$-nonvanishing over a field.
* `Representation.tameWeilIncomingD2`, `Representation.tameWeilE3`,
  `Representation.tameWeilE3OneEquivE2One`,
  `Representation.exists_nontrivial_tameWeilE2_and_E3_one`: cohomological-dimension-$2$
  spectral-sequence degeneration on the $p = 1$ column and nonvanishing criterion.
* `Representation.tameSteinbergSigma`, `Representation.tameSteinbergTau`,
  `Representation.tameSteinbergSub`, `Representation.isTameWeilPair_tameSteinberg`,
  `Representation.tameSteinberg_sub_invariant`, `Representation.tameSteinberg_quot_trivial`,
  `Representation.tameSteinberg_finrank_all_zero`, `Representation.tameSplit_finrank_eq`,
  `Representation.not_isTameWeilPair_swap_diag`: tame Steinberg extension, total acyclicity, sharp
  split witness, and `[Nontrivial]` negative witness.
-/

public section

namespace Representation

/-! ### Tame Weil pair relation and norm operator -/

section TameWeilSemiring

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- A pair of $k$-linear endomorphisms $(\sigma, \tau)$ of $V$ satisfies the tame Weil relation
of parameter $q \in \mathbb{N}$ if $\tau \circ \sigma = \sigma \circ \tau^q$. -/
def IsTameWeilPair (q : ℕ) (σ τ : Module.End k V) : Prop :=
  τ ∘ₗ σ = σ ∘ₗ τ ^ q

theorem isTameWeilPair_def {q : ℕ} {σ τ : Module.End k V} :
    IsTameWeilPair q σ τ = (τ ∘ₗ σ = σ ∘ₗ τ ^ q) := by rfl

@[simp, grind =]
theorem isTameWeilPair_iff {q : ℕ} {σ τ : Module.End k V} :
    IsTameWeilPair q σ τ ↔ τ ∘ₗ σ = σ ∘ₗ τ ^ q := by rfl

/-- Elementwise form of the tame Weil relation $\tau(\sigma(v)) = \sigma(\tau^q(v))$. -/
theorem IsTameWeilPair.apply {q : ℕ} {σ τ : Module.End k V} (h : IsTameWeilPair q σ τ) (v : V) :
    τ (σ v) = σ ((τ ^ q) v) :=
  LinearMap.congr_fun h v

/-- Iterated tame Weil relation: $\tau^n \circ \sigma = \sigma \circ \tau^{q n}$. -/
theorem IsTameWeilPair.pow {q : ℕ} {σ τ : Module.End k V} (h : IsTameWeilPair q σ τ) (n : ℕ) :
    (τ ^ n) ∘ₗ σ = σ ∘ₗ τ ^ (q * n) := by
  induction n with
  | zero => simp [← Module.End.mul_eq_comp]
  | succ n ih =>
    calc (τ ^ (n + 1)) ∘ₗ σ = τ ∘ₗ ((τ ^ n) ∘ₗ σ) := by
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = (τ ∘ₗ σ) ∘ₗ τ ^ (q * n) := by rw [ih, LinearMap.comp_assoc]
      _ = σ ∘ₗ (τ ^ q * τ ^ (q * n)) := by
          rw [isTameWeilPair_iff.mp h, LinearMap.comp_assoc, Module.End.mul_eq_comp]
      _ = σ ∘ₗ τ ^ (q * (n + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]

/-- Any unramified pair $(\sigma, 1)$ satisfies the tame Weil relation for every
$q \in \mathbb{N}$. -/
theorem isTameWeilPair_one_right (q : ℕ) (σ : Module.End k V) : IsTameWeilPair q σ 1 := by
  simp [isTameWeilPair_iff, ← Module.End.mul_eq_comp]

/-- When $\sigma \in \mathrm{GL}_k(V)$ is invertible, $\tau \circ \sigma = \sigma \circ \tau^q$
is equivalent to $\sigma^{-1} \circ \tau \circ \sigma = \tau^q$. -/
theorem isTameWeilPair_iff_conj {q : ℕ} (σ : LinearMap.GeneralLinearGroup k V)
    (τ : Module.End k V) :
    IsTameWeilPair q (σ : Module.End k V) τ ↔
      ((σ⁻¹ : LinearMap.GeneralLinearGroup k V) : Module.End k V) ∘ₗ τ ∘ₗ
        (σ : Module.End k V) = τ ^ q := by
  rw [isTameWeilPair_iff]
  constructor
  · intro h
    calc ((σ⁻¹ : LinearMap.GeneralLinearGroup k V) : Module.End k V) ∘ₗ τ ∘ₗ (σ : Module.End k V)
        = (((σ⁻¹ : LinearMap.GeneralLinearGroup k V) : Module.End k V) *
            (σ : Module.End k V)) * τ ^ q := by
          rw [h, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
      _ = τ ^ q := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro h
    calc τ ∘ₗ (σ : Module.End k V)
        = ((σ : Module.End k V) * ((σ⁻¹ : LinearMap.GeneralLinearGroup k V) : Module.End k V)) *
            (τ ∘ₗ (σ : Module.End k V)) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = (σ : Module.End k V) ∘ₗ
            (((σ⁻¹ : LinearMap.GeneralLinearGroup k V) : Module.End k V) ∘ₗ
              τ ∘ₗ (σ : Module.End k V)) := by
          rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = (σ : Module.End k V) ∘ₗ τ ^ q := by rw [h]

private theorem conj_pow {W : Type*} [AddCommMonoid W] [Module k W] (e : V ≃ₗ[k] W)
    (τ : Module.End k V) (n : ℕ) : (e.conj τ) ^ n = e.conj (τ ^ n) := by
  induction n with
  | zero => ext w; simp [LinearEquiv.conj_apply]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp]

/-- Transport of the tame Weil relation along a $k$-linear equivalence $e : V \simeq_k W$. -/
theorem isTameWeilPair_conj_iff {W : Type*} [AddCommMonoid W] [Module k W] (e : V ≃ₗ[k] W)
    {q : ℕ} {σ τ : Module.End k V} :
    IsTameWeilPair q (e.conj σ) (e.conj τ) ↔ IsTameWeilPair q σ τ := by
  rw [isTameWeilPair_iff, isTameWeilPair_iff, conj_pow, ← LinearEquiv.conj_comp,
    ← LinearEquiv.conj_comp]
  exact e.conj.injective.eq_iff

/-- The tame Weil norm operator $N_q(\tau) = \sum_{i=0}^{q-1} \tau^i \in \mathrm{End}_k(V)$. -/
def tameNormOp (q : ℕ) (τ : Module.End k V) : Module.End k V :=
  ∑ i ∈ Finset.range q, τ ^ i

theorem tameNormOp_def (q : ℕ) (τ : Module.End k V) :
    tameNormOp q τ = ∑ i ∈ Finset.range q, τ ^ i := by rfl

@[simp, grind =]
theorem tameNormOp_apply (q : ℕ) (τ : Module.End k V) (v : V) :
    tameNormOp q τ v = ∑ i ∈ Finset.range q, (τ ^ i) v := by simp [tameNormOp]

@[simp, grind =]
theorem tameNormOp_zero (τ : Module.End k V) : tameNormOp 0 τ = 0 := by simp [tameNormOp]

@[simp, grind =]
theorem tameNormOp_one_left (τ : Module.End k V) : tameNormOp 1 τ = 1 := by simp [tameNormOp]

@[simp, grind =]
theorem tameNormOp_one_right (q : ℕ) :
    tameNormOp q (1 : Module.End k V) = (q : Module.End k V) := by simp [tameNormOp]

/-- Elementwise action of $N_q(1)$: $N_q(1)(v) = q \cdot v$. -/
theorem tameNormOp_one_right_apply (q : ℕ) (v : V) :
    tameNormOp q (1 : Module.End k V) v = (q : k) • v := by simp [Nat.cast_smul_eq_nsmul]

/-- Recursive expansion $N_{q+1}(\tau) = N_q(\tau) + \tau^q$. -/
theorem tameNormOp_succ (q : ℕ) (τ : Module.End k V) :
    tameNormOp (q + 1) τ = tameNormOp q τ + τ ^ q := by
  simp [tameNormOp, Finset.sum_range_succ]

/-- The norm operator $N_q(\tau)$ commutes with $\tau$. -/
theorem tameNormOp_comm_left (q : ℕ) (τ : Module.End k V) :
    τ ∘ₗ tameNormOp q τ = tameNormOp q τ ∘ₗ τ := by
  simp only [tameNormOp, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_succ', ← pow_succ]

/-- Conjugation equivariance of the tame norm operator along a linear equivalence. -/
theorem tameNormOp_conj {W : Type*} [AddCommMonoid W] [Module k W] (e : V ≃ₗ[k] W) (q : ℕ)
    (τ : Module.End k V) : tameNormOp q (e.conj τ) = e.conj (tameNormOp q τ) := by
  induction q with
  | zero => simp
  | succ n ih => rw [tameNormOp_succ, tameNormOp_succ, ih, conj_pow, map_add]

end TameWeilSemiring

section TameWeilRing

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Right telescoping identity $N_q(\tau) \circ (\tau - 1) = \tau^q - 1$. -/
theorem tameNormOp_mul_sub_one (q : ℕ) (τ : Module.End k V) :
    tameNormOp q τ ∘ₗ (τ - 1) = τ ^ q - 1 := by
  rw [tameNormOp_def, ← Module.End.mul_eq_comp]; exact geom_sum_mul τ q

/-- Left telescoping identity $(\tau - 1) \circ N_q(\tau) = \tau^q - 1$. -/
theorem sub_one_mul_tameNormOp (q : ℕ) (τ : Module.End k V) :
    (τ - 1) ∘ₗ tameNormOp q τ = τ ^ q - 1 := by
  rw [tameNormOp_def, ← Module.End.mul_eq_comp]; exact mul_geom_sum τ q

/-- Fundamental square commutativity for a tame Weil pair $(\sigma, \tau)$:
$(\sigma \circ N_q(\tau) - 1) \circ (\tau - 1) = (\tau - 1) \circ (\sigma - 1)$. -/
theorem IsTameWeilPair.square_comm {q : ℕ} {σ τ : Module.End k V} (h : IsTameWeilPair q σ τ) :
    (σ ∘ₗ tameNormOp q τ - 1) ∘ₗ (τ - 1) = (τ - 1) ∘ₗ (σ - 1) := by
  calc (σ ∘ₗ tameNormOp q τ - 1) ∘ₗ (τ - 1)
      = σ ∘ₗ (tameNormOp q τ ∘ₗ (τ - 1)) - (τ - 1) := by
        rw [← Module.End.mul_eq_comp, sub_mul, one_mul, Module.End.mul_eq_comp,
          LinearMap.comp_assoc]
    _ = σ ∘ₗ (τ ^ q - 1) - (τ - 1) := by rw [tameNormOp_mul_sub_one]
    _ = (σ ∘ₗ τ ^ q - σ) - (τ - 1) := by
        rw [← Module.End.mul_eq_comp, mul_sub, mul_one, Module.End.mul_eq_comp]
    _ = (τ ∘ₗ σ - σ) - (τ - 1) := by rw [← isTameWeilPair_iff.mp h]
    _ = (τ - 1) ∘ₗ (σ - 1) := by
        simp only [← Module.End.mul_eq_comp, sub_mul, mul_sub, mul_one, one_mul]

/-! ### Two-step tame Weil cochain complex and cohomology -/

/-- The degree-$0$ differential $d^0(v) = ((\tau - 1)v, (\sigma - 1)v)$ of the two-step tame
Weil cochain complex. -/
def tameWeilD0 (σ τ : Module.End k V) : V →ₗ[k] V × V :=
  LinearMap.prod (τ - 1) (σ - 1)

theorem tameWeilD0_def (σ τ : Module.End k V) :
    tameWeilD0 σ τ = LinearMap.prod (τ - 1) (σ - 1) := by rfl

@[simp, grind =]
theorem tameWeilD0_apply (σ τ : Module.End k V) (v : V) :
    tameWeilD0 σ τ v = ((τ - 1) v, (σ - 1) v) := by rfl

/-- The degree-$1$ differential $d^1(u, w) = (\sigma \circ N_q(\tau) - 1) u - (\tau - 1) w$ of
the two-step tame Weil cochain complex. -/
def tameWeilD1 (q : ℕ) (σ τ : Module.End k V) : V × V →ₗ[k] V :=
  (σ ∘ₗ tameNormOp q τ - 1) ∘ₗ LinearMap.fst k V V - (τ - 1) ∘ₗ LinearMap.snd k V V

theorem tameWeilD1_def (q : ℕ) (σ τ : Module.End k V) :
    tameWeilD1 q σ τ =
      (σ ∘ₗ tameNormOp q τ - 1) ∘ₗ LinearMap.fst k V V - (τ - 1) ∘ₗ LinearMap.snd k V V := by rfl

@[simp, grind =]
theorem tameWeilD1_apply (q : ℕ) (σ τ : Module.End k V) (p : V × V) :
    tameWeilD1 q σ τ p = (σ ∘ₗ tameNormOp q τ - 1) p.1 - (τ - 1) p.2 := by rfl

/-- Cochain complex condition $d^1 \circ d^0 = 0$ for any tame Weil pair $(\sigma, \tau)$. -/
theorem IsTameWeilPair.d1_comp_d0_eq_zero {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) : tameWeilD1 q σ τ ∘ₗ tameWeilD0 σ τ = 0 :=
  LinearMap.ext fun v ↦ sub_eq_zero.mpr (LinearMap.congr_fun h.square_comm v)

/-- Elementwise cochain complex condition $d^1(d^0(v)) = 0$. -/
theorem IsTameWeilPair.d1_d0_apply {q : ℕ} {σ τ : Module.End k V} (h : IsTameWeilPair q σ τ)
    (v : V) : tameWeilD1 q σ τ (tameWeilD0 σ τ v) = 0 :=
  LinearMap.congr_fun h.d1_comp_d0_eq_zero v

/-- Coboundaries lie inside cocycles: $\mathrm{im}(d^0) \le \ker(d^1)$. -/
theorem IsTameWeilPair.range_d0_le_ker_d1 {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) :
    LinearMap.range (tameWeilD0 σ τ) ≤ LinearMap.ker (tameWeilD1 q σ τ) := by
  rintro _ ⟨v, rfl⟩; exact h.d1_d0_apply v

/-- Degree-$0$ tame Weil cohomology $H^0 = \ker(d^0) = V^{\sigma = 1, \tau = 1}$. -/
def tameWeilH0 (σ τ : Module.End k V) : Submodule k V :=
  LinearMap.ker (tameWeilD0 σ τ)

theorem tameWeilH0_def (σ τ : Module.End k V) :
    tameWeilH0 σ τ = LinearMap.ker (tameWeilD0 σ τ) := by rfl

@[simp, grind =]
theorem mem_tameWeilH0_iff {σ τ : Module.End k V} {v : V} :
    v ∈ tameWeilH0 σ τ ↔ τ v = v ∧ σ v = v := by
  simp [tameWeilH0, LinearMap.mem_ker, Prod.ext_iff, sub_eq_zero]

/-- Characterization of $H^0$ as $\ker(\tau - 1) \cap \ker(\sigma - 1)$. -/
theorem tameWeilH0_eq_inf (σ τ : Module.End k V) :
    tameWeilH0 σ τ = LinearMap.ker (τ - 1) ⊓ LinearMap.ker (σ - 1) := by
  ext v; simp [sub_eq_zero]

/-- $H^0$ is subsingleton if and only if $H^0 = \bot$. -/
theorem subsingleton_tameWeilH0_iff {σ τ : Module.End k V} :
    Subsingleton (tameWeilH0 σ τ) ↔ tameWeilH0 σ τ = ⊥ :=
  Submodule.subsingleton_iff_eq_bot

/-- Degree-$1$ tame Weil cohomology $H^1 = \ker(d^1) / \mathrm{im}(d^0)$. -/
abbrev tameWeilH1 (q : ℕ) (σ τ : Module.End k V) : Type _ :=
  LinearMap.ker (tameWeilD1 q σ τ) ⧸
    (LinearMap.range (tameWeilD0 σ τ)).comap (LinearMap.ker (tameWeilD1 q σ τ)).subtype

/-- Canonical quotient projection $\ker(d^1) \to H^1$. -/
def tameWeilH1Mk (q : ℕ) (σ τ : Module.End k V) :
    LinearMap.ker (tameWeilD1 q σ τ) →ₗ[k] tameWeilH1 q σ τ :=
  Submodule.mkQ _

theorem tameWeilH1Mk_def (q : ℕ) (σ τ : Module.End k V) :
    tameWeilH1Mk q σ τ = Submodule.mkQ _ := by rfl

/-- The canonical projection $\ker(d^1) \to H^1$ is surjective. -/
theorem tameWeilH1Mk_surjective (q : ℕ) (σ τ : Module.End k V) :
    Function.Surjective (tameWeilH1Mk q σ τ) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem tameWeilH1Mk_eq_zero_iff {q : ℕ} {σ τ : Module.End k V}
    {z : LinearMap.ker (tameWeilD1 q σ τ)} :
    tameWeilH1Mk q σ τ z = 0 ↔ (z : V × V) ∈ LinearMap.range (tameWeilD0 σ τ) := by
  rw [tameWeilH1Mk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

/-- Degree-$2$ tame Weil cohomology $H^2 = V / \mathrm{im}(d^1)$. -/
abbrev tameWeilH2 (q : ℕ) (σ τ : Module.End k V) : Type _ :=
  V ⧸ LinearMap.range (tameWeilD1 q σ τ)

/-- Canonical quotient projection $V \to H^2$. -/
def tameWeilH2Mk (q : ℕ) (σ τ : Module.End k V) : V →ₗ[k] tameWeilH2 q σ τ :=
  Submodule.mkQ _

theorem tameWeilH2Mk_def (q : ℕ) (σ τ : Module.End k V) :
    tameWeilH2Mk q σ τ = Submodule.mkQ _ := by rfl

/-- The canonical projection $V \to H^2$ is surjective. -/
theorem tameWeilH2Mk_surjective (q : ℕ) (σ τ : Module.End k V) :
    Function.Surjective (tameWeilH2Mk q σ τ) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem tameWeilH2Mk_eq_zero_iff {q : ℕ} {σ τ : Module.End k V} {v : V} :
    tameWeilH2Mk q σ τ v = 0 ↔ v ∈ LinearMap.range (tameWeilD1 q σ τ) := by
  rw [tameWeilH2Mk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- $H^2$ is subsingleton if and only if $d^1$ is surjective. -/
theorem subsingleton_tameWeilH2_iff {q : ℕ} {σ τ : Module.End k V} :
    Subsingleton (tameWeilH2 q σ τ) ↔ Function.Surjective (tameWeilD1 q σ τ) := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

/-! ### Equivariant functoriality along linear equivalences -/

section Functoriality

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Equivariance of $d^0$ along an intertwining $k$-linear equivalence $e : V \simeq_k W$. -/
theorem tameWeilD0_equiv (e : V ≃ₗ[k] W) {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) (v : V) :
    (LinearEquiv.prodCongr e e) (tameWeilD0 σ τ v) = tameWeilD0 σ' τ' (e v) := by
  ext <;> simp [hσ, hτ]

/-- Equivariance of $d^1$ along an intertwining $k$-linear equivalence $e : V \simeq_k W$. -/
theorem tameWeilD1_equiv (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) (p : V × V) :
    e (tameWeilD1 q σ τ p) = tameWeilD1 q σ' τ' ((LinearEquiv.prodCongr e e) p) := by
  have hτpow : ∀ n v, e ((τ ^ n) v) = (τ' ^ n) (e v) := fun n ↦ by
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', mul_apply_eq_comp, hτ, ih, pow_succ', mul_apply_eq_comp]
  have hnorm : ∀ v, e (tameNormOp q τ v) = tameNormOp q τ' (e v) := fun v ↦ by
    simp only [tameNormOp_apply, map_sum, hτpow]
  simp only [tameWeilD1_apply, LinearMap.sub_apply, LinearMap.comp_apply, one_apply_eq_self,
    map_sub, hσ, hnorm, hτ]; rfl

/-- Linear equivalence on $H^0$ induced by an equivariant linear equivalence $e : V \simeq_k W$. -/
def tameWeilH0Equiv (e : V ≃ₗ[k] W) {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) :
    tameWeilH0 σ τ ≃ₗ[k] tameWeilH0 σ' τ' where
  toFun v := ⟨e v.1, by
    have hv := mem_tameWeilH0_iff.mp v.2
    exact mem_tameWeilH0_iff.mpr ⟨by rw [← hτ, hv.1], by rw [← hσ, hv.2]⟩⟩
  invFun w := ⟨e.symm w.1, by
    have hw := mem_tameWeilH0_iff.mp w.2
    exact mem_tameWeilH0_iff.mpr ⟨e.injective (by rw [hτ, e.apply_symm_apply, hw.1]),
      e.injective (by rw [hσ, e.apply_symm_apply, hw.2])⟩⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' u v := Subtype.ext (e.map_add u.1 v.1)
  map_smul' c v := Subtype.ext (e.map_smul c v.1)

@[simp]
theorem tameWeilH0Equiv_apply (e : V ≃ₗ[k] W) {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) (v : tameWeilH0 σ τ) :
    (tameWeilH0Equiv e hσ hτ v : W) = e v := by rfl

@[simp]
theorem tameWeilH0Equiv_symm_apply (e : V ≃ₗ[k] W) {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) (w : tameWeilH0 σ' τ') :
    ((tameWeilH0Equiv e hσ hτ).symm w : V) = e.symm w := by rfl

private def tameWeilKerD1Equiv (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V}
    {σ' τ' : Module.End k W} (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) :
    LinearMap.ker (tameWeilD1 q σ τ) ≃ₗ[k] LinearMap.ker (tameWeilD1 q σ' τ') where
  toFun z := ⟨(LinearEquiv.prodCongr e e) z.1, by
    rw [LinearMap.mem_ker, ← tameWeilD1_equiv e hσ hτ, LinearMap.mem_ker.mp z.2, map_zero]⟩
  invFun z' := ⟨(LinearEquiv.prodCongr e e).symm z'.1, by
    rw [LinearMap.mem_ker]; apply e.injective
    rw [tameWeilD1_equiv e hσ hτ, (LinearEquiv.prodCongr e e).apply_symm_apply, map_zero]
    exact LinearMap.mem_ker.mp z'.2⟩
  left_inv z := Subtype.ext ((LinearEquiv.prodCongr e e).symm_apply_apply z.1)
  right_inv z' := Subtype.ext ((LinearEquiv.prodCongr e e).apply_symm_apply z'.1)
  map_add' z₁ z₂ := Subtype.ext ((LinearEquiv.prodCongr e e).map_add z₁.1 z₂.1)
  map_smul' c z := Subtype.ext ((LinearEquiv.prodCongr e e).map_smul c z.1)

/-- Linear equivalence on $H^1$ induced by an equivariant linear equivalence $e : V \simeq_k W$. -/
def tameWeilH1Equiv (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) :
    tameWeilH1 q σ τ ≃ₗ[k] tameWeilH1 q σ' τ' :=
  Submodule.Quotient.equiv _ _ (tameWeilKerD1Equiv e hσ hτ) <| by
    ext ⟨p', hp'⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨p, _⟩, ⟨v, hv⟩, heq⟩
      have h1 : (LinearEquiv.prodCongr e e) p = p' := congrArg Subtype.val heq
      have hv' : tameWeilD0 σ τ v = p := hv
      exact ⟨e v, by rw [← h1, ← hv', tameWeilD0_equiv e hσ hτ]⟩
    · rintro ⟨w, hw⟩
      have hp : (LinearEquiv.prodCongr e e).symm p' ∈ LinearMap.ker (tameWeilD1 q σ τ) := by
        rw [LinearMap.mem_ker]; apply e.injective
        rw [tameWeilD1_equiv e hσ hτ, (LinearEquiv.prodCongr e e).apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.mp hp'
      refine ⟨⟨(LinearEquiv.prodCongr e e).symm p', hp⟩, ⟨e.symm w, ?_⟩,
        Subtype.ext ((LinearEquiv.prodCongr e e).apply_symm_apply p')⟩
      apply (LinearEquiv.prodCongr e e).injective
      rw [tameWeilD0_equiv e hσ hτ, e.apply_symm_apply,
        (LinearEquiv.prodCongr e e).apply_symm_apply]
      exact hw

@[simp]
theorem tameWeilH1Equiv_apply (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V}
    {σ' τ' : Module.End k W} (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v))
    (z : LinearMap.ker (tameWeilD1 q σ τ)) :
    tameWeilH1Equiv e hσ hτ (tameWeilH1Mk q σ τ z) =
      tameWeilH1Mk q σ' τ'
        ⟨(LinearEquiv.prodCongr e e) z.1, by
          rw [LinearMap.mem_ker, ← tameWeilD1_equiv e hσ hτ, LinearMap.mem_ker.mp z.2,
            map_zero]⟩ := by rfl

/-- Linear equivalence on $H^2$ induced by an equivariant linear equivalence $e : V \simeq_k W$. -/
def tameWeilH2Equiv (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V} {σ' τ' : Module.End k W}
    (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v)) :
    tameWeilH2 q σ τ ≃ₗ[k] tameWeilH2 q σ' τ' :=
  Submodule.Quotient.equiv _ _ e <| by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(LinearEquiv.prodCongr e e) p, (tameWeilD1_equiv e hσ hτ p).symm⟩
    · rintro ⟨p', rfl⟩
      refine ⟨tameWeilD1 q σ τ ((LinearEquiv.prodCongr e e).symm p'),
        ⟨(LinearEquiv.prodCongr e e).symm p', rfl⟩, ?_⟩
      change e (tameWeilD1 q σ τ ((LinearEquiv.prodCongr e e).symm p')) = tameWeilD1 q σ' τ' p'
      rw [tameWeilD1_equiv e hσ hτ, (LinearEquiv.prodCongr e e).apply_symm_apply]

@[simp]
theorem tameWeilH2Equiv_apply (e : V ≃ₗ[k] W) {q : ℕ} {σ τ : Module.End k V}
    {σ' τ' : Module.End k W} (hσ : ∀ v, e (σ v) = σ' (e v)) (hτ : ∀ v, e (τ v) = τ' (e v))
    (v : V) :
    tameWeilH2Equiv e hσ hτ (tameWeilH2Mk q σ τ v) = tameWeilH2Mk q σ' τ' (e v) := by rfl

end Functoriality

end TameWeilRing

/-! ### Euler–Poincaré characteristic vanishing over a field -/

section EulerCharacteristic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- For a finite-dimensional tame Weil pair over a field $k$,
$\dim_k H^1 = \dim_k H^0 + \dim_k H^2$. -/
theorem IsTameWeilPair.finrank_tameWeilH1_eq_add {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) :
    Module.finrank k (tameWeilH1 q σ τ) =
      Module.finrank k (tameWeilH0 σ τ) + Module.finrank k (tameWeilH2 q σ τ) := by
  have hd0 := LinearMap.finrank_range_add_finrank_ker (tameWeilD0 σ τ)
  rw [← tameWeilH0_def] at hd0
  have hd1 := LinearMap.finrank_range_add_finrank_ker (tameWeilD1 q σ τ)
  rw [Module.finrank_prod] at hd1
  have hh2 : Module.finrank k (tameWeilH2 q σ τ) +
      Module.finrank k (LinearMap.range (tameWeilD1 q σ τ)) = Module.finrank k V :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (tameWeilD1 q σ τ))
  have hh1 : Module.finrank k (tameWeilH1 q σ τ) +
      Module.finrank k
        ((LinearMap.range (tameWeilD0 σ τ)).comap (LinearMap.ker (tameWeilD1 q σ τ)).subtype) =
      Module.finrank k (LinearMap.ker (tameWeilD1 q σ τ)) :=
    Submodule.finrank_quotient_add_finrank _
  let eComap :
      ((LinearMap.range (tameWeilD0 σ τ)).comap (LinearMap.ker (tameWeilD1 q σ τ)).subtype) ≃ₗ[k]
        LinearMap.range (tameWeilD0 σ τ) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, h.range_d0_le_ker_d1 y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomap := eComap.finrank_eq
  omega

/-- Euler–Poincaré characteristic vanishing: $\dim_k H^0 - \dim_k H^1 + \dim_k H^2 = 0$. -/
theorem IsTameWeilPair.eulerChar_tameWeil_eq_zero {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) :
    (Module.finrank k (tameWeilH0 σ τ) : ℤ) - Module.finrank k (tameWeilH1 q σ τ) +
      Module.finrank k (tameWeilH2 q σ τ) = 0 := by
  have hadd := h.finrank_tameWeilH1_eq_add; omega

/-- If either $H^0$ or $H^2$ is nontrivial for a finite-dimensional tame Weil pair over a field,
then $H^1$ is nontrivial. -/
theorem IsTameWeilPair.nontrivial_tameWeilH1_of_nontrivial_H0_or_H2 {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ)
    (hne : Nontrivial (tameWeilH0 σ τ) ∨ Nontrivial (tameWeilH2 q σ τ)) :
    Nontrivial (tameWeilH1 q σ τ) := by
  have hadd := h.finrank_tameWeilH1_eq_add
  rw [← Module.finrank_pos_iff (R := k), ← Module.finrank_pos_iff (R := k)] at hne
  rw [← Module.finrank_pos_iff (R := k)]; rcases hne with h0 | h2 <;> omega

/-- For a finite-dimensional tame Weil pair over a field, $H^1$ vanishes if and only if both
$H^0$ and $H^2$ vanish. -/
theorem IsTameWeilPair.subsingleton_tameWeilH1_iff {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) :
    Subsingleton (tameWeilH1 q σ τ) ↔
      Subsingleton (tameWeilH0 σ τ) ∧ Subsingleton (tameWeilH2 q σ τ) := by
  have hadd := h.finrank_tameWeilH1_eq_add
  rw [← Module.finrank_zero_iff (R := k), ← Module.finrank_zero_iff (R := k),
    ← Module.finrank_zero_iff (R := k)]; omega

/-- Equivalent `finrank` form of total acyclicity: $\dim_k H^1 = 0$ iff
$\dim_k H^0 = 0 \land \dim_k H^2 = 0$. -/
theorem IsTameWeilPair.finrank_tameWeilH1_eq_zero_iff {q : ℕ} {σ τ : Module.End k V}
    (h : IsTameWeilPair q σ τ) :
    Module.finrank k (tameWeilH1 q σ τ) = 0 ↔
      Module.finrank k (tameWeilH0 σ τ) = 0 ∧ Module.finrank k (tameWeilH2 q σ τ) = 0 := by
  have hadd := h.finrank_tameWeilH1_eq_add; omega

end EulerCharacteristic

/-! ### Cohomological-dimension-2 spectral-sequence nonvanishing criterion -/

section SpectralSequenceBase

variable {k : Type*} [CommRing k]
variable {E2 : ℤ → ℤ → Type*} [∀ p q, AddCommGroup (E2 p q)] [∀ p q, Module k (E2 p q)]

private def bidegreeCastEquiv {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    E2 p₁ q₁ ≃ₗ[k] E2 p₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl k (E2 p₁ q₁)

/-- The incoming $E_2$-page differential $E_2^{p-2, q+1} \to E_2^{p, q}$ obtained from
$d_2 : E_2^{p, q} \to E_2^{p+2, q-1}$ via $((p - 2) + 2, (q + 1) - 1) = (p, q)$. -/
def tameWeilIncomingD2 (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (p q : ℤ) :
    E2 (p - 2) (q + 1) →ₗ[k] E2 p q :=
  (bidegreeCastEquiv (E2 := E2) (sub_add_cancel p 2) (add_sub_cancel_right q 1)).toLinearMap ∘ₗ
    d2 (p - 2) (q + 1)

/-- The $E_3$-page cohomology $E_3^{p, q} = \ker(d_2^{p, q}) / \mathrm{im}(d_2^{p-2, q+1})$. -/
abbrev tameWeilE3 (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (p q : ℤ) : Type _ :=
  LinearMap.ker (d2 p q) ⧸
    (LinearMap.range (tameWeilIncomingD2 d2 p q)).comap (LinearMap.ker (d2 p q)).subtype

/-- Canonical quotient projection $\ker(d_2^{p, q}) \to E_3^{p, q}$. -/
def tameWeilE3Mk (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (p q : ℤ) :
    LinearMap.ker (d2 p q) →ₗ[k] tameWeilE3 d2 p q :=
  Submodule.mkQ _

theorem tameWeilE3Mk_def (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (p q : ℤ) :
    tameWeilE3Mk d2 p q = Submodule.mkQ _ := by rfl

/-- The canonical projection $\ker(d_2^{p, q}) \to E_3^{p, q}$ is surjective. -/
theorem tameWeilE3Mk_surjective (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (p q : ℤ) :
    Function.Surjective (tameWeilE3Mk d2 p q) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem tameWeilE3Mk_eq_zero_iff {d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)} {p q : ℤ}
    {z : LinearMap.ker (d2 p q)} :
    tameWeilE3Mk d2 p q z = 0 ↔ (z : E2 p q) ∈ LinearMap.range (tameWeilIncomingD2 d2 p q) := by
  rw [tameWeilE3Mk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

/-- If $E_2^{p, q}$ is supported in $p \in \{0, 1, 2\}$, then $d_2^{1, q} = 0$. -/
theorem tameWeilD2_one_eq_zero
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) : d2 1 q = 0 := by
  have : Subsingleton (E2 (1 + 2) (q - 1)) := hsupp 3 (q - 1) (by decide)
  exact Subsingleton.elim _ _

/-- If $E_2^{p, q}$ is supported in $p \in \{0, 1, 2\}$, then $d_2^{-1, q+1} = 0$. -/
theorem tameWeilD2_neg_one_eq_zero
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) : d2 (-1) (q + 1) = 0 := by
  have hsub : Subsingleton (E2 (-1) (q + 1)) := hsupp (-1) (q + 1) (by decide)
  exact LinearMap.ext fun x ↦ by rw [hsub.elim x 0, map_zero, LinearMap.zero_apply]

/-- The incoming differential `tameWeilIncomingD2 d2 1 q` vanishes when $E_2$ is supported in
$p \in \{0, 1, 2\}$. -/
theorem tameWeilIncomingD2_one_eq_zero
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) :
    tameWeilIncomingD2 d2 1 q = 0 := by
  dsimp only [tameWeilIncomingD2]
  rw [show d2 (1 - 2) (q + 1) = 0 from tameWeilD2_neg_one_eq_zero hsupp d2 q, LinearMap.comp_zero]

/-- If $E_2$ is supported in $p \in \{0, 1, 2\}$, then $E_3^{p, q}$ is subsingleton for
$p \notin \{0, 1, 2\}$. -/
theorem tameWeilE3_subsingleton_of_not_mem
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) {p q : ℤ}
    (hp : p ∉ ({0, 1, 2} : Set ℤ)) : Subsingleton (tameWeilE3 d2 p q) := by
  have hsub : Subsingleton (E2 p q) := hsupp p q hp
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := tameWeilE3Mk_surjective d2 p q x
  obtain ⟨b, rfl⟩ := tameWeilE3Mk_surjective d2 p q y
  exact congrArg (tameWeilE3Mk d2 p q) (Subtype.ext (hsub.elim a.1 b.1))

/-- Every higher differential $d_r : E_3^{p, q} \to E_3^{p+r, q-r+1}$ with $r \ge 3$ vanishes
identically when $E_2$ is supported in $p \in \{0, 1, 2\}$, so $E_3 = E_\infty$. -/
theorem tameWeilDr_eq_zero_of_three_le
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) {r : ℤ} (hr : 3 ≤ r)
    (dr : ∀ p q : ℤ, tameWeilE3 d2 p q →ₗ[k] tameWeilE3 d2 (p + r) (q - r + 1)) (p q : ℤ) :
    dr p q = 0 := by
  by_cases hp : p ∈ ({0, 1, 2} : Set ℤ)
  · have hpr : p + r ∉ ({0, 1, 2} : Set ℤ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; omega
    have := tameWeilE3_subsingleton_of_not_mem hsupp d2 (q := q - r + 1) hpr
    exact Subsingleton.elim _ _
  · have hsub := tameWeilE3_subsingleton_of_not_mem hsupp d2 (q := q) hp
    exact LinearMap.ext fun x ↦ by rw [hsub.elim x 0, map_zero, LinearMap.zero_apply]

/-- When $E_2$ is supported in $p \in \{0, 1, 2\}$, the $p = 1$ column on the $E_3$ page is
canonically $k$-linearly equivalent to $E_2^{1, q}$. -/
def tameWeilE3OneEquivE2One
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) :
    tameWeilE3 d2 1 q ≃ₗ[k] E2 1 q :=
  (Submodule.quotEquivOfEqBot _ (by
      rw [tameWeilIncomingD2_one_eq_zero hsupp d2 q, LinearMap.range_zero, Submodule.comap_bot,
        Submodule.ker_subtype])).trans <|
    (LinearEquiv.ofEq _ ⊤ (by rw [tameWeilD2_one_eq_zero hsupp d2 q, LinearMap.ker_zero])).trans
      Submodule.topEquiv

@[simp]
theorem tameWeilE3OneEquivE2One_apply
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) (z : LinearMap.ker (d2 1 q)) :
    tameWeilE3OneEquivE2One hsupp d2 q (tameWeilE3Mk d2 1 q z) = z.1 := by rfl

@[simp]
theorem tameWeilE3OneEquivE2One_symm_apply
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1)) (q : ℤ) (x : E2 1 q) :
    (tameWeilE3OneEquivE2One hsupp d2 q).symm x =
      tameWeilE3Mk d2 1 q
        ⟨x, by rw [tameWeilD2_one_eq_zero hsupp d2 q]; exact LinearMap.mem_ker.mpr rfl⟩ := by rfl

end SpectralSequenceBase

section SpectralSequenceField

variable {k : Type*} [Field k]
variable {E2 : ℤ → ℤ → Type*} [∀ p q, AddCommGroup (E2 p q)] [∀ p q, Module k (E2 p q)]
variable [∀ p q, FiniteDimensional k (E2 p q)]

/-- Row-wise nonvanishing on the $p = 1$ column from Euler-characteristic balance
$\dim_k E_2^{1, q} = \dim_k E_2^{0, q} + \dim_k E_2^{2, q}$. -/
theorem nontrivial_tameWeilE2_one_of_zero_or_two (q : ℤ)
    (hbal : Module.finrank k (E2 1 q) =
      Module.finrank k (E2 0 q) + Module.finrank k (E2 2 q))
    (hne : Nontrivial (E2 0 q) ∨ Nontrivial (E2 2 q)) : Nontrivial (E2 1 q) := by
  rw [← Module.finrank_pos_iff (R := k), ← Module.finrank_pos_iff (R := k)] at hne
  rw [← Module.finrank_pos_iff (R := k)]; rcases hne with h0 | h2 <;> omega

/-- Cohomological-dimension-$2$ spectral-sequence nonvanishing criterion: if $E_2^{p, q}$ is
supported in $p \in \{0, 1, 2\}$ with $\dim_k E_2^{1, q} = \dim_k E_2^{0, q} + \dim_k E_2^{2, q}$
for every $q \in \mathbb{Z}$, and some $E_2^{0, q}$ or $E_2^{2, q}$ is nontrivial, then both
$E_2^{1, q}$ and the permanent column $E_3^{1, q}$ are nontrivial for some $q \in \mathbb{Z}$. -/
theorem exists_nontrivial_tameWeilE2_and_E3_one
    (hsupp : ∀ p q : ℤ, p ∉ ({0, 1, 2} : Set ℤ) → Subsingleton (E2 p q))
    (hbal : ∀ q : ℤ, Module.finrank k (E2 1 q) =
      Module.finrank k (E2 0 q) + Module.finrank k (E2 2 q))
    (d2 : ∀ p q : ℤ, E2 p q →ₗ[k] E2 (p + 2) (q - 1))
    (hne : ∃ q : ℤ, Nontrivial (E2 0 q) ∨ Nontrivial (E2 2 q)) :
    ∃ q : ℤ, Nontrivial (E2 1 q) ∧ Nontrivial (tameWeilE3 d2 1 q) := by
  obtain ⟨q, hq⟩ := hne
  have h1 : Nontrivial (E2 1 q) := nontrivial_tameWeilE2_one_of_zero_or_two q (hbal q) hq
  exact ⟨q, h1, (tameWeilE3OneEquivE2One hsupp d2 q).symm.injective.nontrivial⟩

end SpectralSequenceField

/-! ### Tame Steinberg extension, total acyclicity, and sharp witnesses -/

section TameSteinberg

variable {k : Type*}

/-- The diagonal Frobenius endomorphism $\sigma = \mathrm{diag}(q^{-1}, 1)$ on $k^2$. -/
def tameSteinbergSigma [Field k] (q : ℕ) : Module.End k (Fin 2 → k) where
  toFun v := ![(q : k)⁻¹ * v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

@[simp, grind =]
theorem tameSteinbergSigma_apply [Field k] (q : ℕ) (v : Fin 2 → k) :
    tameSteinbergSigma q v = ![(q : k)⁻¹ * v 0, v 1] := by rfl

/-- The unipotent monodromy endomorphism $\tau = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
on $k^2$. -/
def tameSteinbergTau [CommSemiring k] : Module.End k (Fin 2 → k) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_assoc, add_left_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]

@[simp, grind =]
theorem tameSteinbergTau_apply [CommSemiring k] (v : Fin 2 → k) :
    tameSteinbergTau v = ![v 0 + v 1, v 1] := by rfl

/-- Explicit powers of the unipotent monodromy operator: $\tau^n(x, y) = (x + n y, y)$. -/
theorem tameSteinbergTau_pow_apply [CommSemiring k] (n : ℕ) (v : Fin 2 → k) :
    (tameSteinbergTau ^ n) v = ![v 0 + (n : k) * v 1, v 1] := by
  induction n with
  | zero => ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, tameSteinbergTau_apply]
    ext i; fin_cases i <;> simp [add_mul, add_assoc]

/-- Explicit formula for the tame norm operator $N_q(\tau)$ on $k^2$. -/
theorem tameNormOp_tameSteinbergTau_apply [CommSemiring k] (q : ℕ) (v : Fin 2 → k) :
    tameNormOp q (tameSteinbergTau (k := k)) v =
      ![(q : k) * v 0 + (∑ i ∈ Finset.range q, (i : k)) * v 1, (q : k) * v 1] := by
  ext i; fin_cases i
  · simp [tameNormOp_apply, tameSteinbergTau_pow_apply, Finset.sum_add_distrib, Finset.sum_mul]
  · simp [tameNormOp_apply, tameSteinbergTau_pow_apply]

/-- The distinguished $1$-dimensional cyclotomic submodule $\mathrm{span}_k\{e_0\} \subseteq k^2$
of the tame Steinberg extension $0 \to \mathbf{1}(1) \to E_q \to \mathbf{1} \to 0$. -/
def tameSteinbergSub (k : Type*) [CommSemiring k] : Submodule k (Fin 2 → k) :=
  Submodule.span k {![(1 : k), 0]}

theorem tameSteinbergSub_def (k : Type*) [CommSemiring k] :
    tameSteinbergSub k = Submodule.span k {![(1 : k), 0]} := by rfl

@[simp, grind =]
theorem mem_tameSteinbergSub_iff [CommSemiring k] {v : Fin 2 → k} :
    v ∈ tameSteinbergSub k ↔ v 1 = 0 := by
  rw [tameSteinbergSub_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro hv1; exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1]⟩

variable [Field k]

/-- The tame Steinberg endomorphisms $(\sigma, \tau)$ satisfy the tame Weil relation
$\tau \circ \sigma = \sigma \circ \tau^q$ whenever $(q : k) \neq 0$. -/
theorem isTameWeilPair_tameSteinberg {q : ℕ} (hq0 : (q : k) ≠ 0) :
    IsTameWeilPair q (tameSteinbergSigma (k := k) q) tameSteinbergTau := by
  rw [isTameWeilPair_iff]; ext v i; fin_cases i
  · simp only [LinearMap.comp_apply, tameSteinbergSigma_apply, tameSteinbergTau_apply,
      tameSteinbergTau_pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  · simp [tameSteinbergTau_pow_apply]

/-- The cyclotomic submodule `tameSteinbergSub k` has dimension $1$ over $k$. -/
theorem finrank_tameSteinbergSub : Module.finrank k (tameSteinbergSub k) = 1 := by
  let e : tameSteinbergSub k ≃ₗ[k] k :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun a ↦ ⟨![a, 0], mem_tameSteinbergSub_iff.mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [mem_tameSteinbergSub_iff.mp v.2]
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- The $1$-dimensional submodule $\mathrm{span}_k\{e_0\}$ is $(\sigma, \tau)$-invariant, with
$\sigma$ acting by $q^{-1}$ and $\tau$ acting trivially (the Tate twist $\mathbf{1}(1)$). -/
theorem tameSteinberg_sub_invariant (q : ℕ) :
    Module.finrank k (tameSteinbergSub k) = 1 ∧
      ∀ v ∈ tameSteinbergSub k,
        tameSteinbergSigma q v ∈ tameSteinbergSub k ∧
          tameSteinbergTau v ∈ tameSteinbergSub k ∧
          tameSteinbergSigma q v = (q : k)⁻¹ • v ∧
          tameSteinbergTau v = v := by
  refine ⟨finrank_tameSteinbergSub, fun v hv ↦ ?_⟩
  have hv1 : v 1 = 0 := mem_tameSteinbergSub_iff.mp hv
  exact ⟨by simp [hv1], by simp [hv1], by ext i; fin_cases i <;> simp [hv1],
    by ext i; fin_cases i <;> simp [hv1]⟩

/-- The quotient $k^2 / \mathrm{span}_k\{e_0\}$ has dimension $1$ over $k$. -/
theorem finrank_tameSteinbergQuot :
    Module.finrank k ((Fin 2 → k) ⧸ tameSteinbergSub k) = 1 := by
  have h := Submodule.finrank_quotient_add_finrank (tameSteinbergSub k)
  rw [finrank_tameSteinbergSub, Module.finrank_fin_fun] at h; omega

/-- The quotient $k^2 / \mathrm{span}_k\{e_0\}$ is $1$-dimensional with both $\sigma$ and $\tau$
acting trivially (the trivial tame Weil representation $\mathbf{1}$). -/
theorem tameSteinberg_quot_trivial (q : ℕ) :
    Module.finrank k ((Fin 2 → k) ⧸ tameSteinbergSub k) = 1 ∧
      (∀ v : Fin 2 → k,
        Submodule.Quotient.mk (p := tameSteinbergSub k) (tameSteinbergSigma q v) =
          Submodule.Quotient.mk v) ∧
      (∀ v : Fin 2 → k,
        Submodule.Quotient.mk (p := tameSteinbergSub k) (tameSteinbergTau v) =
          Submodule.Quotient.mk v) := by
  refine ⟨finrank_tameSteinbergQuot, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Submodule.Quotient.eq, mem_tameSteinbergSub_iff]; simp
  · rw [Submodule.Quotient.eq, mem_tameSteinbergSub_iff]; simp

private theorem inv_ne_one_of_ne {q : ℕ} (hq0 : (q : k) ≠ 0) (hq1 : (q : k) ≠ 1) :
    (q : k)⁻¹ ≠ 1 := fun h ↦ hq1 <| by
  have hq := congrArg (fun x : k ↦ (q : k) * x) h
  simpa [mul_inv_cancel₀ hq0] using hq.symm

/-- Degree-$0$ acyclicity of the tame Steinberg extension: $H^0(E_q) = 0$ whenever
$(q : k) \neq 0$ and $(q : k) \neq 1$. -/
theorem tameSteinberg_subsingleton_H0 {q : ℕ} (hq0 : (q : k) ≠ 0) (hq1 : (q : k) ≠ 1) :
    Subsingleton (tameWeilH0 (tameSteinbergSigma (k := k) q) tameSteinbergTau) := by
  rw [subsingleton_tameWeilH0_iff, Submodule.eq_bot_iff]
  intro v hv; rw [mem_tameWeilH0_iff] at hv
  have hv1 : v 1 = 0 := by simpa using congrFun hv.1 0
  have hv0 : v 0 = 0 := by
    have h0 := congrFun hv.2 0
    simp only [tameSteinbergSigma_apply, Matrix.cons_val_zero] at h0
    have hmul : ((q : k)⁻¹ - 1) * v 0 = 0 := by rw [sub_mul, one_mul, h0, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (inv_ne_one_of_ne hq0 hq1))
  ext i; fin_cases i <;> simp [hv0, hv1]

/-- Degree-$2$ acyclicity of the tame Steinberg extension: $H^2(E_q) = 0$ whenever
$(q : k) \neq 1$. -/
theorem tameSteinberg_subsingleton_H2 {q : ℕ} (hq1 : (q : k) ≠ 1) :
    Subsingleton (tameWeilH2 q (tameSteinbergSigma (k := k) q) tameSteinbergTau) := by
  rw [subsingleton_tameWeilH2_iff]; intro b
  let S : k := ∑ i ∈ Finset.range q, (i : k)
  let u₁ : k := ((q : k) - 1)⁻¹ * b 1
  let w₁ : k := (q : k)⁻¹ * S * u₁ - b 0
  refine ⟨(![0, u₁], ![0, w₁]), ?_⟩
  ext i; fin_cases i
  · simp only [tameWeilD1_apply, LinearMap.sub_apply, LinearMap.comp_apply, one_apply_eq_self,
      tameNormOp_tameSteinbergTau_apply, tameSteinbergSigma_apply, tameSteinbergTau_apply,
      Pi.sub_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
      sub_zero]
    dsimp only [S, w₁]; ring
  · have hqsub : (q : k) - 1 ≠ 0 := sub_ne_zero.mpr hq1
    simp only [tameWeilD1_apply, LinearMap.sub_apply, LinearMap.comp_apply, one_apply_eq_self,
      tameNormOp_tameSteinbergTau_apply, tameSteinbergSigma_apply, tameSteinbergTau_apply,
      Pi.sub_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, sub_zero]
    calc (q : k) * u₁ - u₁ = ((q : k) - 1) * (((q : k) - 1)⁻¹ * b 1) := by dsimp only [u₁]; ring
      _ = b 1 := by rw [← mul_assoc, mul_inv_cancel₀ hqsub, one_mul]

/-- Degree-$1$ acyclicity of the tame Steinberg extension: $H^1(E_q) = 0$ whenever
$(q : k) \neq 0$ and $(q : k) \neq 1$. -/
theorem tameSteinberg_subsingleton_H1 {q : ℕ} (hq0 : (q : k) ≠ 0) (hq1 : (q : k) ≠ 1) :
    Subsingleton (tameWeilH1 q (tameSteinbergSigma (k := k) q) tameSteinbergTau) :=
  (isTameWeilPair_tameSteinberg hq0).subsingleton_tameWeilH1_iff.mpr
    ⟨tameSteinberg_subsingleton_H0 hq0 hq1, tameSteinberg_subsingleton_H2 hq1⟩

/-- Total acyclicity of the tame Steinberg extension $E_q$:
$\dim_k H^0(E_q) = \dim_k H^1(E_q) = \dim_k H^2(E_q) = 0$ whenever
$(q : k) \neq 0$ and $(q : k) \neq 1$. -/
theorem tameSteinberg_finrank_all_zero {q : ℕ} (hq0 : (q : k) ≠ 0) (hq1 : (q : k) ≠ 1) :
    Module.finrank k (tameWeilH0 (tameSteinbergSigma (k := k) q) tameSteinbergTau) = 0 ∧
      Module.finrank k (tameWeilH1 q (tameSteinbergSigma (k := k) q) tameSteinbergTau) = 0 ∧
      Module.finrank k (tameWeilH2 q (tameSteinbergSigma (k := k) q) tameSteinbergTau) = 0 := by
  have := tameSteinberg_subsingleton_H0 (k := k) hq0 hq1
  have := tameSteinberg_subsingleton_H1 (k := k) hq0 hq1
  have := tameSteinberg_subsingleton_H2 (k := k) hq1
  exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton⟩

/-- The split pair $(\mathrm{diag}(q^{-1}, 1), 1)$ satisfies the tame Weil relation for every
$q \in \mathbb{N}$. -/
theorem isTameWeilPair_tameSplit (q : ℕ) :
    IsTameWeilPair q (tameSteinbergSigma (k := k) q) 1 :=
  isTameWeilPair_one_right q _

/-- Sharp split witness: for the split direct sum $\mathbf{1}(1) \oplus \mathbf{1}$ with
$\sigma = \mathrm{diag}(q^{-1}, 1)$ and $\tau = 1$, whenever $(q : k) \neq 0$ and $(q : k) \neq 1$,
the cohomology dimensions are $(1, 2, 1)$ rather than $(0, 0, 0)$. -/
theorem tameSplit_finrank_eq {q : ℕ} (hq0 : (q : k) ≠ 0) (hq1 : (q : k) ≠ 1) :
    Module.finrank k (tameWeilH0 (tameSteinbergSigma (k := k) q) 1) = 1 ∧
      Module.finrank k (tameWeilH1 q (tameSteinbergSigma (k := k) q) 1) = 2 ∧
      Module.finrank k (tameWeilH2 q (tameSteinbergSigma (k := k) q) 1) = 1 := by
  have h0_mem : ∀ v : Fin 2 → k, v ∈ tameWeilH0 (tameSteinbergSigma (k := k) q) 1 ↔ v 0 = 0 := by
    intro v; rw [mem_tameWeilH0_iff]
    constructor
    · rintro ⟨_, hσ⟩
      have h0 := congrFun hσ 0
      simp only [tameSteinbergSigma_apply, Matrix.cons_val_zero] at h0
      have hmul : ((q : k)⁻¹ - 1) * v 0 = 0 := by rw [sub_mul, one_mul, h0, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (inv_ne_one_of_ne hq0 hq1))
    · intro hv0; exact ⟨rfl, by ext i; fin_cases i <;> simp [hv0]⟩
  let e0 : tameWeilH0 (tameSteinbergSigma (k := k) q) 1 ≃ₗ[k] k :=
    { toFun := fun v ↦ v.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun a ↦ ⟨![0, a], (h0_mem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [(h0_mem v.1).mp v.2]
      right_inv := fun _ ↦ rfl }
  have h0 : Module.finrank k (tameWeilH0 (tameSteinbergSigma (k := k) q) 1) = 1 := by
    rw [e0.finrank_eq, Module.finrank_self]
  have hr1 : LinearMap.range (tameWeilD1 q (tameSteinbergSigma (k := k) q) 1) =
      LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) (0 : Fin 2)) := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      simp only [tameWeilD1_apply, LinearMap.sub_apply, LinearMap.comp_apply, one_apply_eq_self,
        tameNormOp_one_right_apply, tameSteinbergSigma_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, sub_self, LinearMap.zero_apply, Pi.zero_apply, sub_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul, sub_self]
    · intro hv0
      have hqsub : (q : k) - 1 ≠ 0 := sub_ne_zero.mpr hq1
      refine ⟨(![0, ((q : k) - 1)⁻¹ * v 1], 0), ?_⟩
      ext i; fin_cases i
      · simp [hv0]
      · simp only [tameWeilD1_apply, LinearMap.sub_apply, LinearMap.comp_apply, one_apply_eq_self,
          tameNormOp_one_right_apply, tameSteinbergSigma_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self,
          LinearMap.zero_apply, Pi.zero_apply, sub_zero]
        calc (q : k) * (((q : k) - 1)⁻¹ * v 1) - ((q : k) - 1)⁻¹ * v 1
            = ((q : k) - 1) * (((q : k) - 1)⁻¹ * v 1) := by ring
          _ = v 1 := by rw [← mul_assoc, mul_inv_cancel₀ hqsub, one_mul]
  let e2 : tameWeilH2 q (tameSteinbergSigma (k := k) q) 1 ≃ₗ[k] k :=
    (Submodule.quotEquivOfEq _ _ hr1).trans
      ((LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) (0 : Fin 2)).quotKerEquivOfSurjective
        fun a ↦ ⟨![a, 0], rfl⟩)
  have h2 : Module.finrank k (tameWeilH2 q (tameSteinbergSigma (k := k) q) 1) = 1 := by
    rw [e2.finrank_eq, Module.finrank_self]
  have h1 : Module.finrank k (tameWeilH1 q (tameSteinbergSigma (k := k) q) 1) = 2 := by
    rw [(isTameWeilPair_tameSplit q).finrank_tameWeilH1_eq_add, h0, h2]
  exact ⟨h0, h1, h2⟩

end TameSteinberg

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- The coordinate-swap endomorphism $(x, y) \mapsto (y, x)$ on $\mathbb{Q}^2$. -/
def tameSwapEndRat : Module.End ℚ (Fin 2 → ℚ) where
  toFun v := ![v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem tameSwapEndRat_apply (v : Fin 2 → ℚ) : tameSwapEndRat v = ![v 1, v 0] := by rfl

/-- The diagonal endomorphism $(x, y) \mapsto (2x, y)$ on $\mathbb{Q}^2$. -/
def tameDiagEndRat : Module.End ℚ (Fin 2 → ℚ) where
  toFun v := ![2 * v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

@[simp, grind =]
theorem tameDiagEndRat_apply (v : Fin 2 → ℚ) : tameDiagEndRat v = ![2 * v 0, v 1] := by rfl

/-- Negative witness on the `[Nontrivial]` carrier $\mathbb{Q}^2$: the coordinate swap
$\sigma = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and diagonal operator
$\tau = \mathrm{diag}(2, 1)$ do not form a tame Weil pair for $q = 2$. -/
theorem not_isTameWeilPair_swap_diag :
    ¬ IsTameWeilPair 2 tameSwapEndRat tameDiagEndRat := by
  intro h
  have h1 := congrFun (h.apply ![1, 0]) 1
  simp [pow_two] at h1
  norm_num at h1

/-- Positive `[Nontrivial]` witness over $\mathbb{Q}$ at $q = 2$: the tame Steinberg extension is a
tame Weil pair with total acyclicity, while the split pair has cohomology dimensions $(1, 2, 1)$. -/
theorem tameSteinberg_and_split_rat_two :
    IsTameWeilPair 2 (tameSteinbergSigma (k := ℚ) 2) tameSteinbergTau ∧
      (Module.finrank ℚ (tameWeilH0 (tameSteinbergSigma (k := ℚ) 2) tameSteinbergTau) = 0 ∧
        Module.finrank ℚ (tameWeilH1 2 (tameSteinbergSigma (k := ℚ) 2) tameSteinbergTau) = 0 ∧
        Module.finrank ℚ (tameWeilH2 2 (tameSteinbergSigma (k := ℚ) 2) tameSteinbergTau) = 0) ∧
      (Module.finrank ℚ (tameWeilH0 (tameSteinbergSigma (k := ℚ) 2) 1) = 1 ∧
        Module.finrank ℚ (tameWeilH1 2 (tameSteinbergSigma (k := ℚ) 2) 1) = 2 ∧
        Module.finrank ℚ (tameWeilH2 2 (tameSteinbergSigma (k := ℚ) 2) 1) = 1) := by
  have hq0 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hq1 : ((2 : ℕ) : ℚ) ≠ 1 := by norm_num
  exact ⟨isTameWeilPair_tameSteinberg hq0,
    tameSteinberg_finrank_all_zero hq0 hq1,
    tameSplit_finrank_eq hq0 hq1⟩

end ConcreteWitnesses

end Representation
