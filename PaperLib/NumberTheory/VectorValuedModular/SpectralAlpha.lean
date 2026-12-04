module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Spectral Phase Invariant $\alpha(M)$ of Finite-Order Complex Endomorphisms

This module formalizes the intrinsic spectral phase invariant
$\alpha(M) = \sum_{j=0}^{m-1} (j / m) \dim_{\mathbb{C}} \ker(M - e^{2\pi i j / m} \cdot 1)$
attached to $M \in \mathrm{End}_{\mathbb{C}}(V)$ at $m = \mathrm{ord}(M)$ ($\alpha(M) = 0$ when $M$
is not of finite order), proves its exponent-independence across all positive multiples of
$\mathrm{ord}(M)$ together with conjugation invariance and product additivity, and establishes
closed-form trace formulas for $M^2 = 1$ and $M^3 = 1$ via Lagrange spectral idempotents.

## Main declarations

- `LinearMap.spectralAlpha`, `LinearMap.spectralAlpha_def`: intrinsic spectral phase invariant.
- `LinearMap.spectralAlpha_eq_sum_of_pow_eq_one`, `LinearMap.spectralAlpha_one`,
  `LinearMap.spectralAlpha_of_not_isOfFinOrder`, `LinearMap.spectralAlpha_of_subsingleton`,
  `LinearMap.spectralAlpha_conj`, `LinearMap.spectralAlpha_prodMap`,
  `LinearMap.spectralAlpha_exp_smul_one`, `LinearMap.spectralAlpha_neg_one`: exponent-independence,
  conjugation invariance, direct-sum additivity, and scalar-operator evaluation.
- `LinearMap.alphaOrderTwo`, `LinearMap.alphaOrderTwo_def`, `LinearMap.alphaOrderTwo_zero`,
  `LinearMap.alphaOrderTwo_add`, `LinearMap.alphaOrderTwo_sum`, `LinearMap.alphaOrderTwo_neg_one`,
  `LinearMap.alphaOrderThree`, `LinearMap.alphaOrderThree_def`, `LinearMap.alphaOrderThree_zero`,
  `LinearMap.alphaOrderThree_add`, `LinearMap.alphaOrderThree_sum`,
  `LinearMap.alphaOrderThree_exp_two_pi_I_div_three`: closed-form order-$2$ and order-$3$ functions.
- `LinearMap.spectralAlpha_eq_finrank_ker_add_one_div_two`,
  `LinearMap.isCompl_ker_sub_one_ker_add_one`,
  `LinearMap.finrank_eq_finrank_ker_sub_one_add_ker_add_one`,
  `LinearMap.trace_eq_finrank_sub_of_pow_two_eq_one`, `LinearMap.spectralAlpha_of_pow_two_eq_one`,
  `LinearMap.spectralAlpha_eq_of_pow_three_eq_one`,
  `LinearMap.isInternal_eigenspaces_of_pow_three_eq_one`,
  `LinearMap.finrank_eq_sum_eigenspaces_of_pow_three_eq_one`,
  `LinearMap.trace_eq_of_pow_three_eq_one`, `LinearMap.trace_sq_eq_of_pow_three_eq_one`,
  `LinearMap.spectralAlpha_of_pow_three_eq_one`: eigenspace and trace formulas for $M^2 = 1$ and
  $M^3 = 1$.
- `LinearMap.exists_order_two_spectralAlpha_witness`,
  `LinearMap.exists_order_three_spectralAlpha_witness`: non-scalar witnesses on `Fin 2 → ℂ`.
-/

public section

namespace LinearMap

private lemma two_pi_mul_I_ne_zero : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma dvd_of_exp_two_pi_I_mul_div_eq_one {b : ℕ} (hb : 0 < b) {a : ℤ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (b : ℂ)) = 1) : (b : ℤ) ∣ a := by
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  have h1 := (div_eq_iff (Nat.cast_ne_zero.mpr hb.ne')).mp hn
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * (n : ℂ)) = 0 := by
    linear_combination h1
  have h3 : (a : ℂ) = (((b : ℤ) * n : ℤ) : ℂ) := by
    push_cast; exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_pi_mul_I_ne_zero)
  exact ⟨n, Int.cast_injective h3⟩

private lemma exp_two_pi_I_mul_div_ne_of_ne {m j k : ℕ} (hj : j < m) (hk : k < m) (hjk : j ≠ k) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) ≠
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by
  intro heq
  have hm : 0 < m := Nat.zero_lt_of_lt hj
  have hdiv :
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (m : ℂ)) = 1 := by
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) -
          2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) := by push_cast; ring
    rw [hexp, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  rcases dvd_of_exp_two_pi_I_mul_div_eq_one hm hdiv with ⟨n, hn⟩
  have hn0 : n = 0 := by
    have hlo : -(m : ℤ) < (j : ℤ) - (k : ℤ) := by omega
    have hhi : (j : ℤ) - (k : ℤ) < (m : ℤ) := by omega
    rw [hn] at hlo hhi; nlinarith
  rw [hn0, mul_zero] at hn; omega

private lemma apply_pow_of_mem_ker_sub_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : Module.End ℂ V} {c : ℂ} {v : V} (hv : v ∈ LinearMap.ker (M - c • 1)) (k : ℕ) :
    (M ^ k) v = (c ^ k) • v := by
  have hv' : M v = c • v := by
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero] at hv
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv', smul_smul, mul_comm, ← pow_succ']

private lemma ker_sub_smul_eq_bot_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : Module.End ℂ V} {d : ℕ} (hMd : M ^ d = 1) {c : ℂ} (hc : c ^ d ≠ 1) :
    LinearMap.ker (M - c • 1) = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  have hpow := apply_pow_of_mem_ker_sub_smul hv d
  rw [hMd, one_apply_eq_self] at hpow
  have hzero : (1 - c ^ d) • v = 0 := by rw [sub_smul, one_smul, ← hpow, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc.symm)

/-! ### Intrinsic spectral phase invariant `spectralAlpha` -/

section SpectralAlpha

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The intrinsic spectral phase invariant
$\alpha(M) = \sum_{j=0}^{m-1} (j / m) \dim_{\mathbb{C}} \ker(M - e^{2\pi i j / m} \cdot 1)$
of $M \in \mathrm{End}_{\mathbb{C}}(V)$ at $m = \mathrm{ord}(M)$ ($\alpha(M) = 0$ when $M$ is not of
finite multiplicative order). -/
noncomputable def spectralAlpha (M : Module.End ℂ V) : ℂ :=
  ∑ j ∈ Finset.range (orderOf M), ((j : ℂ) / (orderOf M : ℂ)) *
    (Module.finrank ℂ
      (LinearMap.ker
        (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (orderOf M : ℂ)) • 1)) : ℂ)

/-- Definitional unfolding of `LinearMap.spectralAlpha`. -/
theorem spectralAlpha_def (M : Module.End ℂ V) :
    spectralAlpha M =
      ∑ j ∈ Finset.range (orderOf M), ((j : ℂ) / (orderOf M : ℂ)) *
        (Module.finrank ℂ
          (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (orderOf M : ℂ)) • 1)) : ℂ) :=
  by rfl

/-- The spectral phase invariant of the identity endomorphism vanishes. -/
@[simp, grind =]
theorem spectralAlpha_one : spectralAlpha (1 : Module.End ℂ V) = 0 := by simp [spectralAlpha_def]

/-- Any endomorphism $M \in \mathrm{End}_{\mathbb{C}}(V)$ not of finite multiplicative order has
$\alpha(M) = 0$. -/
theorem spectralAlpha_of_not_isOfFinOrder {M : Module.End ℂ V} (h : ¬ IsOfFinOrder M) :
    spectralAlpha M = 0 := by rw [spectralAlpha_def, orderOf_eq_zero h]; simp

/-- On a subsingleton complex module $V$, every endomorphism has $\alpha(M) = 0$. -/
theorem spectralAlpha_of_subsingleton [Subsingleton V] (M : Module.End ℂ V) :
    spectralAlpha M = 0 := by
  rw [spectralAlpha_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [Module.finrank_zero_of_subsingleton]

/-- **Exponent-independence of `LinearMap.spectralAlpha`**: for $M \in \mathrm{End}_{\mathbb{C}}(V)$
and any positive integer $m > 0$ with $M^m = 1$, $\alpha(M)$ coincides with the $m$-th root-of-unity
eigenspace sum $\sum_{j=0}^{m-1} (j / m) \dim_{\mathbb{C}} \ker(M - e^{2\pi i j / m} \cdot 1)$. -/
theorem spectralAlpha_eq_sum_of_pow_eq_one {M : Module.End ℂ V} {m : ℕ}
    (hm : 0 < m) (hM : M ^ m = 1) :
    spectralAlpha M =
      ∑ j ∈ Finset.range m, ((j : ℂ) / (m : ℂ)) *
        (Module.finrank ℂ
          (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) := by
  set d := orderOf M with hd_def
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hM⟩)
  have hMd : M ^ d = 1 := pow_orderOf_eq_one M
  have hd_dvd : d ∣ m := orderOf_dvd_of_pow_eq_one hM
  rcases hd_dvd with ⟨q, hm_eq⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp [hm_eq] at hm
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let term : ℕ → ℂ := fun r ↦ ((r : ℂ) / (m : ℂ)) *
    (Module.finrank ℂ
      (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) • 1)) : ℂ)
  have hsub : (Finset.range d).image (· * q) ⊆ Finset.range m := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢; exact hm_eq ▸ Nat.mul_lt_mul_of_pos_right hj hq_pos
  have hzero : ∀ r ∈ Finset.range m, r ∉ (Finset.range d).image (· * q) → term r = 0 := by
    intro r hr hnotmem
    have hndvd : ¬ (q ∣ r) := by
      rintro ⟨j, rfl⟩; refine hnotmem (Finset.mem_image.mpr ⟨j, ?_, mul_comm j q⟩)
      rw [Finset.mem_range] at hr ⊢; rw [hm_eq, mul_comm d q] at hr
      exact Nat.lt_of_mul_lt_mul_left hr
    let ζ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
    have hζd : ζ ^ d ≠ 1 := by
      intro h1; rw [← Complex.exp_nat_mul] at h1
      have hexp_eq : (d : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)) =
          2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) / (q : ℂ) := by
        rw [hm_eq]; push_cast; field_simp [hdC, hqC]
      rw [hexp_eq] at h1
      exact hndvd (Int.natCast_dvd_natCast.mp (dvd_of_exp_two_pi_I_mul_div_eq_one hq_pos h1))
    change ((r : ℂ) / (m : ℂ)) * (Module.finrank ℂ (LinearMap.ker (M - ζ • 1)) : ℂ) = 0
    rw [ker_sub_smul_eq_bot_of_pow_eq_one hMd hζd, finrank_bot, Nat.cast_zero, mul_zero]
  change spectralAlpha M = ∑ r ∈ Finset.range m, term r
  rw [← Finset.sum_subset hsub hzero]
  have hinj : Set.InjOn (· * q) ↑(Finset.range d) :=
    fun _ _ _ _ h ↦ mul_left_injective₀ hq_pos.ne' h
  rw [Finset.sum_image hinj, spectralAlpha_def, ← hd_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfrac1 : ((j * q : ℕ) : ℂ) / (m : ℂ) = (j : ℂ) / (d : ℂ) := by
    rw [hm_eq]; push_cast; field_simp [hdC, hqC]
  have hfrac2 : 2 * (Real.pi : ℂ) * Complex.I * ((j * q : ℕ) : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ) := by
    rw [hm_eq]; push_cast; field_simp [hdC, hqC]
  dsimp only [term]; rw [hfrac1, hfrac2]

private lemma conj_pow {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (M : Module.End ℂ V) (k : ℕ) : (e.conj M) ^ k = e.conj (M ^ k) := by
  induction k with
  | zero => ext w; simp [LinearEquiv.conj_apply]
  | succ k ih =>
    ext w; rw [pow_succ, mul_apply_eq_comp, ih]; simp [pow_succ, LinearEquiv.conj_apply]

private lemma orderOf_conj {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (M : Module.End ℂ V) : orderOf (e.conj M) = orderOf M := by
  have hconj1 : e.conj (1 : Module.End ℂ V) = 1 := by ext w; simp [LinearEquiv.conj_apply]
  rw [orderOf_eq_orderOf_iff]; intro n; rw [conj_pow]
  exact ⟨fun h ↦ e.conj.injective (h.trans hconj1.symm), fun h ↦ by rw [h, hconj1]⟩

private noncomputable def kerConjSubSMulEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (M : Module.End ℂ V) (c : ℂ) :
    LinearMap.ker (M - c • 1) ≃ₗ[ℂ] LinearMap.ker (e.conj M - c • 1) where
  toFun x := ⟨e x.1, LinearMap.mem_ker.mpr <| by
    have hx := LinearMap.mem_ker.mp x.2
    have h1 : (e.conj M) (e x.1) = e (M x.1) := by simp [LinearEquiv.conj_apply]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, h1, ← map_smul, ← map_sub,
      hx, map_zero]⟩
  map_add' x y := by ext; exact map_add e x.1 y.1
  map_smul' r x := by ext; exact map_smul e r x.1
  invFun y := ⟨e.symm y.1, LinearMap.mem_ker.mpr <| e.injective <| by
    have hy := LinearMap.mem_ker.mp y.2
    have h1 : e (M (e.symm y.1)) = (e.conj M) y.1 := by simp [LinearEquiv.conj_apply]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hy
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      e.apply_symm_apply, h1, hy, map_zero]⟩
  left_inv x := by ext; exact e.symm_apply_apply x.1
  right_inv y := by ext; exact e.apply_symm_apply y.1

/-- Conjugating an endomorphism $M \in \mathrm{End}_{\mathbb{C}}(V)$ by a complex linear equivalence
$e : V \simeq_{\mathbb{C}} W$ preserves `LinearMap.spectralAlpha`. -/
theorem spectralAlpha_conj {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (M : Module.End ℂ V) : spectralAlpha (e.conj M) = spectralAlpha M := by
  rw [spectralAlpha_def, spectralAlpha_def, orderOf_conj]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(kerConjSubSMulEquiv e M _).finrank_eq]

private lemma prodMap_pow {W : Type*} [AddCommGroup W] [Module ℂ W]
    (M₁ : Module.End ℂ V) (M₂ : Module.End ℂ W) (k : ℕ) :
    (M₁.prodMap M₂) ^ k = (M₁ ^ k).prodMap (M₂ ^ k) := by
  induction k with
  | zero => ext x <;> simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext x <;> rfl

/-- **Direct-sum / product additivity of `LinearMap.spectralAlpha`**: for finite-order endomorphisms
$M_1 \in \mathrm{End}_{\mathbb{C}}(V)$ and $M_2 \in \mathrm{End}_{\mathbb{C}}(W)$ on
finite-dimensional complex vector spaces, $\alpha(M_1 \times M_2) = \alpha(M_1) + \alpha(M_2)$. -/
theorem spectralAlpha_prodMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {M₁ : Module.End ℂ V} {M₂ : Module.End ℂ W}
    (h₁ : IsOfFinOrder M₁) (h₂ : IsOfFinOrder M₂) :
    spectralAlpha (M₁.prodMap M₂) = spectralAlpha M₁ + spectralAlpha M₂ := by
  set m := Nat.lcm (orderOf M₁) (orderOf M₂) with hm_def
  have hm : 0 < m := Nat.lcm_pos h₁.orderOf_pos h₂.orderOf_pos
  have hM₁m : M₁ ^ m = 1 := by
    rcases Nat.dvd_lcm_left (orderOf M₁) (orderOf M₂) with ⟨k, hk⟩
    rw [hm_def, hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have hM₂m : M₂ ^ m = 1 := by
    rcases Nat.dvd_lcm_right (orderOf M₁) (orderOf M₂) with ⟨k, hk⟩
    rw [hm_def, hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have hMm : (M₁.prodMap M₂) ^ m = 1 := by rw [prodMap_pow, hM₁m, hM₂m]; ext x <;> simp
  rw [spectralAlpha_eq_sum_of_pow_eq_one hm hMm, spectralAlpha_eq_sum_of_pow_eq_one hm hM₁m,
    spectralAlpha_eq_sum_of_pow_eq_one hm hM₂m, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let c := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))
  have hsub : M₁.prodMap M₂ - c • (1 : Module.End ℂ (V × W)) =
      (M₁ - c • 1).prodMap (M₂ - c • 1) := by ext x <;> simp
  have hrank :
      Module.finrank ℂ (LinearMap.ker (M₁.prodMap M₂ - c • (1 : Module.End ℂ (V × W)))) =
        Module.finrank ℂ (LinearMap.ker (M₁ - c • 1)) +
          Module.finrank ℂ (LinearMap.ker (M₂ - c • 1)) := by
    rw [hsub, LinearMap.ker_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  change ((j : ℂ) / (m : ℂ)) *
      (Module.finrank ℂ (LinearMap.ker (M₁.prodMap M₂ - c • (1 : Module.End ℂ (V × W)))) : ℂ) =
    ((j : ℂ) / (m : ℂ)) * (Module.finrank ℂ (LinearMap.ker (M₁ - c • 1)) : ℂ) +
      ((j : ℂ) / (m : ℂ)) * (Module.finrank ℂ (LinearMap.ker (M₂ - c • 1)) : ℂ)
  rw [hrank, Nat.cast_add, mul_add]

/-- **Scalar root-of-unity operator formula**: for any $0 \le j < m$, scaling the identity on $V$
by $\exp(2\pi i j / m)$ has spectral phase invariant $(j / m) \dim_{\mathbb{C}} V$. -/
theorem spectralAlpha_exp_smul_one {m j : ℕ} (hj : j < m) :
    spectralAlpha
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • (1 : Module.End ℂ V)) =
      ((j : ℂ) / (m : ℂ)) * (Module.finrank ℂ V : ℂ) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hj
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let ζ : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hζm : ζ j ^ m = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (m : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ)) =
        (j : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hMm : (ζ j • (1 : Module.End ℂ V)) ^ m = 1 := by rw [smul_pow, one_pow, hζm, one_smul]
  rw [spectralAlpha_eq_sum_of_pow_eq_one hm hMm, Finset.sum_eq_single j]
  · change ((j : ℂ) / (m : ℂ)) *
        (Module.finrank ℂ (LinearMap.ker (ζ j • (1 : Module.End ℂ V) - ζ j • 1)) : ℂ) = _
    rw [sub_self, LinearMap.ker_zero, finrank_top]
  · intro k hk hkj
    have hne : ζ j - ζ k ≠ 0 :=
      sub_ne_zero.mpr (exp_two_pi_I_mul_div_ne_of_ne hj (Finset.mem_range.mp hk) hkj.symm)
    have hker : LinearMap.ker (ζ j • (1 : Module.End ℂ V) - ζ k • 1) = ⊥ := by
      rw [← sub_smul, eq_bot_iff]; intro v hv
      rw [LinearMap.mem_ker, LinearMap.smul_apply, one_apply_eq_self] at hv
      exact (smul_eq_zero.mp hv).resolve_left hne
    change ((k : ℂ) / (m : ℂ)) *
        (Module.finrank ℂ (LinearMap.ker (ζ j • (1 : Module.End ℂ V) - ζ k • 1)) : ℂ) = 0
    rw [hker, finrank_bot, Nat.cast_zero, mul_zero]
  · exact fun hj_not_mem ↦ absurd (Finset.mem_range.mpr hj) hj_not_mem

/-- The spectral phase invariant of $-1 \in \mathrm{End}_{\mathbb{C}}(V)$ equals
$\frac{1}{2} \dim_{\mathbb{C}} V$. -/
@[simp, grind =]
theorem spectralAlpha_neg_one :
    spectralAlpha (-1 : Module.End ℂ V) = (Module.finrank ℂ V : ℂ) / 2 := by
  have h := spectralAlpha_exp_smul_one (V := V) (m := 2) (j := 1) (by norm_num)
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hexp, neg_one_smul] at h; rw [h]; push_cast; ring

end SpectralAlpha

/-! ### Closed-form trace functions `alphaOrderTwo` and `alphaOrderThree` -/

/-- Closed-form expression $d / 4 - t / 4$ for the spectral phase invariant $\alpha(M)$ of a
complex linear operator $M$ satisfying $M^2 = 1$ on a $d$-dimensional space with trace $t$. -/
noncomputable def alphaOrderTwo (d t : ℂ) : ℂ := d / 4 - t / 4

/-- Definitional unfolding of `LinearMap.alphaOrderTwo`. -/
theorem alphaOrderTwo_def (d t : ℂ) : alphaOrderTwo d t = d / 4 - t / 4 := by rfl

@[simp, grind =]
theorem alphaOrderTwo_zero : alphaOrderTwo 0 0 = 0 := by simp [alphaOrderTwo_def]

/-- Additivity of `LinearMap.alphaOrderTwo` in dimension and trace. -/
theorem alphaOrderTwo_add (d₁ d₂ t₁ t₂ : ℂ) :
    alphaOrderTwo (d₁ + d₂) (t₁ + t₂) = alphaOrderTwo d₁ t₁ + alphaOrderTwo d₂ t₂ := by
  simp only [alphaOrderTwo_def]; ring

/-- `LinearMap.alphaOrderTwo` commutes with finite sums in dimension and trace. -/
theorem alphaOrderTwo_sum {ι : Type*} (s : Finset ι) (d t : ι → ℂ) :
    alphaOrderTwo (∑ i ∈ s, d i) (∑ i ∈ s, t i) = ∑ i ∈ s, alphaOrderTwo (d i) (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, alphaOrderTwo_add, ih]

/-- Value of `LinearMap.alphaOrderTwo` when the trace equals $-1$. -/
theorem alphaOrderTwo_neg_one (d : ℂ) : alphaOrderTwo d (-1) = d / 4 + 1 / 4 := by
  simp only [alphaOrderTwo_def]; ring

private noncomputable abbrev ζ₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma ζ₃_arg : 2 * (Real.pi : ℂ) * Complex.I / 3 =
    ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring

private lemma ζ₃_re : ζ₃.re = -1 / 2 := by
  rw [ζ₃, ζ₃_arg, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma ζ₃_im : ζ₃.im = Real.sqrt 3 / 2 := by
  rw [ζ₃, ζ₃_arg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma ζ₃_pow_three : ζ₃ ^ 3 = 1 := by
  rw [ζ₃, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ζ₃_sq_re : (ζ₃ ^ 2).re = -1 / 2 := by
  rw [sq, Complex.mul_re, ζ₃_re, ζ₃_im]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma ζ₃_sq_im : (ζ₃ ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [sq, Complex.mul_im, ζ₃_re, ζ₃_im]; ring

private lemma one_add_ζ₃_add_sq : 1 + ζ₃ + ζ₃ ^ 2 = 0 := by
  apply Complex.ext; · simp [ζ₃_re, ζ₃_sq_re]; ring
  · simp [ζ₃_im, ζ₃_sq_im]

private lemma ζ₃_ne_one : ζ₃ ≠ 1 := by
  intro h; have hre := congr_arg Complex.re h; rw [ζ₃_re, Complex.one_re] at hre; norm_num at hre

private lemma ζ₃_sq_ne_one : ζ₃ ^ 2 ≠ 1 := by
  intro h; have hre := congr_arg Complex.re h; rw [ζ₃_sq_re, Complex.one_re] at hre; norm_num at hre

private lemma ζ₃_ne_sq : ζ₃ ≠ ζ₃ ^ 2 := by
  intro h; have him := congr_arg Complex.im h; rw [ζ₃_im, ζ₃_sq_im] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma sqrt_three_cast_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

/-- Closed-form expression
$d / 3 - \mathrm{Re}(t_{\mathrm{inv}}) / 3 + \mathrm{Im}(t_{\mathrm{inv}}) / (3\sqrt{3})$
for the spectral phase invariant $\alpha(M)$ of a complex linear operator $M$ satisfying $M^3 = 1$
on a $d$-dimensional space with inverse trace $t_{\mathrm{inv}} = \mathrm{tr}(M^{-1})$. -/
noncomputable def alphaOrderThree (d tInv : ℂ) : ℂ :=
  d / 3 - (tInv.re : ℂ) / 3 + (tInv.im : ℂ) / (3 * (Real.sqrt 3 : ℂ))

/-- Definitional unfolding of `LinearMap.alphaOrderThree`. -/
theorem alphaOrderThree_def (d tInv : ℂ) :
    alphaOrderThree d tInv =
      d / 3 - (tInv.re : ℂ) / 3 + (tInv.im : ℂ) / (3 * (Real.sqrt 3 : ℂ)) := by rfl

@[simp, grind =]
theorem alphaOrderThree_zero : alphaOrderThree 0 0 = 0 := by simp [alphaOrderThree_def]

/-- Additivity of `LinearMap.alphaOrderThree` in dimension and inverse trace. -/
theorem alphaOrderThree_add (d₁ d₂ t₁ t₂ : ℂ) :
    alphaOrderThree (d₁ + d₂) (t₁ + t₂) = alphaOrderThree d₁ t₁ + alphaOrderThree d₂ t₂ := by
  simp only [alphaOrderThree_def, Complex.add_re, Complex.add_im, Complex.ofReal_add]; ring

/-- `LinearMap.alphaOrderThree` commutes with finite sums in dimension and inverse trace. -/
theorem alphaOrderThree_sum {ι : Type*} (s : Finset ι) (d t : ι → ℂ) :
    alphaOrderThree (∑ i ∈ s, d i) (∑ i ∈ s, t i) = ∑ i ∈ s, alphaOrderThree (d i) (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, alphaOrderThree_add, ih]

/-- Evaluating `LinearMap.alphaOrderThree` at $t_{\mathrm{inv}} = \exp(2\pi i / 3)$ gives
$d / 3 + 1 / 3$. -/
theorem alphaOrderThree_exp_two_pi_I_div_three (d : ℂ) :
    alphaOrderThree d (Complex.exp (2 * Real.pi * Complex.I / 3)) = d / 3 + 1 / 3 := by
  change alphaOrderThree d ζ₃ = d / 3 + 1 / 3
  rw [alphaOrderThree_def, ζ₃_re, ζ₃_im]
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_cast_ne_zero
  push_cast; field_simp [h3]; ring

private lemma alphaOrderTwo_of_multiplicities {m₀ m₁ d t : ℂ}
    (hd : m₀ + m₁ = d) (ht : m₀ - m₁ = t) : m₁ / 2 = alphaOrderTwo d t := by
  rw [alphaOrderTwo_def]; linear_combination (1 / 4 : ℂ) * hd - (1 / 4 : ℂ) * ht

private lemma alphaOrderThree_of_multiplicities {m₀ m₁ m₂ d : ℝ} {tInv : ℂ}
    (hd : m₀ + m₁ + m₂ = d)
    (ht : (m₀ : ℂ) + (m₁ : ℂ) * ζ₃ ^ 2 + (m₂ : ℂ) * ζ₃ = tInv) :
    (m₁ : ℂ) / 3 + 2 * (m₂ : ℂ) / 3 = alphaOrderThree (d : ℂ) tInv := by
  have hre : tInv.re = m₀ - m₁ / 2 - m₂ / 2 := by
    have h := congr_arg Complex.re ht
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, ζ₃_sq_re, ζ₃_re] at h; linarith
  have him : tInv.im = (-m₁ / 2 + m₂ / 2) * Real.sqrt 3 := by
    have h := congr_arg Complex.im ht
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, ζ₃_sq_im, ζ₃_im] at h; linarith
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_cast_ne_zero
  have hdC : (m₀ : ℂ) + (m₁ : ℂ) + (m₂ : ℂ) = (d : ℂ) := by exact_mod_cast hd
  have hreC : (tInv.re : ℂ) = (m₀ : ℂ) - (m₁ : ℂ) / 2 - (m₂ : ℂ) / 2 := by exact_mod_cast hre
  have himC : (tInv.im : ℂ) = (-(m₁ : ℂ) / 2 + (m₂ : ℂ) / 2) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast him
  rw [alphaOrderThree_def, hreC, himC]; field_simp [h3]; linear_combination 2 * hdC

/-! ### Closed-form spectral and trace theorems for $M^2 = 1$ -/

section OrderTwo

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For any complex linear endomorphism $M \in \mathrm{End}_{\mathbb{C}}(V)$ satisfying $M^2 = 1$
(without assuming finite-dimensionality), $\alpha(M) = \frac{1}{2} \dim_{\mathbb{C}} \ker(M + 1)$.
-/
theorem spectralAlpha_eq_finrank_ker_add_one_div_two {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    spectralAlpha M = (Module.finrank ℂ (LinearMap.ker (M + 1)) : ℂ) / 2 := by
  rw [spectralAlpha_eq_sum_of_pow_eq_one (by norm_num : 0 < 2) hM,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hsub : M - (-1 : ℂ) • (1 : Module.End ℂ V) = M + 1 := by rw [neg_one_smul, sub_neg_eq_add]
  rw [hexp, hsub]; push_cast; ring

private noncomputable def orderTwoPosProj (M : Module.End ℂ V) : Module.End ℂ V :=
  (2 : ℂ)⁻¹ • (1 + M)

private noncomputable def orderTwoNegProj (M : Module.End ℂ V) : Module.End ℂ V :=
  (2 : ℂ)⁻¹ • (1 - M)

private lemma isProj_orderTwoPosProj {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    LinearMap.IsProj (LinearMap.ker (M - 1)) (orderTwoPosProj M) where
  map_mem v := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, orderTwoPosProj,
      LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, map_smul, map_add]
    have hM2 : M (M v) = v := by
      simpa [sq, mul_apply_eq_comp, one_apply_eq_self] using congr_arg (fun f ↦ f v) hM
    rw [hM2, add_comm, sub_self]
  map_id v hv := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
    simp only [orderTwoPosProj, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, hv]
    rw [← two_smul ℂ v, smul_smul]; norm_num

private lemma isProj_orderTwoNegProj {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    LinearMap.IsProj (LinearMap.ker (M + 1)) (orderTwoNegProj M) where
  map_mem v := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, orderTwoNegProj,
      LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sub]
    have hM2 : M (M v) = v := by
      simpa [sq, mul_apply_eq_comp, one_apply_eq_self] using congr_arg (fun f ↦ f v) hM
    rw [hM2, ← smul_add]; simp
  map_id v hv := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg] at hv
    simp only [orderTwoNegProj, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, hv,
      sub_neg_eq_add]
    rw [← two_smul ℂ v, smul_smul]; norm_num

private lemma orderTwoPosProj_add_negProj (M : Module.End ℂ V) :
    orderTwoPosProj M + orderTwoNegProj M = 1 := by
  ext v; simp only [orderTwoPosProj, orderTwoNegProj, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, ← smul_add]
  rw [add_add_sub_cancel, ← two_smul ℂ v, smul_smul]; norm_num

private lemma orderTwoPosProj_sub_negProj (M : Module.End ℂ V) :
    orderTwoPosProj M - orderTwoNegProj M = M := by
  ext v; simp only [orderTwoPosProj, orderTwoNegProj, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, one_apply_eq_self, ← smul_sub]
  rw [add_sub_sub_cancel, ← two_smul ℂ (M v), smul_smul]; norm_num

/-- **Eigenspace decomposition for $M^2 = 1$**: any complex vector space $V$ decomposes as
$V = \ker(M - 1) \oplus \ker(M + 1)$ for any $M \in \mathrm{End}_{\mathbb{C}}(V)$ satisfying
$M^2 = 1$. -/
theorem isCompl_ker_sub_one_ker_add_one {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    IsCompl (LinearMap.ker (M - 1)) (LinearMap.ker (M + 1)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    have h1 : M v = v := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hv1)
    have h2 : M v = -v := add_eq_zero_iff_eq_neg.mp (by simpa using LinearMap.mem_ker.mp hv2)
    have h2v : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 1 [← h1]; rw [h2, neg_add_cancel]
    exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero
  · rw [eq_top_iff]; intro v _
    have hdecomp : v = orderTwoPosProj M v + orderTwoNegProj M v := by
      simpa [LinearMap.add_apply, one_apply_eq_self] using
        (congr_arg (fun f ↦ f v) (orderTwoPosProj_add_negProj M)).symm
    rw [hdecomp]
    exact Submodule.add_mem_sup ((isProj_orderTwoPosProj hM).map_mem v)
      ((isProj_orderTwoNegProj hM).map_mem v)

/-- Dimension decomposition $\dim_{\mathbb{C}} V = \dim_{\mathbb{C}} \ker(M - 1)
+ \dim_{\mathbb{C}} \ker(M + 1)$ for any $M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^2 = 1$ on a
finite-dimensional complex vector space. -/
theorem finrank_eq_finrank_ker_sub_one_add_ker_add_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.ker (M - 1)) + Module.finrank ℂ (LinearMap.ker (M + 1)) := by
  have htr : LinearMap.trace ℂ V (1 : Module.End ℂ V) =
      LinearMap.trace ℂ V (orderTwoPosProj M) + LinearMap.trace ℂ V (orderTwoNegProj M) := by
    rw [← map_add, orderTwoPosProj_add_negProj]
  rw [LinearMap.trace_one, (isProj_orderTwoPosProj hM).trace,
    (isProj_orderTwoNegProj hM).trace] at htr
  exact_mod_cast htr

/-- **Trace formula for $M^2 = 1$**: on a finite-dimensional complex vector space $V$, any
$M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^2 = 1$ satisfies
$\mathrm{tr}(M) = \dim_{\mathbb{C}} \ker(M - 1) - \dim_{\mathbb{C}} \ker(M + 1)$. -/
theorem trace_eq_finrank_sub_of_pow_two_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    LinearMap.trace ℂ V M =
      (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) -
        (Module.finrank ℂ (LinearMap.ker (M + 1)) : ℂ) := by
  have htr : LinearMap.trace ℂ V M =
      LinearMap.trace ℂ V (orderTwoPosProj M) - LinearMap.trace ℂ V (orderTwoNegProj M) := by
    rw [← map_sub, orderTwoPosProj_sub_negProj]
  rw [htr, (isProj_orderTwoPosProj hM).trace, (isProj_orderTwoNegProj hM).trace]

/-- **Closed-form spectral invariant for $M^2 = 1$**: on a finite-dimensional complex vector space
$V$, any $M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^2 = 1$ satisfies
$\alpha(M) = (\dim_{\mathbb{C}} V) / 4 - \mathrm{tr}(M) / 4$. -/
theorem spectralAlpha_of_pow_two_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 2 = 1) :
    spectralAlpha M = alphaOrderTwo (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V M) := by
  rw [spectralAlpha_eq_finrank_ker_add_one_div_two hM]
  have hd : (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) +
      (Module.finrank ℂ (LinearMap.ker (M + 1)) : ℂ) = (Module.finrank ℂ V : ℂ) := by
    exact_mod_cast (finrank_eq_finrank_ker_sub_one_add_ker_add_one hM).symm
  exact alphaOrderTwo_of_multiplicities hd (trace_eq_finrank_sub_of_pow_two_eq_one hM).symm

end OrderTwo

/-! ### Closed-form spectral and trace theorems for $M^3 = 1$ -/

section OrderThree

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For any complex linear endomorphism $M \in \mathrm{End}_{\mathbb{C}}(V)$ satisfying $M^3 = 1$
(without assuming finite-dimensionality),
$\alpha(M) = \dim_{\mathbb{C}} \ker(M - \zeta_3 \cdot 1) / 3
+ 2 \dim_{\mathbb{C}} \ker(M - \zeta_3^2 \cdot 1) / 3$, where $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem spectralAlpha_eq_of_pow_three_eq_one {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    spectralAlpha M =
      (Module.finrank ℂ
          (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) • 1)) : ℂ) / 3 +
        2 * (Module.finrank ℂ
          (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 • 1)) : ℂ) / 3 := by
  rw [spectralAlpha_eq_sum_of_pow_eq_one (by norm_num : 0 < 3) hM,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by congr 1; push_cast; ring
  have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp1, hexp2]; push_cast; ring

private noncomputable def orderThreeProj (M : Module.End ℂ V) (a : ℂ) : Module.End ℂ V :=
  (3 : ℂ)⁻¹ • (1 + (a ^ 2) • M + a • M ^ 2)

private lemma isProj_orderThreeProj {M : Module.End ℂ V} (hM : M ^ 3 = 1)
    {a : ℂ} (ha : a ^ 3 = 1) :
    LinearMap.IsProj (LinearMap.ker (M - a • 1)) (orderThreeProj M a) where
  map_mem v := by
    have hM3 : M (M (M v)) = v := by
      simpa [pow_succ, mul_apply_eq_comp, one_apply_eq_self] using congr_arg (fun f ↦ f v) hM
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      orderThreeProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.smul_apply, LinearMap.smul_apply, pow_two M,
      mul_apply_eq_comp, map_smul, map_add, map_add, map_smul, map_smul, hM3,
      smul_comm a (3 : ℂ)⁻¹, ← smul_sub]
    have hzero :
        M v + a ^ 2 • M (M v) + a • v - a • (v + a ^ 2 • M v + a • M (M v)) = 0 := by
      rw [smul_add, smul_add, smul_smul, smul_smul, show a * a ^ 2 = a ^ 3 by ring, ha,
        one_smul, show a * a = a ^ 2 by ring]; abel
    rw [hzero, smul_zero]
  map_id v hv := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero] at hv
    have hv2 : (M ^ 2) v = a ^ 2 • v := by
      rw [pow_two M, mul_apply_eq_comp, hv, map_smul, hv, smul_smul, sq]
    simp only [orderThreeProj, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
      hv, hv2, smul_smul]
    rw [show a ^ 2 * a = a ^ 3 by ring, show a * a ^ 2 = a ^ 3 by ring, ha, one_smul]
    have hv3 : v + v + v = (3 : ℂ) • v := by
      have h : ((1 + 1 + 1 : ℂ)) • v = v + v + v := by simp only [add_smul, one_smul]
      rw [← h]; norm_num
    rw [hv3, smul_smul]; norm_num

private lemma orderThreeProj_eq_zero_of_ne {M : Module.End ℂ V} {a b : ℂ}
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hab : a ≠ b)
    {v : V} (hv : v ∈ LinearMap.ker (M - b • 1)) : orderThreeProj M a v = 0 := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    sub_eq_zero] at hv
  have hv2 : (M ^ 2) v = b ^ 2 • v := by
    rw [pow_two M, mul_apply_eq_comp, hv, map_smul, hv, smul_smul, sq]
  simp only [orderThreeProj, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    hv, hv2, smul_smul]
  have hsum : (1 : ℂ) + a ^ 2 * b + a * b ^ 2 = 0 := by
    have hprod : (a - b) * (1 + a ^ 2 * b + a * b ^ 2) = 0 := by
      linear_combination b * ha - a * hb
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
  have hcomb : v + (a ^ 2 * b) • v + (a * b ^ 2) • v = (1 + a ^ 2 * b + a * b ^ 2) • v := by
    simp only [add_smul, one_smul]
  rw [hcomb, hsum, zero_smul, smul_zero]

private lemma orderThreeProj_linear_comb (M : Module.End ℂ V) (c₀ c₁ c₂ : ℂ) :
    c₀ • orderThreeProj M 1 + c₁ • orderThreeProj M ζ₃ + c₂ • orderThreeProj M (ζ₃ ^ 2) =
      ((3 : ℂ)⁻¹ * (c₀ + c₁ + c₂)) • (1 : Module.End ℂ V) +
        ((3 : ℂ)⁻¹ * (c₀ + c₁ * ζ₃ ^ 2 + c₂ * ζ₃)) • M +
        ((3 : ℂ)⁻¹ * (c₀ + c₁ * ζ₃ + c₂ * ζ₃ ^ 2)) • M ^ 2 := by
  have hζ4 : (ζ₃ ^ 2) ^ 2 = ζ₃ := by linear_combination ζ₃ * ζ₃_pow_three
  ext v
  simp only [orderThreeProj, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    one_pow, one_smul, hζ4, smul_add, smul_smul]
  have hrearr :
      ((c₀ * 3⁻¹) • v + (c₀ * 3⁻¹) • M v + (c₀ * 3⁻¹) • (M ^ 2) v) +
        ((c₁ * 3⁻¹) • v + (c₁ * 3⁻¹ * ζ₃ ^ 2) • M v + (c₁ * 3⁻¹ * ζ₃) • (M ^ 2) v) +
        ((c₂ * 3⁻¹) • v + (c₂ * 3⁻¹ * ζ₃) • M v + (c₂ * 3⁻¹ * ζ₃ ^ 2) • (M ^ 2) v) =
      (c₀ * 3⁻¹ + c₁ * 3⁻¹ + c₂ * 3⁻¹) • v +
        (c₀ * 3⁻¹ + c₁ * 3⁻¹ * ζ₃ ^ 2 + c₂ * 3⁻¹ * ζ₃) • M v +
        (c₀ * 3⁻¹ + c₁ * 3⁻¹ * ζ₃ + c₂ * 3⁻¹ * ζ₃ ^ 2) • (M ^ 2) v := by
    simp only [add_smul]; abel
  simp only [← mul_assoc] at hrearr ⊢; rw [hrearr]
  congr 1; · congr 1 <;> (congr 1; ring)
  · congr 1; ring

private lemma orderThreeProj_sum_eq_one (M : Module.End ℂ V) :
    orderThreeProj M 1 + orderThreeProj M ζ₃ + orderThreeProj M (ζ₃ ^ 2) = 1 := by
  have h := orderThreeProj_linear_comb M 1 1 1
  have hsum : 1 + ζ₃ + ζ₃ ^ 2 = 0 := one_add_ζ₃_add_sq
  have h1 : (3 : ℂ)⁻¹ * (1 + 1 + 1) = 1 := by norm_num
  have h2 : (3 : ℂ)⁻¹ * (1 + 1 * ζ₃ ^ 2 + 1 * ζ₃) = 0 := by linear_combination (3 : ℂ)⁻¹ * hsum
  have h3 : (3 : ℂ)⁻¹ * (1 + 1 * ζ₃ + 1 * ζ₃ ^ 2) = 0 := by linear_combination (3 : ℂ)⁻¹ * hsum
  simpa only [one_smul, h1, h2, h3, zero_smul, add_zero] using h

private lemma orderThreeProj_weighted_sum_eq_self (M : Module.End ℂ V) :
    orderThreeProj M 1 + ζ₃ • orderThreeProj M ζ₃ + ζ₃ ^ 2 • orderThreeProj M (ζ₃ ^ 2) = M := by
  have h := orderThreeProj_linear_comb M 1 ζ₃ (ζ₃ ^ 2)
  have hζ3 : ζ₃ ^ 3 = 1 := ζ₃_pow_three; have hsum : 1 + ζ₃ + ζ₃ ^ 2 = 0 := one_add_ζ₃_add_sq
  have h1 : (3 : ℂ)⁻¹ * (1 + ζ₃ + ζ₃ ^ 2) = 0 := by linear_combination (3 : ℂ)⁻¹ * hsum
  have h2 : (3 : ℂ)⁻¹ * (1 + ζ₃ * ζ₃ ^ 2 + ζ₃ ^ 2 * ζ₃) = 1 := by
    linear_combination (2 / 3 : ℂ) * hζ3
  have h3 : (3 : ℂ)⁻¹ * (1 + ζ₃ * ζ₃ + ζ₃ ^ 2 * ζ₃ ^ 2) = 0 := by
    linear_combination (3 : ℂ)⁻¹ * hsum + (3 : ℂ)⁻¹ * ζ₃ * hζ3
  simpa only [one_smul, h1, h2, h3, zero_smul, zero_add, add_zero] using h

private lemma orderThreeProj_weighted_sum_eq_sq (M : Module.End ℂ V) :
    orderThreeProj M 1 + ζ₃ ^ 2 • orderThreeProj M ζ₃ + ζ₃ • orderThreeProj M (ζ₃ ^ 2) = M ^ 2 := by
  have h := orderThreeProj_linear_comb M 1 (ζ₃ ^ 2) ζ₃
  have hζ3 : ζ₃ ^ 3 = 1 := ζ₃_pow_three; have hsum : 1 + ζ₃ + ζ₃ ^ 2 = 0 := one_add_ζ₃_add_sq
  have h1 : (3 : ℂ)⁻¹ * (1 + ζ₃ ^ 2 + ζ₃) = 0 := by linear_combination (3 : ℂ)⁻¹ * hsum
  have h2 : (3 : ℂ)⁻¹ * (1 + ζ₃ ^ 2 * ζ₃ ^ 2 + ζ₃ * ζ₃) = 0 := by
    linear_combination (3 : ℂ)⁻¹ * hsum + (3 : ℂ)⁻¹ * ζ₃ * hζ3
  have h3 : (3 : ℂ)⁻¹ * (1 + ζ₃ ^ 2 * ζ₃ + ζ₃ * ζ₃ ^ 2) = 1 := by
    linear_combination (2 / 3 : ℂ) * hζ3
  simpa only [one_smul, h1, h2, h3, zero_smul, zero_add] using h

private lemma trace_orderThreeProj_sum [FiniteDimensional ℂ V] {M : Module.End ℂ V}
    (hM : M ^ 3 = 1) (c₁ c₂ : ℂ) :
    LinearMap.trace ℂ V
        (orderThreeProj M 1 + c₁ • orderThreeProj M ζ₃ + c₂ • orderThreeProj M (ζ₃ ^ 2)) =
      (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) +
        (Module.finrank ℂ (LinearMap.ker (M - ζ₃ • 1)) : ℂ) * c₁ +
        (Module.finrank ℂ (LinearMap.ker (M - ζ₃ ^ 2 • 1)) : ℂ) * c₂ := by
  have hζ3sq : (ζ₃ ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ζ₃_pow_three, one_pow]
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    (by simpa [one_smul] using isProj_orderThreeProj hM (one_pow 3) :
      LinearMap.IsProj (LinearMap.ker (M - 1)) (orderThreeProj M 1)).trace,
    (isProj_orderThreeProj hM ζ₃_pow_three).trace, (isProj_orderThreeProj hM hζ3sq).trace]
  ring

/-- **Eigenspace decomposition for $M^3 = 1$**: any complex vector space $V$ decomposes as the
internal direct sum
$V = \ker(M - 1) \oplus \ker(M - \zeta_3 \cdot 1) \oplus \ker(M - \zeta_3^2 \cdot 1)$
for any $M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^3 = 1$, where $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem isInternal_eigenspaces_of_pow_three_eq_one {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    DirectSum.IsInternal (fun k : Fin 3 ↦
      LinearMap.ker (M - (Complex.exp (2 * Real.pi * Complex.I / 3) ^ (k : ℕ)) • 1)) := by
  change DirectSum.IsInternal (fun k : Fin 3 ↦ LinearMap.ker (M - (ζ₃ ^ (k : ℕ)) • 1))
  let E : Fin 3 → Submodule ℂ V := fun k ↦ LinearMap.ker (M - (ζ₃ ^ (k : ℕ)) • 1)
  have hpow3 : ∀ k : Fin 3, (ζ₃ ^ (k : ℕ)) ^ 3 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, ζ₃_pow_three, one_pow]
  have hinj : Function.Injective (fun k : Fin 3 ↦ ζ₃ ^ (k : ℕ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_eq_mk, pow_zero, pow_one] at hij ⊢ <;>
      first
      | exact absurd hij.symm ζ₃_ne_one | exact absurd hij.symm ζ₃_sq_ne_one
      | exact absurd hij ζ₃_ne_one | exact absurd hij ζ₃_ne_sq
      | exact absurd hij ζ₃_sq_ne_one | exact absurd hij.symm ζ₃_ne_sq
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro v hvi hvsup
    have hle : (⨆ (j : Fin 3) (_ : j ≠ i), E j) ≤
        LinearMap.ker (orderThreeProj M (ζ₃ ^ (i : ℕ))) :=
      iSup₂_le fun j hji _ hw ↦ LinearMap.mem_ker.mpr
        (orderThreeProj_eq_zero_of_ne (hpow3 i) (hpow3 j) (fun h ↦ hji (hinj h).symm) hw)
    exact ((isProj_orderThreeProj hM (hpow3 i)).map_id v hvi).symm.trans
      (LinearMap.mem_ker.mp (hle hvsup))
  · rw [eq_top_iff]; intro v _
    have hdecomp : v = orderThreeProj M 1 v + orderThreeProj M ζ₃ v +
        orderThreeProj M (ζ₃ ^ 2) v := by
      simpa [LinearMap.add_apply, one_apply_eq_self] using
        (congr_arg (fun f ↦ f v) (orderThreeProj_sum_eq_one M)).symm
    have h0 : orderThreeProj M 1 v ∈ E 0 := by
      simpa [E, pow_zero] using (isProj_orderThreeProj hM (one_pow 3)).map_mem v
    have h1 : orderThreeProj M ζ₃ v ∈ E 1 := by
      simpa [E, pow_one] using (isProj_orderThreeProj hM ζ₃_pow_three).map_mem v
    have h2 : orderThreeProj M (ζ₃ ^ 2) v ∈ E 2 := by
      simpa [E] using (isProj_orderThreeProj hM (hpow3 2)).map_mem v
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 h0) (Submodule.mem_iSup_of_mem 1 h1))
      (Submodule.mem_iSup_of_mem 2 h2)

/-- Dimension decomposition $\dim_{\mathbb{C}} V = \dim_{\mathbb{C}} \ker(M - 1)
+ \dim_{\mathbb{C}} \ker(M - \zeta_3 \cdot 1) + \dim_{\mathbb{C}} \ker(M - \zeta_3^2 \cdot 1)$
for any $M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^3 = 1$ on a finite-dimensional complex vector
space, where $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem finrank_eq_sum_eigenspaces_of_pow_three_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.ker (M - 1)) +
        Module.finrank ℂ (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) • 1)) +
        Module.finrank ℂ
          (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 • 1)) := by
  have htr := trace_orderThreeProj_sum hM 1 1
  simp only [one_smul, mul_one, orderThreeProj_sum_eq_one M, LinearMap.trace_one] at htr
  exact_mod_cast htr

/-- **Trace formula for $M$ when $M^3 = 1$**: on a finite-dimensional complex vector space $V$, any
$M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^3 = 1$ satisfies
$\mathrm{tr}(M) = d_0 + d_1 \zeta_3 + d_2 \zeta_3^2$, where
$d_k = \dim_{\mathbb{C}} \ker(M - \zeta_3^k \cdot 1)$ and $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem trace_eq_of_pow_three_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    LinearMap.trace ℂ V M =
      (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) +
        (Module.finrank ℂ (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) • 1)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / 3) +
        (Module.finrank ℂ
          (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 • 1)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
  have htr := trace_orderThreeProj_sum hM ζ₃ (ζ₃ ^ 2)
  rwa [orderThreeProj_weighted_sum_eq_self M] at htr

/-- **Inverse-trace formula for $M^3 = 1$**: on a finite-dimensional complex vector space $V$, any
$M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^3 = 1$ (so $M^{-1} = M^2$) satisfies
$\mathrm{tr}(M^2) = d_0 + d_1 \zeta_3^2 + d_2 \zeta_3$, where
$d_k = \dim_{\mathbb{C}} \ker(M - \zeta_3^k \cdot 1)$ and $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem trace_sq_eq_of_pow_three_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    LinearMap.trace ℂ V (M ^ 2) =
      (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) +
        (Module.finrank ℂ (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) • 1)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
        (Module.finrank ℂ
          (LinearMap.ker (M - Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 • 1)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have htr := trace_orderThreeProj_sum hM (ζ₃ ^ 2) ζ₃
  rwa [orderThreeProj_weighted_sum_eq_sq M] at htr

/-- **Closed-form spectral invariant for $M^3 = 1$**: on a finite-dimensional complex vector space
$V$, any $M \in \mathrm{End}_{\mathbb{C}}(V)$ with $M^3 = 1$ (so $M^{-1} = M^2$) satisfies
$\alpha(M) = (\dim_{\mathbb{C}} V) / 3 - \mathrm{Re}(\mathrm{tr}(M^2)) / 3
+ \mathrm{Im}(\mathrm{tr}(M^2)) / (3\sqrt{3})$. -/
theorem spectralAlpha_of_pow_three_eq_one [FiniteDimensional ℂ V]
    {M : Module.End ℂ V} (hM : M ^ 3 = 1) :
    spectralAlpha M =
      alphaOrderThree (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V (M ^ 2)) := by
  rw [spectralAlpha_eq_of_pow_three_eq_one hM]
  have hd : (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℝ) +
      (Module.finrank ℂ (LinearMap.ker (M - ζ₃ • 1)) : ℝ) +
      (Module.finrank ℂ (LinearMap.ker (M - ζ₃ ^ 2 • 1)) : ℝ) = (Module.finrank ℂ V : ℝ) := by
    exact_mod_cast (finrank_eq_sum_eigenspaces_of_pow_three_eq_one hM).symm
  have htr : ((Module.finrank ℂ (LinearMap.ker (M - 1)) : ℝ) : ℂ) +
      ((Module.finrank ℂ (LinearMap.ker (M - ζ₃ • 1)) : ℝ) : ℂ) * ζ₃ ^ 2 +
      ((Module.finrank ℂ (LinearMap.ker (M - ζ₃ ^ 2 • 1)) : ℝ) : ℂ) * ζ₃ =
      LinearMap.trace ℂ V (M ^ 2) := by
    simpa only [Complex.ofReal_natCast] using (trace_sq_eq_of_pow_three_eq_one hM).symm
  simpa only [Complex.ofReal_natCast] using alphaOrderThree_of_multiplicities hd htr

end OrderThree

/-! ### Concrete non-vacuity witnesses on `Fin 2 → ℂ` -/

/-- Concrete non-scalar order-$2$ operator witness on `Fin 2 → ℂ`: the reflection
$(v_0, v_1) \mapsto (v_0, -v_1)$ is non-scalar, has exact multiplicative order $2$, satisfies
$\mathrm{tr}(M) = 0$, and has nonzero spectral phase invariant $\alpha(M) = 1 / 2$. -/
theorem exists_order_two_spectralAlpha_witness :
    ∃ M : Module.End ℂ (Fin 2 → ℂ), (∀ c : ℂ, M ≠ c • 1) ∧ orderOf M = 2 ∧ M ^ 2 = 1 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) M = 0 ∧ spectralAlpha M = 1 / 2 := by
  let M : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLin' (Matrix.diagonal ![1, (-1 : ℂ)])
  have hM2 : M ^ 2 = 1 := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i <;> simp [M, sq, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hnonscalar : ∀ c : ℂ, M ≠ c • 1 := fun c h ↦ by
    have hv0 := congr_fun (congr_arg (fun f ↦ f ![1, 0]) h) 0
    have hv1 := congr_fun (congr_arg (fun f ↦ f ![0, 1]) h) 1
    simp only [M, Matrix.toLin'_apply, Matrix.mulVec_diagonal, LinearMap.smul_apply,
      one_apply_eq_self] at hv0 hv1
    have hc : (1 : ℂ) = -1 := by simpa using hv0.trans hv1.symm
    norm_num at hc
  have hord : orderOf M = 2 := orderOf_eq_prime hM2 (by simpa only [one_smul] using hnonscalar 1)
  have htr : LinearMap.trace ℂ (Fin 2 → ℂ) M = 0 := by
    simp [M, Matrix.trace_diagonal, Fin.sum_univ_two]
  have halpha : spectralAlpha M = 1 / 2 := by
    rw [spectralAlpha_of_pow_two_eq_one hM2, htr, Module.finrank_fin_fun, alphaOrderTwo_def]
    norm_num
  exact ⟨M, hnonscalar, hord, hM2, htr, halpha⟩

/-- Concrete non-scalar order-$3$ operator witness on `Fin 2 → ℂ`: the diagonal operator
$(v_0, v_1) \mapsto (v_0, \zeta_3^2 v_1)$ with $\zeta_3 = \exp(2\pi i / 3)$ is non-scalar, has
exact multiplicative order $3$, satisfies $\mathrm{tr}(M^2) = 1 + \zeta_3$, and has nonzero
spectral phase invariant $\alpha(M) = 2 / 3$. -/
theorem exists_order_three_spectralAlpha_witness :
    ∃ M : Module.End ℂ (Fin 2 → ℂ), (∀ c : ℂ, M ≠ c • 1) ∧ orderOf M = 3 ∧ M ^ 3 = 1 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (M ^ 2) = 1 + Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      spectralAlpha M = 2 / 3 := by
  have hζ3 : ζ₃ ^ 3 = 1 := ζ₃_pow_three
  let M : Module.End ℂ (Fin 2 → ℂ) :=
    Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else ζ₃ ^ 2)
  have hM3 : M ^ 3 = 1 := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i
    · simp [M, pow_succ, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    · simp only [M, pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self,
        Matrix.toLin'_apply, Matrix.mulVec_diagonal, Fin.mk_one, Fin.one_eq_zero_iff]
      norm_num; linear_combination (ζ₃ ^ 3 + 1) * v 1 * hζ3
  have hnonscalar : ∀ c : ℂ, M ≠ c • 1 := fun c h ↦ by
    have hv0 := congr_fun (congr_arg (fun f ↦ f (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) h) 0
    have hv1 := congr_fun (congr_arg (fun f ↦ f (fun i : Fin 2 ↦ if i = 0 then 0 else 1)) h) 1
    simp only [M, Matrix.toLin'_apply, Matrix.mulVec_diagonal, LinearMap.smul_apply,
      one_apply_eq_self, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_one] at hv0 hv1
    exact ζ₃_sq_ne_one (by simpa using hv1.trans hv0.symm)
  have hord : orderOf M = 3 := orderOf_eq_prime hM3 (by simpa only [one_smul] using hnonscalar 1)
  have hM2_eq : M ^ 2 =
      Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else ζ₃) :=
    LinearMap.ext fun v ↦ funext fun i ↦ by
      fin_cases i
      · simp [M, sq, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      · simp only [M, sq, mul_apply_eq_comp, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
          Fin.mk_one, Fin.one_eq_zero_iff]
        norm_num; linear_combination ζ₃ * v 1 * hζ3
  have htr : LinearMap.trace ℂ (Fin 2 → ℂ) (M ^ 2) = 1 + ζ₃ := by
    rw [hM2_eq]; simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  have halpha : spectralAlpha M = 2 / 3 := by
    rw [spectralAlpha_of_pow_three_eq_one hM3, htr, Module.finrank_fin_fun]
    have hsplit : alphaOrderThree (2 : ℂ) (1 + ζ₃) =
        alphaOrderThree 1 1 + alphaOrderThree 1 ζ₃ := by rw [← alphaOrderThree_add]; norm_num
    rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, hsplit, alphaOrderThree_exp_two_pi_I_div_three]
    simp only [alphaOrderThree_def, Complex.one_re, Complex.one_im]; norm_num
  exact ⟨M, hnonscalar, hord, hM3, htr, halpha⟩

end LinearMap
