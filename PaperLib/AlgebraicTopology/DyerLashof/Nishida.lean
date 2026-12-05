module

public import PaperLib.AlgebraicTopology.DyerLashof.Defs
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DualSteenrod

/-!
# Nishida Algebras, Projective Transfer Modules, and Kochman's $\mathrm{SO}$ Homology Model

Nishida modules, Cartan dual Steenrod and Nishida algebras over $\mathbb{Z}/2\mathbb{Z}$, mod-$2$
Vandermonde convolution and Cartan stability, the Kahn–Priddy transfer module on
$\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$, and Kochman's exterior model $\Lambda_{\mathrm{SO}}$.

## Main declarations
- `IsNishidaModule`, `IsCartanDualSteenrodAlgebra`, `IsNishidaAlgebra`, `nishidaSubalgebra`,
  `modTwoGenChoose_add_right`, `sum_modTwoGenChoose_mul_eq`, `isNishidaAlgebra_of_adjoin_eq_top`,
  `kahnPriddyQ`, `kahnPriddyOps`, `posProjectiveSubmodule`, `isNishidaModule_kahnPriddy`,
  `KochmanSO`, `kochmanLinearEquiv`, `kochmanBasis`, `kochmanGen`, `kochmanWeight`
-/

@[expose] public section

namespace AlgebraicTopology
private lemma sum_nishidaSummand_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [DualSteenrodOps R M] (Q : ℕ → M →ₗ[R] M) (r s : ℕ) :
    ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i (0 : M) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by rw [nishidaSummand_def]; split_ifs <;> simp

private lemma sum_nishidaSummand_add {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [DualSteenrodOps R M] (Q : ℕ → M →ₗ[R] M) (r s : ℕ) (x y : M) :
    (∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i (x + y)) = (∑ i ∈ Finset.range (r + 1),
      nishidaSummand Q r s i x) + ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i y := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [nishidaSummand_def, nishidaSummand_def, nishidaSummand_def]; split_ifs <;> simp [smul_add]

private lemma zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
section NishidaModule
/-- Mixin asserting that $(M, P_\bullet, Q^\bullet)$ is a dual Steenrod $R$-module satisfying
Nishida's relation $P_r(Q^s(x)) = \sum_{i=0}^r N_{r,s,i}(Q, x)$. -/
class IsNishidaModule (R : Type*) {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [DualSteenrodOps R M] (Q : ℕ → M →ₗ[R] M) : Prop extends IsDualSteenrodModule R M where
  /-- Nishida's commutation relation between $P_r$ and $Q^s$. -/
  nishida_rel : ∀ (r s : ℕ) (x : M),
    steenrodP (R := R) r (Q s x) = ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i x

/-- Unbundled characterization of `AlgebraicTopology.IsNishidaModule`. -/
@[grind =] theorem isNishidaModule_iff (R : Type*) {M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [DualSteenrodOps R M] (Q : ℕ → M →ₗ[R] M) :
    IsNishidaModule R Q ↔ IsDualSteenrodModule R M ∧ ∀ (r s : ℕ) (x : M),
      steenrodP (R := R) r (Q s x) = ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i x :=
  ⟨fun h ↦ ⟨h.toIsDualSteenrodModule, h.nishida_rel⟩, fun ⟨_, hn⟩ ↦ ⟨hn⟩⟩

attribute [local instance] trivialDualSteenrodOps in
/-- Positive witness: $Q = 0$ under `trivialDualSteenrodOps R M` satisfies `IsNishidaModule`. -/
theorem isNishidaModule_zero (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsNishidaModule R (0 : ℕ → M →ₗ[R] M) :=
  { toIsDualSteenrodModule := isDualSteenrodModule_trivial R M, nishida_rel := fun _ _ _ ↦ by
      simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ by rw [nishidaSummand_def]; split_ifs <;> simp).symm }

attribute [local instance] trivialDualSteenrodOps in
/-- Negative witness: on nontrivial $M$, $Q^s = \mathrm{id}_M$ under `trivialDualSteenrodOps`
violates `IsNishidaModule` at $r = 1, s = 2$. -/
theorem not_isNishidaModule_id (M : Type*) [AddCommMonoid M] [Module (ZMod 2) M] [Nontrivial M] :
    ¬ IsNishidaModule (ZMod 2) (fun _ : ℕ ↦ (LinearMap.id : M →ₗ[ZMod 2] M)) := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : M); have hrel := h.nishida_rel 1 2 v
  rw [trivialDualSteenrodOps_steenrodP, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    LinearMap.zero_apply, Finset.sum_range_succ, Finset.sum_range_one,
    nishidaSummand_of_le _ (by decide) (by decide),
    nishidaSummand_eq_zero_of_two_mul_gt _ (by decide), add_zero, trivialDualSteenrodOps_steenrodP,
    ite_eq_left rfl, show (nishidaCoeff 1 2 0 : ZMod 2) = 1 by decide, one_smul] at hrel
  exact hv hrel.symm
end NishidaModule
section NishidaAlgebra
/-- Mixin asserting that a commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$ is a dual Steenrod
module satisfying $P_r(1) = 0$ ($r \ge 1$) and $P_r(x y) = \sum_{a=0}^r P_a(x) P_{r-a}(y)$. -/
class IsCartanDualSteenrodAlgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] : Prop extends IsDualSteenrodModule (ZMod 2) A where
  /-- Positive-degree unit vanishing: $P_r(1) = 0$ for $r \ge 1$. -/
  steenrodP_pos_one : ∀ {r : ℕ}, 1 ≤ r → steenrodP (R := ZMod 2) r (1 : A) = 0
  /-- Multiplicative Cartan formula for downward dual Steenrod operations. -/
  steenrodP_mul : ∀ (r : ℕ) (x y : A), steenrodP (R := ZMod 2) r (x * y) =
    ∑ a ∈ Finset.range (r + 1), steenrodP (R := ZMod 2) a x * steenrodP (R := ZMod 2) (r - a) y

/-- Unbundled characterization of `AlgebraicTopology.IsCartanDualSteenrodAlgebra`. -/
@[grind =] theorem isCartanDualSteenrodAlgebra_iff (A : Type*) [CommRing A]
    [Algebra (ZMod 2) A] [DualSteenrodOps (ZMod 2) A] :
    IsCartanDualSteenrodAlgebra A ↔ IsDualSteenrodModule (ZMod 2) A ∧
      (∀ {r : ℕ}, 1 ≤ r → steenrodP (R := ZMod 2) r (1 : A) = 0) ∧
      ∀ (r : ℕ) (x y : A), steenrodP (R := ZMod 2) r (x * y) = ∑ a ∈ Finset.range (r + 1),
        steenrodP (R := ZMod 2) a x * steenrodP (R := ZMod 2) (r - a) y :=
  ⟨fun h ↦ ⟨h.toIsDualSteenrodModule, h.steenrodP_pos_one, h.steenrodP_mul⟩,
   fun ⟨_, h1, hm⟩ ↦ ⟨h1, hm⟩⟩

/-- Evaluation of $P_r(1)$ in a Cartan dual Steenrod algebra. -/
theorem steenrodP_one {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DualSteenrodOps (ZMod 2) A]
    [IsCartanDualSteenrodAlgebra A] (r : ℕ) :
    steenrodP (R := ZMod 2) r (1 : A) = if r = 0 then 1 else 0 := by
  rcases r with _ | r <;> [simp; exact (ite_eq_right (Nat.succ_ne_zero r)).symm ▸
    IsCartanDualSteenrodAlgebra.steenrodP_pos_one (Nat.succ_pos r)]

/-- Mixin asserting that a Cartan dual Steenrod $\mathbb{Z}/2\mathbb{Z}$-algebra $A$ equipped with
Dyer–Lashof operations satisfies Nishida's relations for all $r, s \in \mathbb{N}$ and $x \in A$. -/
class IsNishidaAlgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DualSteenrodOps (ZMod 2) A]
    [DyerLashofOps A] : Prop extends IsCartanDualSteenrodAlgebra A where
  /-- Nishida's commutation relation between $P_r$ and $Q^s$ on $A$. -/
  nishida_rel : ∀ (r s : ℕ) (x : A), steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s x) =
    ∑ i ∈ Finset.range (r + 1), nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i x

/-- Unbundled characterization of `AlgebraicTopology.IsNishidaAlgebra`. -/
@[grind =] theorem isNishidaAlgebra_iff (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [DyerLashofOps A] :
    IsNishidaAlgebra A ↔ IsCartanDualSteenrodAlgebra A ∧ ∀ (r s : ℕ) (x : A),
      steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s x) = ∑ i ∈ Finset.range (r + 1),
        nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i x :=
  ⟨fun h ↦ ⟨h.toIsCartanDualSteenrodAlgebra, h.nishida_rel⟩, fun ⟨_, hn⟩ ↦ ⟨hn⟩⟩

/-- Every `IsNishidaAlgebra` is an `IsNishidaModule` over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem IsNishidaAlgebra.isNishidaModule {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [DyerLashofOps A] (h : IsNishidaAlgebra A) :
    IsNishidaModule (ZMod 2) (DyerLashofOps.dyerLashofLinear (A := A)) :=
  { toIsDualSteenrodModule := h.toIsDualSteenrodModule, nishida_rel := h.nishida_rel }

attribute [local instance] trivialDualSteenrodOps in
/-- `trivialDualSteenrodOps (ZMod 2) A` makes $A$ a Cartan dual Steenrod algebra. -/
theorem isCartanDualSteenrodAlgebra_trivial (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    IsCartanDualSteenrodAlgebra A where
  toIsDualSteenrodModule := isDualSteenrodModule_trivial (ZMod 2) A
  steenrodP_pos_one {_} hr := by simp [trivialDualSteenrodOps_steenrodP, Nat.ne_of_gt hr]
  steenrodP_mul r _ _ := by
    rcases r with _ | r <;> [simp; simp only [trivialDualSteenrodOps_steenrodP,
      Nat.succ_ne_zero, ite_false, LinearMap.zero_apply]]
    exact (Finset.sum_eq_zero fun a _ ↦ by rcases eq_or_ne a 0 with rfl | ha0 <;> simp [*]).symm

attribute [local instance] trivialDualSteenrodOps frobeniusDyerLashofOps in
/-- Positive witness: `frobeniusDyerLashofOps` with `trivialDualSteenrodOps` is Nishida. -/
theorem isNishidaAlgebra_frobenius_trivial (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    IsNishidaAlgebra A where
  toIsCartanDualSteenrodAlgebra := isCartanDualSteenrodAlgebra_trivial A
  nishida_rel r s x := by
    have := isDualSteenrodModule_trivial (ZMod 2) A
    rw [sum_nishidaCoeff_of_isSteenrodAnnihilated _ r s fun _ hj ↦ by
      simp [trivialDualSteenrodOps_steenrodP, Nat.ne_of_gt hj]]
    rcases r with _ | r <;> [simp; skip]
    rw [trivialDualSteenrodOps_steenrodP, ite_eq_right (Nat.succ_ne_zero r), LinearMap.zero_apply]
    split_ifs with hrs <;> [rw [DyerLashofOps.dyerLashofLinear_apply]; rfl]
    rcases eq_or_ne (s - (r + 1)) 0 with h0 | hne <;>
      [(obtain rfl : s = r + 1 := (by omega); simp);
       (obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have h0k : DyerLashofOps.dyerLashof (k + 1) x = 0 := rfl; rw [hk, h0k, smul_zero])]
end NishidaAlgebra
section GeneralizedVandermonde
/-- Simultaneous additive translation invariance $\gamma(s + c, r + c, k) = \gamma(s, r, k)$. -/
theorem modTwoGenChoose_add_right (s r c k : ℕ) :
    modTwoGenChoose (s + c) (r + c) k = modTwoGenChoose s r k := by by_cases h : r ≤ s <;>
  [rw [modTwoGenChoose_of_le (by omega), modTwoGenChoose_of_le h, Nat.add_sub_add_right];
   rw [modTwoGenChoose_of_lt (by omega), modTwoGenChoose_of_lt (by omega), Nat.add_sub_add_right]]

private lemma modTwoGenChoose_eq_of_add_eq (s₁ r₁ s₂ r₂ : ℕ) (h : s₁ + r₂ = s₂ + r₁) (k : ℕ) :
    modTwoGenChoose s₁ r₁ k = modTwoGenChoose s₂ r₂ k := by
  rw [← modTwoGenChoose_add_right s₁ r₁ r₂, h, ← modTwoGenChoose_add_right s₂ r₂ r₁, add_comm r₂]

private noncomputable def modTwoGenChooseSeries (s r : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k ↦ (modTwoGenChoose s r k : ZMod 2)

private lemma one_add_X_pow_mul_modTwoGenChooseSeries (n s r : ℕ) :
    (1 + PowerSeries.X) ^ n * modTwoGenChooseSeries s r = modTwoGenChooseSeries (s + n) r := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← Nat.add_assoc]; ext (_ | k) <;>
      simp [modTwoGenChooseSeries, add_mul, PowerSeries.coeff_succ_X_mul,
        natCast_modTwoGenChoose_succ_left]

private lemma one_add_X_pow_mul_modTwoGenChooseSeries_self (s r : ℕ) :
    (1 + PowerSeries.X) ^ r * modTwoGenChooseSeries s r = (1 + PowerSeries.X) ^ s := by
  have hs0 : modTwoGenChooseSeries (s + r) r = modTwoGenChooseSeries s 0 := by
    ext k; rw [modTwoGenChooseSeries, modTwoGenChooseSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, modTwoGenChoose_eq_of_add_eq (s + r) r s 0 (by omega) k]
  have h2 := one_add_X_pow_mul_modTwoGenChooseSeries s 0 0; rw [zero_add, show modTwoGenChooseSeries
    0 0 = 1 by ext (_ | k) <;> simp [modTwoGenChooseSeries, PowerSeries.coeff_one], mul_one] at h2
  rw [one_add_X_pow_mul_modTwoGenChooseSeries, hs0, ← h2]

private lemma one_add_X_pow_mul_left_cancel : ∀ (n : ℕ) {f g : PowerSeries (ZMod 2)},
    (1 + PowerSeries.X) ^ n * f = (1 + PowerSeries.X) ^ n * g → f = g
  | 0, _, _, h => by simpa using h
  | n + 1, f, g, h => one_add_X_pow_mul_left_cancel n <| by
    have h1 : (1 + PowerSeries.X) * ((1 + PowerSeries.X) ^ n * f) =
        (1 + PowerSeries.X) * ((1 + PowerSeries.X) ^ n * g) := by
      simpa [pow_succ', mul_assoc] using h
    ext k; induction k with
    | zero => simpa [add_mul] using congr_arg (PowerSeries.coeff 0) h1
    | succ k ih =>
      simpa [add_mul, PowerSeries.coeff_succ_X_mul, ih] using
        congr_arg (PowerSeries.coeff (k + 1)) h1

/-- Generalized mod-$2$ Vandermonde convolution identity for `modTwoGenChoose`. -/
theorem sum_modTwoGenChoose_mul_eq (u v i j m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (modTwoGenChoose u i k : ZMod 2) *
      (modTwoGenChoose v j (m - k) : ZMod 2)) = (modTwoGenChoose (u + v) (i + j) m : ZMod 2) := by
  have heq : modTwoGenChooseSeries u i * modTwoGenChooseSeries v j =
      modTwoGenChooseSeries (u + v) (i + j) := one_add_X_pow_mul_left_cancel (i + j) <| by
    rw [show (1 + PowerSeries.X) ^ (i + j) * (modTwoGenChooseSeries u i * modTwoGenChooseSeries v j)
      = ((1 + PowerSeries.X) ^ i * modTwoGenChooseSeries u i) *
        ((1 + PowerSeries.X) ^ j * modTwoGenChooseSeries v j) by rw [pow_add]; ring,
      one_add_X_pow_mul_modTwoGenChooseSeries_self, one_add_X_pow_mul_modTwoGenChooseSeries_self,
      ← pow_add, one_add_X_pow_mul_modTwoGenChooseSeries_self]
  simpa [modTwoGenChooseSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using congr_arg (PowerSeries.coeff m) heq
end GeneralizedVandermonde
section NishidaSubalgebra
private lemma nishida_pair_sum {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [DyerLashofOps A] (r s i j : ℕ) (x y : A) :
    (∑ au ∈ Finset.range (r + 1) ×ˢ Finset.range (s + 1),
      nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) au.1 au.2 i x *
        nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) (r - au.1) (s - au.2) j y) =
    if r ≤ s + (i + j) ∧ 2 * (i + j) ≤ r then (nishidaCoeff r s (i + j) : ZMod 2) •
      DyerLashofOps.dyerLashof (s + (i + j) - r)
        (steenrodP (R := ZMod 2) i x * steenrodP (R := ZMod 2) j y) else 0 := by
  let Q := DyerLashofOps.dyerLashofLinear (A := A)
  by_cases hcond : r ≤ s + (i + j) ∧ 2 * (i + j) ≤ r
  · rw [ite_eq_left hcond, DyerLashofOps.dyerLashof_mul, Finset.smul_sum]
    let S := (Finset.range (r + 1) ×ˢ Finset.range (s + 1)).filter fun au ↦
      (au.1 ≤ au.2 + i ∧ 2 * i ≤ au.1) ∧ (r - au.1 ≤ s - au.2 + j ∧ 2 * j ≤ r - au.1)
    trans ∑ au ∈ S, nishidaSummand Q au.1 au.2 i x * nishidaSummand Q (r - au.1) (s - au.2) j y
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs with h <;> [rfl; (simp only [nishidaSummand_def]; split_ifs <;> simp_all)]
    symm; trans ∑ u'k ∈ Finset.range (s + (i + j) - r + 1) ×ˢ Finset.range (r - 2 * (i + j) + 1),
      ((modTwoGenChoose u'k.1 i u'k.2 : ZMod 2) * (modTwoGenChoose (s + (i + j) - r - u'k.1) j
        (r - 2 * (i + j) - u'k.2) : ZMod 2)) • (Q u'k.1 (steenrodP (R := ZMod 2) i x) *
          Q (s + (i + j) - r - u'k.1) (steenrodP (R := ZMod 2) j y))
    · rw [Finset.sum_product]; refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      rw [Finset.mem_range] at hu'; dsimp only [Q, DyerLashofOps.dyerLashofLinear_apply]
      rw [← Finset.sum_smul, sum_modTwoGenChoose_mul_eq, nishidaCoeff_eq_modTwoGenChoose hcond.2,
        modTwoGenChoose_eq_of_add_eq s r (u' + (s + (i + j) - r - u')) (i + j) (by omega)]
    symm; exact Finset.sum_nbij' (fun au ↦ (au.2 + i - au.1, au.1 - 2 * i))
      (fun u'k ↦ (2 * i + u'k.2, u'k.1 + i + u'k.2))
      (fun ⟨_, _⟩ hau ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hau ⊢; omega)
      (fun ⟨_, _⟩ huk ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huk ⊢; omega)
      (fun ⟨_, _⟩ h ↦ by simp only [S, Finset.mem_filter] at h; ext <;> dsimp <;> omega)
      (fun ⟨_, _⟩ _ ↦ by ext <;> dsimp <;> omega) fun ⟨a, u⟩ h ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
        rw [nishidaSummand_of_le _ h.2.1.1 h.2.1.2, nishidaSummand_of_le _ h.2.2.1 h.2.2.2,
          smul_mul_smul_comm, nishidaCoeff_eq_modTwoGenChoose h.2.1.2,
          nishidaCoeff_eq_modTwoGenChoose h.2.2.2,
          modTwoGenChoose_eq_of_add_eq u a (u + i - a) i (by omega),
          modTwoGenChoose_eq_of_add_eq (s - u) (r - a) (s + (i + j) - r - (u + i - a)) j
            (by omega),
          show r - a - 2 * j = r - 2 * (i + j) - (a - 2 * i) by omega,
          show s - u + j - (r - a) = s + (i + j) - r - (u + i - a) by omega]
  · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun ⟨a, u⟩ hau ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hau
    by_cases h1 : a ≤ u + i ∧ 2 * i ≤ a <;>
      [rw [nishidaSummand_def (Q := Q) (r := r - a), ite_eq_right (by omega), mul_zero];
       rw [nishidaSummand_def (Q := Q) (r := a), ite_eq_right h1, zero_mul]]

private lemma nishida_one_mem (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [IsCartanDualSteenrodAlgebra A] [DyerLashofOps A] (r s : ℕ) :
    steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s (1 : A)) = ∑ i ∈ Finset.range (r + 1),
      nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i (1 : A) := by
  rw [sum_nishidaCoeff_of_isSteenrodAnnihilated _ r s
    (fun _ hj ↦ IsCartanDualSteenrodAlgebra.steenrodP_pos_one hj), DyerLashofOps.dyerLashof_one]
  rcases s with _ | s
  · rw [ite_eq_left rfl]; rcases r with _ | r <;> [simp;
      rw [IsCartanDualSteenrodAlgebra.steenrodP_pos_one (Nat.succ_pos r), ite_eq_right (by omega)]]
  · rw [ite_eq_right (Nat.succ_ne_zero s), map_zero]; split_ifs with hr <;> [skip; rfl]
    rw [DyerLashofOps.dyerLashofLinear_apply, DyerLashofOps.dyerLashof_one]
    by_cases h0 : s + 1 - r = 0 <;> [simp [show r = s + 1 by omega]; simp [h0]]

private lemma nishida_mul_mem (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [IsCartanDualSteenrodAlgebra A] [DyerLashofOps A] {x y : A}
    (hx : ∀ r s, steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s x) = ∑ i ∈
      Finset.range (r + 1), nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i x)
    (hy : ∀ r s, steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s y) = ∑ i ∈
      Finset.range (r + 1), nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i y)
    (r s : ℕ) : steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s (x * y)) = ∑ l ∈
      Finset.range (r + 1), nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s l
        (x * y) := by
  let Q := DyerLashofOps.dyerLashofLinear (A := A)
  have hext (a u : ℕ) (ha : a ≤ r) (z : A) : (∑ i ∈ Finset.range (a + 1), nishidaSummand Q a u i z)
      = ∑ i ∈ Finset.range (r + 1), nishidaSummand Q a u i z :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun _ _ hnot ↦
      nishidaSummand_eq_zero_of_two_mul_gt _ (by rw [Finset.mem_range] at hnot; omega) _
  rw [DyerLashofOps.dyerLashof_mul, map_sum]; simp_rw [IsCartanDualSteenrodAlgebra.steenrodP_mul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  trans ∑ au ∈ Finset.range (r + 1) ×ˢ Finset.range (s + 1),
    ∑ ij ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
      nishidaSummand Q au.1 au.2 ij.1 x * nishidaSummand Q (r - au.1) (s - au.2) ij.2 y
  · refine Finset.sum_congr rfl fun ⟨a, u⟩ hau ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hau
    rw [hx a u, hy (r - a) (s - u), hext a u (by omega) x, hext (r - a) (s - u) (by omega) y,
      Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_comm]; dsimp only [Q]; simp_rw [nishida_pair_sum]; symm
  trans ∑ l ∈ Finset.range (r + 1), ∑ ij ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
      if ij.1 + ij.2 = l ∧ r ≤ s + (ij.1 + ij.2) ∧ 2 * (ij.1 + ij.2) ≤ r then
        (nishidaCoeff r s (ij.1 + ij.2) : ZMod 2) • Q (s + (ij.1 + ij.2) - r)
          (steenrodP (R := ZMod 2) ij.1 x * steenrodP (R := ZMod 2) ij.2 y) else 0
  · refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_range] at hl
    by_cases hc : r ≤ s + l ∧ 2 * l ≤ r
    · rw [nishidaSummand_of_le _ hc.1 hc.2, IsCartanDualSteenrodAlgebra.steenrodP_mul,
        map_sum, Finset.smul_sum, ← Finset.sum_filter]
      exact Finset.sum_nbij' (fun i ↦ (i, l - i)) Prod.fst
        (fun _ h ↦ by
          simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at h ⊢; omega)
        (fun ⟨_, _⟩ h ↦ by
          simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at h ⊢; omega)
        (fun _ _ ↦ rfl)
        (fun ⟨_, _⟩ h ↦ by rw [Finset.mem_filter] at h; exact Prod.ext rfl (by dsimp; omega))
        (fun i hi ↦ by rw [Finset.mem_range] at hi; dsimp; rw [show i + (l - i) = l by omega]; rfl)
    · rw [nishidaSummand_def, ite_eq_right hc]; symm
      exact Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ ite_eq_right fun ⟨heq, h2⟩ ↦ hc (heq ▸ h2)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  by_cases hc : r ≤ s + (i + j) ∧ 2 * (i + j) ≤ r
  · rw [Finset.sum_eq_single (i + j) (fun _ _ h' ↦ ite_eq_right fun h ↦ h' h.1.symm)
      (fun h' ↦ (h' (Finset.mem_range.mpr (by omega))).elim)]
    exact (ite_eq_left ⟨rfl, hc⟩).trans (ite_eq_left hc).symm
  · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hc h.2

/-- Elements of a Cartan dual Steenrod algebra $A$ satisfying Nishida's formula form a
$\mathbb{Z}/2\mathbb{Z}$-subalgebra. -/
def nishidaSubalgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DualSteenrodOps (ZMod 2) A]
    [IsCartanDualSteenrodAlgebra A] [DyerLashofOps A] : Subalgebra (ZMod 2) A where
  carrier := {x : A | ∀ r s : ℕ, steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s x) =
    ∑ i ∈ Finset.range (r + 1), nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i x}
  mul_mem' := by intro _ _ hx hy; exact nishida_mul_mem A hx hy
  one_mem' := by exact nishida_one_mem A
  add_mem' hx hy r s := by rw [map_add, map_add, hx r s, hy r s, sum_nishidaSummand_add]
  zero_mem' r s := by rw [map_zero, map_zero, sum_nishidaSummand_zero]
  algebraMap_mem' c := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      [(rw [map_zero]; intro r s; rw [map_zero, map_zero, sum_nishidaSummand_zero]);
       (rw [map_one]; exact nishida_one_mem A)]

/-- Membership characterization for `AlgebraicTopology.nishidaSubalgebra`. -/
@[grind =] theorem mem_nishidaSubalgebra_iff {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [IsCartanDualSteenrodAlgebra A] [DyerLashofOps A] {x : A} :
    x ∈ nishidaSubalgebra A ↔ ∀ r s : ℕ, steenrodP (R := ZMod 2) r (DyerLashofOps.dyerLashof s x) =
      ∑ i ∈ Finset.range (r + 1),
        nishidaSummand (DyerLashofOps.dyerLashofLinear (A := A)) r s i x := Iff.rfl

/-- If $A$ is generated by $G \subseteq \mathrm{nishidaSubalgebra}(A)$, then $A$ is a Nishida
algebra. -/
theorem isNishidaAlgebra_of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DualSteenrodOps (ZMod 2) A] [IsCartanDualSteenrodAlgebra A] [DyerLashofOps A] {G : Set A}
    (hG : G ⊆ nishidaSubalgebra A) (hadj : Algebra.adjoin (ZMod 2) G = ⊤) : IsNishidaAlgebra A where
  nishida_rel r s x := mem_nishidaSubalgebra_iff.mp
    ((top_unique (hadj ▸ Algebra.adjoin_le hG) : nishidaSubalgebra A = ⊤) ▸
      (Algebra.mem_top : x ∈ ⊤)) r s
end NishidaSubalgebra
section KahnPriddyModel
/-- Kahn–Priddy projective suspension operation $Q_{\mathrm{KP}}^s$ on
$\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def kahnPriddyQ (s : ℕ) : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun d ↦ LinearMap.toSpanSingleton (ZMod 2) (ℕ →₀ ZMod 2)
    (if d < s then ((s - 1).choose d : ZMod 2) • Finsupp.single (s + d) (1 : ZMod 2) else 0)

/-- Definitional expansion of `AlgebraicTopology.kahnPriddyQ`. -/
theorem kahnPriddyQ_def (s : ℕ) : kahnPriddyQ s = Finsupp.lsum (ZMod 2) fun d ↦
    LinearMap.toSpanSingleton (ZMod 2) (ℕ →₀ ZMod 2)
      (if d < s then ((s - 1).choose d : ZMod 2) • Finsupp.single (s + d) (1 : ZMod 2)
        else 0) := rfl

/-- Action of `kahnPriddyQ s` on a scaled basis element `Finsupp.single d r`. -/
@[simp, grind =] theorem kahnPriddyQ_single (s d : ℕ) (r : ZMod 2) :
    kahnPriddyQ s (Finsupp.single d r) = r • if d < s then
      ((s - 1).choose d : ZMod 2) • Finsupp.single (s + d) (1 : ZMod 2) else 0 := by
  simp [kahnPriddyQ]

/-- Action of `kahnPriddyQ s` on the basis vector $e_d = \mathrm{single}\;d\;1$. -/
@[grind =] theorem kahnPriddyQ_single_one (s d : ℕ) :
    kahnPriddyQ s (Finsupp.single d (1 : ZMod 2)) =
      if d < s then ((s - 1).choose d : ZMod 2) • Finsupp.single (s + d) (1 : ZMod 2) else 0 := by
  simp [kahnPriddyQ]

/-- On $e_0$, $Q_{\mathrm{KP}}^s(e_0) = e_s$ for all $1 \le s$. -/
theorem kahnPriddyQ_single_zero {s : ℕ} (hs : 1 ≤ s) :
    kahnPriddyQ s (Finsupp.single 0 (1 : ZMod 2)) = Finsupp.single s (1 : ZMod 2) := by
  rw [kahnPriddyQ_single_one, ite_eq_left (by omega : 0 < s), Nat.choose_zero_right, Nat.cast_one,
    one_smul, Nat.add_zero]

/-- `KudoArakiOps` structure on $\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$ given by `kahnPriddyQ`. -/
@[instance_reducible] noncomputable def kahnPriddyOps : KudoArakiOps (ℕ →₀ ZMod 2) := ⟨kahnPriddyQ⟩

/-- Positive-degree projective submodule $M_{\mathrm{RP}}^+ = \ker(\mathrm{lapply}_0)$. -/
noncomputable def posProjectiveSubmodule : Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
  LinearMap.ker (Finsupp.lapply 0)

/-- Membership in `posProjectiveSubmodule` is vanishing at degree $0$. -/
@[simp, grind =] theorem mem_posProjectiveSubmodule_iff {f : ℕ →₀ ZMod 2} :
    f ∈ posProjectiveSubmodule ↔ f 0 = 0 := Iff.rfl

/-- `posProjectiveSubmodule` is invariant under all `finsuppSteenrodP r`. -/
theorem finsuppSteenrodP_mem_posProjective (r : ℕ) {f : ℕ →₀ ZMod 2}
    (hf : f ∈ posProjectiveSubmodule) : finsuppSteenrodP (ZMod 2) r f ∈ posProjectiveSubmodule := by
  rw [mem_posProjectiveSubmodule_iff, ← Finsupp.lapply_apply (R := ZMod 2) (M := ZMod 2) 0,
    ← Finsupp.sum_single f, Finsupp.sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn0 : n ≠ 0 := fun h ↦ Finsupp.mem_support_iff.mp hn (h ▸ hf)
  rw [Finsupp.lapply_apply, finsuppSteenrodP_single]; split_ifs with hrn <;> [skip; simp]
  rcases eq_or_ne (n - r) 0 with h0 | hne <;>
    [(obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0; simp [show r = m + 1 by omega]);
     simp [Finsupp.single_eq_of_ne hne.symm]]

/-- `posProjectiveSubmodule` is invariant under all `kahnPriddyQ s`. -/
theorem kahnPriddyQ_mem_posProjective (s : ℕ) {f : ℕ →₀ ZMod 2}
    (hf : f ∈ posProjectiveSubmodule) : kahnPriddyQ s f ∈ posProjectiveSubmodule := by
  rw [mem_posProjectiveSubmodule_iff, ← Finsupp.lapply_apply (R := ZMod 2) (M := ZMod 2) 0,
    ← Finsupp.sum_single f, Finsupp.sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ Finsupp.mem_support_iff.mp hn (h ▸ hf)
  rw [Finsupp.lapply_apply, kahnPriddyQ_single]; split_ifs <;>
    simp [Finsupp.single_eq_of_ne (by omega : 0 ≠ s + n)]

private lemma choose_add_two_mod_two (N : ℕ) : ∀ k : ℕ, ((N + 2).choose k : ZMod 2) =
    (N.choose k : ZMod 2) + if 2 ≤ k then (N.choose (k - 2) : ZMod 2) else 0
  | 0 => by simp
  | 1 => by simp [Nat.choose_one_right, CharTwo.two_eq_zero]
  | k + 2 => by
    simp only [Nat.choose_succ_succ, show 2 ≤ k + 2 by omega, ite_true, Nat.add_sub_cancel,
      Nat.cast_add]; linear_combination CharTwo.add_self_eq_zero (N.choose (k + 1) : ZMod 2)

private lemma choose_add_one_mod_two (N : ℕ) : ∀ k : ℕ, ((N + 1).choose k : ZMod 2) =
    (N.choose k : ZMod 2) + if 1 ≤ k then (N.choose (k - 1) : ZMod 2) else 0
  | 0 => by simp
  | k + 1 => by simp [Nat.choose_succ_succ, add_comm]

private lemma one_add_X_pow_eq_mk (N : ℕ) : (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ N =
    PowerSeries.mk fun m ↦ (N.choose m : ZMod 2) := by
  ext m; simpa [modTwoGenChooseSeries] using congr_arg (PowerSeries.coeff m)
    (one_add_X_pow_mul_modTwoGenChooseSeries_self N 0).symm

private noncomputable def kpSeriesP (M r : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d ↦ ((M + r - 1).choose d : ZMod 2) * ((M + d).choose r : ZMod 2)

private noncomputable def kpSeriesS (M r : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d ↦ if d % 2 = 0 ∧ d ≤ r then
    (M.choose (r - d) : ZMod 2) * ((M - 1 + d / 2).choose (d / 2) : ZMod 2) else 0

private noncomputable def kpSeriesQ (M r : ℕ) : PowerSeries (ZMod 2) :=
  (1 + PowerSeries.X) ^ (M - 1) * kpSeriesS M r

private lemma kpSeriesP_one (r : ℕ) : kpSeriesP 1 r = PowerSeries.X ^ (2 * (r / 2)) := by
  have htwo : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  ext d; rw [kpSeriesP, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, show 1 + r - 1 = r by omega]
  rcases (by omega : d + 1 < r ∨ r < d ∨ d = r ∨ r = d + 1) with h1 | h2 | rfl | rfl
  · simp [show d ≠ 2 * (r / 2) by omega, Nat.choose_eq_zero_of_lt (by omega : 1 + d < r)]
  · simp [show d ≠ 2 * (r / 2) by omega, Nat.choose_eq_zero_of_lt h2]
  · rw [Nat.choose_self, add_comm 1 d, Nat.choose_succ_self_right]
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩ <;> [rw [ite_eq_left (by omega)];
      rw [ite_eq_right (by omega)]] <;> push_cast <;>
      [linear_combination (k : ZMod 2) * htwo; linear_combination ((k : ZMod 2) + 1) * htwo]
  · rw [add_comm 1 d, Nat.choose_self, Nat.choose_succ_self_right]
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩ <;> [rw [ite_eq_left (by omega)];
      rw [ite_eq_right (by omega)]] <;> push_cast <;>
      [linear_combination (k : ZMod 2) * htwo; linear_combination ((k : ZMod 2) + 1) * htwo]

private lemma kpSeriesQ_one (r : ℕ) : kpSeriesQ 1 r = PowerSeries.X ^ (2 * (r / 2)) := by
  ext d; simp only [kpSeriesQ, Nat.sub_self, pow_zero, one_mul, kpSeriesS, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  by_cases hd : d = 2 * (r / 2) <;> [subst hd; (rw [ite_eq_right hd]; split_ifs <;>
    [simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r - d)]; rfl])]
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl]
  rcases (by omega : r - 2 * (r / 2) = 0 ∨ r - 2 * (r / 2) = 1) with h | h <;> simp [h]

private lemma kpSeriesP_succ_zero (M : ℕ) (hM : 1 ≤ M) :
    kpSeriesP (M + 1) 0 = (1 + PowerSeries.X) * kpSeriesP M 0 := by
  ext (_ | d) <;> [simp [kpSeriesP]; simp only [add_mul, one_mul, map_add,
    PowerSeries.coeff_succ_X_mul, kpSeriesP, PowerSeries.coeff_mk, Nat.add_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_sub_cancel]]
  conv_lhs => rw [show M = (M - 1) + 1 by omega, choose_add_one_mod_two (M - 1) (d + 1),
    ite_eq_left (by omega), Nat.add_sub_cancel]

private lemma kpSeriesP_succ_succ (M r : ℕ) (hM : 1 ≤ M) : kpSeriesP (M + 1) (r + 1) +
    (if 1 ≤ r then PowerSeries.X ^ 2 * kpSeriesP (M + 1) (r - 1) else 0) =
      (1 + PowerSeries.X) * (kpSeriesP M (r + 1) + kpSeriesP M r) := by
  have hX1 (f : PowerSeries (ZMod 2)) (d : ℕ) : PowerSeries.coeff d (PowerSeries.X * f) =
      if 1 ≤ d then PowerSeries.coeff (d - 1) f else 0 := by
    cases d <;> simp [PowerSeries.coeff_succ_X_mul]
  ext d; rw [add_mul, one_mul, map_add, map_add, map_add, hX1]
  let A := M + r - 1; let B := M + d - 1; let c0 : ZMod 2 := A.choose d
  let c1 : ZMod 2 := if 1 ≤ d then A.choose (d - 1) else 0; let b0 : ZMod 2 := B.choose r
  let c2 : ZMod 2 := if 2 ≤ d then A.choose (d - 2) else 0; let b1 : ZMod 2 := B.choose (r + 1)
  let bm : ZMod 2 := if 1 ≤ r then B.choose (r - 1) else 0
  have hL2 : PowerSeries.coeff d
      (if 1 ≤ r then PowerSeries.X ^ 2 * kpSeriesP (M + 1) (r - 1) else 0) = c2 * bm := by
    by_cases hr : 1 ≤ r <;> [rw [ite_eq_left hr, PowerSeries.coeff_X_pow_mul']; simp [bm, hr]]
    by_cases hd : 2 ≤ d <;>
      [simp [kpSeriesP, c2, bm, A, B, hr, hd, show M + 1 + (d - 2) = M + d - 1 by omega];
       simp [c2, hd]]
  have hR2 : (if 1 ≤ d then PowerSeries.coeff (d - 1) (kpSeriesP M (r + 1) + kpSeriesP M r)
      else 0) = (c1 + c2) * b1 + c1 * b0 := by
    by_cases hd : 1 ≤ d <;> [skip; simp [c1, c2, hd, show ¬ 2 ≤ d by omega]]
    rw [ite_eq_left hd, map_add, kpSeriesP, kpSeriesP, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      show M + (r + 1) - 1 = A + 1 by omega, show M + r - 1 = A from rfl,
      show M + (d - 1) = B by omega, choose_add_one_mod_two A (d - 1)]
    by_cases hd2 : 2 ≤ d <;> simp [c1, c2, b1, b0, hd, hd2, show (1 ≤ d - 1) ↔ 2 ≤ d by omega,
      Nat.sub_sub, add_mul]
  rw [hL2, hR2, kpSeriesP, kpSeriesP, kpSeriesP, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, show M + 1 + (r + 1) - 1 = A + 2 by omega,
    show M + (r + 1) - 1 = A + 1 by omega, show M + r - 1 = A from rfl,
    show M + 1 + d = B + 2 by omega, show M + d = B + 1 by omega, choose_add_two_mod_two A d,
    choose_add_one_mod_two A d, choose_add_two_mod_two B (r + 1), choose_add_one_mod_two B (r + 1),
    ite_eq_left (by omega : 1 ≤ r + 1), Nat.add_sub_cancel, choose_add_one_mod_two B r,
    show (if 2 ≤ r + 1 then (B.choose (r + 1 - 2) : ZMod 2) else 0) = bm by
      by_cases hr : 1 ≤ r <;> simp [bm, hr, show (2 ≤ r + 1) ↔ 1 ≤ r by omega]]
  change (c0 + c2) * (b1 + bm) + c2 * bm = (c0 + c1) * (b1 + b0) + c0 * (b0 + bm) + _
  linear_combination (c2 * bm - c0 * b0 - c1 * b1 - c1 * b0) * CharTwo.two_eq_zero (R := ZMod 2)

private lemma kpSeriesS_succ_succ (M r : ℕ) (hM : 1 ≤ M) : kpSeriesS (M + 1) (r + 1) +
    (if 1 ≤ r then PowerSeries.X ^ 2 * kpSeriesS (M + 1) (r - 1) else 0) =
      kpSeriesS M (r + 1) + kpSeriesS M r := by
  let SR (N k : ℕ) : PowerSeries (ZMod 2) :=
    PowerSeries.mk fun m ↦ PowerSeries.coeff k (kpSeriesS N m)
  have hSR (N k : ℕ) : SR N k = if k % 2 = 0 then PowerSeries.C
      ((N - 1 + k / 2).choose (k / 2) : ZMod 2) * (PowerSeries.X ^ k * (1 + PowerSeries.X) ^ N)
      else 0 := by
    ext m; rw [one_add_X_pow_eq_mk N, PowerSeries.coeff_mk, kpSeriesS, PowerSeries.coeff_mk]
    split_ifs with hk hkm <;> simp_all [PowerSeries.coeff_X_pow_mul', mul_comm]
  have htwo : (2 : PowerSeries (ZMod 2)) = 0 :=
    (map_ofNat (PowerSeries.C (R := ZMod 2)) 2).symm.trans <|
      (congr_arg _ CharTwo.two_eq_zero).trans (map_zero _)
  have hrel (d : ℕ) : SR (M + 1) d + (if 2 ≤ d then PowerSeries.X ^ 2 * SR (M + 1) (d - 2) else 0) =
      (1 + PowerSeries.X) * SR M d := by
    rcases d with _ | _ | d <;> [simp [hSR, pow_succ']; simp [hSR]; skip]
    rw [ite_eq_left (by omega), show d + 1 + 1 - 2 = d from rfl, hSR, hSR, hSR]
    by_cases hd : d % 2 = 0 <;> [skip; simp [hd, show ¬ (d + 1 + 1) % 2 = 0 by omega]]
    rw [ite_eq_left (by omega), ite_eq_left hd, ite_eq_left (by omega),
      show (d + 1 + 1) / 2 = d / 2 + 1 by omega, show M + 1 - 1 = M by omega,
      show M + (d / 2 + 1) = (M - 1 + (d / 2 + 1)) + 1 by omega,
      show M + d / 2 = M - 1 + (d / 2 + 1) by omega,
      Nat.choose_succ_succ (M - 1 + (d / 2 + 1)) (d / 2), Nat.cast_add, map_add,
      pow_succ' (1 + PowerSeries.X) M, show PowerSeries.X ^ (d + 1 + 1) =
        (PowerSeries.X : PowerSeries (ZMod 2)) ^ 2 * PowerSeries.X ^ d by ring]
    linear_combination PowerSeries.C ((M - 1 + (d / 2 + 1)).choose (d / 2) : ZMod 2) *
      PowerSeries.X ^ 2 * PowerSeries.X ^ d * (1 + PowerSeries.X) ^ M * (1 + PowerSeries.X) * htwo
  ext d; have hc := congr_arg (PowerSeries.coeff (r + 1)) (hrel d)
  rcases d with _ | _ | d <;> rcases r with _ | r <;>
    simpa [SR, add_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul] using hc

private lemma kpSeriesP_eq_kpSeriesQ (M : ℕ) (hM : 1 ≤ M) (r : ℕ) :
    kpSeriesP M r = kpSeriesQ M r := by
  revert r; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM; induction k with
  | zero => intro r; rw [zero_add, kpSeriesP_one, kpSeriesQ_one]
  | succ k ih =>
    intro r; induction r using Nat.strong_induction_on with | ind r ihr => ?_
    have hpow := pow_succ' (1 + PowerSeries.X : PowerSeries (ZMod 2)) k; rcases r with _ | r
    · rw [kpSeriesP_succ_zero (k + 1) k.succ_pos, ih k.succ_pos 0, kpSeriesQ, kpSeriesQ,
        Nat.add_sub_cancel, Nat.add_sub_cancel, show kpSeriesS (k + 1 + 1) 0 = kpSeriesS (k + 1) 0
          by ext d; by_cases hd : d = 0 <;> simp [kpSeriesS, hd], hpow, mul_assoc]
    · have hp := kpSeriesP_succ_succ (k + 1) r k.succ_pos
      have hs := congr_arg ((1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ (k + 1) * ·)
        (kpSeriesS_succ_succ (k + 1) r k.succ_pos)
      rw [mul_add, mul_add, hpow] at hs; rw [ih k.succ_pos (r + 1), ih k.succ_pos r] at hp
      by_cases hr : 1 ≤ r <;> [rw [ite_eq_left hr, ihr (r - 1) (by omega)] at hp;
        rw [ite_eq_right hr] at hp] <;> [rw [ite_eq_left hr] at hs; rw [ite_eq_right hr] at hs] <;>
        simp only [kpSeriesQ, Nat.add_sub_cancel] at hp ⊢ <;> linear_combination hp - hs

private lemma coeff_kpSeriesQ (M r d : ℕ) : PowerSeries.coeff d (kpSeriesQ M r) =
    ∑ i ∈ Finset.range (r + 1), if 2 * i ≤ r ∧ 2 * i ≤ d then (M.choose (r - 2 * i) : ZMod 2) *
      (((M - 1 + i).choose i : ZMod 2) * ((M - 1).choose (d - 2 * i) : ZMod 2)) else 0 := by
  rw [kpSeriesQ, one_add_X_pow_eq_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [kpSeriesS, PowerSeries.coeff_mk, mul_ite, mul_zero]; symm
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i ↦ d - 2 * i) (fun a ↦ (d - a) / 2)
    (fun _ h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at h ⊢; omega)
    (fun _ h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at h ⊢; omega)
    (fun _ h ↦ by simp only [Finset.mem_filter] at h; omega)
    (fun _ h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at h; omega) fun i hi ↦ by
      simp only [Finset.mem_filter] at hi
      rw [show d - (d - 2 * i) = 2 * i by omega, show (2 * i) / 2 = i by omega]; ring

/-- The Kahn–Priddy projective suspension model is a Nishida $(\mathbb{Z}/2\mathbb{Z})$-module. -/
theorem isNishidaModule_kahnPriddy : IsNishidaModule (ZMod 2) kahnPriddyQ where
  nishida_rel r s x := by
    refine Finsupp.induction_linear x (by rw [map_zero, map_zero, sum_nishidaSummand_zero])
      (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, sum_nishidaSummand_add]) fun d c ↦ ?_
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      [rw [Finsupp.single_zero, map_zero, map_zero, sum_nishidaSummand_zero]; skip]
    by_cases hrs : s ≤ r
    · trans (0 : ℕ →₀ ZMod 2)
      · rw [kahnPriddyQ_single_one]; split_ifs with hd <;>
          [rw [map_smul, steenrodP_finsupp_single_one]; simp]
        split_ifs <;> simp [Nat.choose_eq_zero_of_lt (by omega : s + d - r < r)]
      symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [nishidaSummand_def]; split_ifs with hc <;> [rw [steenrodP_finsupp_single_one]; rfl]
      split_ifs with hid <;> [rw [map_smul, kahnPriddyQ_single_one]; simp]
      split_ifs with hlt <;> [simp [Nat.choose_eq_zero_of_lt (by omega : d - i < i)]; simp]
    · let M := s - r; have hM : 1 ≤ M := by omega
      trans PowerSeries.coeff d (kpSeriesP M r) • Finsupp.single (M + d) 1
      · rw [kpSeriesP, PowerSeries.coeff_mk, kahnPriddyQ_single_one]; by_cases hd : d < s <;>
          [rw [ite_eq_left hd, map_smul, steenrodP_finsupp_single_one,
             ite_eq_left (by omega : r ≤ s + d), smul_smul, show s - 1 = M + r - 1 by omega,
             show s + d - r = M + d by omega];
           simp [hd, Nat.choose_eq_zero_of_lt (by omega : M + r - 1 < d)]]
      rw [kpSeriesP_eq_kpSeriesQ M hM r, coeff_kpSeriesQ M r d, Finset.sum_smul]; symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hc : 2 * i ≤ r ∧ 2 * i ≤ d
      · rw [ite_eq_left hc, nishidaSummand_of_le _ (by omega) hc.1, nishidaCoeff_of_le hc.1
          (by omega), show s - r = M from rfl, steenrodP_finsupp_single_one, ite_eq_left
          (by omega : i ≤ d), map_smul, kahnPriddyQ_single_one]; by_cases hdlt : d - i < s + i - r
        · rw [ite_eq_left hdlt, show s + i - r + (d - i) = M + d by omega,
            show s + i - r - 1 = M - 1 + i by omega, smul_smul, smul_smul]; congr 1
          rw [mul_assoc, ← Nat.cast_mul ((d - i).choose i), mul_comm ((d - i).choose i),
            Nat.choose_mul (n := M - 1 + i) (k := d - i) (s := i) (by omega),
            show M - 1 + i - i = M - 1 by omega, show d - i - i = d - 2 * i by omega, Nat.cast_mul]
        · simp [hdlt, Nat.choose_eq_zero_of_lt (by omega : M - 1 < d - 2 * i)]
      · rw [ite_eq_right hc, zero_smul]; by_cases h2i : 2 * i ≤ r <;>
          [(rw [nishidaSummand_of_le _ (by omega) h2i, steenrodP_finsupp_single_one];
            split_ifs <;> simp [Nat.choose_eq_zero_of_lt (by omega : d - i < i)]);
           exact nishidaSummand_eq_zero_of_two_mul_gt _ (by omega) _]
end KahnPriddyModel
section KochmanModel
/-- Kochman's exterior algebra $\Lambda_{\mathrm{SO}} = H_*(\mathrm{SO}; \mathbb{F}_2)$ over
$\mathbb{Z}/2\mathbb{Z}$ on positive-degree generators $\{e_{\{d\}} \mid d \in \mathbb{N}_+\}$. -/
@[ext] structure KochmanSO where
  /-- Underlying finitely supported coordinate function on $\mathrm{Finset}(\mathbb{N}_+)$. -/
  toFinsupp : Finset ℕ+ →₀ ZMod 2

/-- Underlying bijection `KochmanSO ≃ (Finset ℕ+ →₀ ZMod 2)`. -/
def kochmanEquiv : KochmanSO ≃ (Finset ℕ+ →₀ ZMod 2) :=
  ⟨KochmanSO.toFinsupp, KochmanSO.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
namespace KochmanSO
/-- Additive commutative group structure on `KochmanSO`. -/
noncomputable instance instAddCommGroup : AddCommGroup KochmanSO := kochmanEquiv.addCommGroup

/-- $\mathbb{Z}/2\mathbb{Z}$-module structure on `KochmanSO`. -/
noncomputable instance instModuleZMod2 : Module (ZMod 2) KochmanSO :=
  AddEquiv.module (ZMod 2) (Equiv.addEquiv kochmanEquiv)

/-- The underlying coordinate function of `0 : KochmanSO` is `0`. -/
@[simp, grind =] lemma toFinsupp_zero : (0 : KochmanSO).toFinsupp = 0 := rfl

/-- Addition in `KochmanSO` acts coordinatewise on `toFinsupp`. -/
@[simp, grind =] lemma toFinsupp_add (x y : KochmanSO) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Scalar multiplication in `KochmanSO` acts coordinatewise on `toFinsupp`. -/
@[simp, grind =] lemma toFinsupp_smul (r : ZMod 2) (x : KochmanSO) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl
end KochmanSO
/-- Canonical linear equivalence `KochmanSO ≃ₗ[ZMod 2] (Finset ℕ+ →₀ ZMod 2)`. -/
noncomputable def kochmanLinearEquiv : KochmanSO ≃ₗ[ZMod 2] (Finset ℕ+ →₀ ZMod 2) :=
  AddEquiv.linearEquiv (ZMod 2) (Equiv.addEquiv kochmanEquiv)

/-- Forward evaluation of `kochmanLinearEquiv`. -/
@[simp, grind =] theorem kochmanLinearEquiv_apply (x : KochmanSO) :
    kochmanLinearEquiv x = x.toFinsupp := rfl

/-- Inverse evaluation of `kochmanLinearEquiv`. -/
@[simp, grind =] theorem kochmanLinearEquiv_symm_apply (f : Finset ℕ+ →₀ ZMod 2) :
    kochmanLinearEquiv.symm f = ⟨f⟩ := rfl

/-- Exterior monomial basis element $e_S \in \Lambda_{\mathrm{SO}}$. -/
noncomputable def kochmanBasis (S : Finset ℕ+) : KochmanSO := ⟨Finsupp.single S 1⟩

/-- Definitional expansion of `AlgebraicTopology.kochmanBasis`. -/
theorem kochmanBasis_def (S : Finset ℕ+) : kochmanBasis S = ⟨Finsupp.single S 1⟩ := rfl

/-- Positive-degree exterior algebra generator $e_{\{d\}} \in \Lambda_{\mathrm{SO}}$. -/
noncomputable def kochmanGen (d : ℕ+) : KochmanSO := kochmanBasis {d}

/-- Definitional expansion of `AlgebraicTopology.kochmanGen`. -/
theorem kochmanGen_def (d : ℕ+) : kochmanGen d = kochmanBasis {d} := rfl

/-- Homogeneous weight $\mathrm{wt}(S) = \sum_{d \in S} d$ of an exterior basis index $S$. -/
def kochmanWeight (S : Finset ℕ+) : ℕ := ∑ d ∈ S, (d : ℕ)

/-- Definitional expansion of `AlgebraicTopology.kochmanWeight`. -/
theorem kochmanWeight_def (S : Finset ℕ+) : kochmanWeight S = ∑ d ∈ S, (d : ℕ) := rfl

/-- The empty basis index `∅` has weight $0$. -/
@[simp, grind =] theorem kochmanWeight_empty : kochmanWeight ∅ = 0 := rfl

/-- The weight of a singleton `{d}` is `(d : ℕ)`. -/
@[simp, grind =] theorem kochmanWeight_singleton (d : ℕ+) : kochmanWeight {d} = (d : ℕ) := by
  simp [kochmanWeight]
namespace KochmanSO
/-- Bilinear exterior multiplication on `Finset ℕ+ →₀ ZMod 2`. -/
noncomputable def mulMap :
    (Finset ℕ+ →₀ ZMod 2) →ₗ[ZMod 2] (Finset ℕ+ →₀ ZMod 2) →ₗ[ZMod 2] (Finset ℕ+ →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun S ↦ LinearMap.toSpanSingleton (ZMod 2) _ <|
    Finsupp.lsum (ZMod 2) fun T ↦ LinearMap.toSpanSingleton (ZMod 2) _
      (if Disjoint S T then Finsupp.single (S ∪ T) (1 : ZMod 2) else 0)

private lemma mulMap_single (S T : Finset ℕ+) (a b : ZMod 2) :
    mulMap (Finsupp.single S a) (Finsupp.single T b) =
      (a * b) • if Disjoint S T then Finsupp.single (S ∪ T) 1 else 0 := by simp [mulMap]

private lemma mulMap_assoc (x y z : Finset ℕ+ →₀ ZMod 2) :
    mulMap (mulMap x y) z = mulMap x (mulMap y z) := by
  refine Finsupp.induction_linear x (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]) fun R a ↦
    Finsupp.induction_linear y (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]) fun S b ↦
    Finsupp.induction_linear z (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]) fun T c ↦ ?_
  by_cases hRS : Disjoint R S <;> by_cases hST : Disjoint S T <;> by_cases hRT : Disjoint R T <;>
    simp [mulMap_single, hRS, hST, hRT, mul_assoc, Finset.union_assoc]

/-- Exterior multiplication on `KochmanSO`. -/
noncomputable instance instMul : Mul KochmanSO := ⟨fun x y ↦ ⟨mulMap x.toFinsupp y.toFinsupp⟩⟩

/-- Multiplicative unit $e_\emptyset$ of `KochmanSO`. -/
noncomputable instance instOne : One KochmanSO := ⟨kochmanBasis ∅⟩

/-- Multiplication in `KochmanSO` acts on `toFinsupp` via `KochmanSO.mulMap`. -/
@[simp, grind =] lemma toFinsupp_mul (x y : KochmanSO) :
    (x * y).toFinsupp = mulMap x.toFinsupp y.toFinsupp := rfl

/-- The underlying coordinate function of `1 : KochmanSO` is `Finsupp.single ∅ 1`. -/
@[simp, grind =] lemma toFinsupp_one : (1 : KochmanSO).toFinsupp = Finsupp.single ∅ 1 := rfl

/-- Commutative ring structure on `KochmanSO`. -/
noncomputable instance instCommRing : CommRing KochmanSO :=
  { instAddCommGroup with
    mul := (· * ·), one := 1
    natCast := fun n ↦ (n : ZMod 2) • (1 : KochmanSO)
    intCast := fun n ↦ (n : ZMod 2) • (1 : KochmanSO)
    zero_mul := fun _ ↦ KochmanSO.ext (by simp)
    mul_zero := fun _ ↦ KochmanSO.ext (by simp)
    left_distrib := fun _ _ _ ↦ KochmanSO.ext (by simp)
    right_distrib := fun _ _ _ ↦ KochmanSO.ext (by simp)
    one_mul := fun x ↦ by
      ext : 1; simp only [toFinsupp_mul, toFinsupp_one]; exact Finsupp.induction_linear x.toFinsupp
        (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]) fun _ _ ↦ by simp [mulMap_single]
    mul_one := fun x ↦ by
      ext : 1; simp only [toFinsupp_mul, toFinsupp_one]; exact Finsupp.induction_linear x.toFinsupp
        (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]) fun _ _ ↦ by simp [mulMap_single]
    mul_comm := fun x y ↦ by
      ext : 1; simp only [toFinsupp_mul]; exact Finsupp.induction_linear x.toFinsupp (by simp)
        (fun _ _ hu hv ↦ by simp [hu, hv]) fun S a ↦ Finsupp.induction_linear y.toFinsupp (by simp)
          (fun _ _ hu hv ↦ by simp [hu, hv]) fun T b ↦ by
            simp only [mulMap_single, mul_comm a b, disjoint_comm, Finset.union_comm]
    mul_assoc := fun x y z ↦ by ext : 1; exact mulMap_assoc x.toFinsupp y.toFinsupp z.toFinsupp
    natCast_zero := zero_smul (ZMod 2) (1 : KochmanSO)
    natCast_succ := fun n ↦ by
      change ((n + 1 : ℕ) : ZMod 2) • (1 : KochmanSO) = ((n : ZMod 2) • 1) + 1
      push_cast; rw [add_smul, one_smul]
    intCast_ofNat := fun _ ↦ rfl
    intCast_negSucc := fun n ↦ by
      change ((Int.negSucc n : ℤ) : ZMod 2) • (1 : KochmanSO) = -(((n + 1 : ℕ) : ZMod 2) • 1)
      rw [Int.cast_negSucc, neg_smul] }

/-- Commutative $\mathbb{Z}/2\mathbb{Z}$-algebra structure on `KochmanSO`. -/
noncomputable instance instAlgebraZMod2 : Algebra (ZMod 2) KochmanSO :=
  Algebra.ofModule (fun _ _ _ ↦ by ext : 1; simp) (fun _ _ _ ↦ by ext : 1; simp)

/-- `KochmanSO` has characteristic $2$. -/
instance instCharP : CharP KochmanSO 2 := ⟨fun n ↦ by
  rw [← map_natCast (algebraMap (ZMod 2) KochmanSO), Algebra.algebraMap_eq_smul_one,
    ← ZMod.natCast_eq_zero_iff]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa using congr_arg (fun z : KochmanSO ↦ z.toFinsupp ∅) h⟩

/-- `KochmanSO` is nontrivial ($1 = e_\emptyset \neq 0$). -/
instance instNontrivial : Nontrivial KochmanSO :=
  ⟨⟨1, 0, fun h ↦ by simpa using congr_arg (fun z : KochmanSO ↦ z.toFinsupp ∅) h⟩⟩
end KochmanSO
/-- The empty basis element $e_\emptyset$ is the multiplicative unit $1$ of `KochmanSO`. -/
@[simp, grind =] theorem kochmanBasis_empty : kochmanBasis ∅ = 1 := rfl

/-- Exterior product rule $e_S \cdot e_T = e_{S \cup T}$ for disjoint $S, T$, and $0$ otherwise. -/
@[simp, grind =] theorem kochmanBasis_mul (S T : Finset ℕ+) :
    kochmanBasis S * kochmanBasis T = if Disjoint S T then kochmanBasis (S ∪ T) else 0 := by
  ext : 1; simp only [KochmanSO.toFinsupp_mul, kochmanBasis, KochmanSO.mulMap_single, one_mul,
    one_smul]; split_ifs <;> rfl

/-- Every nonempty exterior basis element squares to $0$ in `KochmanSO`. -/
@[simp, grind =] theorem kochmanBasis_sq_of_nonempty {S : Finset ℕ+} (hS : S.Nonempty) :
    kochmanBasis S ^ 2 = 0 := by
  obtain ⟨d, hd⟩ := hS
  rw [sq, kochmanBasis_mul, ite_eq_right (Finset.not_disjoint_iff.mpr ⟨d, hd, hd⟩)]

/-- Every exterior generator $e_{\{d\}}$ squares to $0$ in `KochmanSO`. -/
@[simp, grind =] theorem kochmanGen_sq (d : ℕ+) : kochmanGen d ^ 2 = 0 :=
  kochmanBasis_sq_of_nonempty (Finset.singleton_nonempty d)

private lemma kochmanBasis_cons (d : ℕ+) (T : Finset ℕ+) (hd : d ∉ T) :
    kochmanBasis (Finset.cons d T hd) = kochmanGen d * kochmanBasis T := by
  rw [kochmanGen_def, kochmanBasis_mul, ite_eq_left (Finset.disjoint_singleton_left.mpr hd),
    Finset.cons_eq_insert, Finset.singleton_union]

private lemma prod_kochmanGen (S : Finset ℕ+) : ∏ d ∈ S, kochmanGen d = kochmanBasis S := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons d T hd ih => rw [Finset.prod_cons, ih, kochmanBasis_cons]

private lemma eq_sum_kochmanBasis (x : KochmanSO) :
    x = ∑ S ∈ x.toFinsupp.support, x.toFinsupp S • kochmanBasis S :=
  kochmanLinearEquiv.injective <| by
    rw [map_sum, kochmanLinearEquiv_apply]; exact ((Finset.sum_congr rfl fun _ _ ↦ by
      rw [kochmanLinearEquiv_apply, KochmanSO.toFinsupp_smul, kochmanBasis,
        Finsupp.smul_single_one]).trans (Finsupp.sum_single x.toFinsupp)).symm

/-- The positive-degree generators $\{e_{\{d\}} \mid d \in \mathbb{N}_+\}$ generate `KochmanSO`. -/
theorem kochmanGen_adjoin_eq_top : Algebra.adjoin (ZMod 2) (Set.range kochmanGen) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ eq_sum_kochmanBasis x ▸ Subalgebra.sum_mem _ fun S _ ↦
    Subalgebra.smul_mem _ (prod_kochmanGen S ▸ Subalgebra.prod_mem _ fun d _ ↦
      Algebra.subset_adjoin ⟨d, rfl⟩) _
namespace KochmanSO
/-- Linear extension of generator evaluation $e_S \mapsto \prod_{d \in S} g(d)$. -/
noncomputable def liftExteriorLinear {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (g : ℕ+ → R) : KochmanSO →ₗ[ZMod 2] R := (Finsupp.lsum (ZMod 2) fun S ↦
    LinearMap.toSpanSingleton (ZMod 2) R (∏ d ∈ S, g d)).comp kochmanLinearEquiv.toLinearMap

private lemma liftExteriorLinear_kochmanBasis {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (g : ℕ+ → R) (S : Finset ℕ+) : liftExteriorLinear g (kochmanBasis S) = ∏ d ∈ S, g d := by
  change (Finsupp.lsum (ZMod 2) fun T ↦
    LinearMap.toSpanSingleton (ZMod 2) R (∏ d ∈ T, g d)) (Finsupp.single S 1) = _; simp

private lemma liftExteriorLinear_map_mul {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (g : ℕ+ → R)
    (hg : ∀ d : ℕ+, g d ^ 2 = 0) (x y : KochmanSO) :
    liftExteriorLinear g (x * y) = liftExteriorLinear g x * liftExteriorLinear g y := by
  conv_lhs => rw [eq_sum_kochmanBasis x, eq_sum_kochmanBasis y, Finset.sum_mul, map_sum]
  conv_rhs => rw [eq_sum_kochmanBasis x, eq_sum_kochmanBasis y, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm]; congr 1
  rw [kochmanBasis_mul, liftExteriorLinear_kochmanBasis, liftExteriorLinear_kochmanBasis]
  by_cases hST : Disjoint S T <;> [exact (ite_eq_left hST).symm ▸
    (liftExteriorLinear_kochmanBasis g _).trans (Finset.prod_union hST); skip]
  rw [ite_eq_right hST, map_zero]; obtain ⟨d, hdS, hdT⟩ := Finset.not_disjoint_iff.mp hST
  rw [← Finset.insert_erase hdS, ← Finset.insert_erase hdT,
    Finset.prod_insert (Finset.notMem_erase d S), Finset.prod_insert (Finset.notMem_erase d T)]
  linear_combination ((∏ x ∈ S.erase d, g x) * ∏ x ∈ T.erase d, g x) * (hg d).symm

/-- Universal algebra homomorphism out of `KochmanSO` for square-zero targets. -/
noncomputable def liftExterior {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (g : ℕ+ → R) (hg : ∀ d : ℕ+, g d ^ 2 = 0) : KochmanSO →ₐ[ZMod 2] R :=
  AlgHom.ofLinearMap (liftExteriorLinear g)
    (by rw [← kochmanBasis_empty, liftExteriorLinear_kochmanBasis, Finset.prod_empty])
    (by exact liftExteriorLinear_map_mul g hg)

private lemma liftExterior_kochmanGen {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (g : ℕ+ → R)
    (hg : ∀ d : ℕ+, g d ^ 2 = 0) (d : ℕ+) : liftExterior g hg (kochmanGen d) = g d :=
  (liftExteriorLinear_kochmanBasis g {d}).trans (Finset.prod_singleton g d)
end KochmanSO
/-- Total downward Steenrod power series on $e_{\{d\}} \in \Lambda_{\mathrm{SO}}$. -/
noncomputable def kochmanGenSeriesP (d : ℕ+) : PowerSeries KochmanSO :=
  PowerSeries.mk fun r ↦ if r < (d : ℕ) then
    (((d : ℕ) - r).choose r : ZMod 2) • kochmanGen ((d : ℕ) - r).toPNat' else 0

/-- Total Dyer–Lashof power series on $e_{\{d\}} \in \Lambda_{\mathrm{SO}}$. -/
noncomputable def kochmanGenSeriesQ (d : ℕ+) : PowerSeries KochmanSO :=
  PowerSeries.mk fun s ↦ if (d : ℕ) < s then
    ((s - 1).choose (d : ℕ) : ZMod 2) • kochmanGen (s + (d : ℕ)).toPNat' else 0
namespace KochmanSO
private lemma powerSeries_sq_zero (f : PowerSeries KochmanSO)
    (hf : ∀ n : ℕ, PowerSeries.coeff n f ^ 2 = 0) : f ^ 2 = 0 := by
  apply PowerSeries.ext; intro n; rw [sq, PowerSeries.coeff_mul, map_zero]
  exact Finset.sum_involution (fun ab _ ↦ ab.swap)
    (fun ⟨_, _⟩ _ ↦ by dsimp; rw [mul_comm, CharTwo.add_self_eq_zero])
    (fun ⟨a, _⟩ _ hmul hswap ↦ hmul ((Prod.ext_iff.mp hswap).2 ▸ sq (PowerSeries.coeff a f) ▸ hf a))
    (fun ⟨_, _⟩ h ↦ Finset.mem_antidiagonal.2 ((add_comm _ _).trans (Finset.mem_antidiagonal.1 h)))
    (fun ⟨_, _⟩ _ ↦ Prod.swap_swap _)

private lemma kochmanGenSeriesP_sq (d : ℕ+) : kochmanGenSeriesP d ^ 2 = 0 :=
  powerSeries_sq_zero _ fun r ↦ by by_cases hr : r < (d : ℕ) <;>
    [simp [kochmanGenSeriesP, hr, smul_pow]; simp [kochmanGenSeriesP, hr]]

private lemma kochmanGenSeriesQ_sq (d : ℕ+) : kochmanGenSeriesQ d ^ 2 = 0 :=
  powerSeries_sq_zero _ fun s ↦ by by_cases hs : (d : ℕ) < s <;>
    [simp [kochmanGenSeriesQ, hs, smul_pow]; simp [kochmanGenSeriesQ, hs]]

/-- Total downward Steenrod power series algebra map on `KochmanSO`. -/
noncomputable def totalSeriesP : KochmanSO →ₐ[ZMod 2] PowerSeries KochmanSO :=
  liftExterior kochmanGenSeriesP (by exact kochmanGenSeriesP_sq)

/-- Total Dyer–Lashof power series algebra map on `KochmanSO`. -/
noncomputable def totalSeriesQ : KochmanSO →ₐ[ZMod 2] PowerSeries KochmanSO :=
  liftExterior kochmanGenSeriesQ (by exact kochmanGenSeriesQ_sq)

/-- Cartan-extended downward dual Steenrod operations on `KochmanSO`. -/
noncomputable instance instDualSteenrodOps : DualSteenrodOps (ZMod 2) KochmanSO where
  steenrodP r := ((PowerSeries.coeff r).restrictScalars (ZMod 2)).comp totalSeriesP.toLinearMap

/-- Cartan-extended Dyer–Lashof operations on `KochmanSO`. -/
noncomputable instance instDyerLashofOps : DyerLashofOps KochmanSO :=
  DyerLashofOps.ofTotalSeries totalSeriesQ.toRingHom
end KochmanSO
/-- Action of the downward dual Steenrod operation $P_r$ on an exterior generator $e_{\{d\}}$. -/
@[simp, grind =] theorem steenrodP_kochmanGen (r : ℕ) (d : ℕ+) :
    steenrodP (R := ZMod 2) r (kochmanGen d) = if r < (d : ℕ) then
      (((d : ℕ) - r).choose r : ZMod 2) • kochmanGen ((d : ℕ) - r).toPNat' else 0 := by
  change PowerSeries.coeff r (KochmanSO.totalSeriesP (kochmanGen d)) = _
  rw [KochmanSO.totalSeriesP, KochmanSO.liftExterior_kochmanGen, kochmanGenSeriesP,
    PowerSeries.coeff_mk]

/-- Action of the Dyer–Lashof operation $Q^s$ on an exterior generator $e_{\{d\}}$. -/
@[simp, grind =] theorem dyerLashof_kochmanGen (s : ℕ) (d : ℕ+) :
    DyerLashofOps.dyerLashof s (kochmanGen d) = if (d : ℕ) < s then
      ((s - 1).choose (d : ℕ) : ZMod 2) • kochmanGen (s + (d : ℕ)).toPNat' else 0 := by
  change PowerSeries.coeff s (KochmanSO.totalSeriesQ (kochmanGen d)) = _
  rw [KochmanSO.totalSeriesQ, KochmanSO.liftExterior_kochmanGen, kochmanGenSeriesQ,
    PowerSeries.coeff_mk]
namespace KochmanSO
/-- `KochmanSO` forms a Cartan dual Steenrod algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsCartanDualSteenrodAlgebra : IsCartanDualSteenrodAlgebra KochmanSO where
  steenrodP_zero := LinearMap.ext fun x ↦ by
    rw [LinearMap.id_apply]; conv_lhs => rw [eq_sum_kochmanBasis x, map_sum]
    conv_rhs => rw [eq_sum_kochmanBasis x]
    refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [map_smul]; congr 1
    change PowerSeries.coeff 0 (liftExteriorLinear kochmanGenSeriesP (kochmanBasis T)) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, liftExteriorLinear_kochmanBasis, map_prod,
      ← prod_kochmanGen]; refine Finset.prod_congr rfl fun d _ ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, kochmanGenSeriesP, PowerSeries.coeff_mk,
        ite_eq_left d.pos]; simp [PNat.coe_toPNat']
  exists_steenrodP_eq_zero x := by
    have hvan (T : Finset ℕ+) : ∀ k : ℕ, kochmanWeight T < k →
        PowerSeries.coeff k (totalSeriesP (kochmanBasis T)) = 0 := by
      induction T using Finset.cons_induction with
      | empty =>
        intro k hk; rw [kochmanBasis_empty, map_one, PowerSeries.coeff_one, ite_eq_right (by omega)]
      | cons d U hd ih =>
        intro k hU; rw [kochmanWeight, Finset.sum_cons, ← kochmanWeight] at hU
        rw [kochmanBasis_cons, map_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_eq_zero fun a _ ↦ ?_; by_cases had : a < (d : ℕ) <;>
          [rw [ih (k - a) (by omega), mul_zero];
           simp [totalSeriesP, liftExterior_kochmanGen, kochmanGenSeriesP, had]]
    refine ⟨x.toFinsupp.support.sup kochmanWeight + 1, fun j hj ↦ ?_⟩
    rw [eq_sum_kochmanBasis x, map_sum]; refine Finset.sum_eq_zero fun S hS ↦ ?_; rw [map_smul]
    exact smul_eq_zero_of_right _ (hvan S j (lt_of_le_of_lt (Finset.le_sup hS) (by omega)))
  steenrodP_pos_one {_} hr := (congr_arg (PowerSeries.coeff _) totalSeriesP.map_one).trans <| by
    rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
  steenrodP_mul r x y := (congr_arg (PowerSeries.coeff r) (totalSeriesP.map_mul x y)).trans <| by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl

/-- Canonical topological weight `DyerLashofGrading` on `KochmanSO`. -/
noncomputable instance instDyerLashofGrading : DyerLashofGrading KochmanSO where
  dlHomogeneous w :=
    { carrier := {x | ∀ S, x.toFinsupp S ≠ 0 → kochmanWeight S = w}
      add_mem' := fun {f g} hf hg S hS ↦
        if h : f.toFinsupp S = 0 then hg S (by simpa [h] using hS) else hf S h
      zero_mem' := fun _ h ↦ (h rfl).elim
      smul_mem' := fun _ _ hf S hS ↦ hf S fun h0 ↦ hS (by simp [h0]) }
end KochmanSO
private lemma kochmanBasis_mem_dlHomogeneous (S : Finset ℕ+) :
    kochmanBasis S ∈ dlHomogeneous (A := KochmanSO) (kochmanWeight S) := fun T hT ↦ by
  by_cases h : S = T <;> [exact h ▸ rfl; exact (hT (Finsupp.single_eq_of_ne (Ne.symm h))).elim]

/-- Every generator $e_{\{d\}} \in \Lambda_{\mathrm{SO}}$ is homogeneous of degree $d$. -/
theorem kochmanGen_mem_dlHomogeneous (d : ℕ+) :
    kochmanGen d ∈ dlHomogeneous (A := KochmanSO) (d : ℕ) := by
  rw [kochmanGen_def, ← kochmanWeight_singleton d]; exact kochmanBasis_mem_dlHomogeneous {d}
namespace KochmanSO
private lemma mul_mem_dlHomogeneous_aux {d e : ℕ} {x y : KochmanSO}
    (hx : x ∈ dlHomogeneous d) (hy : y ∈ dlHomogeneous e) : x * y ∈ dlHomogeneous (d + e) := by
  rw [eq_sum_kochmanBasis x, eq_sum_kochmanBasis y, Finset.sum_mul]
  refine sum_mem fun S hS ↦ ?_; rw [Finset.mul_sum]; refine sum_mem fun T hT ↦ ?_
  rw [smul_mul_smul_comm, kochmanBasis_mul]; refine Submodule.smul_mem _ _ ?_
  by_cases hST : Disjoint S T <;> [rw [ite_eq_left hST]; (rw [ite_eq_right hST]; exact zero_mem _)]
  exact (show kochmanWeight (S ∪ T) = d + e by
    rw [kochmanWeight, Finset.sum_union hST, ← kochmanWeight, ← kochmanWeight,
      hx S (Finsupp.mem_support_iff.mp hS), hy T (Finsupp.mem_support_iff.mp hT)]) ▸
    kochmanBasis_mem_dlHomogeneous (S ∪ T)

private lemma dyerLashof_kochmanBasis_mem_and_lt (S : Finset ℕ+) : ∀ s,
    DyerLashofOps.dyerLashof s (kochmanBasis S) ∈ dlHomogeneous (kochmanWeight S + s) ∧
    (s ≤ kochmanWeight S → S.Nonempty → DyerLashofOps.dyerLashof s (kochmanBasis S) = 0) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro s; rw [kochmanBasis_empty, DyerLashofOps.dyerLashof_one]
    refine ⟨?_, fun _ hne ↦ (Finset.not_nonempty_empty hne).elim⟩; rcases s with _ | s <;>
      [exact (ite_eq_left rfl).symm ▸ (Nat.add_zero 0).symm ▸ kochmanBasis_mem_dlHomogeneous ∅;
       exact (ite_eq_right (Nat.succ_ne_zero s)).symm ▸ zero_mem _]
  | cons d T hd ih =>
    intro s; rw [kochmanBasis_cons, show kochmanWeight (Finset.cons d T hd) =
      (d : ℕ) + kochmanWeight T by rw [kochmanWeight, Finset.sum_cons, ← kochmanWeight],
      DyerLashofOps.dyerLashof_mul]
    refine ⟨sum_mem fun a ha ↦ ?_, fun hle _ ↦ Finset.sum_eq_zero fun a ha ↦ ?_⟩ <;>
      rw [Finset.mem_range] at ha
    · have ha_gen : DyerLashofOps.dyerLashof a (kochmanGen d) ∈ dlHomogeneous ((d : ℕ) + a) := by
        rw [dyerLashof_kochmanGen]; split_ifs with hda <;> [refine Submodule.smul_mem _ _ ?_;
          exact zero_mem _]
        exact (show ((a + (d : ℕ)).toPNat' : ℕ) = (d : ℕ) + a by
          rw [PNat.toPNat'_coe (by omega)]; omega) ▸ kochmanGen_mem_dlHomogeneous _
      exact (by omega : ((d : ℕ) + a) + (kochmanWeight T + (s - a)) =
        (d : ℕ) + kochmanWeight T + s) ▸ mul_mem_dlHomogeneous_aux ha_gen (ih (s - a)).1
    · by_cases hda : (d : ℕ) < a <;>
        [(rcases T.eq_empty_or_nonempty with rfl | hTne <;>
           [exact (by rw [kochmanWeight_empty] at hle; omega);
            rw [(ih (s - a)).2 (by omega) hTne, mul_zero]]);
         rw [dyerLashof_kochmanGen, ite_eq_right hda, zero_mul]]

private lemma dyerLashof_eq_zero_of_le_pos {s w : ℕ} {x : KochmanSO} (hw0 : w ≠ 0) (hle : s ≤ w)
    (hx : x ∈ dlHomogeneous w) : DyerLashofOps.dyerLashof s x = 0 := by
  rw [eq_sum_kochmanBasis x, map_sum]; refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [← DyerLashofOps.dyerLashofLinear_apply, map_smul, DyerLashofOps.dyerLashofLinear_apply]
  have hw := hx S (Finsupp.mem_support_iff.mp hS)
  rcases S.eq_empty_or_nonempty with rfl | hSne <;> [exact (hw0 hw.symm).elim;
    rw [(dyerLashof_kochmanBasis_mem_and_lt S s).2 (hw ▸ hle) hSne, smul_zero]]

/-- `KochmanSO` forms an unstable graded Dyer–Lashof algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsUnstableDyerLashofAlgebra : IsUnstableDyerLashofAlgebra KochmanSO where
  one_mem_dlHomogeneous_zero := kochmanBasis_mem_dlHomogeneous ∅
  mul_mem_dlHomogeneous hx hy := mul_mem_dlHomogeneous_aux hx hy
  dyerLashof_mem_dlHomogeneous s {_ x} hx := by
    rw [eq_sum_kochmanBasis x, map_sum]; refine sum_mem fun S hS ↦ ?_
    rw [← DyerLashofOps.dyerLashofLinear_apply, map_smul, DyerLashofOps.dyerLashofLinear_apply]
    exact Submodule.smul_mem _ _ (hx S (Finsupp.mem_support_iff.mp hS) ▸
      (dyerLashof_kochmanBasis_mem_and_lt S s).1)
  dyerLashof_eq_zero_of_lt {_ _ _} hlt hx :=
    dyerLashof_eq_zero_of_le_pos (by omega) (Nat.le_of_lt hlt) hx
  dyerLashof_self_eq_sq {w x} hx := by
    have hSe (S : Finset ℕ+) : kochmanWeight S = 0 ↔ S = ∅ :=
      ⟨fun h0 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦ by
        have := Finset.single_le_sum (f := fun k : ℕ+ ↦ (k : ℕ)) (fun _ _ ↦ Nat.zero_le _) hd
        have := d.pos; rw [kochmanWeight] at h0; omega, fun h ↦ h ▸ rfl⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [show x = x.toFinsupp ∅ • (1 : KochmanSO) from KochmanSO.ext <| Finsupp.ext fun S ↦ by
        simp only [toFinsupp_smul, toFinsupp_one, Finsupp.smul_single_one]
        by_cases hS : S = ∅ <;> [simp [hS]; rw [Finsupp.single_eq_of_ne hS]]
        exact Decidable.byContradiction fun hne ↦ hS ((hSe S).mp (hx S hne))]
      rcases zmod2_eq_zero_or_one (x.toFinsupp ∅) with h | h <;> rw [h] <;> simp
    · rw [dyerLashof_eq_zero_of_le_pos hw0 (le_refl w) hx, eq_sum_kochmanBasis x, CharTwo.sum_sq]
      exact (Finset.sum_eq_zero fun S hS ↦ by
        rw [smul_pow, kochmanBasis_sq_of_nonempty (Finset.nonempty_iff_ne_empty.mpr fun h ↦
          hw0 ((hx S (Finsupp.mem_support_iff.mp hS)).symm.trans ((hSe S).mpr h))), smul_zero]).symm

private noncomputable def posProjToKochman : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] KochmanSO :=
  Finsupp.lsum (ZMod 2) fun n ↦
    LinearMap.toSpanSingleton (ZMod 2) KochmanSO (if 0 < n then kochmanGen n.toPNat' else 0)

private lemma posProjToKochman_single_pos {n : ℕ} (hn : 0 < n) :
    posProjToKochman (Finsupp.single n 1) = kochmanGen n.toPNat' := by simp [posProjToKochman, hn]

private lemma posProjToKochman_steenrodP (r : ℕ) {n : ℕ} (hn : 0 < n) :
    posProjToKochman (steenrodP (R := ZMod 2) r (Finsupp.single n (1 : ZMod 2))) =
      steenrodP (R := ZMod 2) r (posProjToKochman (Finsupp.single n (1 : ZMod 2))) := by
  rw [posProjToKochman_single_pos hn, steenrodP_finsupp_single_one, steenrodP_kochmanGen,
    PNat.toPNat'_coe hn]; by_cases hrn : r < n
  · rw [ite_eq_left (Nat.le_of_lt hrn), ite_eq_left hrn, map_smul,
      posProjToKochman_single_pos (by omega)]
  · rw [ite_eq_right hrn]; split_ifs with hle <;>
      [(obtain rfl : r = n := (by omega); rcases r with _ | r <;> [omega; simp]); simp]

private lemma posProjToKochman_kahnPriddyQ (s : ℕ) {x : ℕ →₀ ZMod 2}
    (hx : x ∈ posProjectiveSubmodule) :
    posProjToKochman (kahnPriddyQ s x) = DyerLashofOps.dyerLashof s (posProjToKochman x) := by
  rw [mem_posProjectiveSubmodule_iff] at hx; rw [← Finsupp.sum_single x]
  simp only [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ Finsupp.mem_support_iff.mp hn (h ▸ hx)
  rw [← Finsupp.smul_single_one n (x n), map_smul, map_smul, map_smul,
    ← DyerLashofOps.dyerLashofLinear_apply, map_smul, DyerLashofOps.dyerLashofLinear_apply,
    posProjToKochman_single_pos hn0, dyerLashof_kochmanGen, kahnPriddyQ_single_one,
    PNat.toPNat'_coe hn0]; congr 1; by_cases hns : n < s <;>
    [rw [ite_eq_left hns, ite_eq_left hns, map_smul, posProjToKochman_single_pos (by omega)];
     rw [ite_eq_right hns, map_zero, ite_eq_right hns]]

/-- `KochmanSO` is a Nishida algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsNishidaAlgebra : IsNishidaAlgebra KochmanSO := by
  refine isNishidaAlgebra_of_adjoin_eq_top (G := Set.range kochmanGen) ?_ kochmanGen_adjoin_eq_top
  rintro _ ⟨d, rfl⟩; rw [SetLike.mem_coe, mem_nishidaSubalgebra_iff]; intro r s
  have hd_mem : Finsupp.single (d : ℕ) (1 : ZMod 2) ∈ posProjectiveSubmodule :=
    Finsupp.single_eq_of_ne (Nat.ne_of_lt d.pos)
  rw [show kochmanGen d = posProjToKochman (Finsupp.single (d : ℕ) 1) by
    rw [posProjToKochman_single_pos d.pos, PNat.coe_toPNat'], ← posProjToKochman_kahnPriddyQ s
    hd_mem, show steenrodP (R := ZMod 2) r (posProjToKochman (kahnPriddyQ s
      (Finsupp.single (d : ℕ) 1))) = posProjToKochman (steenrodP (R := ZMod 2) r
        (kahnPriddyQ s (Finsupp.single (d : ℕ) 1))) by
      rw [kahnPriddyQ_single_one]; by_cases hds : (d : ℕ) < s <;> [skip; simp [hds]]
      rw [ite_eq_left hds, map_smul, map_smul, map_smul, map_smul,
        posProjToKochman_steenrodP r (by omega : 0 < s + (d : ℕ))],
    isNishidaModule_kahnPriddy.nishida_rel, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : r ≤ s + i ∧ 2 * i ≤ r <;> [skip; simp [nishidaSummand_def, ite_eq_right hc]]
  rw [nishidaSummand_of_le _ hc.1 hc.2, nishidaSummand_of_le _ hc.1 hc.2, map_smul,
    DyerLashofOps.dyerLashofLinear_apply]; congr 1; rw [← posProjToKochman_steenrodP i d.pos]
  exact posProjToKochman_kahnPriddyQ (s + i - r) (finsuppSteenrodP_mem_posProjective i hd_mem)
end KochmanSO
/-- Negative witness: `KochmanSO` with `idZeroDyerLashofOps` is a nontrivial Cartan dual Steenrod
algebra that fails `IsNishidaAlgebra` at $x = e_{\{2\}}, r = 1, s = 0$. -/
theorem not_isNishidaAlgebra_kochman_idZero :
    ¬ @IsNishidaAlgebra KochmanSO _ _ KochmanSO.instDualSteenrodOps
        (idZeroDyerLashofOps KochmanSO) := fun h ↦ by
  have hrel := h.nishida_rel 1 0 (kochmanGen 2)
  have h1 : (((2 - 1).choose 1 : ℕ) : ZMod 2) = 1 := by decide
  change steenrodP (R := ZMod 2) 1 (kochmanGen 2) = _ at hrel
  rw [steenrodP_kochmanGen, show ((2 : ℕ+) : ℕ) = 2 from rfl, ite_eq_left (by decide), h1,
    one_smul, show Nat.toPNat' (2 - 1) = (1 : ℕ+) by decide, Finset.sum_range_succ,
    Finset.sum_range_one, nishidaSummand_eq_zero_of_lt _ (by decide),
    nishidaSummand_eq_zero_of_two_mul_gt _ (by decide), add_zero] at hrel
  simpa [kochmanGen, kochmanBasis] using congr_arg (fun z : KochmanSO ↦ z.toFinsupp {1}) hrel

/-- Product evaluation witness in `KochmanSO`: $Q^5(e_{\{1\}} \cdot e_{\{2\}}) = e_{\{3, 5\}}$. -/
theorem dyerLashof_five_kochmanGen_one_mul_two :
    DyerLashofOps.dyerLashof 5 (kochmanGen 1 * kochmanGen 2) = kochmanBasis {3, 5} := by
  rw [DyerLashofOps.dyerLashof_mul, Finset.sum_eq_single 2 (fun a ha hne ↦ ?_)
    (fun hm ↦ (hm (by decide)).elim)]
  · have h1 : (((2 - 1).choose 1 : ℕ) : ZMod 2) = 1 := by decide
    have h2 : (((5 - 2 - 1).choose 2 : ℕ) : ZMod 2) = 1 := by decide
    rw [dyerLashof_kochmanGen, dyerLashof_kochmanGen, show ((1 : ℕ+) : ℕ) = 1 from rfl,
      show ((2 : ℕ+) : ℕ) = 2 from rfl, ite_eq_left (by decide), ite_eq_left (by decide), h1, h2,
      one_smul, one_smul, show Nat.toPNat' (2 + 1) = (3 : ℕ+) by decide,
      show Nat.toPNat' (5 - 2 + 2) = (5 : ℕ+) by decide, kochmanGen_def, kochmanGen_def,
      kochmanBasis_mul, ite_eq_left (by decide : Disjoint ({(3 : ℕ+)} : Finset ℕ+) {(5 : ℕ+)})]; rfl
  · rw [Finset.mem_range] at ha; rcases (by omega : a ≤ 1 ∨ (3 ≤ a ∧ a ≤ 5)) with hle | hge <;>
      [rw [dyerLashof_kochmanGen, ite_eq_right (by change ¬ 1 < a; omega), zero_mul];
       rw [dyerLashof_kochmanGen (5 - a), ite_eq_right (by change ¬ 2 < 5 - a; omega), mul_zero]]

/-- Non-vanishing product witness in `KochmanSO`: $Q^5(e_{\{1\}} \cdot e_{\{2\}}) \neq 0$. -/
theorem dyerLashof_five_kochmanGen_one_mul_two_ne_zero :
    DyerLashofOps.dyerLashof 5 (kochmanGen 1 * kochmanGen 2) ≠ 0 :=
  dyerLashof_five_kochmanGen_one_mul_two ▸ fun h ↦ by
    simpa [kochmanBasis] using congr_arg (fun z : KochmanSO ↦ z.toFinsupp {3, 5}) h
end KochmanModel
end AlgebraicTopology
