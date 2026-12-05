module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Binomial

/-!
# Formal Differential Operators on Formal Laurent Series

Coordinate derivation $\partial_z = -X^2 \frac{d}{dX}$ on $K((X))$ ($z = X^{-1}$), the
weight-filtered ring and $K$-algebra $\mathcal{D} = \mathrm{FormalDiffOp}(K)$ of formal
differential operators $P = \sum_{k=0}^\infty a_k(X) \partial_z^k$ with
$\lim_{k \to \infty} (\mathrm{ord}_X(a_k) + k) = +\infty$, canonical generators (`ofLaurent`, `dz`,
`z`, `zInv`, `euler`), faithful representation on $K((X))$ in characteristic zero, and the
direct-sum splitting $\mathcal{D} = \mathcal{D}_+ \oplus \mathcal{D}_-$.

## Main declarations

- `LaurentSeries.dzLinearMap`, `LaurentSeries.dzLinearMap_pow_mul`,
  `LaurentSeries.dzLinearMap_iterate_single_neg_nat`,
  `LaurentSeries.dzLinearMap_iterate_mem_lattice`,
  `LaurentSeries.dzLinearMap_iterate_mem_polarCutoffSubmodule_one`
- `LaurentSeries.FormalDiffOp`, `LaurentSeries.FormalDiffOp.exists_min_weight`,
  `LaurentSeries.FormalDiffOp.instRing`, `LaurentSeries.FormalDiffOp.instAlgebra`,
  `LaurentSeries.FormalDiffOp.instNontrivial`
- `LaurentSeries.FormalDiffOp.ofLaurent`, `LaurentSeries.FormalDiffOp.ofLaurent_injective`,
  `LaurentSeries.FormalDiffOp.dz`, `LaurentSeries.FormalDiffOp.dz_pow_mul_ofLaurent`,
  `LaurentSeries.FormalDiffOp.dz_mul_ofLaurent`, `LaurentSeries.FormalDiffOp.zPow`,
  `LaurentSeries.FormalDiffOp.z`, `LaurentSeries.FormalDiffOp.zInv`,
  `LaurentSeries.FormalDiffOp.z_mul_zInv`, `LaurentSeries.FormalDiffOp.zInv_mul_z`,
  `LaurentSeries.FormalDiffOp.dz_mul_z_sub`, `LaurentSeries.FormalDiffOp.lie_dz_z`,
  `LaurentSeries.FormalDiffOp.euler`
- `LaurentSeries.FormalDiffOp.act`, `LaurentSeries.FormalDiffOp.toEndAlgHom`,
  `LaurentSeries.FormalDiffOp.act_mul`, `LaurentSeries.FormalDiffOp.toEndAlgHom_injective`,
  `LaurentSeries.FormalDiffOp.ext_act_zPow`, `LaurentSeries.FormalDiffOp.ext_act`
- `LaurentSeries.FormalDiffOp.holoSubalgebra`, `LaurentSeries.FormalDiffOp.polarSubmodule`,
  `LaurentSeries.FormalDiffOp.holoProj`, `LaurentSeries.FormalDiffOp.polarOpProj`,
  `LaurentSeries.FormalDiffOp.isCompl_holoSubalgebra_polarSubmodule`,
  `LaurentSeries.FormalDiffOp.act_mem_polarCutoffSubmodule_one`
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries

namespace LaurentSeries

section DzDerivation

variable (K : Type*) [CommRing K]

/-- Coordinate derivation $\partial_z = -X^2 \frac{d}{dX}$ on $K((X))$ for $z = X^{-1}$. -/
noncomputable def dzLinearMap : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun f := -single (2 : ℤ) (1 : K) * derivative K f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by rw [map_smul, mul_smul_comm, RingHom.id_apply]

/-- Definitional evaluation of `dzLinearMap`. -/
lemma dzLinearMap_def (f : K⸨X⸩) :
    dzLinearMap K f = -single (2 : ℤ) (1 : K) * derivative K f := rfl

variable {K}

/-- Factorization of `dzLinearMap` through `TauCeti.laurentSeriesDerivation`. -/
theorem dzLinearMap_eq_mul_deriv (f : K⸨X⸩) :
    dzLinearMap K f = -single (2 : ℤ) (1 : K) * TauCeti.laurentSeriesDerivation K f := by
  rw [TauCeti.laurentSeriesDerivation_apply, dzLinearMap_def]

/-- Coefficient formula for $\partial_z$: $[X^n](\partial_z f) = -(n - 1) [X^{n-1}] f$. -/
@[simp, grind =]
theorem coeff_dzLinearMap (f : K⸨X⸩) (n : ℤ) :
    (dzLinearMap K f).coeff n = -((n - 1 : ℤ) : K) * f.coeff (n - 1) := by
  rw [dzLinearMap_def, neg_mul, coeff_neg, coeff_single_mul, one_mul, coeff_derivative,
    show n - 2 + 1 = n - 1 by omega, zsmul_eq_mul, Int.cast_sub, Int.cast_one, neg_mul]

/-- $\partial_z$ annihilates $1 \in K((X))$. -/
@[simp, grind =]
theorem dzLinearMap_one : dzLinearMap K (1 : K⸨X⸩) = 0 := by
  rw [dzLinearMap_eq_mul_deriv, (TauCeti.laurentSeriesDerivation K).map_one_eq_zero, mul_zero]

/-- Leibniz product rule $\partial_z(f g) = (\partial_z f) g + f (\partial_z g)$. -/
theorem dzLinearMap_mul (f g : K⸨X⸩) :
    dzLinearMap K (f * g) = dzLinearMap K f * g + f * dzLinearMap K g := by
  rw [dzLinearMap_def, derivative_mul, dzLinearMap_def, dzLinearMap_def]; ring

/-- Action of $\partial_z$ on $z^m = X^{-m}$: $\partial_z(X^{-m}) = m X^{-(m - 1)}$. -/
@[simp, grind =]
theorem dzLinearMap_single (m : ℤ) :
    dzLinearMap K (single (-m) (1 : K)) = (m : K) • single (-(m - 1)) (1 : K) := by
  ext n; rw [coeff_dzLinearMap, coeff_smul, smul_eq_mul, coeff_single, coeff_single]
  by_cases hn : n = -(m - 1)
  · subst hn; simp
  · rw [ite_eq_right (by omega : n - 1 ≠ -m), ite_eq_right hn, mul_zero, mul_zero]

/-- Action of $\partial_z$ on an arbitrary Laurent monomial $c X^n$. -/
theorem dzLinearMap_single_general (n : ℤ) (c : K) :
    dzLinearMap K (single n c) = -(n : K) • single (n + 1) c := by
  ext m; rw [coeff_dzLinearMap, coeff_smul, smul_eq_mul, coeff_single, coeff_single]
  by_cases hm : m = n + 1
  · subst hm; simp
  · rw [ite_eq_right (by omega), ite_eq_right hm, mul_zero, mul_zero]

/-- Iterated action of $\partial_z^m$ on $z^k = X^{-k}$ ($k \in \mathbb{N}$). -/
theorem dzLinearMap_iterate_single_neg_nat (m k : ℕ) :
    (dzLinearMap K)^[m] (single (-(k : ℤ)) (1 : K)) =
      if m ≤ k then ((k.descFactorial m : ℕ) : K) • single (-((k - m : ℕ) : ℤ)) (1 : K)
      else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hmk : m + 1 ≤ k
    · rw [ite_eq_left (by omega : m ≤ k), ite_eq_left hmk, map_smul, dzLinearMap_single,
        smul_smul, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((k - m : ℕ) : K),
        Int.cast_natCast, show -(((k - m : ℕ) : ℤ) - 1) = -((k - (m + 1) : ℕ) : ℤ) by omega]
    · by_cases hm : m ≤ k
      · obtain rfl : k = m := by omega
        simp
      · rw [ite_eq_right hm, ite_eq_right hmk, map_zero]

/-- Iterated Leibniz rule $\partial_z^k(f g) = \sum_{j=0}^k \binom{k}{j} (\partial_z^{k-j} f)
(\partial_z^j g)$. -/
theorem dzLinearMap_pow_mul (k : ℕ) (f g : K⸨X⸩) :
    (dzLinearMap K)^[k] (f * g) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : K) • ((dzLinearMap K)^[k - j] f * (dzLinearMap K)^[j] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_smul, dzLinearMap_mul, smul_add, Finset.sum_add_distrib]
    let F (a b : ℕ) := (dzLinearMap K)^[a] f * (dzLinearMap K)^[b] g
    have hL : ∑ x ∈ Finset.range (k + 1), (k.choose x : K) •
        (dzLinearMap K ((dzLinearMap K)^[k - x] f) * (dzLinearMap K)^[x] g) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : K) • F (k + 1 - j) j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [F]
        rw [show k + 1 - j = (k - j) + 1 by omega, Function.iterate_succ_apply']
    have hR : ∑ x ∈ Finset.range (k + 1), (k.choose x : K) •
        ((dzLinearMap K)^[k - x] f * dzLinearMap K ((dzLinearMap K)^[x] g)) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : K) • F (k - j) (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; rw [Function.iterate_succ_apply']
    change _ + _ = ∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : K) • F (k + 1 - j) j
    rw [hL, hR, Finset.sum_range_succ' (fun j ↦ ((k + 1).choose j : K) • F (k + 1 - j) j),
      Finset.sum_range_succ' (fun j ↦ (k.choose j : K) • F (k + 1 - j) j),
      Finset.sum_range_succ (fun x ↦ (k.choose x : K) • F (k - x) (x + 1)),
      Finset.sum_range_succ (fun i ↦ ((k + 1).choose (i + 1) : K) • F (k + 1 - (i + 1)) (i + 1))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ j ∈ Finset.range k, (k.choose (j + 1) : K) • F (k - j) (j + 1) +
        ∑ j ∈ Finset.range k, (k.choose j : K) • F (k - j) (j + 1) =
        ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : K) • F (k - j) (j + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add, add_comm (k.choose j : K)]
    rw [← hmid]; abel

/-- Iterated valuation shift for $\partial_z^k$: if $[X^m] f = 0$ for $m < a$, then
$[X^n](\partial_z^k f) = 0$ for $n < a + k$. -/
theorem coeff_dzLinearMap_iterate_eq_zero {f : K⸨X⸩} {a : ℤ}
    (hf : ∀ m < a, f.coeff m = 0) (k : ℕ) {n : ℤ} (hn : n < a + k) :
    ((dzLinearMap K)^[k] f).coeff n = 0 := by
  induction k generalizing n with
  | zero => simpa using hf n (by simpa using hn)
  | succ k ih => rw [Function.iterate_succ_apply', coeff_dzLinearMap, ih (by omega), mul_zero]

/-- Lattice shift for $\partial_z^k$: $\partial_z^k(U_a(K)) \subseteq U_{a + k}(K)$. -/
theorem dzLinearMap_iterate_mem_lattice {f : K⸨X⸩} {a : ℤ}
    (hf : f ∈ TauCeti.LaurentSeries.lattice K K a) (k : ℕ) :
    (dzLinearMap K)^[k] f ∈ TauCeti.LaurentSeries.lattice K K (a + k) :=
  TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ hn ↦
    coeff_dzLinearMap_iterate_eq_zero (TauCeti.LaurentSeries.mem_lattice_iff.mp hf) k hn

/-- $\partial_z$ preserves the holomorphic polynomial submodule $P_1(K) = K[z]$. -/
theorem dzLinearMap_mem_polarCutoffSubmodule_one {f : K⸨X⸩}
    (hf : f ∈ polarCutoffSubmodule K K 1) : dzLinearMap K f ∈ polarCutoffSubmodule K K 1 := by
  intro n hn; rw [coeff_dzLinearMap]
  rcases eq_or_ne n 1 with rfl | h1 <;> [simp; rw [hf (n - 1) (by omega), mul_zero]]

/-- Every iterate $\partial_z^k$ preserves $P_1(K) = K[z]$. -/
theorem dzLinearMap_iterate_mem_polarCutoffSubmodule_one {f : K⸨X⸩}
    (hf : f ∈ polarCutoffSubmodule K K 1) (k : ℕ) :
    (dzLinearMap K)^[k] f ∈ polarCutoffSubmodule K K 1 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact dzLinearMap_mem_polarCutoffSubmodule_one ih

private lemma mul_mem_polarCutoffSubmodule_one {f g : K⸨X⸩}
    (hf : f ∈ polarCutoffSubmodule K K 1) (hg : g ∈ polarCutoffSubmodule K K 1) :
    f * g ∈ polarCutoffSubmodule K K 1 := by
  intro n hn; by_contra hne
  obtain ⟨i, hi, j, hj, hij⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hne)
  have hi0 : i < 1 := by_contra fun hi' ↦ hi (hf i (not_lt.mp hi'))
  have hj0 : j < 1 := by_contra fun hj' ↦ hj (hg j (not_lt.mp hj'))
  omega

private lemma coeff_mul_dz_eq_zero_of_bounds {a b : K⸨X⸩} (c d : ℤ) {j : ℕ} {n : ℤ}
    (ha : ∀ m < c, a.coeff m = 0) (hb : ∀ m < d, b.coeff m = 0) (hn : n < c + d + j) :
    (a * (dzLinearMap K)^[j] b).coeff n = 0 :=
  TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice
    (TauCeti.LaurentSeries.mul_mem_lattice (TauCeti.LaurentSeries.mem_lattice_iff.mpr ha)
      (dzLinearMap_iterate_mem_lattice (TauCeti.LaurentSeries.mem_lattice_iff.mpr hb) j))
    (by omega)

private lemma dzLinearMap_iterate_zero (k : ℕ) : (dzLinearMap K)^[k] 0 = 0 := by
  simp only [← pow_apply_eq_iterate (dzLinearMap K), map_zero]

private lemma dzLinearMap_iterate_add (k : ℕ) (f g : K⸨X⸩) :
    (dzLinearMap K)^[k] (f + g) = (dzLinearMap K)^[k] f + (dzLinearMap K)^[k] g := by
  simp only [← pow_apply_eq_iterate (dzLinearMap K), map_add]

private lemma dzLinearMap_iterate_smul (k : ℕ) (c : K) (f : K⸨X⸩) :
    (dzLinearMap K)^[k] (c • f) = c • (dzLinearMap K)^[k] f := by
  simp only [← pow_apply_eq_iterate (dzLinearMap K), map_smul]

private lemma dzLinearMap_iterate_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → K⸨X⸩) :
    (dzLinearMap K)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (dzLinearMap K)^[k] (f i) := by
  simp only [← pow_apply_eq_iterate (dzLinearMap K), map_sum]

end DzDerivation

section FormalDiffOpRing

/-- Weight-filtered formal differential operators $P = \sum_{k=0}^\infty a_k(X) \partial_z^k$ on
$K((X))$ whose coefficients satisfy the adic weight condition
$\lim_{k \to \infty} (\mathrm{ord}_X(a_k) + k) = +\infty$. -/
@[ext]
structure FormalDiffOp (K : Type*) [Field K] where
  /-- The $k$-th differential coefficient $a_k(X) \in K((X))$ multiplying $\partial_z^k$. -/
  coeff : ℕ → K⸨X⸩
  /-- Adic weight decay: for every cutoff $M \in \mathbb{Z}$, all sufficiently high differential
  orders $k \ge N$ have $[X^n](a_k) = 0$ whenever $n + k < M$. -/
  weight_tendsto : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, ∀ n : ℤ, n + (k : ℤ) < M → (coeff k).coeff n = 0

variable {K : Type*} [Field K]

/-- Definitional projection for `FormalDiffOp.coeff`. -/
lemma FormalDiffOp.coeff_def (c : ℕ → K⸨X⸩) (h) : (FormalDiffOp.mk c h).coeff = c := rfl

namespace FormalDiffOp

/-- Evaluating `FormalDiffOp.mk` at differential order $k$ extracts the $k$-th series. -/
@[simp]
lemma coeff_mk (c : ℕ → K⸨X⸩) (h) (k : ℕ) : (mk c h).coeff k = c k := rfl

private lemma isPWO_of_bddBelow {s : Set ℤ} (hs : BddBelow s) : s.IsPWO :=
  Set.IsWF.isPWO hs.wellFoundedOn_lt

/-- Zero formal differential operator. -/
instance instZero : Zero (FormalDiffOp K) where
  zero := ⟨0, fun _ ↦ ⟨0, fun _ _ _ _ ↦ rfl⟩⟩

/-- Every differential coefficient of $0$ is $0$. -/
@[simp, grind =] theorem coeff_zero (k : ℕ) : (0 : FormalDiffOp K).coeff k = 0 := rfl

/-- Default inhabited instance on `FormalDiffOp K`. -/
instance instInhabited : Inhabited (FormalDiffOp K) := ⟨0⟩

/-- Identity formal differential operator $1 = 1 \cdot \partial_z^0$. -/
noncomputable instance instOne : One (FormalDiffOp K) where
  one := ⟨fun k ↦ if k = 0 then 1 else 0,
    fun _ ↦ ⟨1, fun _ hk _ _ ↦ by rw [ite_eq_right (by omega), HahnSeries.coeff_zero]⟩⟩

/-- Differential coefficients of $1 \in \mathrm{FormalDiffOp}(K)$. -/
@[simp, grind =]
theorem coeff_one (k : ℕ) : (1 : FormalDiffOp K).coeff k = if k = 0 then 1 else 0 := rfl

/-- Addition of formal differential operators. -/
noncomputable instance instAdd : Add (FormalDiffOp K) where
  add P Q := ⟨fun k ↦ P.coeff k + Q.coeff k, fun M ↦ by
    obtain ⟨N₁, hN₁⟩ := P.weight_tendsto M; obtain ⟨N₂, hN₂⟩ := Q.weight_tendsto M
    exact ⟨max N₁ N₂, fun k hk n hn ↦ by
      rw [HahnSeries.coeff_add, hN₁ k (le_of_max_le_left hk) n hn,
        hN₂ k (le_of_max_le_right hk) n hn, add_zero]⟩⟩

/-- Differential coefficients of $P + Q$. -/
@[simp, grind =]
theorem coeff_add (P Q : FormalDiffOp K) (k : ℕ) : (P + Q).coeff k = P.coeff k + Q.coeff k := rfl

/-- Negation of formal differential operators. -/
noncomputable instance instNeg : Neg (FormalDiffOp K) where
  neg P := ⟨fun k ↦ -P.coeff k, fun M ↦ by
    obtain ⟨N, hN⟩ := P.weight_tendsto M
    exact ⟨N, fun k hk n hn ↦ by rw [HahnSeries.coeff_neg, hN k hk n hn, neg_zero]⟩⟩

/-- Differential coefficients of $-P$. -/
@[simp, grind =] theorem coeff_neg (P : FormalDiffOp K) (k : ℕ) : (-P).coeff k = -P.coeff k := rfl

/-- Subtraction of formal differential operators. -/
noncomputable instance instSub : Sub (FormalDiffOp K) where
  sub P Q := ⟨fun k ↦ P.coeff k - Q.coeff k, fun M ↦ by
    obtain ⟨N₁, hN₁⟩ := P.weight_tendsto M; obtain ⟨N₂, hN₂⟩ := Q.weight_tendsto M
    exact ⟨max N₁ N₂, fun k hk n hn ↦ by
      rw [HahnSeries.coeff_sub, hN₁ k (le_of_max_le_left hk) n hn,
        hN₂ k (le_of_max_le_right hk) n hn, sub_zero]⟩⟩

/-- Differential coefficients of $P - Q$. -/
@[simp, grind =]
theorem coeff_sub (P Q : FormalDiffOp K) (k : ℕ) : (P - Q).coeff k = P.coeff k - Q.coeff k := rfl

/-- Scalar multiplication on `FormalDiffOp K` over any scalar type acting coefficientwise on $K$. -/
noncomputable instance instSMul {R : Type*} [Zero R] [SMulWithZero R K] :
    SMul R (FormalDiffOp K) where
  smul c P := ⟨fun k ↦ c • P.coeff k, fun M ↦ by
    obtain ⟨N, hN⟩ := P.weight_tendsto M
    exact ⟨N, fun k hk n hn ↦ by rw [HahnSeries.coeff_smul, hN k hk n hn, smul_zero]⟩⟩

/-- Differential coefficients of $c \cdot P$. -/
@[simp, grind =]
theorem coeff_smul {R : Type*} [Zero R] [SMulWithZero R K] (c : R) (P : FormalDiffOp K) (k : ℕ) :
    (c • P).coeff k = c • P.coeff k := rfl

/-- Additive commutative group structure on `FormalDiffOp K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalDiffOp K) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ FormalDiffOp.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- $K$-module structure on `FormalDiffOp K`. -/
noncomputable instance instModule : Module K (FormalDiffOp K) :=
  Function.Injective.module K ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ FormalDiffOp.ext)
    (fun _ _ ↦ rfl)

/-- Differential coefficients of a finite sum of formal differential operators. -/
@[simp, grind =]
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FormalDiffOp K) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

end FormalDiffOp

/-- Predicate that every nonzero term $[X^n](P_k) X^n \partial_z^k$ of $P$ has total weight
$n + k \ge w$. -/
def HasMinWeight (w : ℤ) (P : FormalDiffOp K) : Prop :=
  ∀ k : ℕ, ∀ n : ℤ, n + (k : ℤ) < w → (P.coeff k).coeff n = 0

/-- Unfolding characterization of `HasMinWeight`. -/
@[simp, grind =]
theorem hasMinWeight_iff (w : ℤ) (P : FormalDiffOp K) :
    HasMinWeight w P ↔ ∀ k : ℕ, ∀ n : ℤ, n + (k : ℤ) < w → (P.coeff k).coeff n = 0 := Iff.rfl

namespace FormalDiffOp

/-- Uniform lower bound on total weight: every $P \in \mathrm{FormalDiffOp}(K)$ satisfies
`HasMinWeight w P` for some $w \in \mathbb{Z}$. -/
theorem exists_min_weight (P : FormalDiffOp K) : ∃ w : ℤ, HasMinWeight w P := by
  obtain ⟨N, hN⟩ := P.weight_tendsto 0
  let S : Finset ℤ := (Finset.range N).image fun k ↦ (P.coeff k).order + (k : ℤ)
  refine ⟨insert (0 : ℤ) S |>.min' (Finset.insert_nonempty 0 S), fun k n hnk ↦ ?_⟩
  by_cases hk : N ≤ k
  · exact hN k hk n (lt_of_lt_of_le hnk (Finset.min'_le _ 0 (Finset.mem_insert_self 0 S)))
  · have hle : (insert (0 : ℤ) S).min' (Finset.insert_nonempty 0 S) ≤ (P.coeff k).order + k :=
      Finset.min'_le (insert 0 S) _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    exact coeff_eq_zero_of_lt_order (by omega)

private noncomputable def leibnizTerm (P Q : FormalDiffOp K) (r k j : ℕ) : K⸨X⸩ :=
  if j ≤ k ∧ j + r ≥ k then
    (k.choose j : K) • (P.coeff k * (LaurentSeries.dzLinearMap K)^[j] (Q.coeff (j + r - k)))
  else 0

private lemma coeff_leibnizTerm_eq_zero_of_weight {P Q : FormalDiffOp K} {wP wQ : ℤ}
    (hwP : HasMinWeight wP P) (hwQ : HasMinWeight wQ Q)
    (r k j : ℕ) {n : ℤ} (hn : n + (r : ℤ) < wP + wQ) :
    (leibnizTerm P Q r k j).coeff n = 0 := by
  unfold leibnizTerm; split_ifs with h
  · rw [HahnSeries.coeff_smul, coeff_mul_dz_eq_zero_of_bounds (wP - k) (wQ - (j + r - k : ℕ))
      (fun m hm ↦ hwP k m (by omega)) (fun m hm ↦ hwQ _ m (by omega)) (by omega), smul_zero]
  · rfl

private lemma coeff_leibnizTerm_eq_zero_of_split {P Q : FormalDiffOp K} {wP wQ M : ℤ} {NP NQ : ℕ}
    (hwP : HasMinWeight wP P) (hwQ : HasMinWeight wQ Q)
    (hNP : ∀ k ≥ NP, ∀ m : ℤ, m + (k : ℤ) < M → (P.coeff k).coeff m = 0)
    (hNQ : ∀ l ≥ NQ, ∀ m : ℤ, m + (l : ℤ) < M - wP → (Q.coeff l).coeff m = 0)
    (r k j : ℕ) {n : ℤ} (hn : n + (r : ℤ) < M + min 0 wQ)
    (hsplit : j ≤ k ∧ j + r ≥ k → NP ≤ k ∨ NQ ≤ j + r - k) :
    (leibnizTerm P Q r k j).coeff n = 0 := by
  unfold leibnizTerm; split_ifs with h
  · rw [HahnSeries.coeff_smul]
    rcases hsplit h with hkP | hlQ
    · rw [coeff_mul_dz_eq_zero_of_bounds (M - k) (wQ - (j + r - k : ℕ))
        (fun m hm ↦ hNP k hkP m (by omega)) (fun m hm ↦ hwQ _ m (by omega)) (by omega), smul_zero]
    · rw [coeff_mul_dz_eq_zero_of_bounds (wP - k) (M - wP - (j + r - k : ℕ))
        (fun m hm ↦ hwP k m (by omega)) (fun m hm ↦ hNQ _ hlQ m (by omega)) (by omega), smul_zero]
  · rfl

/-- Multiplication of formal differential operators via the Leibniz rule:
$(P Q)_r = \sum_{k, j \le k \le j + r} \binom{k}{j} P_k \partial_z^j(Q_{j + r - k})$. -/
noncomputable instance instMul : Mul (FormalDiffOp K) where
  mul P Q :=
    { coeff r :=
        { coeff n := ∑ᶠ kj : ℕ × ℕ,
            (if kj.2 ≤ kj.1 ∧ kj.2 + r ≥ kj.1 then
              (kj.1.choose kj.2 : K) •
                (P.coeff kj.1 * (LaurentSeries.dzLinearMap K)^[kj.2] (Q.coeff (kj.2 + r - kj.1)))
            else 0).coeff n
          isPWO_support' := by
            obtain ⟨wP, hwP⟩ := P.exists_min_weight; obtain ⟨wQ, hwQ⟩ := Q.exists_min_weight
            refine isPWO_of_bddBelow ⟨wP + wQ - r, fun n hn ↦ ?_⟩; by_contra hlt
            exact hn (finsum_eq_zero_of_forall_eq_zero fun kj ↦
              coeff_leibnizTerm_eq_zero_of_weight hwP hwQ r kj.1 kj.2 (by omega)) }
      weight_tendsto M := by
        obtain ⟨wP, hwP⟩ := P.exists_min_weight; obtain ⟨wQ, hwQ⟩ := Q.exists_min_weight
        let M' : ℤ := M - min 0 wQ
        obtain ⟨NP, hNP⟩ := P.weight_tendsto M'; obtain ⟨NQ, hNQ⟩ := Q.weight_tendsto (M' - wP)
        exact ⟨NP + NQ, fun r hr n hn ↦ finsum_eq_zero_of_forall_eq_zero fun ⟨k, j⟩ ↦
          coeff_leibnizTerm_eq_zero_of_split hwP hwQ hNP hNQ r k j (by omega) (by omega)⟩ }

/-- Coefficient formula for the Leibniz product $(P Q)_r$:
$[X^n]((P Q)_r) = \sum_{j \le k \le j + r} \binom{k}{j} [X^n](P_k \partial_z^j Q_{j + r - k})$. -/
theorem coeff_mul_coeff (P Q : FormalDiffOp K) (r : ℕ) (n : ℤ) :
    ((P * Q).coeff r).coeff n =
      ∑ᶠ kj : ℕ × ℕ,
        (if kj.2 ≤ kj.1 ∧ kj.2 + r ≥ kj.1 then
          (kj.1.choose kj.2 : K) •
            (P.coeff kj.1 * (LaurentSeries.dzLinearMap K)^[kj.2] (Q.coeff (kj.2 + r - kj.1)))
        else 0).coeff n := rfl

end FormalDiffOp

/-- Weight additivity under Leibniz multiplication: if `HasMinWeight w₁ P` and `HasMinWeight w₂ Q`,
then `HasMinWeight (w₁ + w₂) (P * Q)`. -/
theorem hasMinWeight_mul {w₁ w₂ : ℤ} {P Q : FormalDiffOp K}
    (hP : HasMinWeight w₁ P) (hQ : HasMinWeight w₂ Q) : HasMinWeight (w₁ + w₂) (P * Q) :=
  fun r _ hn ↦ finsum_eq_zero_of_forall_eq_zero fun kj ↦
    FormalDiffOp.coeff_leibnizTerm_eq_zero_of_weight hP hQ r kj.1 kj.2 hn

namespace FormalDiffOp

private lemma exists_mul_cutoff (P Q : FormalDiffOp K) (r : ℕ) (n : ℤ) :
    ∃ B : ℕ, ∀ B' ≥ B,
      ((P * Q).coeff r).coeff n =
        ∑ k ∈ Finset.range B', ∑ j ∈ Finset.range (k + 1),
          (if j + r ≥ k then
            (k.choose j : K) •
              (P.coeff k * (LaurentSeries.dzLinearMap K)^[j] (Q.coeff (j + r - k)))
          else 0).coeff n := by
  obtain ⟨wP, hwP⟩ := P.exists_min_weight; obtain ⟨wQ, hwQ⟩ := Q.exists_min_weight
  let M : ℤ := n + (r : ℤ) - min 0 wQ + 1
  obtain ⟨NP, hNP⟩ := P.weight_tendsto M; obtain ⟨NQ, hNQ⟩ := Q.weight_tendsto (M - wP)
  refine ⟨NP + NQ + r, fun B' hB' ↦ ?_⟩
  have hsub : Function.support (fun kj : ℕ × ℕ ↦ (leibnizTerm P Q r kj.1 kj.2).coeff n) ⊆
      ↑(Finset.range B' ×ˢ Finset.range B') := by
    rintro ⟨k, j⟩ hkj; rw [Function.mem_support] at hkj
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    by_contra hnot; apply hkj
    exact coeff_leibnizTerm_eq_zero_of_split hwP hwQ hNP hNQ r k j (by omega) (by omega)
  change ∑ᶠ kj : ℕ × ℕ, (leibnizTerm P Q r kj.1 kj.2).coeff n = _
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ B')) fun j _ hj ↦ by
    rw [Finset.mem_range] at hj; unfold leibnizTerm; rw [ite_eq_right (by omega)]; rfl]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj; unfold leibnizTerm
  by_cases hjrk : j + r ≥ k <;> simp [show j ≤ k by omega, hjrk]

private lemma exists_mul_cutoff_kl (P Q : FormalDiffOp K) (r : ℕ) (n : ℤ) :
    ∃ B : ℕ, ∀ B' ≥ B,
      ((P * Q).coeff r).coeff n =
        ∑ k ∈ Finset.range B', ∑ l ∈ Finset.range B',
          (if r ≤ k + l ∧ l ≤ r then
            (k.choose (k + l - r) : K) •
              (P.coeff k * (LaurentSeries.dzLinearMap K)^[k + l - r] (Q.coeff l))
          else 0).coeff n := by
  obtain ⟨B₀, hB₀⟩ := exists_mul_cutoff P Q r n
  refine ⟨B₀ + r + 1, fun B' hB' ↦ ?_⟩; rw [hB₀ B' (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  let f1 := fun j ↦ (k.choose j : K) •
    (P.coeff k * (LaurentSeries.dzLinearMap K)^[j] (Q.coeff (j + r - k)))
  let f2 := fun l ↦ (k.choose (k + l - r) : K) •
    (P.coeff k * (LaurentSeries.dzLinearMap K)^[k + l - r] (Q.coeff l))
  trans ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j + r ≥ k), (f1 j).coeff n
  · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [f1]
  symm; trans ∑ l ∈ (Finset.range B').filter (fun l ↦ r ≤ k + l ∧ l ≤ r), (f2 l).coeff n
  · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [f2]
  exact (Finset.sum_nbij' (fun j ↦ j + r - k) (fun l ↦ k + l - r)
    (fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
    (fun l hl ↦ by rw [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_range] at hj; omega)
    (fun l hl ↦ by rw [Finset.mem_filter, Finset.mem_range] at hl; omega) fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj; dsimp only [f1, f2]
      rw [show k + (j + r - k) - r = j by omega]).symm

private lemma mul_zero_op (P : FormalDiffOp K) : P * 0 = 0 := by
  ext r n; refine finsum_eq_zero_of_forall_eq_zero fun ⟨k, j⟩ ↦ ?_
  split_ifs <;> [rw [coeff_zero, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]; rfl

private lemma zero_mul_op (P : FormalDiffOp K) : 0 * P = 0 := by
  ext r n; refine finsum_eq_zero_of_forall_eq_zero fun ⟨k, j⟩ ↦ ?_
  split_ifs <;> [rw [coeff_zero, zero_mul, smul_zero]; rfl]; rfl

private lemma one_mul_op (P : FormalDiffOp K) : 1 * P = P := by
  ext r n; obtain ⟨B, hB⟩ := exists_mul_cutoff 1 P r n
  rw [hB (max B 1) (le_max_left B 1), Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs <;> [rw [coeff_one, ite_eq_right hk0, zero_mul, smul_zero]; rfl]; rfl
  · intro h0; exact absurd (Finset.mem_range.mpr (le_max_right B 1)) h0

private lemma mul_one_op (P : FormalDiffOp K) : P * 1 = P := by
  ext r n; obtain ⟨B, hB⟩ := exists_mul_cutoff P 1 r n
  rw [hB (max B (r + 1)) (le_max_left B (r + 1)), Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0; rw [Finset.mem_range] at hj
      split_ifs <;> [rw [Nat.add_sub_cancel, coeff_one, ite_eq_right hj0,
        dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]; rfl
    · simp
  · intro k _ hkr; refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    split_ifs with hcond
    · by_cases hl0 : j + r - k = 0
      · rw [hl0, coeff_one, ite_eq_left rfl, show j = (j - 1) + 1 by omega,
          Function.iterate_succ_apply, dzLinearMap_one, dzLinearMap_iterate_zero,
          mul_zero, smul_zero, HahnSeries.coeff_zero]
      · rw [coeff_one, ite_eq_right hl0, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl
    · rfl
  · exact fun hr ↦ absurd (Finset.mem_range.mpr (by omega)) hr

private lemma left_distrib_op (P Q R : FormalDiffOp K) : P * (Q + R) = P * Q + P * R := by
  ext r n; obtain ⟨B₁, hB₁⟩ := exists_mul_cutoff P (Q + R) r n
  obtain ⟨B₂, hB₂⟩ := exists_mul_cutoff P Q r n; obtain ⟨B₃, hB₃⟩ := exists_mul_cutoff P R r n
  let B := max B₁ (max B₂ B₃)
  rw [coeff_add, HahnSeries.coeff_add, hB₁ B (le_max_left _ _),
    hB₂ B ((le_max_left _ _).trans (le_max_right _ _)),
    hB₃ B ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp [coeff_add, mul_add, smul_add]

private lemma right_distrib_op (P Q R : FormalDiffOp K) : (P + Q) * R = P * R + Q * R := by
  ext r n; obtain ⟨B₁, hB₁⟩ := exists_mul_cutoff (P + Q) R r n
  obtain ⟨B₂, hB₂⟩ := exists_mul_cutoff P R r n; obtain ⟨B₃, hB₃⟩ := exists_mul_cutoff Q R r n
  let B := max B₁ (max B₂ B₃)
  rw [coeff_add, HahnSeries.coeff_add, hB₁ B (le_max_left _ _),
    hB₂ B ((le_max_left _ _).trans (le_max_right _ _)),
    hB₃ B ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp [coeff_add, add_mul, smul_add]

private noncomputable def truncOp (N : ℕ) (P : FormalDiffOp K) : FormalDiffOp K where
  coeff k := if k < N then P.coeff k else 0
  weight_tendsto _ := ⟨N, fun _ hk _ _ ↦ by rw [ite_eq_right (by omega), HahnSeries.coeff_zero]⟩

private noncomputable def tailOp (N : ℕ) (P : FormalDiffOp K) : FormalDiffOp K where
  coeff k := if N ≤ k then P.coeff k else 0
  weight_tendsto M := by
    obtain ⟨N', hN'⟩ := P.weight_tendsto M
    exact ⟨max N N', fun k hk n hn ↦ by
      rw [ite_eq_left (le_of_max_le_left hk)]; exact hN' k (le_of_max_le_right hk) n hn⟩

private lemma truncOp_add_tailOp (N : ℕ) (P : FormalDiffOp K) : truncOp N P + tailOp N P = P := by
  ext k n
  change (if k < N then P.coeff k else 0).coeff n +
    (if N ≤ k then P.coeff k else 0).coeff n = (P.coeff k).coeff n
  rcases lt_or_ge k N with h | h <;> simp [h, not_le.mpr, not_lt.mpr]

private lemma hasMinWeight_truncOp {w : ℤ} {P : FormalDiffOp K} (N : ℕ) (hP : HasMinWeight w P) :
    HasMinWeight w (truncOp N P) := by
  intro k n hnk; change (if k < N then P.coeff k else 0).coeff n = 0
  split_ifs <;> [exact hP k n hnk; rfl]

private lemma hasMinWeight_tailOp {M : ℤ} {N₀ : ℕ} {P : FormalDiffOp K} {N : ℕ} (hN : N₀ ≤ N)
    (hP : ∀ k ≥ N₀, ∀ n : ℤ, n + (k : ℤ) < M → (P.coeff k).coeff n = 0) :
    HasMinWeight M (tailOp N P) := by
  intro k n hnk; change (if N ≤ k then P.coeff k else 0).coeff n = 0
  split_ifs with hk <;> [exact hP k (hN.trans hk) n hnk; rfl]

private lemma coeff_mul_eq_sum_of_bdd {P Q : FormalDiffOp K} {B : ℕ}
    (hP : ∀ k ≥ B, P.coeff k = 0) (hQ : ∀ l ≥ B, Q.coeff l = 0) (r : ℕ) :
    (P * Q).coeff r =
      ∑ k ∈ Finset.range B, ∑ l ∈ Finset.range B,
        if r ≤ k + l ∧ l ≤ r then
          (k.choose (k + l - r) : K) • (P.coeff k * (dzLinearMap K)^[k + l - r] (Q.coeff l))
        else 0 := by
  ext n; obtain ⟨B₀, hB₀⟩ := exists_mul_cutoff_kl P Q r n
  rw [hB₀ (max B B₀) (le_max_right B B₀), HahnSeries.coeff_sum]; symm
  refine (Finset.sum_subset (Finset.range_mono (le_max_left B B₀)) fun k _ hkB ↦ ?_).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [Finset.mem_range, not_lt] at hkB
    rw [Finset.sum_eq_zero fun l _ ↦ ?_, HahnSeries.coeff_zero]
    split_ifs <;> [rw [hP k hkB, zero_mul, smul_zero]; rfl]
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_subset (Finset.range_mono (le_max_left B B₀)) fun l _ hlB ↦ ?_
    rw [Finset.mem_range, not_lt] at hlB
    split_ifs <;> [rw [hQ l hlB, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]; rfl

private lemma choose_vandermonde_identity {k l N p : ℕ} (hpN : p ≤ N) (hpk : p ≤ k) :
    (k + l - p).choose (N - p) * k.choose p =
      ∑ j ∈ Finset.range (N - p + 1), k.choose (N - j) * l.choose j * (N - j).choose p := by
  rw [show k + l - p = k - p + l by omega, mul_comm, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range_succ_iff] at hj; dsimp only
  rw [show N - p - (N - p - j) = j by omega, ← (show N - j - p = N - p - j by omega),
    ← mul_assoc, ← Nat.choose_mul (by omega : p ≤ N - j)]; ring

private lemma singleTerm_mul_assoc (k l m : ℕ) (a b c : K⸨X⸩) (s : ℕ) :
    (∑ u ∈ Finset.range (k + l + 1),
      if u ≤ k + l ∧ l ≤ u then if s ≤ u + m ∧ m ≤ s then (u.choose (u + m - s) : K) •
        (((k.choose (k + l - u) : K) • (a * (dzLinearMap K)^[k + l - u] b)) *
          (dzLinearMap K)^[u + m - s] c) else 0 else 0) =
    (∑ v ∈ Finset.range (l + m + 1),
      if v ≤ l + m ∧ m ≤ v then if s ≤ k + v ∧ v ≤ s then (k.choose (k + v - s) : K) •
        (a * (dzLinearMap K)^[k + v - s] ((l.choose (l + m - v) : K) •
          (b * (dzLinearMap K)^[l + m - v] c))) else 0 else 0) := by
  by_cases hcond : s ≤ k + l + m ∧ m ≤ s
  · rcases hcond with ⟨hsklm, hms⟩; let N := k + l + m - s
    let term : ℕ → K⸨X⸩ := fun p ↦ a * (dzLinearMap K)^[p] b * (dzLinearMap K)^[N - p] c
    trans ∑ p ∈ Finset.range (min k N + 1),
        (((k + l - p).choose (N - p) * k.choose p : ℕ) : K) • term p
    · let fL := fun u ↦ (u.choose (u + m - s) : K) • (((k.choose (k + l - u) : K) •
        (a * (dzLinearMap K)^[k + l - u] b)) * (dzLinearMap K)^[u + m - s] c)
      trans ∑ u ∈ (Finset.range (k + l + 1)).filter
          (fun u ↦ l ≤ u ∧ s ≤ u + m ∧ u ≤ k + l), fL u
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_range] at hu; by_cases hlu : l ≤ u <;> by_cases hsum : s ≤ u + m <;>
          simp [show u ≤ k + l by omega, hlu, hsum, hms, fL]
      · refine Finset.sum_nbij' (fun u ↦ k + l - u) (fun p ↦ k + l - p)
          (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega)
          (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega)
          (fun u hu ↦ by rw [Finset.mem_filter] at hu; omega)
          (fun p hp ↦ by rw [Finset.mem_range] at hp; omega) fun u hu ↦ ?_
        rw [Finset.mem_filter] at hu; dsimp only [fL, term]
        rw [show k + l - (k + l - u) = u by omega, show u + m - s = N - (k + l - u) by omega,
          smul_mul_assoc, smul_smul, Nat.cast_mul]
    · symm
      let gR := fun v ↦ (k.choose (k + v - s) : K) • (a * (dzLinearMap K)^[k + v - s]
        ((l.choose (l + m - v) : K) • (b * (dzLinearMap K)^[l + m - v] c)))
      let inner := fun j ↦ (k.choose (N - j) : K) •
        (a * (dzLinearMap K)^[N - j] ((l.choose j : K) • (b * (dzLinearMap K)^[j] c)))
      trans ∑ v ∈ (Finset.range (l + m + 1)).filter
          (fun v ↦ m ≤ v ∧ s ≤ k + v ∧ v ≤ s ∧ v ≤ l + m), gR v
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.mem_range] at hv; by_cases hmv : m ≤ v <;> by_cases hskv : s ≤ k + v ∧ v ≤ s <;>
          simp [show v ≤ l + m by omega, hmv, hskv, gR]
      trans ∑ j ∈ Finset.range (N + 1), inner j
      · refine (Finset.sum_nbij'
          (s := (Finset.range (l + m + 1)).filter
            (fun v ↦ m ≤ v ∧ s ≤ k + v ∧ v ≤ s ∧ v ≤ l + m))
          (t := (Finset.range (N + 1)).filter (fun j ↦ j ≤ l ∧ l + m ≤ s + j ∧ s ≤ k + l + m - j))
          (fun v ↦ l + m - v) (fun j ↦ l + m - j)
          (fun v hv ↦ by rw [Finset.mem_filter, Finset.mem_range] at hv ⊢; omega)
          (fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
          (fun v hv ↦ by rw [Finset.mem_filter] at hv; omega)
          (fun j hj ↦ by rw [Finset.mem_filter] at hj; omega) fun v hv ↦ ?_).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_)
        · rw [Finset.mem_filter] at hv; dsimp only [gR, inner]
          rw [show k + v - s = N - (l + m - v) by omega]
        · rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range] at hnot
          dsimp only [inner]; by_cases hjl : j ≤ l
          · rw [Nat.choose_eq_zero_of_lt (by omega : k < N - j), Nat.cast_zero, zero_smul]
          · rw [Nat.choose_eq_zero_of_lt (by omega : l < j), Nat.cast_zero, zero_smul,
              dzLinearMap_iterate_zero, mul_zero, smul_zero]
      · have hexpand : ∀ j ∈ Finset.range (N + 1),
            inner j = ∑ p ∈ Finset.range (min k N + 1),
              ((k.choose (N - j) * l.choose j * (N - j).choose p : ℕ) : K) • term p := by
          intro j hj; rw [Finset.mem_range] at hj; dsimp only [inner]
          rw [dzLinearMap_iterate_smul, dzLinearMap_pow_mul (N - j) b ((dzLinearMap K)^[j] c),
            mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_flip]
          trans ∑ p ∈ Finset.range (N - j + 1),
              ((k.choose (N - j) * l.choose j * (N - j).choose p : ℕ) : K) • term p
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [Finset.mem_range_succ_iff] at hp; dsimp only [term]
            rw [show N - j - (N - j - p) = p by omega, ← Function.iterate_add_apply,
              show N - j - p + j = N - p by omega, Nat.choose_symm hp, mul_smul_comm,
              ← mul_assoc, smul_smul, smul_smul, Nat.cast_mul, Nat.cast_mul]
          · by_cases hNj : N - j ≤ min k N
            · refine Finset.sum_subset (Finset.range_mono (by omega)) fun p hp hpnot ↦ ?_
              rw [Finset.mem_range] at hp hpnot
              rw [Nat.choose_eq_zero_of_lt (by omega : N - j < p), mul_zero, Nat.cast_zero,
                zero_smul]
            · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
                (intro p _; rw [Nat.choose_eq_zero_of_lt (by omega : k < N - j),
                  zero_mul, zero_mul, Nat.cast_zero, zero_smul])
        rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_range] at hp
        rw [← Finset.sum_smul]; congr 1
        rw [← Finset.sum_subset (Finset.range_mono (by omega : N - p + 1 ≤ N + 1))
          fun x hx hxnot ↦ by
            rw [Finset.mem_range] at hx hxnot
            rw [Nat.choose_eq_zero_of_lt (by omega : N - x < p), mul_zero, Nat.cast_zero],
          ← Nat.cast_sum, ← choose_vandermonde_identity (by omega) (by omega)]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> (intro _ _; split_ifs <;> [omega; rfl; rfl])

private lemma mul_assoc_bdd {P Q R : FormalDiffOp K} {B : ℕ}
    (hP : ∀ k ≥ B, P.coeff k = 0) (hQ : ∀ l ≥ B, Q.coeff l = 0)
    (hR : ∀ m ≥ B, R.coeff m = 0) : P * Q * R = P * (Q * R) := by
  have hPQ : ∀ u ≥ 2 * B, (P * Q).coeff u = 0 := fun u hu ↦ by
    rw [coeff_mul_eq_sum_of_bdd hP hQ u]
    exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ by
      rw [Finset.mem_range] at hk hl; exact ite_eq_right (by omega)
  have hQR : ∀ v ≥ 2 * B, (Q * R).coeff v = 0 := fun v hv ↦ by
    rw [coeff_mul_eq_sum_of_bdd hQ hR v]
    exact Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hl hm; exact ite_eq_right (by omega)
  ext s : 2
  rw [coeff_mul_eq_sum_of_bdd hPQ (fun m hm ↦ hR m (by omega)) s,
    coeff_mul_eq_sum_of_bdd (fun k hk ↦ hP k (by omega)) hQR s]
  let F (k l m u : ℕ) : K⸨X⸩ :=
    if u ≤ k + l ∧ l ≤ u then if s ≤ u + m ∧ m ≤ s then (u.choose (u + m - s) : K) •
      (((k.choose (k + l - u) : K) • (P.coeff k * (dzLinearMap K)^[k + l - u] (Q.coeff l))) *
        (dzLinearMap K)^[u + m - s] (R.coeff m)) else 0 else 0
  trans ∑ k ∈ Finset.range B, ∑ l ∈ Finset.range B, ∑ m ∈ Finset.range B,
      ∑ u ∈ Finset.range (k + l + 1), F k l m u
  · trans ∑ u ∈ Finset.range (2 * B), ∑ m ∈ Finset.range B,
        if s ≤ u + m ∧ m ≤ s then (u.choose (u + m - s) : K) •
          ((P * Q).coeff u * (dzLinearMap K)^[u + m - s] (R.coeff m)) else 0
    · exact Finset.sum_congr rfl fun u _ ↦
        (Finset.sum_subset (Finset.range_mono (by omega : B ≤ 2 * B)) fun m _ hmB ↦ by
          rw [Finset.mem_range, not_lt] at hmB
          split_ifs <;> [rw [hR m hmB, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]).symm
    trans ∑ u ∈ Finset.range (2 * B), ∑ m ∈ Finset.range B,
        ∑ k ∈ Finset.range B, ∑ l ∈ Finset.range B, F k l m u
    · simp_rw [coeff_mul_eq_sum_of_bdd hP hQ]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hs : s ≤ u + m ∧ m ≤ s
      · rw [ite_eq_left hs, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [F]
        by_cases hu : u ≤ k + l ∧ l ≤ u <;> simp [hu, hs]
      · rw [ite_eq_right hs]; symm
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [F]; split_ifs <;> rfl
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mem_range] at hk hl; symm
      exact Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ by
        rw [Finset.mem_range] at hu; exact ite_eq_right (by omega)
  let G (k l m v : ℕ) : K⸨X⸩ :=
    if v ≤ l + m ∧ m ≤ v then if s ≤ k + v ∧ v ≤ s then (k.choose (k + v - s) : K) •
      (P.coeff k * (dzLinearMap K)^[k + v - s] ((l.choose (l + m - v) : K) •
        (Q.coeff l * (dzLinearMap K)^[l + m - v] (R.coeff m)))) else 0 else 0
  trans ∑ k ∈ Finset.range B, ∑ l ∈ Finset.range B, ∑ m ∈ Finset.range B,
      ∑ v ∈ Finset.range (l + m + 1), G k l m v
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ singleTerm_mul_assoc k l m _ _ _ s
  · symm
    trans ∑ k ∈ Finset.range B, ∑ v ∈ Finset.range (2 * B),
        if s ≤ k + v ∧ v ≤ s then (k.choose (k + v - s) : K) •
          (P.coeff k * (dzLinearMap K)^[k + v - s] ((Q * R).coeff v)) else 0
    · exact (Finset.sum_subset (Finset.range_mono (by omega : B ≤ 2 * B)) fun k _ hkB ↦ by
        rw [Finset.mem_range, not_lt] at hkB; refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs <;> [rw [hP k hkB, zero_mul, smul_zero]; rfl]).symm
    simp_rw [coeff_mul_eq_sum_of_bdd hQ hR]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    trans ∑ v ∈ Finset.range (2 * B), ∑ l ∈ Finset.range B, ∑ m ∈ Finset.range B, G k l m v
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hs : s ≤ k + v ∧ v ≤ s
      · rw [ite_eq_left hs, dzLinearMap_iterate_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [dzLinearMap_iterate_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [G]
        by_cases hv : v ≤ l + m ∧ m ≤ v
        · simp [hv, hs]
        · rw [ite_eq_right hv, ite_eq_right hv, dzLinearMap_iterate_zero, mul_zero, smul_zero]
      · rw [ite_eq_right hs]; symm
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [G]; split_ifs <;> rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hl hm; symm
      exact Finset.sum_subset (Finset.range_mono (by omega)) fun v _ hv ↦ by
        rw [Finset.mem_range] at hv; exact ite_eq_right (by omega)

private lemma mul_assoc_op (P Q R : FormalDiffOp K) : P * Q * R = P * (Q * R) := by
  ext s n; obtain ⟨wP, hwP⟩ := P.exists_min_weight; obtain ⟨wQ, hwQ⟩ := Q.exists_min_weight
  obtain ⟨wR, hwR⟩ := R.exists_min_weight; let M_P : ℤ := n + (s : ℤ) - min 0 wQ - min 0 wR + 1
  obtain ⟨NP, hNP⟩ := P.weight_tendsto M_P; obtain ⟨NQ, hNQ⟩ := Q.weight_tendsto (M_P - wP)
  obtain ⟨NR, hNR⟩ := R.weight_tendsto (M_P - wP - wQ); let B := NP + NQ + NR + 1
  have hwP' := hasMinWeight_truncOp B hwP; have hwQ' := hasMinWeight_truncOp B hwQ
  have htailP := hasMinWeight_tailOp (N := B) (by omega) hNP
  have htailQ := hasMinWeight_tailOp (N := B) (by omega) hNQ
  have htailR := hasMinWeight_tailOp (N := B) (by omega) hNR
  have hL_eq : ((P * Q * R).coeff s).coeff n =
      ((truncOp B P * truncOp B Q * truncOp B R).coeff s).coeff n := by
    conv_lhs => rw [← truncOp_add_tailOp B P, right_distrib_op, right_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul (hasMinWeight_mul htailP hwQ) hwR s n (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B Q, left_distrib_op, right_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul (hasMinWeight_mul hwP' htailQ) hwR s n (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B R, left_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul (hasMinWeight_mul hwP' hwQ') htailR s n (by omega), add_zero]
  have hR_eq : ((P * (Q * R)).coeff s).coeff n =
      ((truncOp B P * (truncOp B Q * truncOp B R)).coeff s).coeff n := by
    conv_lhs => rw [← truncOp_add_tailOp B P, right_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul htailP (hasMinWeight_mul hwQ hwR) s n (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B Q, right_distrib_op, left_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul hwP' (hasMinWeight_mul htailQ hwR) s n (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B R, left_distrib_op, left_distrib_op]
    rw [coeff_add, HahnSeries.coeff_add,
      hasMinWeight_mul hwP' (hasMinWeight_mul hwQ' htailR) s n (by omega), add_zero]
  rw [hL_eq, hR_eq, mul_assoc_bdd (B := B) (fun _ hk ↦ ite_eq_right (by omega))
    (fun _ hk ↦ ite_eq_right (by omega)) (fun _ hk ↦ ite_eq_right (by omega))]

/-- Ring structure on `FormalDiffOp K` under the Leibniz product. -/
noncomputable instance instRing : Ring (FormalDiffOp K) where
  left_distrib := by exact left_distrib_op
  right_distrib := by exact right_distrib_op
  zero_mul := by exact zero_mul_op
  mul_zero := by exact mul_zero_op
  mul_assoc := by exact mul_assoc_op
  one_mul := by exact one_mul_op
  mul_one := by exact mul_one_op

private lemma smul_mul_assoc_op (c : K) (P Q : FormalDiffOp K) : (c • P) * Q = c • (P * Q) := by
  ext r n; obtain ⟨B₁, hB₁⟩ := exists_mul_cutoff (c • P) Q r n
  obtain ⟨B₂, hB₂⟩ := exists_mul_cutoff P Q r n
  rw [coeff_smul, HahnSeries.coeff_smul, hB₁ (max B₁ B₂) (le_max_left _ _),
    hB₂ (max B₁ B₂) (le_max_right _ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [coeff_smul, smul_mul_assoc, smul_comm (k.choose j : K) c]

private lemma mul_smul_comm_op (c : K) (P Q : FormalDiffOp K) : P * (c • Q) = c • (P * Q) := by
  ext r n; obtain ⟨B₁, hB₁⟩ := exists_mul_cutoff P (c • Q) r n
  obtain ⟨B₂, hB₂⟩ := exists_mul_cutoff P Q r n
  rw [coeff_smul, HahnSeries.coeff_smul, hB₁ (max B₁ B₂) (le_max_left _ _),
    hB₂ (max B₁ B₂) (le_max_right _ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [coeff_smul, dzLinearMap_iterate_smul, mul_smul_comm,
    smul_comm (k.choose j : K) c]

/-- $K$-algebra structure on `FormalDiffOp K`. -/
noncomputable instance instAlgebra : Algebra K (FormalDiffOp K) :=
  { Algebra.ofModule (by exact smul_mul_assoc_op) (by exact mul_smul_comm_op) with
    smul := (· • ·) }

/-- `FormalDiffOp K` is nontrivial over every field $K$. -/
instance instNontrivial : Nontrivial (FormalDiffOp K) :=
  ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun P : FormalDiffOp K ↦ (P.coeff 0).coeff 0) h; simp at h0⟩⟩

section CanonicalOperators

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Embedding of formal Laurent series $K((X))$ as zeroth-order multiplication operators in
`FormalDiffOp K`. -/
noncomputable def ofLaurent : K⸨X⸩ →ₐ[K] FormalDiffOp K where
  toFun f :=
    { coeff k := if k = 0 then f else 0
      weight_tendsto _ :=
        ⟨1, fun k hk _ _ ↦ by rw [ite_eq_right (by omega), HahnSeries.coeff_zero]⟩ }
  map_one' := rfl
  map_mul' f g := by
    ext r : 2
    rw [coeff_mul_eq_sum_of_bdd (B := 1) (fun _ hk ↦ ite_eq_right (by omega))
      (fun _ hl ↦ ite_eq_right (by omega)) r]
    by_cases hr : r = 0 <;> simp [hr]
  map_zero' := by ext k : 2; simp only [coeff_zero]; split_ifs <;> rfl
  map_add' f g := by ext k : 2; simp only [coeff_add]; split_ifs <;> simp
  commutes' c := by
    ext k : 2
    change (if k = 0 then algebraMap K K⸨X⸩ c else 0) = ((algebraMap K (FormalDiffOp K)) c).coeff k
    rw [Algebra.algebraMap_eq_smul_one (R := K) (A := FormalDiffOp K), coeff_smul, coeff_one]
    split_ifs <;>
      [rw [← mul_one (algebraMap K K⸨X⸩ c), TauCeti.laurentSeries_algebraMap_mul_eq_smul];
        rw [smul_zero]]

/-- Definitional formula for `ofLaurent`. -/
lemma ofLaurent_def (f : K⸨X⸩) (k : ℕ) : (ofLaurent f).coeff k = if k = 0 then f else 0 := rfl

/-- Differential coefficients of `ofLaurent f`. -/
@[simp, grind =]
theorem coeff_ofLaurent (f : K⸨X⸩) (k : ℕ) : (ofLaurent f).coeff k = if k = 0 then f else 0 := rfl

/-- `ofLaurent` commutes with scalar multiplication by $K$. -/
@[simp, grind =]
theorem ofLaurent_smul (c : K) (f : K⸨X⸩) : ofLaurent (c • f) = c • ofLaurent f := by
  ext k : 2; rw [coeff_ofLaurent, coeff_smul, coeff_ofLaurent]; split_ifs <;> [rfl; rw [smul_zero]]

/-- `ofLaurent` is injective. -/
theorem ofLaurent_injective : Function.Injective (ofLaurent (K := K)) :=
  fun _ _ h ↦ by simpa using congrArg (fun P ↦ P.coeff 0) h

/-- Multiplication operator by $z^n = X^{-n}$ in `FormalDiffOp K`. -/
noncomputable def zPow (n : ℤ) : FormalDiffOp K := ofLaurent (single (-n) (1 : K))

/-- Definitional unfolding of `zPow`. -/
lemma zPow_def (n : ℤ) : zPow (K := K) n = ofLaurent (single (-n) (1 : K)) := rfl

/-- Differential coefficients of `zPow n`. -/
@[simp, grind =]
theorem coeff_zPow (n : ℤ) (k : ℕ) :
    (zPow (K := K) n).coeff k = if k = 0 then single (-n) (1 : K) else 0 := rfl

/-- `zPow 0` is the identity operator `1`. -/
@[simp, grind =]
theorem zPow_zero : zPow (K := K) 0 = 1 := by rw [zPow_def, neg_zero, single_zero_one, map_one]

/-- Multiplicativity $z^m \cdot z^n = z^{m + n}$ of `zPow`. -/
theorem zPow_add (m n : ℤ) : zPow (K := K) (m + n) = zPow m * zPow n := by
  rw [zPow_def, zPow_def, zPow_def, ← map_mul, single_mul_single, one_mul, neg_add]

/-- Multiplication operator by $z = X^{-1}$. -/
noncomputable def z : FormalDiffOp K := ofLaurent (single (-1) (1 : K))

/-- Definitional unfolding of `z`. -/
lemma z_def : (z : FormalDiffOp K) = ofLaurent (single (-1) (1 : K)) := rfl

/-- `z` agrees with `zPow 1`. -/
theorem z_eq_zPow : (z : FormalDiffOp K) = zPow 1 := rfl

/-- Multiplication operator by $z^{-1} = X$. -/
noncomputable def zInv : FormalDiffOp K := ofLaurent (single 1 (1 : K))

/-- Definitional unfolding of `zInv`. -/
lemma zInv_def : (zInv : FormalDiffOp K) = ofLaurent (single 1 (1 : K)) := rfl

/-- `zInv` agrees with `zPow (-1)`. -/
theorem zInv_eq_zPow : (zInv : FormalDiffOp K) = zPow (-1) := rfl

/-- Coordinate derivation operator $\partial_z \in \mathrm{FormalDiffOp}(K)$. -/
noncomputable def dz : FormalDiffOp K where
  coeff k := if k = 1 then 1 else 0
  weight_tendsto _ := ⟨2, fun k hk _ _ ↦ by rw [ite_eq_right (by omega), HahnSeries.coeff_zero]⟩

/-- Definitional coefficient formula for `dz`. -/
lemma dz_def (k : ℕ) : (dz : FormalDiffOp K).coeff k = if k = 1 then 1 else 0 := rfl

/-- Differential coefficients of `dz`. -/
@[simp, grind =]
theorem coeff_dz (k : ℕ) : (dz : FormalDiffOp K).coeff k = if k = 1 then 1 else 0 := rfl

/-- Differential coefficients of $\partial_z^m$. -/
@[simp, grind =]
theorem coeff_dz_pow (m k : ℕ) :
    ((dz : FormalDiffOp K) ^ m).coeff k = if k = m then 1 else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hm : ∀ u ≥ m + 2, ((dz : FormalDiffOp K) ^ m).coeff u = 0 :=
      fun u hu ↦ by rw [ih u, ite_eq_right (by omega)]
    rw [coeff_mul_eq_sum_of_bdd hm (fun _ hv ↦ ite_eq_right (by omega)) k, Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single 1]
      · rw [ih m, ite_eq_left rfl, coeff_dz, ite_eq_left rfl]
        by_cases hk : k = m + 1
        · subst hk; simp
        · by_cases hcond : k ≤ m + 1 ∧ 1 ≤ k
          · rw [ite_eq_left hcond, ite_eq_right hk,
              show m + 1 - k = (m + 1 - k - 1) + 1 by omega, Function.iterate_succ_apply,
              dzLinearMap_one, dzLinearMap_iterate_zero, mul_zero, smul_zero]
          · rw [ite_eq_right hcond, ite_eq_right hk]
      · intro l _ hl1; split_ifs <;>
          [rw [coeff_dz, ite_eq_right hl1, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    · intro u _ hum; refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs <;> [rw [ih u, ite_eq_right hum, zero_mul, smul_zero]; rfl]
    · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'

/-- Differential coefficients of `ofLaurent f * dz ^ m`. -/
@[simp, grind =]
theorem coeff_ofLaurent_mul_dz_pow (f : K⸨X⸩) (m k : ℕ) :
    (ofLaurent f * (dz : FormalDiffOp K) ^ m).coeff k = if k = m then f else 0 := by
  rw [coeff_mul_eq_sum_of_bdd (B := m + 1) (fun _ hu ↦ ite_eq_right (by omega))
      (fun v hv ↦ by rw [coeff_dz_pow, ite_eq_right (by omega)]) k, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single m]
    · rw [coeff_ofLaurent, ite_eq_left rfl, coeff_dz_pow, ite_eq_left rfl, zero_add]
      by_cases hk : k = m
      · subst hk; simp
      · rw [ite_eq_right (by omega), ite_eq_right hk]
    · intro l _ hlm; split_ifs <;>
        [rw [coeff_dz_pow, ite_eq_right hlm, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]
    · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm'
  · intro u _ hu0; refine Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs <;> [rw [coeff_ofLaurent, ite_eq_right hu0, zero_mul, smul_zero]; rfl]
  · simp

/-- Iterated Leibniz relation in `FormalDiffOp K`:
$\partial_z^k \cdot f = \sum_{j=0}^k \binom{k}{j} (\partial_z^{k - j} f) \partial_z^j$. -/
theorem dz_pow_mul_ofLaurent (k : ℕ) (f : K⸨X⸩) :
    (dz : FormalDiffOp K) ^ k * ofLaurent f =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : K) • (ofLaurent ((dzLinearMap K)^[k - j] f) * (dz : FormalDiffOp K) ^ j) := by
  ext r : 2
  rw [coeff_mul_eq_sum_of_bdd (B := k + 1) (fun _ h ↦ by rw [coeff_dz_pow, ite_eq_right (by omega)])
      (fun _ hv ↦ ite_eq_right (by omega)) r, coeff_finset_sum]
  simp_rw [coeff_smul, coeff_ofLaurent_mul_dz_pow]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single 0]
    · rw [coeff_dz_pow, ite_eq_left rfl, coeff_ofLaurent, ite_eq_left rfl, add_zero]
      by_cases hrk : r ≤ k
      · rw [ite_eq_left ⟨hrk, Nat.zero_le r⟩]; symm; rw [Finset.sum_eq_single r]
        · rw [ite_eq_left rfl, Nat.choose_symm hrk, one_mul]
        · intro j _ hjr; rw [ite_eq_right hjr.symm, smul_zero]
        · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
      · rw [ite_eq_right (by omega)]; symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega : r ≠ j), smul_zero]
    · intro l _ hl0; split_ifs <;>
        [rw [coeff_ofLaurent, ite_eq_right hl0, dzLinearMap_iterate_zero, mul_zero, smul_zero]; rfl]
    · simp
  · intro u _ huk; refine Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs <;> [rw [coeff_dz_pow, ite_eq_right huk, zero_mul, smul_zero]; rfl]
  · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk'

/-- Product $\partial_z \cdot f = f \partial_z + (\partial_z f)$ in `FormalDiffOp K`. -/
theorem dz_mul_ofLaurent (f : K⸨X⸩) :
    (dz : FormalDiffOp K) * ofLaurent f = ofLaurent f * dz + ofLaurent (dzLinearMap K f) := by
  simpa [Finset.sum_range_succ, add_comm] using dz_pow_mul_ofLaurent 1 f

/-- Left inverse identity $z \cdot z^{-1} = 1$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem z_mul_zInv : (z : FormalDiffOp K) * zInv = 1 := by
  rw [z_eq_zPow, zInv_eq_zPow, ← zPow_add, add_neg_cancel, zPow_zero]

/-- Right inverse identity $z^{-1} \cdot z = 1$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem zInv_mul_z : (zInv : FormalDiffOp K) * z = 1 := by
  rw [z_eq_zPow, zInv_eq_zPow, ← zPow_add, neg_add_cancel, zPow_zero]

/-- Explicit Weyl relation $\partial_z z - z \partial_z = 1$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem dz_mul_z_sub : (dz : FormalDiffOp K) * z - z * dz = 1 := by
  rw [z_def, dz_mul_ofLaurent, add_sub_cancel_left, dzLinearMap_single]; simp

/-- Euler operator $z \partial_z \in \mathrm{FormalDiffOp}(K)$. -/
noncomputable def euler : FormalDiffOp K := z * dz

/-- Definitional unfolding of `euler` as `z * dz`. -/
lemma euler_def : (euler : FormalDiffOp K) = z * dz := rfl

/-- Differential coefficients of `euler`. -/
@[simp, grind =]
theorem coeff_euler (k : ℕ) :
    (euler : FormalDiffOp K).coeff k = if k = 1 then single (-1) (1 : K) else 0 := by
  simpa [euler_def, z_def] using coeff_ofLaurent_mul_dz_pow (single (-1 : ℤ) (1 : K)) 1 k

/-- Commutator $[\partial_z, f] = \partial_z(f)$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem lie_dz_ofLaurent (f : K⸨X⸩) :
    ⁅(dz : FormalDiffOp K), ofLaurent f⁆ = ofLaurent (dzLinearMap K f) := by
  change (dz : FormalDiffOp K) * ofLaurent f - ofLaurent f * dz = ofLaurent (dzLinearMap K f)
  rw [dz_mul_ofLaurent, add_sub_cancel_left]

/-- Canonical Weyl commutator $[\partial_z, z] = 1$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem lie_dz_z : ⁅(dz : FormalDiffOp K), (z : FormalDiffOp K)⁆ = 1 := dz_mul_z_sub

/-- Commutator $[\partial_z, z^n] = n z^{n - 1}$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem lie_dz_zPow (n : ℤ) :
    ⁅(dz : FormalDiffOp K), zPow (K := K) n⁆ = (n : K) • zPow (K := K) (n - 1) := by
  rw [zPow_def, zPow_def, lie_dz_ofLaurent, dzLinearMap_single, ofLaurent_smul]

/-- Commutator $[z \partial_z, z^n] = n z^n$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem lie_euler_zPow (n : ℤ) :
    ⁅(euler : FormalDiffOp K), zPow (K := K) n⁆ = (n : K) • zPow (K := K) n := by
  change (z : FormalDiffOp K) * dz * zPow n - zPow n * (z * dz) = (n : K) • zPow n
  have hcomm : (dz : FormalDiffOp K) * zPow n = zPow n * dz + (n : K) • zPow (n - 1) :=
    eq_add_of_sub_eq' (lie_dz_zPow (K := K) n)
  have hzcomm : (z : FormalDiffOp K) * zPow n = zPow n * z := by
    rw [z_eq_zPow, ← zPow_add, ← zPow_add, add_comm]
  have hzpow : (z : FormalDiffOp K) * zPow (n - 1) = zPow n := by
    rw [z_eq_zPow, ← zPow_add, show 1 + (n - 1) = n by omega]
  rw [mul_assoc (z : FormalDiffOp K) dz, hcomm, mul_add, ← mul_assoc (z : FormalDiffOp K) (zPow n),
    hzcomm, mul_assoc, mul_smul_comm, hzpow, add_sub_cancel_left]

/-- Commutator $[z \partial_z, \partial_z] = -\partial_z$ in `FormalDiffOp K`. -/
@[simp, grind =]
theorem lie_euler_dz : ⁅(euler : FormalDiffOp K), (dz : FormalDiffOp K)⁆ = -dz := by
  change (z : FormalDiffOp K) * dz * dz - dz * (z * dz) = -dz
  rw [← mul_assoc (dz : FormalDiffOp K) z dz, eq_add_of_sub_eq' dz_mul_z_sub, add_mul, one_mul,
    sub_add_eq_sub_sub, sub_self, zero_sub]

end CanonicalOperators

section Action

private lemma coeff_act_term_eq_zero_of_weight {P : FormalDiffOp K} {f : K⸨X⸩} {wP wf : ℤ}
    (hwP : HasMinWeight wP P) (hwf : ∀ m : ℤ, m < wf → f.coeff m = 0)
    (k : ℕ) {n : ℤ} (hn : n < wP + wf) :
    (P.coeff k * (dzLinearMap K)^[k] f).coeff n = 0 :=
  coeff_mul_dz_eq_zero_of_bounds (wP - k) wf (fun m hm ↦ hwP k m (by omega)) hwf (by omega)

private lemma coeff_act_term_eq_zero_of_ge {P : FormalDiffOp K} {f : K⸨X⸩} {M : ℤ} {N : ℕ}
    {wf : ℤ} (hwf : ∀ m : ℤ, m < wf → f.coeff m = 0)
    (hNP : ∀ k ≥ N, ∀ m : ℤ, m + (k : ℤ) < M → (P.coeff k).coeff m = 0)
    (k : ℕ) (hk : N ≤ k) {n : ℤ} (hn : n < M + wf) :
    (P.coeff k * (dzLinearMap K)^[k] f).coeff n = 0 :=
  coeff_mul_dz_eq_zero_of_bounds (M - k) wf (fun m hm ↦ hNP k hk m (by omega)) hwf (by omega)

/-- Action of $P = \sum_{k=0}^\infty P_k \partial_z^k$ on $f \in K((X))$ via
$[X^n](P(f)) = \sum_k [X^n](P_k \, \partial_z^k(f))$. -/
noncomputable def act (P : FormalDiffOp K) (f : K⸨X⸩) : K⸨X⸩ where
  coeff n := ∑ᶠ k : ℕ, (P.coeff k * (dzLinearMap K)^[k] f).coeff n
  isPWO_support' := by
    obtain ⟨wP, hwP⟩ := P.exists_min_weight
    refine isPWO_of_bddBelow ⟨wP + f.order, fun n hn ↦ ?_⟩; by_contra hlt
    exact hn (finsum_eq_zero_of_forall_eq_zero fun k ↦
      coeff_act_term_eq_zero_of_weight hwP (fun _ hm ↦ coeff_eq_zero_of_lt_order hm) k (by omega))

/-- Definitional coefficient formula for `FormalDiffOp.act`. -/
lemma coeff_act_def (P : FormalDiffOp K) (f : K⸨X⸩) (n : ℤ) :
    (P.act f).coeff n = ∑ᶠ k : ℕ, (P.coeff k * (dzLinearMap K)^[k] f).coeff n := rfl

private lemma exists_act_cutoff (P : FormalDiffOp K) (f : K⸨X⸩) (n : ℤ) :
    ∃ B : ℕ, ∀ B' ≥ B,
      (P.act f).coeff n = ∑ k ∈ Finset.range B', (P.coeff k * (dzLinearMap K)^[k] f).coeff n := by
  obtain ⟨N, hN⟩ := P.weight_tendsto (n - f.order + 1)
  refine ⟨N, fun B' hB' ↦ ?_⟩; rw [coeff_act_def]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnot
  exact hk (coeff_act_term_eq_zero_of_ge (fun _ hm ↦ coeff_eq_zero_of_lt_order hm) hN k
    (by omega) (by omega))

/-- Additive identity $(P + Q)(f) = P(f) + Q(f)$. -/
@[simp, grind =]
theorem act_add_op (P Q : FormalDiffOp K) (f : K⸨X⸩) : (P + Q).act f = P.act f + Q.act f := by
  ext n; obtain ⟨B₁, hB₁⟩ := exists_act_cutoff (P + Q) f n
  obtain ⟨B₂, hB₂⟩ := exists_act_cutoff P f n; obtain ⟨B₃, hB₃⟩ := exists_act_cutoff Q f n
  let B := max B₁ (max B₂ B₃)
  rw [HahnSeries.coeff_add, hB₁ B (le_max_left _ _),
    hB₂ B ((le_max_left _ _).trans (le_max_right _ _)),
    hB₃ B ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul, HahnSeries.coeff_add]

/-- Scalar compatibility $(c \cdot P)(f) = c \cdot P(f)$. -/
@[simp, grind =]
theorem act_smul_op (c : K) (P : FormalDiffOp K) (f : K⸨X⸩) :
    (c • P).act f = c • P.act f := by
  ext n; obtain ⟨B₁, hB₁⟩ := exists_act_cutoff (c • P) f n
  obtain ⟨B₂, hB₂⟩ := exists_act_cutoff P f n
  rw [HahnSeries.coeff_smul, hB₁ (max B₁ B₂) (le_max_left _ _),
    hB₂ (max B₁ B₂) (le_max_right _ _), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_smul, smul_mul_assoc, HahnSeries.coeff_smul]

/-- Zero operator acts as $0$: $0(f) = 0$. -/
@[simp, grind =]
theorem act_zero_op (f : K⸨X⸩) : (0 : FormalDiffOp K).act f = 0 := by ext n; simp [coeff_act_def]

/-- Action of a zeroth-order operator `ofLaurent g` on $f$ is multiplication $g f$. -/
@[simp, grind =]
theorem act_ofLaurent (g f : K⸨X⸩) : (ofLaurent g).act f = g * f := by
  ext n; obtain ⟨B, hB⟩ := exists_act_cutoff (ofLaurent g) f n
  rw [hB (max B 1) (le_max_left _ _), Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [coeff_ofLaurent, ite_eq_right hk0, zero_mul, HahnSeries.coeff_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Identity operator acts as the identity: $1(f) = f$. -/
@[simp, grind =]
theorem act_one_op (f : K⸨X⸩) : (1 : FormalDiffOp K).act f = f := by
  rw [← map_one ofLaurent, act_ofLaurent, one_mul]

/-- Additivity in the series argument: $P(f + g) = P(f) + P(g)$. -/
@[simp, grind =]
theorem act_add (P : FormalDiffOp K) (f g : K⸨X⸩) : P.act (f + g) = P.act f + P.act g := by
  ext n; obtain ⟨B₁, hB₁⟩ := exists_act_cutoff P (f + g) n
  obtain ⟨B₂, hB₂⟩ := exists_act_cutoff P f n; obtain ⟨B₃, hB₃⟩ := exists_act_cutoff P g n
  let B := max B₁ (max B₂ B₃)
  rw [HahnSeries.coeff_add, hB₁ B (le_max_left _ _),
    hB₂ B ((le_max_left _ _).trans (le_max_right _ _)),
    hB₃ B ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [dzLinearMap_iterate_add, mul_add, HahnSeries.coeff_add]

/-- $K$-linearity in the series argument: $P(c \cdot f) = c \cdot P(f)$. -/
@[simp, grind =]
theorem act_smul (P : FormalDiffOp K) (c : K) (f : K⸨X⸩) : P.act (c • f) = c • P.act f := by
  ext n; obtain ⟨B₁, hB₁⟩ := exists_act_cutoff P (c • f) n
  obtain ⟨B₂, hB₂⟩ := exists_act_cutoff P f n
  rw [HahnSeries.coeff_smul, hB₁ (max B₁ B₂) (le_max_left _ _),
    hB₂ (max B₁ B₂) (le_max_right _ _), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [dzLinearMap_iterate_smul, mul_smul_comm, HahnSeries.coeff_smul]

/-- Action of $\partial_z$ on $f$ equals `dzLinearMap K f`. -/
@[simp, grind =]
theorem act_dz (f : K⸨X⸩) : (dz : FormalDiffOp K).act f = dzLinearMap K f := by
  ext n; obtain ⟨B, hB⟩ := exists_act_cutoff (dz : FormalDiffOp K) f n
  rw [hB (max B 2) (le_max_left _ _), Finset.sum_eq_single 1]
  · simp
  · intro k _ hk1; rw [coeff_dz, ite_eq_right hk1, zero_mul, HahnSeries.coeff_zero]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma act_eq_zero_of_min_weight {P : FormalDiffOp K} {f : K⸨X⸩} {wP wf : ℤ}
    (hwP : HasMinWeight wP P) (hwf : ∀ m : ℤ, m < wf → f.coeff m = 0)
    {n : ℤ} (hn : n < wP + wf) : (P.act f).coeff n = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun k ↦ coeff_act_term_eq_zero_of_weight hwP hwf k hn

private lemma act_bdd_eq_sum {P : FormalDiffOp K} {B : ℕ} (hP : ∀ k ≥ B, P.coeff k = 0)
    (f : K⸨X⸩) : P.act f = ∑ k ∈ Finset.range B, P.coeff k * (dzLinearMap K)^[k] f := by
  ext n; obtain ⟨B₀, hB₀⟩ := exists_act_cutoff P f n
  rw [hB₀ (max B B₀) (le_max_right _ _), HahnSeries.coeff_sum]; symm
  refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hkB ↦ ?_
  rw [Finset.mem_range, not_lt] at hkB; rw [hP k hkB, zero_mul, HahnSeries.coeff_zero]

private lemma act_mul_bdd {P Q : FormalDiffOp K} {B : ℕ}
    (hP : ∀ k ≥ B, P.coeff k = 0) (hQ : ∀ l ≥ B, Q.coeff l = 0) (f : K⸨X⸩) :
    (P * Q).act f = P.act (Q.act f) := by
  have hPQ : ∀ r ≥ 2 * B, (P * Q).coeff r = 0 := fun r hr ↦ by
    rw [coeff_mul_eq_sum_of_bdd hP hQ r]
    exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ by
      rw [Finset.mem_range] at hk hl; exact ite_eq_right (by omega)
  rw [act_bdd_eq_sum hPQ, act_bdd_eq_sum hP, act_bdd_eq_sum hQ]
  simp_rw [coeff_mul_eq_sum_of_bdd hP hQ, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_).trans
    (Finset.sum_congr rfl fun k _ ↦ by rw [dzLinearMap_iterate_sum, Finset.mul_sum])
  rw [Finset.mem_range] at hk hl
  trans ∑ r ∈ (Finset.range (2 * B)).filter (fun r ↦ r ≤ k + l ∧ l ≤ r),
      (k.choose (k + l - r) : K) •
        (P.coeff k * ((dzLinearMap K)^[k + l - r] (Q.coeff l) * (dzLinearMap K)^[r] f))
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> [rw [smul_mul_assoc, mul_assoc]; rw [zero_mul]]
  symm; dsimp only; rw [dzLinearMap_pow_mul k (Q.coeff l) ((dzLinearMap K)^[l] f), Finset.mul_sum]
  exact Finset.sum_nbij' (fun j ↦ j + l) (fun r ↦ r - l)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega)
    (fun r hr ↦ by rw [Finset.mem_filter, Finset.mem_range] at hr; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; omega) fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [show k + l - (j + l) = k - j by omega, ← Function.iterate_add_apply, mul_smul_comm,
        Nat.choose_symm (by omega)]

/-- Multiplicative compatibility of the action: $(P Q)(f) = P(Q(f))$. -/
@[simp, grind =]
theorem act_mul (P Q : FormalDiffOp K) (f : K⸨X⸩) : (P * Q).act f = P.act (Q.act f) := by
  ext n; obtain ⟨wP, hwP⟩ := P.exists_min_weight; obtain ⟨wQ, hwQ⟩ := Q.exists_min_weight
  let M_P : ℤ := n - f.order - min 0 wQ + 1
  obtain ⟨NP, hNP⟩ := P.weight_tendsto M_P; obtain ⟨NQ, hNQ⟩ := Q.weight_tendsto (M_P - wP)
  let B := NP + NQ + 1; have hwP' := hasMinWeight_truncOp B hwP
  have htailP := hasMinWeight_tailOp (N := B) (by omega) hNP
  have htailQ := hasMinWeight_tailOp (N := B) (by omega) hNQ
  have hf : ∀ m : ℤ, m < f.order → f.coeff m = 0 := fun _ hm ↦ coeff_eq_zero_of_lt_order hm
  have hLHS : ((P * Q).act f).coeff n = ((truncOp B P * truncOp B Q).act f).coeff n := by
    conv_lhs => rw [← truncOp_add_tailOp B P, right_distrib_op, act_add_op, HahnSeries.coeff_add]
    rw [act_eq_zero_of_min_weight (hasMinWeight_mul htailP hwQ) hf (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B Q, left_distrib_op, act_add_op, HahnSeries.coeff_add]
    rw [act_eq_zero_of_min_weight (hasMinWeight_mul hwP' htailQ) hf (by omega), add_zero]
  have hRHS : (P.act (Q.act f)).coeff n = ((truncOp B P).act ((truncOp B Q).act f)).coeff n := by
    conv_lhs => rw [← truncOp_add_tailOp B P, act_add_op, HahnSeries.coeff_add]
    rw [act_eq_zero_of_min_weight htailP
      (fun _ hm ↦ act_eq_zero_of_min_weight hwQ hf hm) (by omega), add_zero]
    conv_lhs => rw [← truncOp_add_tailOp B Q, act_add_op, act_add, HahnSeries.coeff_add]
    rw [act_eq_zero_of_min_weight hwP'
      (fun _ hm ↦ act_eq_zero_of_min_weight htailQ hf hm) (by omega), add_zero]
  rw [hLHS, hRHS, act_mul_bdd (B := B) (fun _ hk ↦ ite_eq_right (by omega))
    (fun _ hk ↦ ite_eq_right (by omega))]

/-- Representation of `FormalDiffOp K` as a $K$-algebra homomorphism into `Module.End K K⸨X⸩`. -/
noncomputable def toEndAlgHom : FormalDiffOp K →ₐ[K] Module.End K K⸨X⸩ where
  toFun P := ⟨⟨P.act, act_add P⟩, act_smul P⟩
  map_one' := LinearMap.ext act_one_op
  map_mul' P Q := LinearMap.ext (act_mul P Q)
  map_zero' := LinearMap.ext act_zero_op
  map_add' P Q := LinearMap.ext (act_add_op P Q)
  commutes' c := LinearMap.ext fun f ↦ by
    change (algebraMap K (FormalDiffOp K) c).act f = (algebraMap K (Module.End K K⸨X⸩) c) f
    rw [Algebra.algebraMap_eq_smul_one, act_smul_op, act_one_op, Module.algebraMap_end_apply]

/-- Evaluation of `toEndAlgHom P f` equals `P.act f`. -/
@[simp, grind =]
theorem toEndAlgHom_apply (P : FormalDiffOp K) (f : K⸨X⸩) : toEndAlgHom P f = P.act f := rfl

/-- Evaluating $P(z^j)$ for $j \in \mathbb{N}$:
$P(X^{-j}) = \sum_{k=0}^j (j)_k \, P_k \, X^{-(j - k)}$. -/
theorem act_single_neg_nat (P : FormalDiffOp K) (j : ℕ) :
    P.act (single (-(j : ℤ)) (1 : K)) =
      ∑ k ∈ Finset.range (j + 1),
        ((j.descFactorial k : ℕ) : K) • (P.coeff k * single (-((j - k : ℕ) : ℤ)) (1 : K)) := by
  ext n; obtain ⟨B, hB⟩ := exists_act_cutoff P (single (-(j : ℤ)) (1 : K)) n
  rw [hB (max B (j + 1)) (le_max_left _ _), HahnSeries.coeff_sum]; symm
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (le_max_right B (j + 1))) fun k _ hkj ↦ ?_)
  · rw [Finset.mem_range] at hk
    rw [dzLinearMap_iterate_single_neg_nat k j, ite_eq_left (by omega), mul_smul_comm,
      HahnSeries.coeff_smul]
  · rw [Finset.mem_range, not_lt] at hkj
    rw [dzLinearMap_iterate_single_neg_nat k j, ite_eq_right (by omega), mul_zero,
      HahnSeries.coeff_zero]

/-- Faithfulness on polynomial test functions $z^j = X^{-j}$ ($j \in \mathbb{N}$) in
characteristic zero: if $P(X^{-j}) = Q(X^{-j})$ for all $j \in \mathbb{N}$, then $P = Q$. -/
theorem ext_act_zPow [CharZero K] {P Q : FormalDiffOp K}
    (h : ∀ j : ℕ, P.act (single (-(j : ℤ)) (1 : K)) = Q.act (single (-(j : ℤ)) (1 : K))) :
    P = Q := by
  suffices hzero : ∀ R : FormalDiffOp K,
      (∀ j : ℕ, R.act (single (-(j : ℤ)) (1 : K)) = 0) → R = 0 by
    exact sub_eq_zero.mp (hzero (P - Q) fun j ↦ by
      rw [sub_eq_add_neg, act_add_op, show (-Q).act (single (-(j : ℤ)) (1 : K)) =
        -(Q.act (single (-(j : ℤ)) (1 : K))) by
          simpa using act_smul_op (-1 : K) Q (single (-(j : ℤ)) (1 : K)), h j, add_neg_cancel])
  intro R hR
  suffices hcoeff : ∀ j : ℕ, R.coeff j = 0 by ext j n; rw [hcoeff j, coeff_zero]
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hj := hR j; rw [act_single_neg_nat, Finset.sum_range_succ] at hj
    have htail : ∑ k ∈ Finset.range j,
        ((j.descFactorial k : ℕ) : K) • (R.coeff k * single (-((j - k : ℕ) : ℤ)) (1 : K)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [ih k hk, zero_mul, smul_zero]
    rw [htail, zero_add, Nat.descFactorial_self, Nat.sub_self, Nat.cast_zero, neg_zero,
      single_zero_one, mul_one] at hj
    ext n; have hjn := congrArg (fun f ↦ f.coeff n) hj
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_zero, smul_eq_mul, mul_eq_zero] at hjn
    exact hjn.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

/-- Faithfulness of `toEndAlgHom` in characteristic zero. -/
theorem toEndAlgHom_injective [CharZero K] : Function.Injective (toEndAlgHom (K := K)) :=
  fun _ _ h ↦ ext_act_zPow fun j ↦ by
    simpa only [toEndAlgHom_apply] using DFunLike.congr_fun h (single (-(j : ℤ)) (1 : K))

/-- Faithfulness extensionality on $K((X))$ in characteristic zero. -/
theorem ext_act [CharZero K] {P Q : FormalDiffOp K} (h : ∀ f : K⸨X⸩, P.act f = Q.act f) :
    P = Q :=
  ext_act_zPow fun _ ↦ h _

end Action

section DirectSumSplitting

variable (K)

/-- Holomorphic formal differential operators
$\mathcal{D}_+ = K[z]\llbracket \partial_z \rrbracket$. -/
noncomputable def holoSubalgebra : Subalgebra K (FormalDiffOp K) where
  carrier := {P | ∀ k : ℕ, P.coeff k ∈ polarCutoffSubmodule K K 1}
  mul_mem' {P Q} hP hQ r n hn := by
    obtain ⟨B, hB⟩ := exists_mul_cutoff P Q r n; rw [hB B le_rfl]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs
    · rw [HahnSeries.coeff_smul, mul_mem_polarCutoffSubmodule_one (hP k)
        (dzLinearMap_iterate_mem_polarCutoffSubmodule_one (hQ _) j) n hn, smul_zero]
    · rfl
  one_mem' k := by
    rw [coeff_one]
    split_ifs <;>
      [exact single_mem_polarCutoffSubmodule (by omega) (1 : K); exact Submodule.zero_mem _]
  add_mem' hP hQ k := Submodule.add_mem _ (hP k) (hQ k)
  zero_mem' _ := Submodule.zero_mem _
  algebraMap_mem' c k := by
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
    split_ifs <;>
      [exact Submodule.smul_mem _ c (single_mem_polarCutoffSubmodule (by omega) (1 : K)); simp]

/-- Polar formal differential operators
$\mathcal{D}_- = z^{-1}K\llbracket z^{-1}\rrbracket\llbracket \partial_z \rrbracket$. -/
def polarSubmodule : Submodule K (FormalDiffOp K) where
  carrier := {P | ∀ k : ℕ, P.coeff k ∈ TauCeti.LaurentSeries.lattice K K 1}
  add_mem' hP hQ k := Submodule.add_mem _ (hP k) (hQ k)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hP k := Submodule.smul_mem _ c (hP k)

variable {K}

/-- Membership characterization for `holoSubalgebra K`. -/
@[simp, grind =]
theorem mem_holoSubalgebra_iff {P : FormalDiffOp K} :
    P ∈ holoSubalgebra K ↔ ∀ k : ℕ, P.coeff k ∈ polarCutoffSubmodule K K 1 := Iff.rfl

/-- Membership characterization for `polarSubmodule K`. -/
@[simp, grind =]
theorem mem_polarSubmodule_iff {P : FormalDiffOp K} :
    P ∈ polarSubmodule K ↔ ∀ k : ℕ, P.coeff k ∈ TauCeti.LaurentSeries.lattice K K 1 := Iff.rfl

/-- Every $f \in P_1(K) = K[z]$ satisfies $\partial_z^k(f) = 0$ for
$k \ge (-f.\mathrm{order}).\mathrm{toNat} + 1$. -/
theorem exists_dzLinearMap_iterate_eq_zero_of_mem_polarCutoffSubmodule_one {f : K⸨X⸩}
    (hf : f ∈ polarCutoffSubmodule K K 1) :
    ∃ N : ℕ, ∀ k ≥ N, (dzLinearMap K)^[k] f = 0 := by
  refine ⟨(-f.order).toNat + 1, fun k hk ↦ ?_⟩; ext n; rw [HahnSeries.coeff_zero]
  rcases le_or_gt 1 n with hn | hn
  · exact dzLinearMap_iterate_mem_polarCutoffSubmodule_one hf k n hn
  · exact coeff_dzLinearMap_iterate_eq_zero (fun _ hm ↦ coeff_eq_zero_of_lt_order hm) k (by omega)

/-- Holomorphic projection $\Pi_+ : \mathcal{D} \to_K \mathcal{D}_+$ applying $\pi_{< 1}$
coefficientwise in $\partial_z$. -/
noncomputable def holoProj : FormalDiffOp K →ₗ[K] FormalDiffOp K where
  toFun P :=
    { coeff k := polarCutoffProj K 1 (P.coeff k)
      weight_tendsto M := by
        obtain ⟨N, hN⟩ := P.weight_tendsto M; refine ⟨N, fun k hk n hn ↦ ?_⟩
        rw [coeff_polarCutoffProj]; split_ifs <;> [exact hN k hk n hn; rfl] }
  map_add' P Q := by ext k : 2; rw [coeff_mk, coeff_add, map_add, coeff_add]
  map_smul' c P := by ext k : 2; rw [coeff_mk, coeff_smul, map_smul, coeff_smul, RingHom.id_apply]

/-- Polar projection $\Pi_- : \mathcal{D} \to_K \mathcal{D}_-$ applying $\pi_{\ge 1}$
coefficientwise in $\partial_z$. -/
noncomputable def polarOpProj : FormalDiffOp K →ₗ[K] FormalDiffOp K where
  toFun P :=
    { coeff k := tailCutoffProj K 1 (P.coeff k)
      weight_tendsto M := by
        obtain ⟨N, hN⟩ := P.weight_tendsto M; refine ⟨N, fun k hk n hn ↦ ?_⟩
        rw [coeff_tailCutoffProj]; split_ifs <;> [exact hN k hk n hn; rfl] }
  map_add' P Q := by ext k : 2; rw [coeff_mk, coeff_add, map_add, coeff_add]
  map_smul' c P := by ext k : 2; rw [coeff_mk, coeff_smul, map_smul, coeff_smul, RingHom.id_apply]

/-- Definitional coefficient formula for `holoProj`. -/
@[simp, grind =]
theorem coeff_holoProj (P : FormalDiffOp K) (k : ℕ) :
    (holoProj P).coeff k = polarCutoffProj K 1 (P.coeff k) := rfl

/-- Definitional coefficient formula for `polarOpProj`. -/
@[simp, grind =]
theorem coeff_polarOpProj (P : FormalDiffOp K) (k : ℕ) :
    (polarOpProj P).coeff k = tailCutoffProj K 1 (P.coeff k) := rfl

/-- Every value of `holoProj` belongs to `holoSubalgebra K`. -/
theorem holoProj_mem_holoSubalgebra (P : FormalDiffOp K) : holoProj P ∈ holoSubalgebra K :=
  fun k ↦ polarCutoffProj_mem_polarCutoffSubmodule K 1 (P.coeff k)

/-- Every value of `polarOpProj` belongs to `polarSubmodule K`. -/
theorem polarOpProj_mem_polarSubmodule (P : FormalDiffOp K) : polarOpProj P ∈ polarSubmodule K :=
  fun k ↦ tailCutoffProj_mem_lattice K 1 (P.coeff k)

/-- Additive decomposition $P = \Pi_+(P) + \Pi_-(P)$ in `FormalDiffOp K`. -/
theorem holoProj_add_polarOpProj (P : FormalDiffOp K) : holoProj P + polarOpProj P = P := by
  ext k : 2
  rw [coeff_add, coeff_holoProj, coeff_polarOpProj, polarCutoffProj_add_tailCutoffProj_apply]

/-- Direct-sum splitting $\mathcal{D} = \mathcal{D}_+ \oplus \mathcal{D}_-$. -/
theorem isCompl_holoSubalgebra_polarSubmodule :
    IsCompl (holoSubalgebra K).toSubmodule (polarSubmodule K) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro P ⟨hP1, hP2⟩; rw [Submodule.mem_bot]; ext k n
    rcases lt_or_ge n 1 with hn | hn <;>
      [exact TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice (hP2 k) hn; exact hP1 k n hn]
  · rw [eq_top_iff]; intro P _; rw [← holoProj_add_polarOpProj P]
    exact Submodule.add_mem_sup (holoProj_mem_holoSubalgebra P) (polarOpProj_mem_polarSubmodule P)

/-- Holomorphic operators preserve $P_1(K) = K[z]$. -/
theorem act_mem_polarCutoffSubmodule_one {P : FormalDiffOp K} {f : K⸨X⸩}
    (hP : P ∈ holoSubalgebra K) (hf : f ∈ polarCutoffSubmodule K K 1) :
    P.act f ∈ polarCutoffSubmodule K K 1 := fun n hn ↦ by
  obtain ⟨B, hB⟩ := exists_act_cutoff P f n; rw [hB B le_rfl]
  exact Finset.sum_eq_zero fun k _ ↦ mul_mem_polarCutoffSubmodule_one (hP k)
    (dzLinearMap_iterate_mem_polarCutoffSubmodule_one hf k) n hn

end DirectSumSplitting

section NontrivialWitnesses

/-- Non-commutativity witness in `FormalDiffOp ℚ`: $\partial_z z \neq z \partial_z$. -/
theorem dz_mul_z_ne_z_mul_dz_rat : (dz : FormalDiffOp ℚ) * z ≠ z * dz := by
  intro h; have h1 : ((dz : FormalDiffOp ℚ) * z - z * dz) = 0 := sub_eq_zero.mpr h
  rw [dz_mul_z_sub] at h1; exact one_ne_zero h1

/-- Positive membership witness for `holoSubalgebra ℚ`: $z \in \mathcal{D}_+$. -/
theorem z_mem_holoSubalgebra_rat : (z : FormalDiffOp ℚ) ∈ holoSubalgebra ℚ := fun k ↦ by
  rw [z_def, coeff_ofLaurent]
  split_ifs <;>
    [exact single_mem_polarCutoffSubmodule (by omega) (1 : ℚ); exact Submodule.zero_mem _]

/-- Negative membership witness for `holoSubalgebra ℚ`: $z^{-1} \notin \mathcal{D}_+$. -/
theorem zInv_not_mem_holoSubalgebra_rat : (zInv : FormalDiffOp ℚ) ∉ holoSubalgebra ℚ := by
  intro h; have h0 := h 0 1 le_rfl
  rw [zInv_def, coeff_ofLaurent, ite_eq_left rfl, coeff_single_same] at h0; exact one_ne_zero h0

end NontrivialWitnesses

end FormalDiffOp
end FormalDiffOpRing
end LaurentSeries
