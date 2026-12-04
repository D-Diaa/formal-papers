module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorBasis
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Recursive Adem Generation and Uniqueness on $\mathcal{A}(2)$ and $\mathcal{B}(2)$

This module formalizes the definition, dyadic Lucas-theorem Adem coefficient evaluations, recursive
$8$-operator block generation, and uniqueness of left $\mathcal{A}$-module extensions on the
$64$-dimensional sub-Hopf algebra
$\mathcal{A}(2) = \langle \mathrm{Sq}^1, \mathrm{Sq}^2, \mathrm{Sq}^4 \rangle$ of the mod-$2$
Steenrod algebra $\mathcal{A}$ and its $32$-dimensional quotient coalgebra
$\mathcal{B}(2) = \mathcal{A}(2)//E[Q_2]$. Using Lucas's theorem modulo $2$, the Adem relations for
$\mathrm{Sq}^1 \mathrm{Sq}^{2n}$, $\mathrm{Sq}^2 \mathrm{Sq}^{4n}$, and
$\mathrm{Sq}^4 \mathrm{Sq}^{8n}$ recursively generate each $8$-operator block
$\mathrm{Sq}^{8n}, \dots, \mathrm{Sq}^{8n+7}$ ($n \ge 1$) from $\mathrm{Sq}^{8n}$ and
$\mathrm{Sq}^1, \mathrm{Sq}^2, \mathrm{Sq}^4$, proving that any left $\mathcal{A}$-module
extension on $\mathcal{A}(2)$ or $\mathcal{B}(2)$ is uniquely determined by $\mathrm{Sq}^8$ and
$\mathrm{Sq}^{16}$, alongside zero-action non-tautology witnesses.

## Main declarations

- `AlgebraicTopology.IsAdemExtensionA2`, `AlgebraicTopology.IsAdemExtensionA2.sq_maps_subspaceA2`,
  `AlgebraicTopology.isAdemExtensionA2_iff_maps_subspaceA2`,
  `AlgebraicTopology.IsAdemExtensionB2`, `AlgebraicTopology.IsAdemExtensionB2.sq_maps_subspaceB2`,
  `AlgebraicTopology.isAdemExtensionB2_iff_maps_subspaceB2`: `Prop`-valued mixin classes and
  homogeneous degree-shift characterizations for left $\mathcal{A}$-module extensions of the Milnor
  action of $\mathcal{A}(2)$ on $\mathcal{A}(2)$ and $\mathcal{B}(2)$.
- `AlgebraicTopology.ademCoeff_one_two_mul`,
  `AlgebraicTopology.ademCoeff_two_four_mul_zero`, `AlgebraicTopology.ademCoeff_two_four_mul_one`,
  `AlgebraicTopology.ademCoeff_four_eight_mul_zero`,
  `AlgebraicTopology.ademCoeff_four_eight_mul_one`,
  `AlgebraicTopology.ademCoeff_four_eight_mul_two`: mod-$2$ dyadic Adem binomial evaluations.
- `AlgebraicTopology.ademBlockSq`, `AlgebraicTopology.ademBlockSqA2`,
  `AlgebraicTopology.ademGenerateSqA2`, `AlgebraicTopology.ademBlockSqB2`,
  `AlgebraicTopology.ademGenerateSqB2`, `AlgebraicTopology.IsAdemExtensionA2.eq_ademGenerateSqA2`,
  `AlgebraicTopology.IsAdemExtensionA2.ext_sq8_sq16`,
  `AlgebraicTopology.IsAdemExtensionB2.eq_ademGenerateSqB2`,
  `AlgebraicTopology.IsAdemExtensionB2.ext_sq8_sq16`,
  `AlgebraicTopology.IsAdemExtensionB2.ext_sq8_sq16_unit_top`: recursive Adem generation of
  $\mathrm{Sq}^0, \dots, \mathrm{Sq}^{23}$, uniqueness from $(\mathrm{Sq}^8, \mathrm{Sq}^{16})$, and
  scalar determination of $\mathrm{Sq}^{16}$ on $\mathcal{B}(2)$.
- `AlgebraicTopology.not_isAdemExtensionA2_zero`, `AlgebraicTopology.exists_not_isAdemExtensionA2`,
  `AlgebraicTopology.not_isAdemExtensionB2_zero`, `AlgebraicTopology.exists_not_isAdemExtensionB2`:
  non-tautology witnesses.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### 1. Left $\mathcal{A}$-module extensions on $\mathcal{A}(2)$ and $\mathcal{B}(2)$ -/

section AdemExtensionDefs

/-- Mixin predicate asserting that an operator family
`sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)` is a left $\mathcal{A}$-module extension of the
Milnor action of $\mathcal{A}(2)$ on $\mathcal{A}(2)$: each $s_k$ shifts topological degree by $+k$
on the Milnor basis, agrees with `AlgebraicTopology.milnorSqA2` for $k \le 7$, and satisfies the
mod-$2$ Adem relations for all $0 < a < 2b$. -/
class IsAdemExtensionA2 (sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)) : Prop where
  /-- Degree-shift vanishing of matrix entries: $s_k(e^{\mathcal{A}(2)}_r)(s) = 0$ whenever
  $\deg s \ne \deg r + k$. -/
  sq_deg : ∀ (k : ℕ) (r s : MilnorBasisA2), s.deg ≠ r.deg + k → sq k (basisA2 r) s = 0
  /-- Agreement with `AlgebraicTopology.milnorSqA2` in degree $k \le 7$. -/
  sq_milnor : ∀ k ≤ 7, sq k = milnorSqA2 k
  /-- Mod-$2$ Adem relation for all inadmissible pairs $0 < a < 2b$. -/
  sq_adem : ∀ a b : ℕ, 0 < a → a < 2 * b →
    sq a ∘ₗ sq b =
      ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)

/-- Axiomatic characterization of `AlgebraicTopology.IsAdemExtensionA2`. -/
@[grind =]
theorem isAdemExtensionA2_iff (sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)) :
    IsAdemExtensionA2 sq ↔
      (∀ (k : ℕ) (r s : MilnorBasisA2), s.deg ≠ r.deg + k → sq k (basisA2 r) s = 0) ∧
      (∀ k ≤ 7, sq k = milnorSqA2 k) ∧
      (∀ a b : ℕ, 0 < a → a < 2 * b →
        sq a ∘ₗ sq b =
          ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) :=
  ⟨fun h ↦ ⟨h.sq_deg, h.sq_milnor, h.sq_adem⟩,
    fun ⟨hdeg, hmil, hadem⟩ ↦ ⟨hdeg, hmil, hadem⟩⟩

/-- An $\mathbb{F}_2$-linear endomorphism $f$ of $\mathcal{A}(2)$ has vanishing matrix entries
$f(e^{\mathcal{A}(2)}_r)(s) = 0$ whenever $\deg s \ne \deg r + k$ if and only if $f$ maps every
homogeneous subspace `AlgebraicTopology.subspaceA2` of degree $d$ into degree $d + k$. -/
theorem apply_basisA2_eq_zero_iff_maps_subspaceA2
    (f : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) (k : ℕ) :
    (∀ r s : MilnorBasisA2, s.deg ≠ r.deg + k → f (basisA2 r) s = 0) ↔
      ∀ (d : ℕ) {x : SteenrodA2}, x ∈ subspaceA2 d → f x ∈ subspaceA2 (d + k) := by
  refine ⟨fun hdeg d x hx s hs ↦ ?_, fun hsub r s hne ↦ ?_⟩
  · rw [← sum_smul_basisVec x, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.deg = d
    · rw [map_smul, Pi.smul_apply, hdeg r s (by omega), smul_zero]
    · simp [(mem_subspaceA2_iff d x).mp hx r hr]
  · exact (mem_subspaceA2_iff (r.deg + k) (f (basisA2 r))).mp
      (hsub r.deg (basisA2_mem_subspaceA2 r)) s hne

/-- For any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$, the operator $s_k$ maps the
homogeneous subspace `AlgebraicTopology.subspaceA2` of degree $d$ into degree $d + k$. -/
theorem IsAdemExtensionA2.sq_maps_subspaceA2 {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) (k d : ℕ) {x : SteenrodA2} (hx : x ∈ subspaceA2 d) :
    sq k x ∈ subspaceA2 (d + k) :=
  (apply_basisA2_eq_zero_iff_maps_subspaceA2 (sq k) k).mp (hsq.sq_deg k) d hx

/-- Equivalence of `AlgebraicTopology.IsAdemExtensionA2` with homogeneous degree-shift preservation
on `AlgebraicTopology.subspaceA2`, Milnor agreement for $k \le 7$, and the Adem relations for
$0 < a < 2b$. -/
theorem isAdemExtensionA2_iff_maps_subspaceA2 (sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)) :
    IsAdemExtensionA2 sq ↔
      (∀ (k d : ℕ) {x : SteenrodA2}, x ∈ subspaceA2 d → sq k x ∈ subspaceA2 (d + k)) ∧
      (∀ k ≤ 7, sq k = milnorSqA2 k) ∧
      (∀ a b : ℕ, 0 < a → a < 2 * b →
        sq a ∘ₗ sq b =
          ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) := by
  rw [isAdemExtensionA2_iff]
  exact and_congr_left' (forall_congr' fun k ↦
    apply_basisA2_eq_zero_iff_maps_subspaceA2 (sq k) k)

/-- For any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$, the degree-$0$ operator $s_0$
is the identity map. -/
theorem IsAdemExtensionA2.sq_zero {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) : sq 0 = LinearMap.id := by
  rw [hsq.sq_milnor 0 (by omega), milnorSqA2_zero]

/-- For any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$, the operator $s_k$ vanishes for
all $k \ge 24$. -/
theorem IsAdemExtensionA2.sq_eq_zero_of_ge_twenty_four
    {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) {k : ℕ} (hk : 24 ≤ k) : sq k = 0 := by
  refine linearMap_ext_basisVec fun r _ ↦ ?_
  ext s
  have := MilnorBasisA2.deg_le_twenty_three s
  exact hsq.sq_deg k r s (by omega)

/-- Mixin predicate asserting that an operator family
`sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)` is a left $\mathcal{A}$-module extension of the
Milnor action of $\mathcal{A}(2)$ on $\mathcal{B}(2) = \mathcal{A}(2)//E[Q_2]$: each $s_k$ shifts
topological degree by $+k$ on the Milnor basis, agrees with `AlgebraicTopology.milnorSqB2` for
$k \le 7$, and satisfies the mod-$2$ Adem relations for all $0 < a < 2b$. -/
class IsAdemExtensionB2 (sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)) : Prop where
  /-- Degree-shift vanishing of matrix entries: $s_k(e^{\mathcal{B}(2)}_r)(s) = 0$ whenever
  $\deg s \ne \deg r + k$. -/
  sq_deg : ∀ (k : ℕ) (r s : MilnorBasisB2), s.deg ≠ r.deg + k → sq k (basisB2 r) s = 0
  /-- Agreement with `AlgebraicTopology.milnorSqB2` in degree $k \le 7$. -/
  sq_milnor : ∀ k ≤ 7, sq k = milnorSqB2 k
  /-- Mod-$2$ Adem relation for all inadmissible pairs $0 < a < 2b$. -/
  sq_adem : ∀ a b : ℕ, 0 < a → a < 2 * b →
    sq a ∘ₗ sq b =
      ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)

/-- Axiomatic characterization of `AlgebraicTopology.IsAdemExtensionB2`. -/
@[grind =]
theorem isAdemExtensionB2_iff (sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)) :
    IsAdemExtensionB2 sq ↔
      (∀ (k : ℕ) (r s : MilnorBasisB2), s.deg ≠ r.deg + k → sq k (basisB2 r) s = 0) ∧
      (∀ k ≤ 7, sq k = milnorSqB2 k) ∧
      (∀ a b : ℕ, 0 < a → a < 2 * b →
        sq a ∘ₗ sq b =
          ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) :=
  ⟨fun h ↦ ⟨h.sq_deg, h.sq_milnor, h.sq_adem⟩,
    fun ⟨hdeg, hmil, hadem⟩ ↦ ⟨hdeg, hmil, hadem⟩⟩

/-- An $\mathbb{F}_2$-linear endomorphism $f$ of $\mathcal{B}(2)$ has vanishing matrix entries
$f(e^{\mathcal{B}(2)}_r)(s) = 0$ whenever $\deg s \ne \deg r + k$ if and only if $f$ maps every
homogeneous subspace `AlgebraicTopology.subspaceB2` of degree $d$ into degree $d + k$. -/
theorem apply_basisB2_eq_zero_iff_maps_subspaceB2
    (f : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) (k : ℕ) :
    (∀ r s : MilnorBasisB2, s.deg ≠ r.deg + k → f (basisB2 r) s = 0) ↔
      ∀ (d : ℕ) {x : SteenrodB2}, x ∈ subspaceB2 d → f x ∈ subspaceB2 (d + k) := by
  refine ⟨fun hdeg d x hx s hs ↦ ?_, fun hsub r s hne ↦ ?_⟩
  · rw [← sum_smul_basisVec x, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.deg = d
    · rw [map_smul, Pi.smul_apply, hdeg r s (by omega), smul_zero]
    · simp [(mem_subspaceB2_iff d x).mp hx r hr]
  · exact (mem_subspaceB2_iff (r.deg + k) (f (basisB2 r))).mp
      (hsub r.deg (basisB2_mem_subspaceB2 r)) s hne

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$, the operator $s_k$ maps the
homogeneous subspace `AlgebraicTopology.subspaceB2` of degree $d$ into degree $d + k$. -/
theorem IsAdemExtensionB2.sq_maps_subspaceB2 {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) (k d : ℕ) {x : SteenrodB2} (hx : x ∈ subspaceB2 d) :
    sq k x ∈ subspaceB2 (d + k) :=
  (apply_basisB2_eq_zero_iff_maps_subspaceB2 (sq k) k).mp (hsq.sq_deg k) d hx

/-- Equivalence of `AlgebraicTopology.IsAdemExtensionB2` with homogeneous degree-shift preservation
on `AlgebraicTopology.subspaceB2`, Milnor agreement for $k \le 7$, and the Adem relations for
$0 < a < 2b$. -/
theorem isAdemExtensionB2_iff_maps_subspaceB2 (sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)) :
    IsAdemExtensionB2 sq ↔
      (∀ (k d : ℕ) {x : SteenrodB2}, x ∈ subspaceB2 d → sq k x ∈ subspaceB2 (d + k)) ∧
      (∀ k ≤ 7, sq k = milnorSqB2 k) ∧
      (∀ a b : ℕ, 0 < a → a < 2 * b →
        sq a ∘ₗ sq b =
          ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) := by
  rw [isAdemExtensionB2_iff]
  exact and_congr_left' (forall_congr' fun k ↦
    apply_basisB2_eq_zero_iff_maps_subspaceB2 (sq k) k)

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$, the degree-$0$ operator $s_0$
is the identity map. -/
theorem IsAdemExtensionB2.sq_zero {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) : sq 0 = LinearMap.id := by
  rw [hsq.sq_milnor 0 (by omega), milnorSqB2_zero]

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$, the operator $s_k$ vanishes for
all $k \ge 17$. -/
theorem IsAdemExtensionB2.sq_eq_zero_of_ge_seventeen
    {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) {k : ℕ} (hk : 17 ≤ k) : sq k = 0 := by
  refine linearMap_ext_basisVec fun r _ ↦ ?_
  ext s
  have := MilnorBasisB2.deg_le_sixteen s
  exact hsq.sq_deg k r s (by omega)

end AdemExtensionDefs

/-! ### 2. Mod-$2$ dyadic Adem coefficients and recursive Adem generation -/

section AdemRecursiveGeneration

private lemma choose_mod_two_step (n k : ℕ) :
    n.choose k % 2 = (n % 2).choose (k % 2) * (n / 2).choose (k / 2) % 2 :=
  Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

/-- For every $n \ge 1$, $c_{\mathrm{Adem}}(1, 2n, 0) = 1$. -/
theorem ademCoeff_one_two_mul {n : ℕ} (hn : 1 ≤ n) : ademCoeff 1 (2 * n) 0 = 1 := by
  rw [ademCoeff_eq_one_iff]
  simp only [Nat.sub_zero, mul_zero, Nat.choose_one_right]
  omega

/-- For every $n \ge 1$, $c_{\mathrm{Adem}}(2, 4n, 0) = 1$. -/
theorem ademCoeff_two_four_mul_zero {n : ℕ} (hn : 1 ≤ n) : ademCoeff 2 (4 * n) 0 = 1 := by
  rw [ademCoeff_eq_one_iff]
  simp only [Nat.sub_zero, mul_zero]
  rw [choose_mod_two_step, (by omega : (4 * n - 1) % 2 = 1),
    (by omega : (4 * n - 1) / 2 = 2 * n - 1)]
  simp only [Nat.mod_self, Nat.choose_zero_right, Nat.div_self (by decide : 0 < 2), one_mul,
    Nat.choose_one_right]
  omega

/-- For every $n \in \mathbb{N}$, $c_{\mathrm{Adem}}(2, 4n, 1) = 1$. -/
theorem ademCoeff_two_four_mul_one (n : ℕ) : ademCoeff 2 (4 * n) 1 = 1 :=
  ademCoeff_two_mul_left (4 * n) 1

/-- For every $n \ge 1$, $c_{\mathrm{Adem}}(4, 8n, 0) = 1$. -/
theorem ademCoeff_four_eight_mul_zero {n : ℕ} (hn : 1 ≤ n) : ademCoeff 4 (8 * n) 0 = 1 := by
  rw [ademCoeff_eq_one_iff]
  simp only [Nat.sub_zero, mul_zero]
  rw [choose_mod_two_step, (by omega : (8 * n - 1) % 2 = 1),
    (by omega : (8 * n - 1) / 2 = 4 * n - 1),
    (by decide : Nat.choose 1 (4 % 2) = 1), (by decide : 4 / 2 = 2), one_mul]
  simpa using (ademCoeff_eq_one_iff 2 (4 * n) 0).mp (ademCoeff_two_four_mul_zero hn)

/-- For every $n \ge 1$, $c_{\mathrm{Adem}}(4, 8n, 1) = 1$. -/
theorem ademCoeff_four_eight_mul_one {n : ℕ} (hn : 1 ≤ n) : ademCoeff 4 (8 * n) 1 = 1 := by
  rw [ademCoeff_eq_one_iff, (by omega : 8 * n - 1 - 1 = 8 * n - 2), (rfl : 4 - 2 * 1 = 2),
    choose_mod_two_step, (by omega : (8 * n - 2) % 2 = 0), (by omega : (8 * n - 2) / 2 = 4 * n - 1)]
  simp only [Nat.mod_self, Nat.choose_zero_right, Nat.div_self (by decide : 0 < 2), one_mul,
    Nat.choose_one_right]
  omega

/-- For every $n \in \mathbb{N}$, $c_{\mathrm{Adem}}(4, 8n, 2) = 1$. -/
theorem ademCoeff_four_eight_mul_two (n : ℕ) : ademCoeff 4 (8 * n) 2 = 1 :=
  ademCoeff_two_mul_left (8 * n) 2

private lemma linearMap_add_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V →ₗ[ZMod 2] V) : g + g = 0 := by
  calc g + g = ((1 : ZMod 2) + 1) • g := by rw [add_smul, one_smul]
    _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]

/-- Abstract Adem recursion $s_{2n+1} = s_1 \circ s_{2n}$ over $\mathbb{F}_2$ for $n \ge 1$. -/
theorem adem_sq_two_mul_add_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (had : ∀ a b, 0 < a → a < 2 * b →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j))
    {n : ℕ} (hn : 1 ≤ n) : sq (2 * n + 1) = sq 1 ∘ₗ sq (2 * n) := by
  have h := had 1 (2 * n) (by omega) (by omega)
  rw [(rfl : 1 / 2 + 1 = 1), Finset.sum_range_one, ademCoeff_one_two_mul hn, one_smul,
    Nat.sub_zero, hz, LinearMap.comp_id, Nat.add_comm 1 (2 * n)] at h
  exact h.symm

/-- Abstract Adem recursion $s_{4n+2} = s_2 \circ s_{4n} + s_{4n+1} \circ s_1$ over $\mathbb{F}_2$
for $n \ge 1$. -/
theorem adem_sq_four_mul_add_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (had : ∀ a b, 0 < a → a < 2 * b →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j))
    {n : ℕ} (hn : 1 ≤ n) : sq (4 * n + 2) = sq 2 ∘ₗ sq (4 * n) + sq (4 * n + 1) ∘ₗ sq 1 := by
  have h := had 2 (4 * n) (by omega) (by omega)
  rw [(rfl : 2 / 2 + 1 = 2), Finset.sum_range_succ, Finset.sum_range_one,
    ademCoeff_two_four_mul_zero hn, ademCoeff_two_four_mul_one n, one_smul, one_smul, Nat.sub_zero,
    hz, LinearMap.comp_id, Nat.add_comm 2 (4 * n), (by omega : 4 * n + 2 - 1 = 4 * n + 1)] at h
  set B := sq (4 * n + 1) ∘ₗ sq 1
  calc sq (4 * n + 2) = (sq (4 * n + 2) + B) + B := by
        rw [add_assoc, linearMap_add_self_zmod2 B, add_zero]
    _ = sq 2 ∘ₗ sq (4 * n) + B := by rw [← h]

/-- Abstract Adem recursion $s_{8n+4} = s_4 \circ s_{8n} + s_{8n+3} \circ s_1 + s_{8n+2} \circ s_2$
over $\mathbb{F}_2$ for $n \ge 1$. -/
theorem adem_sq_eight_mul_add_four {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (had : ∀ a b, 0 < a → a < 2 * b →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j))
    {n : ℕ} (hn : 1 ≤ n) :
    sq (8 * n + 4) = sq 4 ∘ₗ sq (8 * n) + sq (8 * n + 3) ∘ₗ sq 1 + sq (8 * n + 2) ∘ₗ sq 2 := by
  have h := had 4 (8 * n) (by omega) (by omega)
  rw [(rfl : 4 / 2 + 1 = 3), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ademCoeff_four_eight_mul_zero hn, ademCoeff_four_eight_mul_one hn,
    ademCoeff_four_eight_mul_two n, one_smul, one_smul, one_smul, Nat.sub_zero, hz,
    LinearMap.comp_id, Nat.add_comm 4 (8 * n), (by omega : 8 * n + 4 - 1 = 8 * n + 3),
    (by omega : 8 * n + 4 - 2 = 8 * n + 2)] at h
  set A := sq (8 * n + 4); set B := sq (8 * n + 3) ∘ₗ sq 1; set C := sq (8 * n + 2) ∘ₗ sq 2
  calc A = A + (B + B) + (C + C) := by
        rw [linearMap_add_self_zmod2 B, linearMap_add_self_zmod2 C, add_zero, add_zero]
    _ = (A + B + C) + B + C := by abel
    _ = sq 4 ∘ₗ sq (8 * n) + B + C := by rw [← h]

/-- In any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$, $s_{2n+1} = s_1 \circ s_{2n}$
for $n \ge 1$. -/
theorem IsAdemExtensionA2.sq_two_mul_add_one {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (2 * n + 1) = sq 1 ∘ₗ sq (2 * n) :=
  adem_sq_two_mul_add_one hsq.sq_zero hsq.sq_adem hn

/-- In any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$,
$s_{4n+2} = s_2 \circ s_{4n} + s_{4n+1} \circ s_1$ for $n \ge 1$. -/
theorem IsAdemExtensionA2.sq_four_mul_add_two {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (4 * n + 2) = sq 2 ∘ₗ sq (4 * n) + sq (4 * n + 1) ∘ₗ sq 1 :=
  adem_sq_four_mul_add_two hsq.sq_zero hsq.sq_adem hn

/-- In any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$,
$s_{8n+4} = s_4 \circ s_{8n} + s_{8n+3} \circ s_1 + s_{8n+2} \circ s_2$ for $n \ge 1$. -/
theorem IsAdemExtensionA2.sq_eight_mul_add_four {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (8 * n + 4) =
      sq 4 ∘ₗ sq (8 * n) + sq (8 * n + 3) ∘ₗ sq 1 + sq (8 * n + 2) ∘ₗ sq 2 :=
  adem_sq_eight_mul_add_four hsq.sq_zero hsq.sq_adem hn

/-- In any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$, $s_{2n+1} = s_1 \circ s_{2n}$
for $n \ge 1$. -/
theorem IsAdemExtensionB2.sq_two_mul_add_one {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (2 * n + 1) = sq 1 ∘ₗ sq (2 * n) :=
  adem_sq_two_mul_add_one hsq.sq_zero hsq.sq_adem hn

/-- In any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$,
$s_{4n+2} = s_2 \circ s_{4n} + s_{4n+1} \circ s_1$ for $n \ge 1$. -/
theorem IsAdemExtensionB2.sq_four_mul_add_two {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (4 * n + 2) = sq 2 ∘ₗ sq (4 * n) + sq (4 * n + 1) ∘ₗ sq 1 :=
  adem_sq_four_mul_add_two hsq.sq_zero hsq.sq_adem hn

/-- In any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$,
$s_{8n+4} = s_4 \circ s_{8n} + s_{8n+3} \circ s_1 + s_{8n+2} \circ s_2$ for $n \ge 1$. -/
theorem IsAdemExtensionB2.sq_eight_mul_add_four {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) {n : ℕ} (hn : 1 ≤ n) :
    sq (8 * n + 4) =
      sq 4 ∘ₗ sq (8 * n) + sq (8 * n + 3) ∘ₗ sq 1 + sq (8 * n + 2) ∘ₗ sq 2 :=
  adem_sq_eight_mul_add_four hsq.sq_zero hsq.sq_adem hn

/-- The $8$-operator block $s_{8n}, \dots, s_{8n+7}$ on $V$ recursively generated from $s_{8n}$ and
$s_1, s_2, s_4$ via Adem relations. -/
def ademBlockSq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s₁ s₂ s₄ sq₀ : V →ₗ[ZMod 2] V) : ℕ → (V →ₗ[ZMod 2] V) :=
  let sq₁ := s₁ ∘ₗ sq₀
  let sq₂ := s₂ ∘ₗ sq₀ + sq₁ ∘ₗ s₁
  let sq₃ := s₁ ∘ₗ sq₂
  let sq₄ := s₄ ∘ₗ sq₀ + sq₃ ∘ₗ s₁ + sq₂ ∘ₗ s₂
  let sq₅ := s₁ ∘ₗ sq₄
  let sq₆ := s₂ ∘ₗ sq₄ + sq₅ ∘ₗ s₁
  let sq₇ := s₁ ∘ₗ sq₆
  fun j ↦ match j with
  | 0 => sq₀ | 1 => sq₁ | 2 => sq₂ | 3 => sq₃ | 4 => sq₄ | 5 => sq₅ | 6 => sq₆ | 7 => sq₇ | _ => 0

/-- Definitional unfolding of `AlgebraicTopology.ademBlockSq`. -/
theorem ademBlockSq_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s₁ s₂ s₄ sq₀ : V →ₗ[ZMod 2] V) (j : ℕ) :
    ademBlockSq s₁ s₂ s₄ sq₀ j =
      let sq₁ := s₁ ∘ₗ sq₀
      let sq₂ := s₂ ∘ₗ sq₀ + sq₁ ∘ₗ s₁
      let sq₃ := s₁ ∘ₗ sq₂
      let sq₄ := s₄ ∘ₗ sq₀ + sq₃ ∘ₗ s₁ + sq₂ ∘ₗ s₂
      let sq₅ := s₁ ∘ₗ sq₄
      let sq₆ := s₂ ∘ₗ sq₄ + sq₅ ∘ₗ s₁
      let sq₇ := s₁ ∘ₗ sq₆
      match j with
      | 0 => sq₀ | 1 => sq₁ | 2 => sq₂ | 3 => sq₃ | 4 => sq₄ | 5 => sq₅ | 6 => sq₆ | 7 => sq₇
      | _ => 0 := rfl

/-- Base evaluation of `AlgebraicTopology.ademBlockSq` at $j = 0$. -/
@[simp, grind =]
theorem ademBlockSq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s₁ s₂ s₄ sq₀ : V →ₗ[ZMod 2] V) :
    ademBlockSq s₁ s₂ s₄ sq₀ 0 = sq₀ := rfl

/-- First recursive step of `AlgebraicTopology.ademBlockSq` at $j = 1$. -/
@[simp, grind =]
theorem ademBlockSq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s₁ s₂ s₄ sq₀ : V →ₗ[ZMod 2] V) :
    ademBlockSq s₁ s₂ s₄ sq₀ 1 = s₁ ∘ₗ sq₀ := rfl

/-- The $8$-operator block $s_{8n}, \dots, s_{8n+7}$ on $\mathcal{A}(2)$ recursively generated from
$s_{8n}$ and `milnorSqA2` at degrees $1, 2, 4$. -/
def ademBlockSqA2 (sq₀ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) :
    ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2) :=
  ademBlockSq (milnorSqA2 1) (milnorSqA2 2) (milnorSqA2 4) sq₀

/-- Definitional unfolding of `AlgebraicTopology.ademBlockSqA2`. -/
theorem ademBlockSqA2_def (sq₀ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) :
    ademBlockSqA2 sq₀ = ademBlockSq (milnorSqA2 1) (milnorSqA2 2) (milnorSqA2 4) sq₀ := rfl

/-- Base evaluation of `AlgebraicTopology.ademBlockSqA2` at $j = 0$. -/
@[simp, grind =]
theorem ademBlockSqA2_zero (sq₀ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) :
    ademBlockSqA2 sq₀ 0 = sq₀ := rfl

/-- First recursive step of `AlgebraicTopology.ademBlockSqA2` at $j = 1$. -/
@[simp, grind =]
theorem ademBlockSqA2_one (sq₀ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) :
    ademBlockSqA2 sq₀ 1 = milnorSqA2 1 ∘ₗ sq₀ := rfl

/-- Recursive Adem generator for all Steenrod squares $s_k$ on $\mathcal{A}(2)$ from $s_8$ and
$s_{16}$. -/
def ademGenerateSqA2 (sq₈ sq₁₆ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) (k : ℕ) :
    SteenrodA2 →ₗ[ZMod 2] SteenrodA2 :=
  if k < 8 then milnorSqA2 k else if k < 16 then ademBlockSqA2 sq₈ (k - 8)
  else if k < 24 then ademBlockSqA2 sq₁₆ (k - 16) else 0

/-- Definitional unfolding of `AlgebraicTopology.ademGenerateSqA2`. -/
theorem ademGenerateSqA2_def (sq₈ sq₁₆ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) (k : ℕ) :
    ademGenerateSqA2 sq₈ sq₁₆ k =
      if k < 8 then milnorSqA2 k else if k < 16 then ademBlockSqA2 sq₈ (k - 8)
      else if k < 24 then ademBlockSqA2 sq₁₆ (k - 16) else 0 := rfl

/-- For $k < 8$, `AlgebraicTopology.ademGenerateSqA2` coincides with `milnorSqA2 k`. -/
@[simp, grind =]
theorem ademGenerateSqA2_of_lt_eight (sq₈ sq₁₆ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) {k : ℕ}
    (hk : k < 8) : ademGenerateSqA2 sq₈ sq₁₆ k = milnorSqA2 k := by
  simp [ademGenerateSqA2, hk]

/-- For $k \ge 24$, `AlgebraicTopology.ademGenerateSqA2` vanishes. -/
@[simp, grind =]
theorem ademGenerateSqA2_of_ge_twenty_four (sq₈ sq₁₆ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2) {k : ℕ}
    (hk : 24 ≤ k) : ademGenerateSqA2 sq₈ sq₁₆ k = 0 := by
  have h8 : ¬ k < 8 := by omega
  have h16 : ¬ k < 16 := by omega
  have h24 : ¬ k < 24 := by omega
  simp [ademGenerateSqA2, h8, h16, h24]

/-- The $8$-operator block $s_{8n}, \dots, s_{8n+7}$ on $\mathcal{B}(2)$ recursively generated from
$s_{8n}$ and `milnorSqB2` at degrees $1, 2, 4$. -/
def ademBlockSqB2 (sq₀ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :=
  ademBlockSq (milnorSqB2 1) (milnorSqB2 2) (milnorSqB2 4) sq₀

/-- Definitional unfolding of `AlgebraicTopology.ademBlockSqB2`. -/
theorem ademBlockSqB2_def (sq₀ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    ademBlockSqB2 sq₀ = ademBlockSq (milnorSqB2 1) (milnorSqB2 2) (milnorSqB2 4) sq₀ := rfl

/-- Base evaluation of `AlgebraicTopology.ademBlockSqB2` at $j = 0$. -/
@[simp, grind =]
theorem ademBlockSqB2_zero (sq₀ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    ademBlockSqB2 sq₀ 0 = sq₀ := rfl

/-- First recursive step of `AlgebraicTopology.ademBlockSqB2` at $j = 1$. -/
@[simp, grind =]
theorem ademBlockSqB2_one (sq₀ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    ademBlockSqB2 sq₀ 1 = milnorSqB2 1 ∘ₗ sq₀ := rfl

/-- Recursive Adem generator for all Steenrod squares $s_k$ on $\mathcal{B}(2)$ from $s_8$ and
$s_{16}$. -/
def ademGenerateSqB2 (sq₈ sq₁₆ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) (k : ℕ) :
    SteenrodB2 →ₗ[ZMod 2] SteenrodB2 :=
  if k < 8 then milnorSqB2 k else if k < 16 then ademBlockSqB2 sq₈ (k - 8)
  else if k < 24 then ademBlockSqB2 sq₁₆ (k - 16) else 0

/-- Definitional unfolding of `AlgebraicTopology.ademGenerateSqB2`. -/
theorem ademGenerateSqB2_def (sq₈ sq₁₆ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) (k : ℕ) :
    ademGenerateSqB2 sq₈ sq₁₆ k =
      if k < 8 then milnorSqB2 k else if k < 16 then ademBlockSqB2 sq₈ (k - 8)
      else if k < 24 then ademBlockSqB2 sq₁₆ (k - 16) else 0 := rfl

/-- For $k < 8$, `AlgebraicTopology.ademGenerateSqB2` coincides with `milnorSqB2 k`. -/
@[simp, grind =]
theorem ademGenerateSqB2_of_lt_eight (sq₈ sq₁₆ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) {k : ℕ}
    (hk : k < 8) : ademGenerateSqB2 sq₈ sq₁₆ k = milnorSqB2 k := by
  simp [ademGenerateSqB2, hk]

/-- For $k \ge 24$, `AlgebraicTopology.ademGenerateSqB2` vanishes. -/
@[simp, grind =]
theorem ademGenerateSqB2_of_ge_twenty_four (sq₈ sq₁₆ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) {k : ℕ}
    (hk : 24 ≤ k) : ademGenerateSqB2 sq₈ sq₁₆ k = 0 := by
  have h8 : ¬ k < 8 := by omega
  have h16 : ¬ k < 16 := by omega
  have h24 : ¬ k < 24 := by omega
  simp [ademGenerateSqB2, h8, h16, h24]

/-- Every operator $s_{8n+j}$ ($0 \le j \le 7$, $n \ge 1$) equals `AlgebraicTopology.ademBlockSq`
applied to $s_{8n}$. -/
theorem adem_sq_eight_mul_add_eq_ademBlockSq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} {msq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (hm : ∀ k ≤ 7, sq k = msq k)
    (had : ∀ a b, 0 < a → a < 2 * b →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j))
    {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < 8) :
    sq (8 * n + j) = ademBlockSq (msq 1) (msq 2) (msq 4) (sq (8 * n)) j := by
  have h1 := hm 1 (by omega); have h2 := hm 2 (by omega); have h4 := hm 4 (by omega)
  have s1 : sq (8 * n + 1) = msq 1 ∘ₗ sq (8 * n) := by
    have := adem_sq_two_mul_add_one hz had (n := 4 * n) (by omega)
    rwa [(by omega : 2 * (4 * n) = 8 * n), h1] at this
  have s2 : sq (8 * n + 2) = msq 2 ∘ₗ sq (8 * n) + sq (8 * n + 1) ∘ₗ msq 1 := by
    have := adem_sq_four_mul_add_two hz had (n := 2 * n) (by omega)
    rwa [(by omega : 4 * (2 * n) = 8 * n), h2, h1] at this
  have s3 : sq (8 * n + 3) = msq 1 ∘ₗ sq (8 * n + 2) := by
    have := adem_sq_two_mul_add_one hz had (n := 4 * n + 1) (by omega)
    rwa [(by omega : 2 * (4 * n + 1) + 1 = 8 * n + 3),
      (by omega : 2 * (4 * n + 1) = 8 * n + 2), h1] at this
  have s4 : sq (8 * n + 4) =
      msq 4 ∘ₗ sq (8 * n) + sq (8 * n + 3) ∘ₗ msq 1 + sq (8 * n + 2) ∘ₗ msq 2 := by
    have := adem_sq_eight_mul_add_four hz had hn; rwa [h4, h1, h2] at this
  have s5 : sq (8 * n + 5) = msq 1 ∘ₗ sq (8 * n + 4) := by
    have := adem_sq_two_mul_add_one hz had (n := 4 * n + 2) (by omega)
    rwa [(by omega : 2 * (4 * n + 2) + 1 = 8 * n + 5),
      (by omega : 2 * (4 * n + 2) = 8 * n + 4), h1] at this
  have s6 : sq (8 * n + 6) = msq 2 ∘ₗ sq (8 * n + 4) + sq (8 * n + 5) ∘ₗ msq 1 := by
    have := adem_sq_four_mul_add_two hz had (n := 2 * n + 1) (by omega)
    rwa [(by omega : 4 * (2 * n + 1) + 2 = 8 * n + 6),
      (by omega : 4 * (2 * n + 1) = 8 * n + 4), (by omega : 8 * n + 4 + 1 = 8 * n + 5),
      h2, h1] at this
  have s7 : sq (8 * n + 7) = msq 1 ∘ₗ sq (8 * n + 6) := by
    have := adem_sq_two_mul_add_one hz had (n := 4 * n + 3) (by omega)
    rwa [(by omega : 2 * (4 * n + 3) + 1 = 8 * n + 7),
      (by omega : 2 * (4 * n + 3) = 8 * n + 6), h1] at this
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ademBlockSq, s1, s2, s3, s4, s5, s6, s7]

private theorem ademGenerateSq_block_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} {msq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (hm : ∀ k ≤ 7, sq k = msq k)
    (had : ∀ a b, 0 < a → a < 2 * b →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j))
    (k n : ℕ) (hn : 1 ≤ n) (hk_ge : 8 * n ≤ k) (hk_lt : k < 8 * n + 8) :
    sq k = ademBlockSq (msq 1) (msq 2) (msq 4) (sq (8 * n)) (k - 8 * n) := by
  conv_lhs => rw [(by omega : k = 8 * n + (k - 8 * n))]
  exact adem_sq_eight_mul_add_eq_ademBlockSq hz hm had hn (by omega)

end AdemRecursiveGeneration

/-! ### 3. Uniqueness from $(\mathrm{Sq}^8, \mathrm{Sq}^{16})$ and non-tautology witnesses -/

section AdemUniqueness

/-- Any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$ coincides with
`AlgebraicTopology.ademGenerateSqA2` applied to $s_8$ and $s_{16}$. -/
theorem IsAdemExtensionA2.eq_ademGenerateSqA2 {sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (hsq : IsAdemExtensionA2 sq) (k : ℕ) : sq k = ademGenerateSqA2 (sq 8) (sq 16) k := by
  rw [ademGenerateSqA2_def, ademBlockSqA2_def, ademBlockSqA2_def]
  split_ifs with h8 h16 h24
  · exact hsq.sq_milnor k (by omega)
  · exact ademGenerateSq_block_eq hsq.sq_zero hsq.sq_milnor hsq.sq_adem k 1 (by omega)
      (by omega) (by omega)
  · exact ademGenerateSq_block_eq hsq.sq_zero hsq.sq_milnor hsq.sq_adem k 2 (by omega)
      (by omega) (by omega)
  · exact hsq.sq_eq_zero_of_ge_twenty_four (by omega)

/-- Any left $\mathcal{A}$-module extension on $\mathcal{A}(2)$ is uniquely determined by $s_8$ and
$s_{16}$. -/
theorem IsAdemExtensionA2.ext_sq8_sq16 {sq₁ sq₂ : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)}
    (h₁ : IsAdemExtensionA2 sq₁) (h₂ : IsAdemExtensionA2 sq₂)
    (h8 : sq₁ 8 = sq₂ 8) (h16 : sq₁ 16 = sq₂ 16) : sq₁ = sq₂ := by
  funext k
  rw [h₁.eq_ademGenerateSqA2 k, h₂.eq_ademGenerateSqA2 k, h8, h16]

/-- Any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$ coincides with
`AlgebraicTopology.ademGenerateSqB2` applied to $s_8$ and $s_{16}$. -/
theorem IsAdemExtensionB2.eq_ademGenerateSqB2 {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (hsq : IsAdemExtensionB2 sq) (k : ℕ) : sq k = ademGenerateSqB2 (sq 8) (sq 16) k := by
  rw [ademGenerateSqB2_def, ademBlockSqB2_def, ademBlockSqB2_def]
  split_ifs with h8 h16 h24
  · exact hsq.sq_milnor k (by omega)
  · exact ademGenerateSq_block_eq hsq.sq_zero hsq.sq_milnor hsq.sq_adem k 1 (by omega)
      (by omega) (by omega)
  · exact ademGenerateSq_block_eq hsq.sq_zero hsq.sq_milnor hsq.sq_adem k 2 (by omega)
      (by omega) (by omega)
  · exact hsq.sq_eq_zero_of_ge_seventeen (by omega)

/-- Any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$ is uniquely determined by $s_8$ and
$s_{16}$. -/
theorem IsAdemExtensionB2.ext_sq8_sq16 {sq₁ sq₂ : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (h₁ : IsAdemExtensionB2 sq₁) (h₂ : IsAdemExtensionB2 sq₂)
    (h8 : sq₁ 8 = sq₂ 8) (h16 : sq₁ 16 = sq₂ 16) : sq₁ = sq₂ := by
  funext k
  rw [h₁.eq_ademGenerateSqB2 k, h₂.eq_ademGenerateSqB2 k, h8, h16]

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$, $s_{16}$ vanishes on every
Milnor basis element $e^{\mathcal{B}(2)}_r$ with $r \ne (0, 0)$. -/
theorem IsAdemExtensionB2.sq_sixteen_basisB2_eq_zero_of_ne_unit
    {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)} (hsq : IsAdemExtensionB2 sq)
    {r : MilnorBasisB2} (hr : r ≠ MilnorBasisB2.unit) : sq 16 (basisB2 r) = 0 := by
  ext s
  have hrdeg : r.deg ≠ 0 := mt MilnorBasisB2.deg_eq_zero_iff.mp hr
  have hs16 := MilnorBasisB2.deg_le_sixteen s
  exact hsq.sq_deg 16 r s (by omega)

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$,
$s_{16}(e^{\mathcal{B}(2)}_{(0,0)})$ equals its $(7, 3)$-coefficient times
$e^{\mathcal{B}(2)}_{(7,3)}$. -/
theorem IsAdemExtensionB2.sq_sixteen_unit_eq_smul_top
    {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)} (hsq : IsAdemExtensionB2 sq) :
    sq 16 (basisB2 MilnorBasisB2.unit) =
      sq 16 (basisB2 MilnorBasisB2.unit) MilnorBasisB2.top •
        basisB2 MilnorBasisB2.top := by
  ext s
  by_cases hs : s = MilnorBasisB2.top
  · subst hs
    simp
  · have hdeg : s.deg ≠ MilnorBasisB2.unit.deg + 16 := by
      rw [MilnorBasisB2.deg_unit, zero_add]
      exact mt MilnorBasisB2.deg_eq_sixteen_iff.mp hs
    rw [hsq.sq_deg 16 MilnorBasisB2.unit s hdeg]
    simp [hs]

/-- For any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$,
$s_{16}(e^{\mathcal{B}(2)}_{(0,0)})$ belongs to the $1$-dimensional subspace
$\mathbb{F}_2 \cdot e^{\mathcal{B}(2)}_{(7,3)}$. -/
theorem IsAdemExtensionB2.sq_sixteen_unit_mem_span_top
    {sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)} (hsq : IsAdemExtensionB2 sq) :
    sq 16 (basisB2 MilnorBasisB2.unit) ∈
      Submodule.span (ZMod 2) {basisB2 MilnorBasisB2.top} := by
  rw [hsq.sq_sixteen_unit_eq_smul_top]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- For any left $\mathcal{A}$-module extensions on $\mathcal{B}(2)$, the operator $s_{16}$ is
uniquely determined across $\mathcal{B}(2)$ by the $(7, 3)$-coefficient of
$s_{16}(e^{\mathcal{B}(2)}_{(0,0)})$. -/
theorem IsAdemExtensionB2.sq_sixteen_eq_of_unit_top_eq
    {sq₁ sq₂ : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (h₁ : IsAdemExtensionB2 sq₁) (h₂ : IsAdemExtensionB2 sq₂)
    (h16 : sq₁ 16 (basisB2 MilnorBasisB2.unit) MilnorBasisB2.top =
      sq₂ 16 (basisB2 MilnorBasisB2.unit) MilnorBasisB2.top) :
    sq₁ 16 = sq₂ 16 := by
  refine linearMap_ext_basisVec fun r _ ↦ ?_
  by_cases hr : r = MilnorBasisB2.unit
  · subst hr
    rw [h₁.sq_sixteen_unit_eq_smul_top, h₂.sq_sixteen_unit_eq_smul_top, h16]
  · rw [h₁.sq_sixteen_basisB2_eq_zero_of_ne_unit hr,
      h₂.sq_sixteen_basisB2_eq_zero_of_ne_unit hr]

/-- Any left $\mathcal{A}$-module extension on $\mathcal{B}(2)$ is uniquely determined by $s_8$ and
the $(7, 3)$-coefficient of $s_{16}(e^{\mathcal{B}(2)}_{(0,0)})$. -/
theorem IsAdemExtensionB2.ext_sq8_sq16_unit_top
    {sq₁ sq₂ : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)}
    (h₁ : IsAdemExtensionB2 sq₁) (h₂ : IsAdemExtensionB2 sq₂)
    (h8 : sq₁ 8 = sq₂ 8)
    (h16 : sq₁ 16 (basisB2 MilnorBasisB2.unit) MilnorBasisB2.top =
      sq₂ 16 (basisB2 MilnorBasisB2.unit) MilnorBasisB2.top) :
    sq₁ = sq₂ :=
  h₁.ext_sq8_sq16 h₂ h8 (h₁.sq_sixteen_eq_of_unit_top_eq h₂ h16)

/-- The zero operator family $(s_k = 0)_{k \in \mathbb{N}}$ is not a left $\mathcal{A}$-module
extension on $\mathcal{A}(2)$. -/
theorem not_isAdemExtensionA2_zero :
    ¬ IsAdemExtensionA2 (0 : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2)) := fun h ↦ by
  have h1 := congrFun (LinearMap.congr_fun h.sq_zero (basisA2 MilnorBasisA2.unit))
    MilnorBasisA2.unit
  simp only [Pi.zero_apply, LinearMap.zero_apply, LinearMap.id_apply, basisVec_apply,
    ↓reduceIte] at h1
  exact zero_ne_one h1

/-- Non-tautology witness: there exists an $\mathbb{F}_2$-linear operator family on
$\mathcal{A}(2)$ violating `AlgebraicTopology.IsAdemExtensionA2`. -/
theorem exists_not_isAdemExtensionA2 :
    ∃ sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2), ¬ IsAdemExtensionA2 sq :=
  ⟨0, not_isAdemExtensionA2_zero⟩

/-- The zero operator family $(s_k = 0)_{k \in \mathbb{N}}$ is not a left $\mathcal{A}$-module
extension on $\mathcal{B}(2)$. -/
theorem not_isAdemExtensionB2_zero :
    ¬ IsAdemExtensionB2 (0 : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)) := fun h ↦ by
  have h1 := congrFun (LinearMap.congr_fun h.sq_zero (basisB2 MilnorBasisB2.unit))
    MilnorBasisB2.unit
  simp only [Pi.zero_apply, LinearMap.zero_apply, LinearMap.id_apply, basisVec_apply,
    ↓reduceIte] at h1
  exact zero_ne_one h1

/-- Non-tautology witness: there exists an $\mathbb{F}_2$-linear operator family on
$\mathcal{B}(2)$ violating `AlgebraicTopology.IsAdemExtensionB2`. -/
theorem exists_not_isAdemExtensionB2 :
    ∃ sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2), ¬ IsAdemExtensionB2 sq :=
  ⟨0, not_isAdemExtensionB2_zero⟩

end AdemUniqueness

end AlgebraicTopology
