module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Canonical

import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Terminal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed Tensor Ages, Integral Phase Families, and Toroidal Base Canonicity

Defines the mixed tensor age $\lambda_{W \otimes \Lambda}(\theta, \varphi)$ and total toroidal base
age $\lambda_V(\theta, \varphi) = \lambda_{\mathrm{Sym}^2 W}(\theta) +
\lambda_{W \otimes \Lambda}(\theta, \varphi)$ for $V = \mathrm{Sym}^2 W \oplus (W \otimes \Lambda)$,
full cyclotomic blocks, and integral phase families `IsIntegralPhase`
($\mathrm{GL}_r(\mathbb{Z})$ eigenvalues). Proves Galois scaling invariance, uniform spacing bounds
for higher full cyclotomic blocks, a linear lower bound across all integral phase families, and the
(under standard Lean axioms) classification of subcanonical toroidal base ages in genus $g \ge 5$.

## Main declarations
- `tensorAge`, `toroidalBaseAge`: mixed tensor age and total toroidal base age with complete API
  (`_def`, `_nonneg`, `_zero`, `_isEmpty_left`/`_right`, `_comp_equiv`, `_le_of_injective_right`,
  `_congr_fract`, `_add_half`, `toroidalBaseAge_eq_zero_iff`).
- `IsFullCyclotomicBlock`, `isFullCyclotomicBlock_iff`, `IsIntegralPhase`,
  `IsFullCyclotomicBlock.mul_coprime`, `IsIntegralPhase.mul_coprime`: full cyclotomic blocks,
  integral phase families, and Galois scaling invariance.
- `one_le_sum_fract_add_of_isFullCyclotomicBlock`, `sum_fract_add_ge_of_isIntegralPhase`:
  cyclotomic spacing and linear integral-phase bounds.
- `toroidalBaseAge_lt_one_imp`, `toroidalBaseAge_eq_half_of_subcanonical`,
  `toroidalBaseAge_lt_one_iff`, `one_le_toroidalBaseAge_of_not_order_two`: subcanonical
  classification and non-order-two canonicity in genus $g \ge 5$.
- `exists_toroidalBaseAge_eq_half_five`, `exists_toroidalBaseAge_eq_half_six`,
  `exists_toroidalBaseAge_eq_one_non_order_two`, `not_isFullCyclotomicBlock_zero`,
  `not_isIntegralPhase_const_one_third`: positive, tightness, and negative witnesses.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section Basic

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The mixed tensor Reid–Tai age $\sum_{i \in I} \sum_{j \in J} \{\theta(i) + \varphi(j)\}$. -/
def tensorAge (θ : I → ℚ) (φ : J → ℚ) : ℚ := ∑ i : I, ∑ j : J, Int.fract (θ i + φ j)

/-- Definitional unfolding of `tensorAge`. -/
theorem tensorAge_def (θ : I → ℚ) (φ : J → ℚ) :
    tensorAge θ φ = ∑ i : I, ∑ j : J, Int.fract (θ i + φ j) := by rfl

/-- Mixed tensor age is nonnegative. -/
theorem tensorAge_nonneg (θ : I → ℚ) (φ : J → ℚ) : 0 ≤ tensorAge θ φ := by
  rw [tensorAge_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _

@[simp]
theorem tensorAge_zero : tensorAge (0 : I → ℚ) (0 : J → ℚ) = 0 := by simp [tensorAge_def]

@[simp]
theorem tensorAge_isEmpty_left [IsEmpty I] (θ : I → ℚ) (φ : J → ℚ) : tensorAge θ φ = 0 := by
  rw [tensorAge_def]; exact Finset.sum_eq_zero fun i _ ↦ isEmptyElim i

@[simp]
theorem tensorAge_isEmpty_right [IsEmpty J] (θ : I → ℚ) (φ : J → ℚ) : tensorAge θ φ = 0 := by
  rw [tensorAge_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ isEmptyElim j

/-- Mixed tensor age is invariant under reindexing either factor by a bijection. -/
theorem tensorAge_comp_equiv {I' J' : Type*} [Fintype I'] [Fintype J']
    (e₁ : I' ≃ I) (e₂ : J' ≃ J) (θ : I → ℚ) (φ : J → ℚ) :
    tensorAge (θ ∘ e₁) (φ ∘ e₂) = tensorAge θ φ := by
  rw [tensorAge_def, tensorAge_def]
  exact Fintype.sum_equiv e₁ _ _ fun _ ↦ Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl

/-- Mixed tensor age is monotone with respect to injective reindexing of the right factor. -/
theorem tensorAge_le_of_injective_right {J' : Type*} [Fintype J']
    (f : J' → J) (hf : Function.Injective f) (θ : I → ℚ) (φ : J → ℚ) :
    tensorAge θ (φ ∘ f) ≤ tensorAge θ φ := by
  rw [tensorAge_def, tensorAge_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j : J', Int.fract (θ i + φ (f j))
      = ∑ j ∈ (Finset.univ : Finset J').map ⟨f, hf⟩, Int.fract (θ i + φ j) :=
        (Finset.sum_map (Finset.univ : Finset J') ⟨f, hf⟩ fun j ↦ Int.fract (θ i + φ j)).symm
    _ ≤ ∑ j : J, Int.fract (θ i + φ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Int.fract_nonneg _

/-- Mixed tensor age depends only on the fractional parts of the two phase families. -/
theorem tensorAge_congr_fract {θ₁ θ₂ : I → ℚ} {φ₁ φ₂ : J → ℚ}
    (hθ : ∀ i, Int.fract (θ₁ i) = Int.fract (θ₂ i))
    (hφ : ∀ j, Int.fract (φ₁ j) = Int.fract (φ₂ j)) :
    tensorAge θ₁ φ₁ = tensorAge θ₂ φ₂ := by
  rw [tensorAge_def, tensorAge_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.fract_fract_add_fract (θ₁ i) (φ₁ j), ← Int.fract_fract_add_fract (θ₂ i) (φ₂ j),
    hθ i, hφ j]

/-- Simultaneously shifting both phase families by $\frac{1}{2}$ preserves `tensorAge`. -/
theorem tensorAge_add_half (θ : I → ℚ) (φ : J → ℚ) :
    tensorAge (fun i ↦ θ i + 1 / 2) (fun j ↦ φ j + 1 / 2) = tensorAge θ φ := by
  rw [tensorAge_def, tensorAge_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(by ring : (θ i + 1 / 2) + (φ j + 1 / 2) = (θ i + φ j) + 1), Int.fract_add_one]

/-- The total toroidal base age $\mathrm{age}_{\mathrm{Sym}^2}(\theta) +
\lambda_{W \otimes \Lambda}(\theta, \varphi)$ on $\mathrm{Sym}^2 W \oplus (W \otimes \Lambda)$. -/
def toroidalBaseAge (θ : I → ℚ) (φ : J → ℚ) : ℚ := sym2Age θ + tensorAge θ φ

/-- Definitional unfolding of `toroidalBaseAge`. -/
theorem toroidalBaseAge_def (θ : I → ℚ) (φ : J → ℚ) :
    toroidalBaseAge θ φ = sym2Age θ + tensorAge θ φ := by rfl

@[simp]
theorem toroidalBaseAge_zero : toroidalBaseAge (0 : I → ℚ) (0 : J → ℚ) = 0 := by
  simp [toroidalBaseAge_def]

/-- Total toroidal base age is nonnegative. -/
theorem toroidalBaseAge_nonneg (θ : I → ℚ) (φ : J → ℚ) : 0 ≤ toroidalBaseAge θ φ := by
  rw [toroidalBaseAge_def]; exact add_nonneg (sym2Age_nonneg θ) (tensorAge_nonneg θ φ)

/-- Simultaneously shifting both phase families by $\frac{1}{2}$ preserves `toroidalBaseAge`. -/
theorem toroidalBaseAge_add_half (θ : I → ℚ) (φ : J → ℚ) :
    toroidalBaseAge (fun i ↦ θ i + 1 / 2) (fun j ↦ φ j + 1 / 2) = toroidalBaseAge θ φ := by
  rw [toroidalBaseAge_def, toroidalBaseAge_def, sym2Age_add_half, tensorAge_add_half]

/-- Total toroidal base age is invariant under reindexing either factor by a bijection. -/
theorem toroidalBaseAge_comp_equiv {I' J' : Type*} [Fintype I'] [Fintype J']
    (e₁ : I' ≃ I) (e₂ : J' ≃ J) (θ : I → ℚ) (φ : J → ℚ) :
    toroidalBaseAge (θ ∘ e₁) (φ ∘ e₂) = toroidalBaseAge θ φ := by
  rw [toroidalBaseAge_def, toroidalBaseAge_def, sym2Age_comp_equiv, tensorAge_comp_equiv]

/-- Total toroidal base age depends only on the fractional parts of the two phase families. -/
theorem toroidalBaseAge_congr_fract {θ₁ θ₂ : I → ℚ} {φ₁ φ₂ : J → ℚ}
    (hθ : ∀ i, Int.fract (θ₁ i) = Int.fract (θ₂ i))
    (hφ : ∀ j, Int.fract (φ₁ j) = Int.fract (φ₂ j)) :
    toroidalBaseAge θ₁ φ₁ = toroidalBaseAge θ₂ φ₂ := by
  rw [toroidalBaseAge_def, toroidalBaseAge_def, sym2Age_congr_fract hθ,
    tensorAge_congr_fract hθ hφ]

/-- For nonempty $I$, `toroidalBaseAge θ φ = 0` iff all fractional parts equal $0$, or all equal
$\frac{1}{2}$. -/
theorem toroidalBaseAge_eq_zero_iff [Nonempty I] (θ : I → ℚ) (φ : J → ℚ) :
    toroidalBaseAge θ φ = 0 ↔
      ((∀ i, Int.fract (θ i) = 0) ∧ (∀ j, Int.fract (φ j) = 0)) ∨
        ((∀ i, Int.fract (θ i) = 1 / 2) ∧ (∀ j, Int.fract (φ j) = 1 / 2)) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hbd := toroidalBaseAge_def θ φ
    have hsn := sym2Age_nonneg θ; have htn := tensorAge_nonneg θ φ
    have hsym0 : sym2Age θ = 0 := by linarith
    have hten0 : tensorAge θ φ = 0 := by linarith
    rw [tensorAge_def] at hten0
    have hpair : ∀ i j, Int.fract (θ i + φ j) = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Int.fract_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _).mp hten0 i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    obtain ⟨i₀⟩ := ‹Nonempty I›
    rcases (sym2Age_eq_zero_iff θ).mp hsym0 with hθ0 | hθh
    · exact Or.inl ⟨hθ0, fun j ↦ by
        have h := hpair i₀ j
        rwa [← Int.fract_fract_add_fract, hθ0 i₀, zero_add, Int.fract_fract] at h⟩
    · refine Or.inr ⟨hθh, fun j ↦ ?_⟩
      have h := hpair i₀ j; rw [← Int.fract_fract_add_fract, hθh i₀] at h
      have hfr : Int.fract (1 / 2 : ℚ) = 1 / 2 := by norm_num [Int.fract]
      rcases Int.fract_add_eq_or (1 / 2 : ℚ) (Int.fract (φ j)) with hl | hg <;>
        rw [hfr, Int.fract_fract] at * <;> linarith [Int.fract_nonneg (φ j), Int.fract_lt_one (φ j)]
  · rintro (⟨hθ0, hφ0⟩ | ⟨hθh, hφh⟩)
    · rw [toroidalBaseAge_congr_fract (θ₂ := 0) (φ₂ := 0)
        (fun i ↦ by rw [hθ0 i, Pi.zero_apply, Int.fract_zero])
        (fun j ↦ by rw [hφ0 j, Pi.zero_apply, Int.fract_zero]), toroidalBaseAge_zero]
    · rw [toroidalBaseAge_congr_fract (θ₂ := fun _ ↦ (0 : ℚ) + 1 / 2)
        (φ₂ := fun _ ↦ (0 : ℚ) + 1 / 2) (fun i ↦ by rw [hθh i]; norm_num [Int.fract])
        (fun j ↦ by rw [hφh j]; norm_num [Int.fract]), toroidalBaseAge_add_half]
      exact toroidalBaseAge_zero

end Basic

section IntegralPhases

/-- A full cyclotomic block of order $d \ge 3$: $\lvert K \rvert = \varphi(d)$ with an injective
numerator map $k : K \to \mathbb{N}$ listing $1 \le k < d$ coprime to $d$ and
$\{\varphi(j)\} = k(j) / d$. -/
def IsFullCyclotomicBlock (d : ℕ) {K : Type*} [Fintype K] (φ : K → ℚ) : Prop :=
  3 ≤ d ∧ Fintype.card K = Nat.totient d ∧
    ∃ k : K → ℕ,
      (∀ j, 1 ≤ k j ∧ k j < d ∧ Nat.Coprime (k j) d ∧ Int.fract (φ j) = (k j : ℚ) / d) ∧
      Function.Injective k

@[simp]
theorem isFullCyclotomicBlock_iff {d : ℕ} {K : Type*} [Fintype K] {φ : K → ℚ} :
    IsFullCyclotomicBlock d φ ↔
      3 ≤ d ∧ Fintype.card K = Nat.totient d ∧
        ∃ k : K → ℕ,
          (∀ j, 1 ≤ k j ∧ k j < d ∧ Nat.Coprime (k j) d ∧ Int.fract (φ j) = (k j : ℚ) / d) ∧
          Function.Injective k := by rfl

/-- Inductive predicate characterizing rational phase families of finite-order elements of
$\mathrm{GL}_r(\mathbb{Z})$, generated by empty families, half-integer singletons, full cyclotomic
blocks of order $d \ge 3$, disjoint unions, and bijections. -/
inductive IsIntegralPhase : ∀ {J : Type u} [Fintype J], (J → ℚ) → Prop
  /-- The empty phase family on an empty index type is integral. -/
  | empty : ∀ {J : Type u} [Fintype J] [IsEmpty J] (φ : J → ℚ), IsIntegralPhase φ
  /-- A singleton phase family with fractional part $0$ or $\frac{1}{2}$ is integral. -/
  | halfIntSingleton : ∀ {J : Type u} [Fintype J] [Unique J] (φ : J → ℚ),
      (Int.fract (φ default) = 0 ∨ Int.fract (φ default) = 1 / 2) → IsIntegralPhase φ
  /-- Any full cyclotomic block of order $d \ge 3$ is integral. -/
  | fullCyclotomicBlock : ∀ {K : Type u} [Fintype K] {d : ℕ} {φ : K → ℚ},
      IsFullCyclotomicBlock d φ → IsIntegralPhase φ
  /-- Disjoint-union concatenation of two integral phase families is integral. -/
  | sumElim : ∀ {J₁ J₂ : Type u} [Fintype J₁] [Fintype J₂] {φ₁ : J₁ → ℚ} {φ₂ : J₂ → ℚ},
      IsIntegralPhase φ₁ → IsIntegralPhase φ₂ → IsIntegralPhase (Sum.elim φ₁ φ₂)
  /-- Transport of an integral phase family along a bijection is integral. -/
  | compEquiv : ∀ {J₁ J₂ : Type u} [Fintype J₁] [Fintype J₂] (e : J₂ ≃ J₁) {φ : J₁ → ℚ},
      IsIntegralPhase φ → IsIntegralPhase (φ ∘ e)

private lemma fract_natCast_mul (a : ℕ) (x : ℚ) :
    Int.fract ((a : ℚ) * x) = Int.fract ((a : ℚ) * Int.fract x) := by
  have h : (a : ℚ) * x = (((a : ℤ) * ⌊x⌋ : ℤ) : ℚ) + (a : ℚ) * Int.fract x := by
    push_cast; rw [← mul_add, Int.floor_add_fract]
  rw [h, Int.fract_intCast_add]

private lemma den_div_natCast_of_coprime {k d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime k d) :
    ((k : ℚ) / d).den = d := by
  set q : ℚ := (k : ℚ) / d
  have hmul_q : (q.num : ℚ) * (d : ℚ) = (k : ℚ) * (q.den : ℚ) := by
    have h1 : q * (d : ℚ) = (k : ℚ) := div_mul_cancel₀ _ (by exact_mod_cast hd.ne')
    have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [← Rat.num_div_den q] at h1; field_simp at h1; linarith
  have hmul_n : q.num.natAbs * d = k * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs
      (by exact_mod_cast hmul_q : q.num * (d : ℤ) = (k : ℤ) * (q.den : ℤ))
  exact Nat.dvd_antisymm (q.reduced.symm.dvd_of_dvd_mul_left ⟨k, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)

/-- Galois scaling invariance of full cyclotomic blocks under multiplication by $a$ coprime to
$d$. -/
theorem IsFullCyclotomicBlock.mul_coprime {d a : ℕ} {K : Type*} [Fintype K] {φ : K → ℚ}
    (hφ : IsFullCyclotomicBlock d φ) (ha : Nat.Coprime a d) :
    IsFullCyclotomicBlock d (fun j ↦ (a : ℚ) * φ j) := by
  rcases isFullCyclotomicBlock_iff.mp hφ with ⟨hd3, hcard, k, hk_prop, hk_inj⟩
  refine isFullCyclotomicBlock_iff.mpr ⟨hd3, hcard, fun j ↦ (a * k j) % d, fun j ↦ ?_, ?_⟩
  · obtain ⟨_, _, hcop_k, hfr⟩ := hk_prop j
    have hcop_mod : Nat.Coprime ((a * k j) % d) d := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha.mul_left hcop_k
    have hge1 : 1 ≤ (a * k j) % d := by
      by_contra h0; rw [(by omega : (a * k j) % d = 0), Nat.coprime_zero_left] at hcop_mod; omega
    refine ⟨hge1, Nat.mod_lt _ (by omega), hcop_mod, ?_⟩
    rw [fract_natCast_mul, hfr, ← mul_div_assoc, ← Nat.cast_mul,
      Int.fract_div_natCast_eq_div_natCast_mod]
  · intro i j hij
    have hkj : k i ≡ k j [MOD d] :=
      Nat.ModEq.cancel_left_of_coprime ha.symm (hij : a * k i ≡ a * k j [MOD d])
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hk_prop i).2.1, Nat.mod_eq_of_lt (hk_prop j).2.1] at hkj
    exact hk_inj hkj

/-- Galois scaling invariance of integral phase families under multiplication by an odd $a$ coprime
to every fractional-part denominator. -/
theorem IsIntegralPhase.mul_coprime {J : Type u} [Fintype J] {φ : J → ℚ}
    (hφ : IsIntegralPhase φ) {a : ℕ} (hodd : Odd a)
    (hcop : ∀ j, Nat.Coprime a (Int.fract (φ j)).den) :
    IsIntegralPhase (fun j ↦ (a : ℚ) * φ j) := by
  induction hφ with
  | empty _ => exact .empty _
  | halfIntSingleton _ h0 =>
    refine .halfIntSingleton _ (h0.elim (fun hz ↦ Or.inl ?_) (fun hh ↦ Or.inr ?_))
    · rw [fract_natCast_mul, hz, mul_zero, Int.fract_zero]
    · rcases hodd with ⟨m, rfl⟩
      rw [fract_natCast_mul, hh,
        (by push_cast; ring : ((2 * m + 1 : ℕ) : ℚ) * (1 / 2) = (m : ℚ) + 1 / 2),
        Int.fract_natCast_add]; norm_num [Int.fract]
  | @fullCyclotomicBlock K _ d φ hcyc =>
    rcases isFullCyclotomicBlock_iff.mp hcyc with ⟨hd3, hcard, k, hk_prop, _⟩
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.totient_pos.mpr (by omega))
    have hden : (Int.fract (φ j₀)).den = d := by
      rw [(hk_prop j₀).2.2.2]; exact den_div_natCast_of_coprime (by omega) (hk_prop j₀).2.2.1
    exact .fullCyclotomicBlock (hcyc.mul_coprime (hden ▸ hcop j₀))
  | @sumElim J₁ J₂ _ _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    have heq : (fun j ↦ (a : ℚ) * Sum.elim φ₁ φ₂ j) =
        Sum.elim (fun j₁ ↦ (a : ℚ) * φ₁ j₁) (fun j₂ ↦ (a : ℚ) * φ₂ j₂) := by
      ext (j₁ | j₂) <;> rfl
    rw [heq]; exact .sumElim (ih₁ fun j₁ ↦ hcop (.inl j₁)) (ih₂ fun j₂ ↦ hcop (.inr j₂))
  | compEquiv e _ ih => exact .compEquiv e (ih fun i ↦ by simpa using hcop (e.symm i))

end IntegralPhases

section SpacingBounds

private lemma four_mul_le_totient_sq_of_odd {n : ℕ} (hodd : Odd n) (hn7 : 7 ≤ n) :
    4 * n ≤ Nat.totient n ^ 2 := by
  have haux : ∀ m : ℕ, Odd m → m = 1 ∨ m = 3 ∨ m = 5 ∨ 4 * m ≤ Nat.totient m ^ 2 := by
    refine Nat.recOnPosPrimePosCoprime ?_ (fun ⟨_, h⟩ ↦ by omega) (fun _ ↦ Or.inl rfl) ?_
    · intro p k hp hk ho
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le; by_contra hlt; have hp2 : p = 2 := by omega
        subst hp2; rcases ho with ⟨u, hu⟩; have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp]
      by_cases hm0 : m = 0
      · subst hm0; simp only [pow_one, pow_zero, one_mul] at ho ⊢
        by_cases h3 : p = 3; · exact Or.inr (Or.inl h3)
        by_cases h5 : p = 5; · exact Or.inr (Or.inr (Or.inl h5))
        right; right; right
        obtain ⟨t, rfl⟩ : ∃ t, p = t + 7 := ⟨p - 7, by rcases ho with ⟨u, hu⟩; omega⟩
        rw [(by omega : t + 7 - 1 = t + 6)]; nlinarith
      · right; right; right
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hp1 : 4 ≤ (p - 1) ^ 2 := by
          obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
          rw [(by omega : t + 3 - 1 = t + 2)]; nlinarith
        calc 4 * p ^ (m' + 1 + 1) ≤ (p ^ m' * (p - 1) ^ 2) * p ^ (m' + 1 + 1) :=
              Nat.mul_le_mul_right _ (by nlinarith [Nat.one_le_pow m' p (by omega)])
          _ = (p ^ (m' + 1) * (p - 1)) ^ 2 := by ring
    · intro a b _ _ hcop iha ihb ho
      have ha := Nat.Odd.of_mul_left ho; have hb := Nat.Odd.of_mul_right ho
      by_cases ha1 : a = 1; · subst ha1; simpa using ihb hb
      by_cases hb1 : b = 1; · subst hb1; simpa using iha ha
      right; right; right; rw [Nat.totient_mul hcop, mul_pow]
      have h3 : ∀ x, Odd x → 5 ≤ x →
          (x = 1 ∨ x = 3 ∨ x = 5 ∨ 4 * x ≤ Nat.totient x ^ 2) → 3 * x ≤ Nat.totient x ^ 2 := by
        rintro x _ hx5 (rfl | rfl | rfl | hx4) <;> [omega; omega; decide; linarith]
      have hphi3 : Nat.totient 3 = 2 := by decide
      by_cases ha3 : a = 3
      · subst ha3; have hb5 : 5 ≤ b := by
          by_cases hb3 : b = 3; · subst hb3; norm_num at hcop
          · rcases hb with ⟨u, hu⟩; omega
        rw [hphi3]; nlinarith [h3 b hb hb5 (ihb hb)]
      · have h3a := h3 a ha (by rcases ha with ⟨u, hu⟩; omega) (iha ha)
        by_cases hb3 : b = 3; · subst hb3; rw [hphi3]; nlinarith
        · nlinarith [h3 b hb (by rcases hb with ⟨u, hu⟩; omega) (ihb hb)]
  rcases haux n hodd with rfl | rfl | rfl | h <;> [omega; omega; omega; exact h]

private lemma two_mul_le_totient_sq_of_even :
    ∀ {d : ℕ}, Even d → 8 ≤ d → d ≠ 10 → d ≠ 12 → 2 * d ≤ Nat.totient d ^ 2 := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro ⟨m, rfl⟩ hd8 hd10 hd12
    rw [(by ring : m + m = 2 * m)] at *
    rcases Nat.even_or_odd m with hm | hm
    · rw [Nat.totient_two_mul_of_even hm]
      by_cases h : m = 4 ∨ m = 10 ∨ m = 12
      · rcases h with rfl | rfl | rfl <;> decide
      · push Not at h
        nlinarith [ih m (by omega) hm (by rcases hm with ⟨u, rfl⟩; omega) h.2.1 h.2.2]
    · rw [Nat.totient_two_mul_of_odd hm]
      linarith [four_mul_le_totient_sq_of_odd hm (by rcases hm with ⟨u, hu⟩; omega)]

private lemma card_sq_le_two_mul_sum_add_card :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → n ^ 2 ≤ 2 * (∑ x ∈ S, x) + n
  | 0, _, _ => by simp
  | m + 1, S, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.max' hne; have ha : a ∈ S := Finset.max'_mem S hne
    have hcard' : (S.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    have hle : m ≤ a := by
      have hc := Finset.card_le_card (show S.erase a ⊆ Finset.range a from fun x hx ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)))
      rwa [Finset.card_range, hcard'] at hc
    have hsum : ∑ x ∈ S, x = a + ∑ x ∈ S.erase a, x := (Finset.add_sum_erase S id ha).symm
    rw [hsum]; nlinarith [card_sq_le_two_mul_sum_add_card m (S.erase a) hcard']

private lemma card_sq_le_sum_add_card_of_same_parity {S : Finset ℕ} {b : ℕ} (hb : b = 0 ∨ b = 1)
    (hS : ∀ x ∈ S, x % 2 = b) : S.card ^ 2 ≤ (∑ x ∈ S, x) + S.card := by
  let T : Finset ℕ := S.image (· / 2)
  have hrec : ∀ x ∈ S, 2 * (x / 2) + b = x := fun x hx ↦ by have := hS x hx; omega
  have hinj : Function.Injective (fun y : ℕ ↦ 2 * y + b) := fun _ _ h ↦ by dsimp at h; omega
  have himg : T.image (fun y ↦ 2 * y + b) = S := by
    ext x; simp only [T, Finset.mem_image]
    refine ⟨?_, fun hx ↦ ⟨x / 2, ⟨x, hx, rfl⟩, hrec x hx⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hrec z hz]
  have hcard : T.card = S.card := by rw [← himg, Finset.card_image_of_injective _ hinj]
  have hsum : ∑ x ∈ S, x = 2 * (∑ y ∈ T, y) + S.card * b := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, hcard]
  have hbase := card_sq_le_two_mul_sum_add_card T.card T rfl
  rw [hcard] at hbase; rcases hb with rfl | rfl <;> omega

/-- Uniform spacing lower bound for higher full cyclotomic blocks: for every $d \ge 5$ with
$d \ne 6$, every full cyclotomic block $\varphi : K \to \mathbb{Q}$ of order $d$, and every
$t \in \mathbb{Q}$, $\sum_{k \in K} \{t + \varphi(k)\} \ge 1$. -/
theorem one_le_sum_fract_add_of_isFullCyclotomicBlock {K : Type*} [Fintype K] {d : ℕ}
    {φ : K → ℚ} (hd5 : 5 ≤ d) (hd6 : d ≠ 6) (hφ : IsFullCyclotomicBlock d φ) (t : ℚ) :
    1 ≤ ∑ k : K, Int.fract (t + φ k) := by
  classical
  rcases isFullCyclotomicBlock_iff.mp hφ with ⟨_, hcard, k, hk_prop, hk_inj⟩
  set q : ℤ := ⌊(d : ℚ) * t⌋; set r : ℚ := Int.fract ((d : ℚ) * t)
  have hr0 := Int.fract_nonneg ((d : ℚ) * t); have hr1 := Int.fract_lt_one ((d : ℚ) * t)
  have hqt : (d : ℚ) * t = (q : ℚ) + r := (Int.floor_add_fract ((d : ℚ) * t)).symm
  let m' : K → ℕ := fun j ↦ ((q + (k j : ℤ)) % (d : ℤ)).toNat
  have hm'_eq : ∀ j : K, (m' j : ℤ) = (q + (k j : ℤ)) % (d : ℤ) := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm'_lt : ∀ j : K, m' j < d := fun j ↦ by
    have := hm'_eq j; have := Int.emod_lt_of_pos (q + (k j : ℤ)) (by omega : (0 : ℤ) < d); omega
  have hm'_inj : Function.Injective m' := fun i j hij ↦ by
    have hmod : (q + (k i : ℤ)) ≡ q + (k j : ℤ) [ZMOD (d : ℤ)] := by
      change (q + (k i : ℤ)) % d = (q + (k j : ℤ)) % d; rw [← hm'_eq i, ← hm'_eq j, hij]
    have hkeq : k i % d = k j % d := by exact_mod_cast Int.ModEq.add_left_cancel' q hmod
    rw [Nat.mod_eq_of_lt (hk_prop i).2.1, Nat.mod_eq_of_lt (hk_prop j).2.1] at hkeq
    exact hk_inj hkeq
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  have hterm : ∀ j : K, (m' j : ℚ) / d ≤ Int.fract (t + φ j) := fun j ↦ by
    let z : ℤ := (q + (k j : ℤ)) / (d : ℤ)
    have hdiv_q : (d : ℚ) * (z : ℚ) + (m' j : ℚ) = (q : ℚ) + (k j : ℚ) := by
      exact_mod_cast (by rw [hm'_eq j]; exact Int.mul_ediv_add_emod (q + (k j : ℤ)) (d : ℤ))
    have hsum_eq : t + (k j : ℚ) / d = (z : ℚ) + ((m' j : ℚ) + r) / d :=
      mul_left_cancel₀ hd_pos.ne' (by field_simp [hd_pos.ne']; linarith)
    have hfr_eq : Int.fract (t + φ j) = Int.fract (t + (k j : ℚ) / d) := by
      rw [add_comm t (φ j), ← Int.fract_fract_add (φ j) t, (hk_prop j).2.2.2, add_comm]
    have hm_le : (m' j : ℚ) + 1 ≤ (d : ℚ) := by exact_mod_cast hm'_lt j
    rw [hfr_eq, hsum_eq, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hd_pos).mpr (by linarith)⟩]
    exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  set S : Finset ℕ := Finset.univ.image m'
  have hS_card : S.card = Nat.totient d := by
    rw [Finset.card_image_of_injective _ hm'_inj, Finset.card_univ, hcard]
  have hS_sum : ∑ x ∈ S, x = ∑ j : K, m' j := Finset.sum_image fun _ _ _ _ h ↦ hm'_inj h
  have hd_le_sum : d ≤ ∑ j : K, m' j := by
    rw [← hS_sum]; set n := Nat.totient d
    rcases Nat.even_or_odd d with heven | hodd
    · have hd8 : 8 ≤ d := by rcases heven with ⟨u, rfl⟩; omega
      let b : ℕ := ((q + 1) % 2).toNat
      have hb_eq : (b : ℤ) = (q + 1) % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hb : b = 0 ∨ b = 1 := by
        have := Int.emod_lt_of_pos (q + 1) (by omega : (0 : ℤ) < 2); omega
      have hbound := card_sq_le_sum_add_card_of_same_parity hb (S := S) fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        have hk_odd : Odd (k j) := by
          by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
          rcases hnot with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩
          have hg : 2 ∣ Nat.gcd (k j) d := Nat.dvd_gcd ⟨u, by omega⟩ ⟨v, by omega⟩
          rw [(hk_prop j).2.2.1] at hg; omega
        have hdiv := Int.mul_ediv_add_emod (q + (k j : ℤ)) (d : ℤ)
        rw [← hm'_eq j] at hdiv; rcases heven with ⟨v, hv⟩; rcases hk_odd with ⟨u, hu⟩
        have hw : (d : ℤ) * ((q + (k j : ℤ)) / (d : ℤ)) =
            2 * ((v : ℤ) * ((q + (k j : ℤ)) / (d : ℤ))) := by rw [hv]; push_cast; ring
        rw [hw] at hdiv; omega
      rw [hS_card] at hbound
      have hdn : d + n ≤ n ^ 2 := by
        by_cases hs : d = 8 ∨ d = 10 ∨ d = 12
        · rcases hs with rfl | rfl | rfl <;> rw [(by decide : n = 4)] <;> norm_num
        · push Not at hs
          have hsq := two_mul_le_totient_sq_of_even heven hd8 hs.2.1 hs.2.2
          have : 2 ≤ n := by nlinarith
          nlinarith
      omega
    · have hbound := card_sq_le_two_mul_sum_add_card n S hS_card
      have h2dn : 2 * d + n ≤ n ^ 2 := by
        by_cases h5 : d = 5; · subst h5; rw [(by decide : n = 4)]; norm_num
        have hsq := four_mul_le_totient_sq_of_odd hodd (by rcases hodd with ⟨u, hu⟩; omega)
        have : 2 ≤ n := by nlinarith
        nlinarith
      omega
  calc (1 : ℚ) = (d : ℚ) / d := (div_self hd_pos.ne').symm
    _ ≤ ((∑ j : K, m' j : ℕ) : ℚ) / d :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd_le_sum) hd_pos.le
    _ = ∑ j : K, (m' j : ℚ) / d := by push_cast; rw [Finset.sum_div]
    _ ≤ ∑ j : K, Int.fract (t + φ j) := Finset.sum_le_sum fun j _ ↦ hterm j

private lemma sum_fract_add_of_isFullCyclotomicBlock_small {K : Type*} [Fintype K] {d : ℕ}
    {φ : K → ℚ} (hd : d = 3 ∨ d = 4 ∨ d = 6) (hφ : IsFullCyclotomicBlock d φ) (t : ℚ) :
    ∑ j : K, Int.fract (t + φ j) =
      Int.fract (t + (1 : ℚ) / d) + Int.fract (t + ((d - 1 : ℕ) : ℚ) / d) := by
  classical
  rcases isFullCyclotomicBlock_iff.mp hφ with ⟨_, hcard, k, hk_prop, hk_inj⟩
  have hcard2 : Fintype.card K = 2 := by rw [hcard]; rcases hd with rfl | rfl | rfl <;> decide
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard2
  let i₀ : K := e.symm 0; let i₁ : K := e.symm 1
  have hne : i₀ ≠ i₁ := fun h ↦ by have : (0 : Fin 2) = 1 := e.symm.injective h; omega
  have huniv : (Finset.univ : Finset K) = {i₀, i₁} := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, hcard2, Finset.card_pair hne])).symm
  have hk_vals : ∀ j : K, k j = 1 ∨ k j = d - 1 := fun j ↦ by
    obtain ⟨h1, hlt, hcop, _⟩ := hk_prop j
    exact (by decide : ∀ d' ∈ ({3, 4, 6} : Finset ℕ), ∀ m ∈ Finset.Ico 1 d',
        Nat.Coprime m d' → m = 1 ∨ m = d' - 1) d (by rcases hd with rfl | rfl | rfl <;> decide)
      (k j) (Finset.mem_Ico.mpr ⟨h1, hlt⟩) hcop
  have hrew : ∀ j : K, Int.fract (t + φ j) = Int.fract (t + (k j : ℚ) / d) := fun j ↦ by
    rw [add_comm t (φ j), ← Int.fract_fract_add (φ j) t, (hk_prop j).2.2.2, add_comm]
  rw [huniv, Finset.sum_pair hne, hrew i₀, hrew i₁]
  have hkne : k i₀ ≠ k i₁ := fun h ↦ hne (hk_inj h)
  rcases hk_vals i₀ with h0 | h0 <;> rcases hk_vals i₁ with h1 | h1
  · exact (hkne (h0.trans h1.symm)).elim
  · rw [h0, h1, Nat.cast_one]
  · rw [h0, h1, Nat.cast_one, add_comm]
  · exact (hkne (h0.trans h1.symm)).elim

private lemma fract_eq_of_fract_add_half {t c : ℚ} (hc1 : c < 1 / 2)
    (h : Int.fract (t + 1 / 2) = c) : Int.fract t = c + 1 / 2 := by
  have := Int.fract_nonneg t; have := Int.fract_lt_one t
  rw [← Int.fract_fract_add t (1 / 2 : ℚ)] at h
  by_cases hlt : Int.fract t < 1 / 2
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at h; linarith
  · rw [(by push_cast; ring : Int.fract t + 1 / 2 = (1 : ℤ) + (Int.fract t - 1 / 2)),
      Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at h; linarith

/-- Linear lower bound for integral phase families: for $c \in \{\frac{1}{6}, \frac{1}{4},
\frac{1}{3}\}$ and $t \in \mathbb{Q}$ with $\{t\} = c$ or $\{t + \frac{1}{2}\} = c$, every
integral phase family $\varphi : J \to \mathbb{Q}$ satisfies $\sum_{j \in J} \{t + \varphi(j)\}
\ge 1$ or $\sum_{j \in J} \{t + \varphi(j)\} \ge \lvert J \rvert c$. -/
theorem sum_fract_add_ge_of_isIntegralPhase {J : Type u} [Fintype J] {φ : J → ℚ}
    (hφ : IsIntegralPhase φ) {t c : ℚ}
    (hc : c = 1 / 6 ∨ c = 1 / 4 ∨ c = 1 / 3)
    (ht : Int.fract t = c ∨ Int.fract (t + 1 / 2) = c) :
    1 ≤ ∑ j : J, Int.fract (t + φ j) ∨
      (Fintype.card J : ℚ) * c ≤ ∑ j : J, Int.fract (t + φ j) := by
  have ht_val : (c = 1 / 6 ∧ (Int.fract t = 1 / 6 ∨ Int.fract t = 2 / 3)) ∨
      (c = 1 / 4 ∧ (Int.fract t = 1 / 4 ∨ Int.fract t = 3 / 4)) ∨
      (c = 1 / 3 ∧ (Int.fract t = 1 / 3 ∨ Int.fract t = 5 / 6)) := by
    have hstep : Int.fract t = c ∨ Int.fract t = c + 1 / 2 :=
      ht.imp id (fract_eq_of_fract_add_half (by rcases hc with rfl | rfl | rfl <;> norm_num))
    rcases hc with rfl | rfl | rfl <;> rcases hstep with h | h <;>
      first
      | exact Or.inl ⟨rfl, Or.inl h⟩ | exact Or.inl ⟨rfl, Or.inr (by linarith)⟩
      | exact Or.inr (Or.inl ⟨rfl, Or.inl h⟩) | exact Or.inr (Or.inl ⟨rfl, Or.inr (by linarith)⟩)
      | exact Or.inr (Or.inr ⟨rfl, Or.inl h⟩) | exact Or.inr (Or.inr ⟨rfl, Or.inr (by linarith)⟩)
  induction hφ with
  | empty _ => right; simp [Fintype.card_eq_zero]
  | halfIntSingleton φ h0 =>
    right; rw [Fintype.card_unique, Nat.cast_one, one_mul, Fintype.sum_unique,
      ← Int.fract_fract_add_fract t (φ default)]
    rcases h0 with hφ0 | hφ0 <;> rw [hφ0] <;>
      rcases ht_val with ⟨rfl, ht1 | ht1⟩ | ⟨rfl, ht1 | ht1⟩ | ⟨rfl, ht1 | ht1⟩ <;>
      rw [ht1] <;> norm_num [Int.fract]
  | @fullCyclotomicBlock K _ d φ hcyc =>
    rcases isFullCyclotomicBlock_iff.mp hcyc with ⟨hd3, hcard, _⟩
    by_cases hsmall : d = 3 ∨ d = 4 ∨ d = 6
    · right
      have hcard2 : Fintype.card K = 2 := by
        rw [hcard]; rcases hsmall with rfl | rfl | rfl <;> decide
      rw [hcard2, Nat.cast_ofNat, sum_fract_add_of_isFullCyclotomicBlock_small hsmall hcyc t,
        ← Int.fract_fract_add t, ← Int.fract_fract_add t]
      rcases hsmall with rfl | rfl | rfl <;>
        rcases ht_val with ⟨rfl, ht1 | ht1⟩ | ⟨rfl, ht1 | ht1⟩ | ⟨rfl, ht1 | ht1⟩ <;>
        rw [ht1] <;> norm_num [Int.fract]
    · push Not at hsmall
      exact Or.inl (one_le_sum_fract_add_of_isFullCyclotomicBlock (by omega) hsmall.2.2 hcyc t)
  | @sumElim J₁ J₂ _ _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add, add_mul]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : 0 ≤ ∑ j : J₁, Int.fract (t + φ₁ j) := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    have h2 : 0 ≤ ∑ j : J₂, Int.fract (t + φ₂ j) := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    rcases ih₁ with _ | _; · exact Or.inl (by linarith)
    rcases ih₂ with _ | _; · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  | @compEquiv J₁ J₂ _ _ e φ _ ih =>
    rw [Fintype.card_congr e, Fintype.sum_equiv e (fun j ↦ Int.fract (t + (φ ∘ e) j))
      (fun i ↦ Int.fract (t + φ i)) fun _ ↦ rfl]; exact ih

private lemma fract_mem_zero_half_of_sum_lt_one {J : Type u} [Fintype J] {φ : J → ℚ}
    (hφ : IsIntegralPhase φ) {t₀ : ℚ} (ht₀ : t₀ = 0 ∨ t₀ = 1 / 2)
    (hlt : ∑ j : J, Int.fract (t₀ + φ j) < 1) :
    ∀ j : J, Int.fract (φ j) = 0 ∨ Int.fract (φ j) = 1 / 2 := by
  induction hφ with
  | empty _ => exact fun j ↦ isEmptyElim j
  | halfIntSingleton _ h0 => exact fun j ↦ by rwa [Subsingleton.elim j default]
  | @fullCyclotomicBlock K _ d φ hcyc =>
    exfalso; rcases isFullCyclotomicBlock_iff.mp hcyc with ⟨hd3, _, _⟩
    have hge1 : 1 ≤ ∑ j : K, Int.fract (t₀ + φ j) := by
      by_cases hsmall : d = 3 ∨ d = 4 ∨ d = 6
      · rw [sum_fract_add_of_isFullCyclotomicBlock_small hsmall hcyc t₀]
        rcases hsmall with rfl | rfl | rfl <;> rcases ht₀ with rfl | rfl <;> norm_num [Int.fract]
      · push Not at hsmall
        exact one_le_sum_fract_add_of_isFullCyclotomicBlock (by omega) hsmall.2.2 hcyc t₀
    linarith
  | @sumElim J₁ J₂ _ _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [Fintype.sum_sum_type] at hlt; simp only [Sum.elim_inl, Sum.elim_inr] at hlt
    have h1 : 0 ≤ ∑ j : J₁, Int.fract (t₀ + φ₁ j) := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    have h2 : 0 ≤ ∑ j : J₂, Int.fract (t₀ + φ₂ j) := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    rintro (j₁ | j₂); · exact ih₁ (by linarith) j₁
    · exact ih₂ (by linarith) j₂
  | @compEquiv J₁ J₂ _ _ e φ _ ih =>
    rw [Fintype.sum_equiv e (fun j ↦ Int.fract (t₀ + (φ ∘ e) j))
      (fun i ↦ Int.fract (t₀ + φ i)) fun _ ↦ rfl] at hlt
    exact fun j ↦ ih hlt (e j)

end SpacingBounds

section MainTheorems

private lemma one_le_toroidalBaseAge_of_single_phase_profile {I J : Type u}
    [Fintype I] [Fintype J] {θ : I → ℚ} {φ : J → ℚ}
    (hφ : IsIntegralPhase φ) (hg : 5 ≤ Fintype.card I + Fintype.card J)
    {m : ℕ} (hm : Fintype.card I = m + 1)
    {δ c : ℚ} (hδ : δ = 0 ∨ δ = 1 / 2) (hc : c = 1 / 6 ∨ c = 1 / 4 ∨ c = 1 / 3)
    (e : Fin (m + 1) ≃ I) (h0 : Int.fract (θ (e 0) + δ) = c)
    (hsucc : ∀ r : Fin m, Int.fract (θ (e r.succ) + δ) = 0) :
    1 ≤ toroidalBaseAge θ φ := by
  have hsym : sym2Age θ = ((m : ℚ) + 2) * c := by
    have hage : sym2Age θ = sym2Age (fun r : Fin (m + 1) ↦ (θ ∘ e) r + δ) := by
      rcases hδ with rfl | rfl
      · simpa only [add_zero] using (sym2Age_comp_equiv e θ).symm
      · rw [sym2Age_add_half (θ ∘ e), sym2Age_comp_equiv]
    rw [hage, sym2Age_congr_fract (θ₂ := Fin.cases c (fun _ : Fin m ↦ (0 : ℚ))) fun r ↦ by
      induction r using Fin.cases with
      | zero =>
        simp only [Function.comp_apply]; rw [h0]
        rcases hc with rfl | rfl | rfl <;> norm_num [Int.fract]
      | succ r' => simp only [Function.comp_apply]; rw [hsucc r']; simp]
    exact sym2Age_fin_cases_const (by rcases hc with rfl | rfl | rfl <;> norm_num)
      (by rcases hc with rfl | rfl | rfl <;> norm_num)
  have hrow : ∑ j : J, Int.fract (θ (e 0) + φ j) ≤ tensorAge θ φ := by
    rw [tensorAge_def]
    exact Finset.single_le_sum (f := fun i ↦ ∑ j : J, Int.fract (θ i + φ j))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _) (Finset.mem_univ (e 0))
  have ht : Int.fract (θ (e 0)) = c ∨ Int.fract (θ (e 0) + 1 / 2) = c := by
    rcases hδ with rfl | rfl; · exact Or.inl (by simpa using h0)
    · exact Or.inr h0
  rw [toroidalBaseAge_def]
  rcases sum_fract_add_ge_of_isIntegralPhase hφ hc ht with hge1 | hlin
  · linarith [sym2Age_nonneg θ]
  · have hq : (5 : ℚ) ≤ (m : ℚ) + 1 + (Fintype.card J : ℚ) := by
      exact_mod_cast (by omega : 5 ≤ m + 1 + Fintype.card J)
    have hc6 : (1 / 6 : ℚ) ≤ c := by rcases hc with rfl | rfl | rfl <;> norm_num
    nlinarith

private lemma one_le_toroidalBaseAge_of_sym2Age_ne_zero {I J : Type u} [Fintype I] [Fintype J]
    {θ : I → ℚ} {φ : J → ℚ} (hθ : IsCrystallographicPhase θ) (hφ : IsIntegralPhase φ)
    (hg : 5 ≤ Fintype.card I + Fintype.card J) (hsym0 : sym2Age θ ≠ 0) :
    1 ≤ toroidalBaseAge θ φ := by
  by_contra hlt; push Not at hlt
  have hsym_lt : sym2Age θ < 1 := by linarith [toroidalBaseAge_def θ φ, tensorAge_nonneg θ φ]
  rcases isSubcanonicalCrystallographicProfile_iff.mp
      ((sym2Age_lt_one_iff_of_isCrystallographicPhase hθ hsym0).mp hsym_lt) with
    ⟨δ, hδ, e, hcases⟩
  dsimp only at hcases
  rcases hcases with ⟨h1, hc1⟩ | ⟨h2, h2cases⟩ | ⟨h3, h3_0, h3_1, h3_2⟩ |
    ⟨h4, h4_0, h4_1, h4_2, h4_3⟩
  · let e' : Fin 1 ≃ I := (finCongr h1.symm).trans e
    rcases hc1 with hc | hc | hc
    · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h1 hδ (Or.inl rfl) e'
        hc fun r ↦ Fin.elim0 r]
    · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h1 hδ
        (Or.inr (Or.inl rfl)) e' hc fun r ↦ Fin.elim0 r]
    · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h1 hδ
        (Or.inr (Or.inr rfl)) e' hc fun r ↦ Fin.elim0 r]
  · let e' : Fin 2 ≃ I := (finCongr h2.symm).trans e
    rcases h2cases with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
    · classical
      let θ' : I → ℚ := fun i ↦ θ i + δ; let φ' : J → ℚ := fun j ↦ φ j + δ
      have hshift : tensorAge θ φ = tensorAge θ' φ' := by
        rcases hδ with rfl | rfl; · simp [θ', φ']
        · exact (tensorAge_add_half θ φ).symm
      have hne01 : e' 0 ≠ e' 1 := fun h ↦ by have := e'.injective h; omega
      have huniv : (Finset.univ : Finset I) = {e' 0, e' 1} := (Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by rw [Finset.card_univ, h2, Finset.card_pair hne01])).symm
      change Int.fract (θ' (e' 0)) = 1 / 2 at hu0; change Int.fract (θ' (e' 1)) = 0 at hu1
      have hten_ge : (Fintype.card J : ℚ) * (1 / 2) ≤ tensorAge θ φ := by
        rw [hshift, tensorAge_def, huniv, Finset.sum_pair hne01, ← Finset.sum_add_distrib]
        calc (Fintype.card J : ℚ) * (1 / 2) = ∑ _j : J, (1 / 2 : ℚ) := by simp
          _ ≤ ∑ j : J, (Int.fract (θ' (e' 0) + φ' j) + Int.fract (θ' (e' 1) + φ' j)) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [← Int.fract_fract_add (θ' (e' 0)) (φ' j), hu0, add_comm (1 / 2 : ℚ),
                  ← Int.fract_fract_add (θ' (e' 1)) (φ' j), hu1, zero_add, add_comm]
                exact half_le_fract_add_fract_add_half (φ' j)
      have hr3 : (3 : ℚ) ≤ (Fintype.card J : ℚ) := by
        exact_mod_cast (by omega : 3 ≤ Fintype.card J)
      linarith [toroidalBaseAge_def θ φ, sym2Age_nonneg θ]
    · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h2 hδ (Or.inl rfl) e'
        hu0 fun r ↦ by fin_cases r; exact hu1]
    · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h2 hδ (Or.inr (Or.inl rfl)) e'
        hu0 fun r ↦ by fin_cases r; exact hu1]
  · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h3 hδ (Or.inl rfl)
      ((finCongr h3.symm).trans e) h3_0 fun r ↦ by fin_cases r; exacts [h3_1, h3_2]]
  · linarith [one_le_toroidalBaseAge_of_single_phase_profile hφ hg h4 hδ (Or.inl rfl)
      ((finCongr h4.symm).trans e) h4_0 fun r ↦ by fin_cases r; exacts [h4_1, h4_2, h4_3]]

/-- Classification of subcanonical toroidal base ages in genus $g = \lvert I \rvert + \lvert J
\rvert \ge 5$ with $\lvert I \rvert \ge 1$: if $\theta$ is crystallographic, $\varphi$ is integral,
and $0 < \lambda_V(\theta, \varphi) < 1$, then $\lvert I \rvert = 1$, $\lvert J \rvert \ge 4$,
$\lambda_V(\theta, \varphi) = \frac{1}{2}$, and up to a shift $\delta \in \{0, \frac{1}{2}\}$,
every phase in $I$ and every phase in $J \setminus \{j_0\}$ has fractional part $\frac{1}{2}$ while
$\{\varphi(j_0) + \delta\} = 0$. -/
theorem toroidalBaseAge_lt_one_imp {I J : Type u} [Fintype I] [Fintype J]
    {θ : I → ℚ} {φ : J → ℚ}
    (hθ : IsCrystallographicPhase θ) (hφ : IsIntegralPhase φ)
    (hg : 5 ≤ Fintype.card I + Fintype.card J) (hh : 1 ≤ Fintype.card I)
    (hne : toroidalBaseAge θ φ ≠ 0) (hlt : toroidalBaseAge θ φ < 1) :
    Fintype.card I = 1 ∧ 4 ≤ Fintype.card J ∧ toroidalBaseAge θ φ = 1 / 2 ∧
      ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧
        (∀ i : I, Int.fract (θ i + δ) = 1 / 2) ∧
        ∃ j₀ : J, Int.fract (φ j₀ + δ) = 0 ∧
          ∀ j : J, j ≠ j₀ → Int.fract (φ j + δ) = 1 / 2 := by
  classical
  have hsym0 : sym2Age θ = 0 := by
    by_contra h; linarith [one_le_toroidalBaseAge_of_sym2Age_ne_zero hθ hφ hg h]
  have hbase_def := toroidalBaseAge_def θ φ
  have hten_lt : tensorAge θ φ < 1 := by linarith
  have hten_ne : tensorAge θ φ ≠ 0 := fun h ↦ hne (by linarith)
  have hcase : ∃ δ t₀ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧ (t₀ = 0 ∨ t₀ = 1 / 2) ∧
      (∀ i : I, Int.fract (θ i) = t₀) ∧ (∀ i : I, Int.fract (θ i + δ) = 1 / 2) ∧
      (∀ x : ℚ, Int.fract (t₀ + x) = Int.fract (1 / 2 + (x + δ))) := by
    rcases (sym2Age_eq_zero_iff θ).mp hsym0 with hθ0 | hθh
    · refine ⟨1 / 2, 0, Or.inr rfl, Or.inl rfl, hθ0, fun i ↦ ?_, fun x ↦ ?_⟩
      · rw [← Int.fract_fract_add, hθ0 i]; norm_num [Int.fract]
      · rw [(by ring : 1 / 2 + (x + 1 / 2) = (0 + x) + 1), Int.fract_add_one]
    · exact ⟨0, 1 / 2, Or.inl rfl, Or.inr rfl, hθh, fun i ↦ by simpa using hθh i, fun _ ↦ by simp⟩
  obtain ⟨δ, t₀, hδ, ht₀, hθ_eq, hθ_shift, hrel⟩ := hcase
  have hten_eq : tensorAge θ φ = (Fintype.card I : ℚ) * ∑ j : J, Int.fract (t₀ + φ j) := by
    rw [tensorAge_def]
    have hrow : ∀ i : I, ∑ j : J, Int.fract (θ i + φ j) = ∑ j : J, Int.fract (t₀ + φ j) :=
      fun i ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← Int.fract_fract_add (θ i) (φ j), hθ_eq i]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set S := ∑ j : J, Int.fract (t₀ + φ j)
  have hS_lt : S < 1 := by
    have : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    have : (1 : ℚ) ≤ (Fintype.card I : ℚ) := by exact_mod_cast hh
    nlinarith
  have hφ_0h := fract_mem_zero_half_of_sum_lt_one hφ ht₀ hS_lt
  have hφ_shift_0h : ∀ j : J, Int.fract (φ j + δ) = 0 ∨ Int.fract (φ j + δ) = 1 / 2 := fun j ↦ by
    rw [← Int.fract_fract_add (φ j) δ]
    rcases hφ_0h j with h | h <;> rcases hδ with rfl | rfl <;> rw [h] <;> norm_num [Int.fract]
  let A : Finset J := Finset.univ.filter fun j : J ↦ Int.fract (φ j + δ) = 0
  have hS_card : S = (A.card : ℚ) * (1 / 2) := by
    have hterm : ∀ j : J, Int.fract (t₀ + φ j) =
        if Int.fract (φ j + δ) = 0 then (1 / 2 : ℚ) else 0 := fun j ↦ by
      rw [hrel (φ j), ← Int.fract_fract_add_fract (1 / 2 : ℚ) (φ j + δ)]
      rcases hφ_shift_0h j with h | h <;> rw [h] <;> norm_num [Int.fract]
    simp_rw [S, hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, A]
  have hprod_eq : tensorAge θ φ = ((Fintype.card I * A.card : ℕ) : ℚ) / 2 := by
    rw [hten_eq, hS_card]; push_cast; ring
  have hprod_pos : 0 < Fintype.card I * A.card := by
    by_contra h0; apply hten_ne; rw [hprod_eq, (by omega : Fintype.card I * A.card = 0)]; norm_num
  have hprod_lt2 : Fintype.card I * A.card < 2 := by
    exact_mod_cast (by linarith : ((Fintype.card I * A.card : ℕ) : ℚ) < 2)
  have hprod1 : Fintype.card I * A.card = 1 := by omega
  obtain ⟨hI1, hA1⟩ := mul_eq_one.mp hprod1
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hA1
  have hj₀_0 : Int.fract (φ j₀ + δ) = 0 := by
    have hm : j₀ ∈ A := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
    exact (Finset.mem_filter.mp hm).2
  refine ⟨hI1, by omega, by rw [hbase_def, hsym0, zero_add, hprod_eq, hprod1]; norm_num,
    δ, hδ, hθ_shift, j₀, hj₀_0, fun j hj ↦ (hφ_shift_0h j).resolve_left fun hz ↦ ?_⟩
  have hm : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩
  rw [hj₀_eq, Finset.mem_singleton] at hm; exact hj hm

/-- Converse calculation: for any $I$ with $\lvert I \rvert = 1$ and any $J$ containing $j_0$
(no lower bound on $\lvert J \rvert$), the order-two profile has `toroidalBaseAge θ φ = 1 / 2`. -/
theorem toroidalBaseAge_eq_half_of_subcanonical {I J : Type*} [Fintype I] [Fintype J]
    {θ : I → ℚ} {φ : J → ℚ} (hI : Fintype.card I = 1) {δ : ℚ} (hδ : δ = 0 ∨ δ = 1 / 2)
    (hθ : ∀ i : I, Int.fract (θ i + δ) = 1 / 2) {j₀ : J} (hj₀ : Int.fract (φ j₀ + δ) = 0)
    (hφ : ∀ j : J, j ≠ j₀ → Int.fract (φ j + δ) = 1 / 2) : toroidalBaseAge θ φ = 1 / 2 := by
  classical
  have hshift : toroidalBaseAge θ φ = toroidalBaseAge (fun i ↦ θ i + δ) (fun j ↦ φ j + δ) := by
    rcases hδ with rfl | rfl; · simp
    · exact (toroidalBaseAge_add_half θ φ).symm
  rw [hshift, toroidalBaseAge_def, (sym2Age_eq_zero_iff _).mpr (Or.inr hθ), zero_add, tensorAge_def]
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hI
  rw [(by ext i; simp [hi₀ i] : (Finset.univ : Finset I) = {i₀}), Finset.sum_singleton]
  have hterm : ∀ j : J, Int.fract ((θ i₀ + δ) + (φ j + δ)) = if j = j₀ then 1 / 2 else 0 := fun j ↦
    by
      rw [← Int.fract_fract_add_fract (θ i₀ + δ) (φ j + δ), hθ i₀]
      by_cases hj : j = j₀
      · subst hj; rw [hj₀]; norm_num [Int.fract]
      · rw [hφ j hj]; simp [hj]; norm_num [Int.fract]
  simp_rw [hterm]; simp

/-- Complete characterization of subcanonical toroidal base ages in genus $g \ge 5$ with
$\lvert I \rvert \ge 1$. -/
theorem toroidalBaseAge_lt_one_iff {I J : Type u} [Fintype I] [Fintype J]
    {θ : I → ℚ} {φ : J → ℚ} (hθ : IsCrystallographicPhase θ) (hφ : IsIntegralPhase φ)
    (hg : 5 ≤ Fintype.card I + Fintype.card J) (hh : 1 ≤ Fintype.card I)
    (hne : toroidalBaseAge θ φ ≠ 0) :
    toroidalBaseAge θ φ < 1 ↔
      Fintype.card I = 1 ∧ 4 ≤ Fintype.card J ∧
        ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧ (∀ i : I, Int.fract (θ i + δ) = 1 / 2) ∧
          ∃ j₀ : J, Int.fract (φ j₀ + δ) = 0 ∧
            ∀ j : J, j ≠ j₀ → Int.fract (φ j + δ) = 1 / 2 :=
  ⟨fun hlt ↦ let ⟨hI, hJ, _, hr⟩ := toroidalBaseAge_lt_one_imp hθ hφ hg hh hne hlt; ⟨hI, hJ, hr⟩,
    fun ⟨hI, _, _, hδ, hθ', _, hj₀, hφ'⟩ ↦ by
      rw [toroidalBaseAge_eq_half_of_subcanonical hI hδ hθ' hj₀ hφ']; norm_num⟩

/-- Canonicity for actions not of order two on $\mathrm{Sym}^2 W \oplus (W \otimes \Lambda)$:
if $\lvert I \rvert + \lvert J \rvert \ge 5$, $\lvert I \rvert \ge 1$, $\theta$ is
crystallographic, $\varphi$ is integral, $\lambda_V(\theta, \varphi) \ne 0$, and some phase on
$\mathrm{Sym}^2 W$ or $W \otimes \Lambda$ does not lie in $\{0, \frac{1}{2}\}$, then
$\lambda_V(\theta, \varphi) \ge 1$. -/
theorem one_le_toroidalBaseAge_of_not_order_two {I J : Type u} [Fintype I] [Fintype J]
    {θ : I → ℚ} {φ : J → ℚ} (hθ : IsCrystallographicPhase θ) (hφ : IsIntegralPhase φ)
    (hg : 5 ≤ Fintype.card I + Fintype.card J) (hh : 1 ≤ Fintype.card I)
    (hne : toroidalBaseAge θ φ ≠ 0)
    (hnot2 : (∃ i i' : I, Int.fract (θ i + θ i') ≠ 0 ∧ Int.fract (θ i + θ i') ≠ 1 / 2) ∨
      (∃ i : I, ∃ j : J, Int.fract (θ i + φ j) ≠ 0 ∧ Int.fract (θ i + φ j) ≠ 1 / 2)) :
    1 ≤ toroidalBaseAge θ φ := by
  by_contra hlt; push Not at hlt
  obtain ⟨_, _, _, δ, hδ, hθ_half, j₀, hj₀, hφ_other⟩ :=
    toroidalBaseAge_lt_one_imp hθ hφ hg hh hne hlt
  have hshift : ∀ a b : ℚ, Int.fract (a + b) = Int.fract ((a + δ) + (b + δ)) := fun a b ↦ by
    rcases hδ with rfl | rfl; · simp
    · rw [(by ring : (a + 1 / 2) + (b + 1 / 2) = (a + b) + 1), Int.fract_add_one]
  rcases hnot2 with ⟨i, i', h0, _⟩ | ⟨i, j, h0, hhalf⟩
  · apply h0; rw [hshift (θ i) (θ i'), ← Int.fract_fract_add_fract (θ i + δ) (θ i' + δ),
      hθ_half i, hθ_half i']; norm_num [Int.fract]
  · rw [hshift (θ i) (φ j), ← Int.fract_fract_add_fract (θ i + δ) (φ j + δ), hθ_half i] at h0 hhalf
    by_cases hj : j = j₀
    · subst hj; rw [hj₀] at hhalf; norm_num [Int.fract] at hhalf
    · rw [hφ_other j hj] at h0; norm_num [Int.fract] at h0

end MainTheorems

section Witnesses

private def finSuccEquivSum (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := by induction i using Fin.cases <;> rfl
  right_inv s := by rcases s with a | b; · fin_cases a; rfl
                    · rfl

private lemma isIntegralPhase_const_fin (c : ℚ) (hc : Int.fract c = 0 ∨ Int.fract c = 1 / 2) :
    ∀ n : ℕ, IsIntegralPhase (fun _ : Fin n ↦ c)
  | 0 => .empty _
  | n + 1 => by
    have hcomp := IsIntegralPhase.compEquiv (finSuccEquivSum n)
      (.sumElim (.halfIntSingleton (fun _ : Fin 1 ↦ c) hc) (isIntegralPhase_const_fin c hc n))
    have heq : Sum.elim (fun _ : Fin 1 ↦ c) (fun _ : Fin n ↦ c) ∘ finSuccEquivSum n =
        (fun _ : Fin (n + 1) ↦ c) := by ext i; induction i using Fin.cases <;> rfl
    rwa [heq] at hcomp

private lemma exists_toroidalBaseAge_eq_half_fin (n : ℕ) :
    ∃ (θ : Fin 1 → ℚ) (φ : Fin (n + 1) → ℚ),
      IsCrystallographicPhase θ ∧ IsIntegralPhase φ ∧ toroidalBaseAge θ φ = 1 / 2 := by
  have hφ : IsIntegralPhase (Fin.cases (0 : ℚ) (fun _ : Fin n ↦ (1 / 2 : ℚ))) := by
    have hcomp := IsIntegralPhase.compEquiv (finSuccEquivSum n)
      (.sumElim (.halfIntSingleton (fun _ : Fin 1 ↦ (0 : ℚ)) (Or.inl (by norm_num [Int.fract])))
        (isIntegralPhase_const_fin (1 / 2) (Or.inr (by norm_num [Int.fract])) n))
    have heq : Sum.elim (fun _ : Fin 1 ↦ (0 : ℚ)) (fun _ : Fin n ↦ (1 / 2 : ℚ)) ∘
        finSuccEquivSum n = Fin.cases (0 : ℚ) (fun _ : Fin n ↦ (1 / 2 : ℚ)) := by
      ext i; induction i using Fin.cases <;> rfl
    rwa [heq] at hcomp
  refine ⟨fun _ ↦ 1 / 2, Fin.cases 0 (fun _ : Fin n ↦ 1 / 2),
    .halfIntSingleton _ (Or.inr (by norm_num [Int.fract])), hφ, ?_⟩
  refine toroidalBaseAge_eq_half_of_subcanonical (Fintype.card_fin 1) (Or.inl rfl)
    (fun _ ↦ by norm_num [Int.fract]) (j₀ := 0) (by norm_num [Int.fract]) fun j hj ↦ ?_
  induction j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ _ => simp; norm_num [Int.fract]

/-- Concrete witness in genus $5$ ($h = 1$, $r = 4$): $\theta = (\frac{1}{2})$,
$\varphi = (0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$ achieves $\lambda_V = \frac{1}{2}$. -/
theorem exists_toroidalBaseAge_eq_half_five :
    ∃ (θ : Fin 1 → ℚ) (φ : Fin 4 → ℚ),
      IsCrystallographicPhase θ ∧ IsIntegralPhase φ ∧ toroidalBaseAge θ φ = 1 / 2 :=
  exists_toroidalBaseAge_eq_half_fin 3

/-- Concrete witness in genus $6$ ($h = 1$, $r = 5$): $\theta = (\frac{1}{2})$,
$\varphi = (0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$ achieves
$\lambda_V = \frac{1}{2}$. -/
theorem exists_toroidalBaseAge_eq_half_six :
    ∃ (θ : Fin 1 → ℚ) (φ : Fin 5 → ℚ),
      IsCrystallographicPhase θ ∧ IsIntegralPhase φ ∧ toroidalBaseAge θ φ = 1 / 2 :=
  exists_toroidalBaseAge_eq_half_fin 4

/-- Sharpness witness for `one_le_toroidalBaseAge_of_not_order_two` in genus $5$ ($h = 1$,
$r = 4$): $\theta = (\frac{1}{6})$ and $\varphi = (\frac{1}{6}, \frac{5}{6}, 0, 0)$ satisfy
$\lambda_V(\theta, \varphi) = \frac{1}{3} + \frac{2}{3} = 1$ with non-order-two action. -/
theorem exists_toroidalBaseAge_eq_one_non_order_two :
    ∃ (θ : Fin 1 → ℚ) (φ : Fin 4 → ℚ),
      IsCrystallographicPhase θ ∧ IsIntegralPhase φ ∧
        ((∃ i i' : Fin 1, Int.fract (θ i + θ i') ≠ 0 ∧ Int.fract (θ i + θ i') ≠ 1 / 2) ∨
          (∃ i : Fin 1, ∃ j : Fin 4, Int.fract (θ i + φ j) ≠ 0 ∧
            Int.fract (θ i + φ j) ≠ 1 / 2)) ∧
        toroidalBaseAge θ φ = 1 := by
  let θ : Fin 1 → ℚ := fun _ ↦ 1 / 6
  let φ₆ : Fin 2 → ℚ := ![1 / 6, 5 / 6]
  let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  let φ : Fin 4 → ℚ := Sum.elim φ₆ (fun _ : Fin 2 ↦ (0 : ℚ)) ∘ e4
  have hθ_cyc : IsCyclotomicHalfBlock 6 θ := isCyclotomicHalfBlock_iff.mpr
    ⟨by omega, by decide, fun _ ↦ 1, fun _ ↦
      ⟨le_rfl, by norm_num, Nat.coprime_one_left 6, by norm_num [θ, Int.fract]⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hφ₆_blk : IsFullCyclotomicBlock 6 φ₆ := isFullCyclotomicBlock_iff.mpr
    ⟨by omega, by decide, ![1, 5], fun j ↦ by
      fin_cases j <;> exact ⟨by norm_num, by norm_num, by decide, by norm_num [φ₆, Int.fract]⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hφ_int : IsIntegralPhase φ := .compEquiv e4 (.sumElim (.fullCyclotomicBlock hφ₆_blk)
    (isIntegralPhase_const_fin 0 (Or.inl (by norm_num [Int.fract])) 2))
  refine ⟨θ, φ, .cyclotomicBlock hθ_cyc, hφ_int,
    Or.inl ⟨0, 0, by norm_num [θ, Int.fract], by norm_num [θ, Int.fract]⟩, ?_⟩
  rw [toroidalBaseAge_def]
  have hsym : sym2Age θ = 1 / 3 := by
    have h2 := two_mul_sym2Age θ; simp [θ] at h2; norm_num [Int.fract] at h2; linarith
  have hten : tensorAge θ φ = 2 / 3 := by
    have h1 := tensorAge_comp_equiv (Equiv.refl (Fin 1)) e4 θ (Sum.elim φ₆ (fun _ : Fin 2 ↦ 0))
    change tensorAge θ φ = tensorAge θ (Sum.elim φ₆ (fun _ : Fin 2 ↦ 0)) at h1
    rw [h1, tensorAge_def, Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [θ, φ₆, Int.fract]
  linarith

/-- Negative witness on the nontrivial carrier `Fin 2`: the constant zero family is not a full
cyclotomic block of order $3$. -/
theorem not_isFullCyclotomicBlock_zero : ¬ IsFullCyclotomicBlock 3 (0 : Fin 2 → ℚ) := by
  intro h; rcases isFullCyclotomicBlock_iff.mp h with ⟨_, _, k, hk_prop, _⟩
  obtain ⟨h1, _, _, hfr⟩ := hk_prop 0; simp only [Pi.zero_apply, Int.fract_zero] at hfr
  have : (1 : ℚ) ≤ (k 0 : ℚ) := by exact_mod_cast h1
  linarith

/-- Negative witness on the nontrivial carrier `Fin 2`: the constant family $(\frac{1}{3},
\frac{1}{3})$ is not an integral phase family. -/
theorem not_isIntegralPhase_const_one_third :
    ¬ IsIntegralPhase (fun _ : Fin 2 ↦ (1 / 3 : ℚ)) := by
  intro h
  have h0h := fract_mem_zero_half_of_sum_lt_one h (t₀ := 0) (Or.inl rfl)
    (by simp; norm_num [Int.fract]) 0
  norm_num [Int.fract] at h0h

end Witnesses

end TauCeti.AlgebraicGeometry.AbelianVariety
