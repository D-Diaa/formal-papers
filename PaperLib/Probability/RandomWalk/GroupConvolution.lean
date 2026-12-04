module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Convolution Random Walks on Groups, Spectral Radius, Exponential Tilting, and Harmonic Bounds

This module develops discrete random walks on an arbitrary group $G$ driven by a probability mass
function $\mu \in \mathcal{P}(G)$ (`PMF G`):

1. **Group convolution and convolution powers**: `PMF.mulConv`, `PMF.mulConvPow`, associativity,
   identity laws, pointwise formulas in $\overline{\mathbb{R}}_{\ge 0}$ and $\mathbb{R}$,
   pushforward compatibility under group homomorphisms $\varphi : G \to^* H$, supermultiplicativity
   $(\mu^{*(m+n)})(gh) \ge (\mu^{*m})(g)(\mu^{*n})(h)$, and exact finite-path summation formulas
   over $G^n$ and $S_\mu^n$.
2. **Non-degeneracy, aperiodicity, and symmetry**: `PMF.IsNonDegenerate` (semigroup generation by
   the support of $\mu$, equivalent to strict positivity of $\mu^{*n}(g)$ for some $n \ge 1$),
   `PMF.IsAperiodic` (eventual positivity of $\mu^{*n}(1)$), and `PMF.IsSymmetric`.
3. **Spectral radius and Fekete convergence**: `PMF.spectralRadius`, bounds
   $0 \le \lambda(G, \mu) \le 1$, strict positivity for non-degenerate walks, homomorphism
   monotonicity $\lambda(G, \mu) \le \lambda(H, \varphi_* \mu)$, and convergence
   $\lim_{n \to \infty} (\mu^{*n}(1))^{1/n} = \lambda(G, \mu)$ under aperiodicity.
4. **Exponential tilting**: `PMF.expTilt` for a positive real character
   $h : G \to^* \mathbb{R}_{>0}$ with summable weight $Z = \sum_{g \in G} \mu(g) h(g)$,
   preserving support, non-degeneracy, and aperiodicity while scaling convolution powers and
   spectral radius by $Z^{-1}$.
5. **Random walk operator and harmonic spectral-radius bound**: `PMF.walkOp`, `PMF.IsHarmonic`,
   $\lambda$-harmonic spectral-radius upper bound `PMF.spectralRadius_le_of_isHarmonic`, and
   `[Nontrivial]` witnesses on `Multiplicative ℤ` and point masses.

## Main declarations

- `PMF.mulConv`, `PMF.mulConv_def`, `PMF.mulConv_apply_eq_tsum`, `PMF.toReal_mulConv_apply`,
  `PMF.mulConv_assoc`, `PMF.pure_one_mulConv`, `PMF.mulConv_pure_one`, `PMF.map_mulConv`.
- `PMF.mulConvPow`, `PMF.mulConvPow_zero`, `PMF.mulConvPow_succ`, `PMF.mulConvPow_one`,
  `PMF.mulConvPow_add`, `PMF.mulConvPow_succ_left`, `PMF.map_mulConvPow`,
  `PMF.mul_le_mulConvPow_add`, `PMF.toReal_mul_le_mulConvPow_add`,
  `PMF.mulConvPow_apply_eq_tsum_fin`, `PMF.toReal_mulConvPow_apply_eq_tsum_fin`.
- `PMF.IsNonDegenerate`, `PMF.isNonDegenerate_def`, `PMF.isNonDegenerate_iff`,
  `PMF.isNonDegenerate_iff_exists_pos_mulConvPow`, `PMF.IsNonDegenerate.map_of_surjective`.
- `PMF.IsAperiodic`, `PMF.isAperiodic_def`, `PMF.isAperiodic_iff`, `PMF.IsSymmetric`.
- `PMF.spectralRadius`, `PMF.spectralRadius_def`, `PMF.spectralRadius_nonneg`,
  `PMF.spectralRadius_le_one`, `PMF.spectralRadius_pos_of_isNonDegenerate`,
  `PMF.spectralRadius_le_map`, `PMF.tendsto_returnProb_rpow_inv_of_isAperiodic`.
- `PMF.expTilt`, `PMF.toReal_expTilt_apply`, `PMF.support_expTilt`,
  `PMF.toReal_mulConvPow_expTilt`, `PMF.spectralRadius_expTilt`.
- `PMF.walkOp`, `PMF.IsHarmonic`, `PMF.spectralRadius_le_of_isHarmonic`.
- `PMF.intSimpleWalk`, `PMF.isNonDegenerate_intSimpleWalk`, `PMF.not_isNonDegenerate_pure_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Finset InnerProductSpace Pointwise Topology

namespace PMF

section RealAPI

variable {α : Type*} (μ : PMF α)

private lemma toReal_apply_le_one (x : α) : (μ x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)

/-- Real singleton weights of a `PMF` have sum `1`. -/
theorem hasSum_toReal : HasSum (fun x : α ↦ (μ x).toReal) 1 := by
  have hsum := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
  have heq : ∑' x : α, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]
  rwa [heq] at hsum

/-- Real singleton weights of a `PMF` are summable. -/
theorem summable_toReal : Summable (fun x : α ↦ (μ x).toReal) :=
  μ.hasSum_toReal.summable

/-- The `tsum` of the real singleton weights of a `PMF` equals `1`. -/
theorem tsum_toReal_eq_one : ∑' x : α, (μ x).toReal = 1 :=
  μ.hasSum_toReal.tsum_eq

/-- Strict positivity of `(μ x).toReal` characterizes membership in `μ.support`. -/
theorem toReal_apply_pos_iff (x : α) : 0 < (μ x).toReal ↔ x ∈ μ.support := by
  rw [ENNReal.toReal_pos_iff, μ.apply_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, μ.apply_lt_top x⟩⟩

/-- Real pushforward mass formula:
`((μ.map f) y).toReal = ∑' x, Set.indicator {x | f x = y} (fun x ↦ (μ x).toReal) x`. -/
theorem toReal_map_apply {β : Type*} (f : α → β) (y : β) :
    ((μ.map f) y).toReal =
      ∑' x : α, Set.indicator {x : α | f x = y} (fun x ↦ (μ x).toReal) x := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun x ↦ by split_ifs <;> simp [μ.apply_ne_top])]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : f x = y
  · simp [hx]
  · simp [hx, Ne.symm hx]

/-- Real pushforward mass formula summed over the fiber `{x : α // f x = y}`. -/
theorem toReal_map_apply_subtype {β : Type*} (f : α → β) (y : β) :
    ((μ.map f) y).toReal = ∑' x : {x : α // f x = y}, (μ x.1).toReal := by
  rw [μ.toReal_map_apply f y]
  exact (tsum_subtype {x : α | f x = y} (fun x ↦ (μ x).toReal)).symm

end RealAPI

section GroupConvolution

variable {G H : Type*} [Group G] [Group H]

/-- Multiplicative group convolution `(μ * ν)` of two probability mass functions on `G`, given by
pushing forward `μ × ν` along `(s, t) ↦ s * t`. -/
def mulConv (μ ν : PMF G) : PMF G :=
  μ.bind fun s ↦ ν.map fun t ↦ s * t

/-- Definitional unfolding of `PMF.mulConv`. -/
theorem mulConv_def (μ ν : PMF G) :
    μ.mulConv ν = μ.bind fun s ↦ ν.map fun t ↦ s * t := rfl

/-- Explicit `ℝ≥0∞` convolution formula `(μ.mulConv ν) g = ∑' s : G, μ s * ν (s⁻¹ * g)`. -/
@[simp, grind =]
theorem mulConv_apply_eq_tsum (μ ν : PMF G) (g : G) :
    μ.mulConv ν g = ∑' s : G, μ s * ν (s⁻¹ * g) := by
  classical
  rw [mulConv_def, PMF.bind_apply]
  refine tsum_congr fun s ↦ ?_
  rw [PMF.map_apply, tsum_eq_single (s⁻¹ * g)]
  · simp
  · intro t ht
    have hneq : g ≠ s * t := fun h ↦ ht (eq_inv_mul_of_mul_eq h.symm)
    simp [hneq]

/-- Explicit real convolution formula
`((μ.mulConv ν) g).toReal = ∑' s, (μ s).toReal * (ν (s⁻¹ * g)).toReal`. -/
theorem toReal_mulConv_apply (μ ν : PMF G) (g : G) :
    ((μ.mulConv ν) g).toReal = ∑' s : G, (μ s).toReal * (ν (s⁻¹ * g)).toReal := by
  rw [mulConv_apply_eq_tsum, ENNReal.tsum_toReal_eq]
  · simp_rw [ENNReal.toReal_mul]
  · intro s; exact ENNReal.mul_ne_top (μ.apply_ne_top s) (ν.apply_ne_top (s⁻¹ * g))

/-- Summability of the real convolution integrand `s ↦ (μ s).toReal * (ν (s⁻¹ * g)).toReal`. -/
theorem summable_toReal_mulConv (μ ν : PMF G) (g : G) :
    Summable (fun s : G ↦ (μ s).toReal * (ν (s⁻¹ * g)).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (ν.toReal_apply_le_one (s⁻¹ * g)))
    μ.summable_toReal

/-- Symmetric change-of-variables formula `(μ.mulConv ν) g = ∑' t : G, μ (g * t⁻¹) * ν t`. -/
theorem mulConv_apply_eq_tsum_right (μ ν : PMF G) (g : G) :
    μ.mulConv ν g = ∑' t : G, μ (g * t⁻¹) * ν t := by
  rw [mulConv_apply_eq_tsum]
  refine (Equiv.tsum_eq ((Equiv.inv G).trans (Equiv.mulLeft g))
    fun t ↦ μ t * ν (t⁻¹ * g)).symm.trans ?_
  refine tsum_congr fun t ↦ ?_
  simp [mul_assoc]

/-- Associativity of multiplicative group convolution on `PMF G`. -/
theorem mulConv_assoc (μ ν ρ : PMF G) :
    (μ.mulConv ν).mulConv ρ = μ.mulConv (ν.mulConv ρ) := by
  simp only [mulConv_def, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, mul_assoc]

/-- Left identity for group convolution: `(PMF.pure 1).mulConv μ = μ`. -/
@[simp]
theorem pure_one_mulConv (μ : PMF G) : (PMF.pure 1).mulConv μ = μ := by
  simp only [mulConv_def, PMF.pure_bind, one_mul]
  exact μ.map_id

/-- Right identity for group convolution: `μ.mulConv (PMF.pure 1) = μ`. -/
@[simp]
theorem mulConv_pure_one (μ : PMF G) : μ.mulConv (PMF.pure 1) = μ := by
  simp [mulConv_def, PMF.pure_map, mul_one, PMF.bind_pure]

/-- Support of a group convolution is the pointwise product `μ.support * ν.support`. -/
@[simp]
theorem support_mulConv (μ ν : PMF G) :
    (μ.mulConv ν).support = μ.support * ν.support := by
  ext g
  simp only [Set.mem_mul, PMF.mem_support_iff, mulConv_apply_eq_tsum, ne_eq, tsum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hs
    exact ⟨s, h1, s⁻¹ * g, h2, mul_inv_cancel_left s g⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, mul_ne_zero hx (by simpa using hy)⟩

/-- Pushforward along a group homomorphism respects group convolution. -/
@[simp]
theorem map_mulConv (φ : G →* H) (μ ν : PMF G) :
    (μ.mulConv ν).map φ = (μ.map φ).mulConv (ν.map φ) := by
  simp [mulConv_def, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, map_mul]

/-- The `n`-th convolution power `μ^{* n}` of a probability mass function `μ : PMF G`. -/
def mulConvPow (μ : PMF G) : ℕ → PMF G
  | 0 => PMF.pure 1
  | n + 1 => (mulConvPow μ n).mulConv μ

/-- Base case `μ^{* 0} = PMF.pure 1`. -/
@[simp, grind =]
theorem mulConvPow_zero (μ : PMF G) : μ.mulConvPow 0 = PMF.pure 1 := rfl

/-- Inductive step `μ^{* (n + 1)} = μ^{* n} * μ`. -/
@[simp, grind =]
theorem mulConvPow_succ (μ : PMF G) (n : ℕ) :
    μ.mulConvPow (n + 1) = (μ.mulConvPow n).mulConv μ := rfl

/-- First convolution power `μ^{* 1} = μ`. -/
@[grind =]
theorem mulConvPow_one (μ : PMF G) : μ.mulConvPow 1 = μ := by
  rw [mulConvPow_succ, mulConvPow_zero, pure_one_mulConv]

/-- Additivity of convolution powers: `μ^{* (m + n)} = μ^{* m} * μ^{* n}`. -/
theorem mulConvPow_add (μ : PMF G) (m n : ℕ) :
    μ.mulConvPow (m + n) = (μ.mulConvPow m).mulConv (μ.mulConvPow n) := by
  induction n with
  | zero => rw [Nat.add_zero, mulConvPow_zero, mulConv_pure_one]
  | succ n ih => rw [← Nat.add_assoc, mulConvPow_succ, ih, mulConvPow_succ, mulConv_assoc]

/-- Left-peeling step `μ^{* (n + 1)} = μ * μ^{* n}`. -/
theorem mulConvPow_succ_left (μ : PMF G) (n : ℕ) :
    μ.mulConvPow (n + 1) = μ.mulConv (μ.mulConvPow n) := by
  rw [show n + 1 = 1 + n by omega, mulConvPow_add, mulConvPow_one]

/-- Real evaluation of `μ^{* (n + 1)} g` as `∑' s, (μ s).toReal * (μ^{* n} (s⁻¹ * g)).toReal`. -/
theorem toReal_mulConvPow_succ_left (μ : PMF G) (n : ℕ) (g : G) :
    (μ.mulConvPow (n + 1) g).toReal =
      ∑' s : G, (μ s).toReal * (μ.mulConvPow n (s⁻¹ * g)).toReal := by
  rw [mulConvPow_succ_left, toReal_mulConv_apply]

/-- Pushforward along a group homomorphism commutes with convolution powers. -/
@[simp]
theorem map_mulConvPow (φ : G →* H) (μ : PMF G) (n : ℕ) :
    (μ.mulConvPow n).map φ = (μ.map φ).mulConvPow n := by
  induction n with
  | zero => simp [mulConvPow_zero, PMF.pure_map]
  | succ n ih => rw [mulConvPow_succ, mulConvPow_succ, map_mulConv, ih]

/-- Supermultiplicativity in `ℝ≥0∞`: `μ^{* m} g * μ^{* n} h ≤ μ^{* (m + n)} (g * h)`. -/
theorem mul_le_mulConvPow_add (μ : PMF G) (m n : ℕ) (g h : G) :
    μ.mulConvPow m g * μ.mulConvPow n h ≤ μ.mulConvPow (m + n) (g * h) := by
  rw [mulConvPow_add, mulConv_apply_eq_tsum]
  have hle := le_tsum (fun s : G ↦ μ.mulConvPow m s * μ.mulConvPow n (s⁻¹ * (g * h))) g
  simpa using hle

/-- Supermultiplicativity in `ℝ`:
`(μ^{* m} g).toReal * (μ^{* n} h).toReal ≤ (μ^{* (m + n)} (g * h)).toReal`. -/
theorem toReal_mul_le_mulConvPow_add (μ : PMF G) (m n : ℕ) (g h : G) :
    (μ.mulConvPow m g).toReal * (μ.mulConvPow n h).toReal ≤
      (μ.mulConvPow (m + n) (g * h)).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ((μ.mulConvPow (m + n)).apply_ne_top (g * h))
    (μ.mul_le_mulConvPow_add m n g h)

/-- Supermultiplicativity of transition weights along shifted targets in `ℝ`:
`(μ^{* k} (g * h⁻¹)).toReal * (μ^{* n} h).toReal ≤ (μ^{* (n + k)} g).toReal`. -/
theorem toReal_mul_le_mulConvPow_add_target (μ : PMF G) (n k : ℕ) (g h : G) :
    (μ.mulConvPow k (g * h⁻¹)).toReal * (μ.mulConvPow n h).toReal ≤
      (μ.mulConvPow (n + k) g).toReal := by
  simpa [add_comm, mul_assoc] using μ.toReal_mul_le_mulConvPow_add k n (g * h⁻¹) h

/-- Exact finite-path formula for `μ^{* n} g` in `ℝ≥0∞` as a sum over `Fin n → G`. -/
theorem mulConvPow_apply_eq_tsum_fin (μ : PMF G) (n : ℕ) (g : G) :
    μ.mulConvPow n g =
      ∑' s : Fin n → G, Set.indicator {s : Fin n → G | (List.ofFn s).prod = g}
        (fun s ↦ ∏ i : Fin n, μ (s i)) s := by
  classical
  induction n generalizing g with
  | zero =>
    rw [tsum_fintype]
    simp only [mulConvPow_zero, PMF.pure_apply, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty,
      Finset.prod_empty, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hg : g = 1
    · subst hg; simp
    · simp [hg, Ne.symm hg]
  | succ n ih =>
    let e : (Fin (n + 1) → G) ≃ G × (Fin n → G) :=
      { toFun := fun s ↦ (s 0, Fin.tail s)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun s ↦ Fin.cons_self_tail s
        right_inv := fun _ ↦ rfl }
    rw [mulConvPow_succ_left, mulConv_apply_eq_tsum]
    have hstep (a : G) :
        μ a * μ.mulConvPow n (a⁻¹ * g) =
          ∑' t : Fin n → G,
            Set.indicator {t : Fin n → G | a * (List.ofFn t).prod = g}
              (fun t ↦ μ a * ∏ i : Fin n, μ (t i)) t := by
      rw [ih (a⁻¹ * g), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      have heq : ((List.ofFn t).prod = a⁻¹ * g) ↔ (a * (List.ofFn t).prod = g) :=
        ⟨fun h ↦ by rw [h, mul_inv_cancel_left], fun h ↦ eq_inv_mul_of_mul_eq h⟩
      by_cases hcond : a * (List.ofFn t).prod = g
      · have hm1 : t ∈ {t : Fin n → G | a * (List.ofFn t).prod = g} := hcond
        have hm2 : t ∈ {s : Fin n → G | (List.ofFn s).prod = a⁻¹ * g} := heq.mpr hcond
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hn1 : t ∉ {t : Fin n → G | a * (List.ofFn t).prod = g} := hcond
        have hn2 : t ∉ {s : Fin n → G | (List.ofFn s).prod = a⁻¹ * g} := mt heq.mp hcond
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, mul_zero]
    simp_rw [hstep]
    have hprod :
        (∑' (s : G) (t : Fin n → G),
          Set.indicator {t : Fin n → G | s * (List.ofFn t).prod = g}
            (fun t ↦ μ s * ∏ i : Fin n, μ (t i)) t) =
          ∑' p : G × (Fin n → G),
            Set.indicator {t : Fin n → G | p.1 * (List.ofFn t).prod = g}
              (fun t ↦ μ p.1 * ∏ i : Fin n, μ (t i)) p.2 :=
      (tsum_prod' (f := fun p : G × (Fin n → G) ↦
        Set.indicator {t : Fin n → G | p.1 * (List.ofFn t).prod = g}
          (fun t ↦ μ p.1 * ∏ i : Fin n, μ (t i)) p.2)).symm
    rw [hprod, ← Equiv.tsum_eq e.symm]
    refine tsum_congr fun ⟨a, t⟩ ↦ ?_
    have he0 : e.symm (a, t) 0 = a := rfl
    have he1 (i : Fin n) : e.symm (a, t) i.succ = t i := rfl
    have hprod2 : (∏ i : Fin (n + 1), μ (e.symm (a, t) i)) = μ a * ∏ i : Fin n, μ (t i) := by
      rw [Fin.prod_univ_succ, he0]
      simp_rw [he1]
    simp [Set.indicator_apply, List.ofFn_succ, he0, he1, hprod2]

/-- Exact real finite-path formula for `(μ^{* n} g).toReal` as a sum over `Fin n → G`. -/
theorem toReal_mulConvPow_apply_eq_tsum_fin (μ : PMF G) (n : ℕ) (g : G) :
    (μ.mulConvPow n g).toReal =
      ∑' s : Fin n → G, Set.indicator {s : Fin n → G | (List.ofFn s).prod = g}
        (fun s ↦ ∏ i : Fin n, (μ (s i)).toReal) s := by
  classical
  rw [mulConvPow_apply_eq_tsum_fin, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun s ↦ ?_
    by_cases hs : (List.ofFn s).prod = g
    · have hm : s ∈ {s : Fin n → G | (List.ofFn s).prod = g} := hs
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ENNReal.toReal_prod]
    · have hn : s ∉ {s : Fin n → G | (List.ofFn s).prod = g} := hs
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, ENNReal.toReal_zero]
  · intro s
    by_cases hs : (List.ofFn s).prod = g
    · have hm : s ∈ {s : Fin n → G | (List.ofFn s).prod = g} := hs
      rw [Set.indicator_of_mem hm]
      exact ENNReal.prod_ne_top fun i _ ↦ μ.apply_ne_top (s i)
    · have hn : s ∉ {s : Fin n → G | (List.ofFn s).prod = g} := hs
      rw [Set.indicator_of_notMem hn]
      exact ENNReal.zero_ne_top

/-- Support restriction: a word `s : Fin n → G` with nonzero `∏ i, μ (s i)` takes values in
`μ.support`. -/
theorem toReal_mulConvPow_apply_eq_tsum_fin_support (μ : PMF G) (n : ℕ) (g : G) :
    (μ.mulConvPow n g).toReal =
      ∑' s : Fin n → μ.support,
        Set.indicator {s : Fin n → μ.support | (List.ofFn (fun i ↦ (s i).1)).prod = g}
          (fun s ↦ ∏ i : Fin n, (μ (s i).1).toReal) s := by
  classical
  rw [toReal_mulConvPow_apply_eq_tsum_fin]
  let f : (Fin n → G) → ℝ := fun s ↦
    Set.indicator {s : Fin n → G | (List.ofFn s).prod = g}
      (fun s ↦ ∏ i : Fin n, (μ (s i)).toReal) s
  have hf_zero : ∀ s : Fin n → G, s ∉ {s : Fin n → G | ∀ i, s i ∈ μ.support} → f s = 0 := by
    intro s hs
    simp only [Set.mem_ofPred_eq, not_forall] at hs
    obtain ⟨i, hi⟩ := hs
    have hzero : (μ (s i)).toReal = 0 := by simp [(μ.apply_eq_zero_iff (s i)).mpr hi]
    have hprod : ∏ j : Fin n, (μ (s j)).toReal = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    by_cases hcond : (List.ofFn s).prod = g
    · have hm : s ∈ {s : Fin n → G | (List.ofFn s).prod = g} := hcond
      simp [f, Set.indicator_of_mem hm, hprod]
    · have hn : s ∉ {s : Fin n → G | (List.ofFn s).prod = g} := hcond
      simp [f, Set.indicator_of_notMem hn]
  let e : (Fin n → μ.support) ≃ {s : Fin n → G // ∀ i, s i ∈ μ.support} :=
    { toFun := fun s ↦ ⟨fun i ↦ (s i).1, fun i ↦ (s i).2⟩
      invFun := fun s i ↦ ⟨s.1 i, s.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change (∑' s : Fin n → G, f s) = _
  rw [← tsum_subtype_eq_of_support_subset (s := {s : Fin n → G | ∀ i, s i ∈ μ.support})
    (fun s hs ↦ by by_contra hmem; exact hs (hf_zero s hmem))]
  exact (Equiv.tsum_eq e (fun s ↦ f s.1)).symm

end GroupConvolution

section NonDegenerateAperiodicSymmetric

variable {G H : Type*} [Group G] [Group H]

/-- A probability mass function `μ : PMF G` is *non-degenerate* if its support generates `G` as a
semigroup. -/
def IsNonDegenerate (μ : PMF G) : Prop :=
  Subsemigroup.closure μ.support = ⊤

/-- Definitional unfolding of `PMF.IsNonDegenerate`. -/
theorem isNonDegenerate_def (μ : PMF G) :
    μ.IsNonDegenerate = (Subsemigroup.closure μ.support = ⊤) := rfl

/-- Equivalence characterization of `PMF.IsNonDegenerate`. -/
@[simp, grind =]
theorem isNonDegenerate_iff {μ : PMF G} :
    μ.IsNonDegenerate ↔ Subsemigroup.closure μ.support = ⊤ := Iff.rfl

/-- An element `g : G` belongs to `Subsemigroup.closure μ.support` if and only if there exists a
positive integer step `n ≥ 1` with `0 < μ^{* n} g`. -/
theorem mem_subsemigroupClosure_support_iff_exists_pos_mulConvPow (μ : PMF G) (g : G) :
    g ∈ Subsemigroup.closure μ.support ↔ ∃ n : ℕ, 0 < n ∧ 0 < μ.mulConvPow n g := by
  constructor
  · intro hg
    induction hg using Subsemigroup.closure_induction with
    | mem x hx =>
      refine ⟨1, Nat.one_pos, ?_⟩
      simpa [mulConvPow_one, PMF.apply_pos_iff] using hx
    | mul x y _ _ ihx ihy =>
      obtain ⟨m, hm, hx⟩ := ihx
      obtain ⟨n, hn, hy⟩ := ihy
      refine ⟨m + n, Nat.add_pos_left hm n, ?_⟩
      exact lt_of_lt_of_le (ENNReal.mul_pos hx.ne' hy.ne') (μ.mul_le_mulConvPow_add m n x y)
  · rintro ⟨n, hn, hpos⟩
    have hmem : g ∈ (μ.mulConvPow n).support := (PMF.apply_pos_iff _ _).mp hpos
    clear hpos
    induction n, hn using Nat.le_induction generalizing g with
    | base =>
      rw [mulConvPow_one] at hmem
      exact Subsemigroup.subset_closure hmem
    | succ k _ ih =>
      rw [mulConvPow_succ, support_mulConv] at hmem
      rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, rfl⟩
      exact (Subsemigroup.closure μ.support).mul_mem (ih a ha) (Subsemigroup.subset_closure hb)

/-- A probability mass function `μ` is non-degenerate if and only if every `g : G` is reachable
in some positive number of steps `n ≥ 1` with `0 < μ^{* n} g`. -/
theorem isNonDegenerate_iff_exists_pos_mulConvPow {μ : PMF G} :
    μ.IsNonDegenerate ↔ ∀ g : G, ∃ n : ℕ, 0 < n ∧ 0 < μ.mulConvPow n g := by
  rw [isNonDegenerate_iff, Subsemigroup.eq_top_iff']
  exact forall_congr' fun g ↦ mem_subsemigroupClosure_support_iff_exists_pos_mulConvPow μ g

/-- Non-degeneracy gives positive real reachability `(μ^{* n} g).toReal > 0` for some `n ≥ 1`. -/
theorem IsNonDegenerate.exists_pos_toReal_mulConvPow {μ : PMF G} (hμ : μ.IsNonDegenerate)
    (g : G) : ∃ n : ℕ, 0 < n ∧ 0 < (μ.mulConvPow n g).toReal := by
  obtain ⟨n, hn, hpos⟩ := isNonDegenerate_iff_exists_pos_mulConvPow.mp hμ g
  exact ⟨n, hn, (PMF.toReal_apply_pos_iff _ _).mpr ((PMF.apply_pos_iff _ _).mp hpos)⟩

/-- If `μ` is non-degenerate, its support generates `G` as a subgroup as well. -/
theorem IsNonDegenerate.subgroup_closure_support_eq_top {μ : PMF G} (hμ : μ.IsNonDegenerate) :
    Subgroup.closure μ.support = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hg : g ∈ Subsemigroup.closure μ.support := by rw [hμ]; trivial
  induction hg using Subsemigroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure hx
  | mul _ _ _ _ hx hy => exact Subgroup.mul_mem _ hx hy

/-- Pushforward along a surjective group homomorphism preserves non-degeneracy. -/
theorem IsNonDegenerate.map_of_surjective {μ : PMF G} (hμ : μ.IsNonDegenerate)
    {φ : G →* H} (hφ : Function.Surjective φ) : (μ.map φ).IsNonDegenerate := by
  rw [isNonDegenerate_iff_exists_pos_mulConvPow]
  intro h
  obtain ⟨g, rfl⟩ := hφ h
  obtain ⟨n, hn, hpos⟩ := isNonDegenerate_iff_exists_pos_mulConvPow.mp hμ g
  refine ⟨n, hn, ?_⟩
  rw [← map_mulConvPow, PMF.apply_pos_iff, PMF.mem_support_map_iff]
  exact ⟨g, (PMF.apply_pos_iff _ _).mp hpos, rfl⟩

/-- A probability mass function `μ : PMF G` is *aperiodic* if there exists `n₀ ≥ 1` such that
`μ^{* n} 1 > 0` for all `n ≥ n₀`. -/
def IsAperiodic (μ : PMF G) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 < μ.mulConvPow n 1

/-- Definitional unfolding of `PMF.IsAperiodic`. -/
theorem isAperiodic_def (μ : PMF G) :
    μ.IsAperiodic = (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 < μ.mulConvPow n 1) := rfl

/-- Equivalence characterization of `PMF.IsAperiodic`. -/
@[simp, grind =]
theorem isAperiodic_iff {μ : PMF G} :
    μ.IsAperiodic ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 < μ.mulConvPow n 1 := Iff.rfl

/-- Real characterization of aperiodicity. -/
theorem isAperiodic_iff_toReal {μ : PMF G} :
    μ.IsAperiodic ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 < (μ.mulConvPow n 1).toReal := by
  simp only [isAperiodic_iff, PMF.toReal_apply_pos_iff, PMF.apply_pos_iff]

/-- Pushforward along a group homomorphism preserves aperiodicity. -/
theorem IsAperiodic.map {μ : PMF G} (hμ : μ.IsAperiodic) (φ : G →* H) :
    (μ.map φ).IsAperiodic := by
  rcases hμ with ⟨n₀, hn₀, hpos⟩
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  rw [← map_mulConvPow, PMF.apply_pos_iff, PMF.mem_support_map_iff]
  exact ⟨1, (PMF.apply_pos_iff _ _).mp (hpos n hn), map_one φ⟩

/-- A probability mass function `μ : PMF G` is *symmetric* if `μ g⁻¹ = μ g` for all `g : G`. -/
def IsSymmetric (μ : PMF G) : Prop :=
  ∀ g : G, μ g⁻¹ = μ g

/-- Definitional unfolding of `PMF.IsSymmetric`. -/
theorem isSymmetric_def (μ : PMF G) : μ.IsSymmetric = (∀ g : G, μ g⁻¹ = μ g) := rfl

/-- Equivalence characterization of `PMF.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff {μ : PMF G} : μ.IsSymmetric ↔ ∀ g : G, μ g⁻¹ = μ g := Iff.rfl

end NonDegenerateAperiodicSymmetric

section SpectralRadius

variable {G H : Type*} [Group G] [Group H]

/-- The *spectral radius* of the random walk `(G, μ)` is
$\lambda(G, \mu) := \limsup_{n \to \infty} (\mu^{* n}(1))^{1/n}$. -/
def spectralRadius (μ : PMF G) : ℝ :=
  limsup (fun n : ℕ ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) atTop

/-- Definitional unfolding of `PMF.spectralRadius`. -/
theorem spectralRadius_def (μ : PMF G) :
    μ.spectralRadius =
      limsup (fun n : ℕ ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) atTop := rfl

private lemma rpow_inv_le_one_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    x ^ ((n : ℝ)⁻¹) ≤ 1 :=
  Real.rpow_le_one hx0 hx1 (by positivity)

/-- Eventual upper boundedness of `n ↦ ((μ^{* n} 1).toReal) ^ (1 / n)`. -/
theorem isBoundedUnder_returnProb_rpow_inv (μ : PMF G) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) :=
  isBoundedUnder_of_eventually_le (a := (1 : ℝ)) <|
    Eventually.of_forall fun (m : ℕ) ↦
      rpow_inv_le_one_of_le_one ENNReal.toReal_nonneg
        ((μ.mulConvPow m).toReal_apply_le_one 1) m

/-- Eventual coboundedness of `n ↦ ((μ^{* n} 1).toReal) ^ (1 / n)`. -/
theorem isCoboundedUnder_returnProb_rpow_inv (μ : PMF G) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) :=
  isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
    Eventually.of_forall fun (k : ℕ) ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg ((k : ℝ)⁻¹)

/-- The spectral radius satisfies `0 ≤ μ.spectralRadius`. -/
theorem spectralRadius_nonneg (μ : PMF G) : 0 ≤ μ.spectralRadius :=
  le_limsup_of_frequently_le
    (Frequently.of_forall fun (k : ℕ) ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg ((k : ℝ)⁻¹))
    μ.isBoundedUnder_returnProb_rpow_inv

/-- The spectral radius satisfies `μ.spectralRadius ≤ 1`. -/
theorem spectralRadius_le_one (μ : PMF G) : μ.spectralRadius ≤ 1 :=
  limsup_le_of_le μ.isCoboundedUnder_returnProb_rpow_inv <|
    Eventually.of_forall fun k ↦
      rpow_inv_le_one_of_le_one ENNReal.toReal_nonneg ((μ.mulConvPow k).toReal_apply_le_one 1) k

/-- Homomorphism monotonicity: `μ.spectralRadius ≤ (μ.map φ).spectralRadius` for any
`φ : G →* H`. -/
theorem spectralRadius_le_map (μ : PMF G) (φ : G →* H) :
    μ.spectralRadius ≤ (μ.map φ).spectralRadius := by
  classical
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    μ.isCoboundedUnder_returnProb_rpow_inv (μ.map φ).isBoundedUnder_returnProb_rpow_inv
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
  rw [← map_mulConvPow, PMF.toReal_map_apply]
  have h1 : (μ.mulConvPow n 1).toReal =
      Set.indicator {g : G | φ g = 1} (fun g ↦ (μ.mulConvPow n g).toReal) 1 := by
    simp [map_one]
  rw [h1]
  exact le_hasSum ((μ.mulConvPow n).summable_toReal.indicator _).hasSum 1
    fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

private lemma mulConvPow_mul_one_ge_pow (μ : PMF G) (k : ℕ) :
    ∀ m : ℕ, ((μ.mulConvPow k 1).toReal) ^ m ≤ (μ.mulConvPow (m * k) 1).toReal
  | 0 => by simp
  | m + 1 => by
    rw [Nat.add_one_mul, pow_succ]
    refine (mul_le_mul_of_nonneg_right (mulConvPow_mul_one_ge_pow μ k m)
      ENNReal.toReal_nonneg).trans ?_
    simpa [mul_one] using μ.toReal_mul_le_mulConvPow_add (m * k) k 1 1

/-- If `μ` is non-degenerate, its spectral radius is strictly positive: `0 < μ.spectralRadius`. -/
theorem spectralRadius_pos_of_isNonDegenerate {μ : PMF G} (hμ : μ.IsNonDegenerate) :
    0 < μ.spectralRadius := by
  obtain ⟨k, hk, hpos⟩ := hμ.exists_pos_toReal_mulConvPow 1
  set r : ℝ := ((μ.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hpos _
  have hfreq : ∃ᶠ n : ℕ in atTop, r ≤ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹) := by
    rw [frequently_atTop]
    intro N
    refine ⟨(N + 1) * k, Nat.le_trans (Nat.le_add_right N 1) (Nat.le_mul_of_pos_right _ hk), ?_⟩
    have hpow : r ^ ((N + 1) * k) ≤ (μ.mulConvPow ((N + 1) * k) 1).toReal := by
      have hrk : r ^ k = (μ.mulConvPow k 1).toReal := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
      calc r ^ ((N + 1) * k) = (r ^ k) ^ (N + 1) := by rw [mul_comm, pow_mul]
        _ = ((μ.mulConvPow k 1).toReal) ^ (N + 1) := by rw [hrk]
        _ ≤ (μ.mulConvPow ((N + 1) * k) 1).toReal := mulConvPow_mul_one_ge_pow μ k (N + 1)
    have hmk_pos : (0 : ℝ) < (((N + 1) * k : ℕ) : ℝ) := by positivity
    calc r = (r ^ ((N + 1) * k)) ^ ((((N + 1) * k : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hmk_pos.ne',
            Real.rpow_one]
      _ ≤ ((μ.mulConvPow ((N + 1) * k) 1).toReal) ^ ((((N + 1) * k : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hr.le _) hpow (by positivity)
  exact lt_of_lt_of_le hr (le_limsup_of_frequently_le hfreq μ.isBoundedUnder_returnProb_rpow_inv)

/-- Fekete limit under aperiodicity: if `μ` is aperiodic, then `((μ^{* n} 1).toReal) ^ (1 / n)`
converges to `μ.spectralRadius`. -/
theorem tendsto_returnProb_rpow_inv_of_isAperiodic {μ : PMF G} (hμ : μ.IsAperiodic) :
    Tendsto (fun n : ℕ ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 μ.spectralRadius) := by
  rcases hμ with ⟨n₀, hn₀, hpos⟩
  have hp_pos (n : ℕ) (hn : n₀ ≤ n) : 0 < (μ.mulConvPow n 1).toReal :=
    (PMF.toReal_apply_pos_iff _ _).mpr ((PMF.apply_pos_iff _ _).mp (hpos n hn))
  set a : ℕ → ℝ := fun n ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)
  have hlim_ge (m : ℕ) (hm : n₀ ≤ m) (l : ℝ) (hl : l < a m) : ∀ᶠ n in atTop, l < a n := by
    by_cases hl0 : l < 0
    · exact Eventually.of_forall fun n ↦
        lt_of_lt_of_le hl0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    push Not at hl0
    have hm_pos : 0 < m := hn₀.trans hm
    have hpm : 0 < (μ.mulConvPow m 1).toReal := hp_pos m hm
    have ham_pos : 0 < a m := Real.rpow_pos_of_pos hpm _
    let R := Finset.Ico n₀ (n₀ + m)
    have hR_ne : R.Nonempty := ⟨n₀, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hm_pos⟩⟩
    let cmin : ℝ := R.inf' hR_ne (fun r ↦ (μ.mulConvPow r 1).toReal)
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      exact hp_pos r (Finset.mem_Ico.mp hr).1
    have hbound_n (n : ℕ) (hn : n₀ + m ≤ n) :
        a m * cmin ^ ((n : ℝ)⁻¹) ≤ a n := by
      have hn_pos : 0 < n := by omega
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      let q : ℕ := (n - n₀) / m
      let r : ℕ := n₀ + (n - n₀) % m
      have hqr : q * m + r = n := by
        have hdm := Nat.div_add_mod (n - n₀) m
        rw [mul_comm] at hdm
        dsimp only [q, r]
        omega
      have hr_mem : r ∈ R := Finset.mem_Ico.mpr
        ⟨Nat.le_add_right n₀ _, Nat.add_lt_add_left (Nat.mod_lt _ hm_pos) n₀⟩
      have hcmin_le_r : cmin ≤ (μ.mulConvPow r 1).toReal := Finset.inf'_le _ hr_mem
      have hsuper : (μ.mulConvPow m 1).toReal ^ q * cmin ≤ (μ.mulConvPow n 1).toReal := by
        calc (μ.mulConvPow m 1).toReal ^ q * cmin
            ≤ (μ.mulConvPow m 1).toReal ^ q * (μ.mulConvPow r 1).toReal := by
              gcongr
          _ ≤ (μ.mulConvPow (q * m) 1).toReal * (μ.mulConvPow r 1).toReal :=
              mul_le_mul_of_nonneg_right (mulConvPow_mul_one_ge_pow μ m q) ENNReal.toReal_nonneg
          _ ≤ (μ.mulConvPow (q * m + r) (1 * 1)).toReal :=
              μ.toReal_mul_le_mulConvPow_add (q * m) r 1 1
          _ = (μ.mulConvPow n 1).toReal := by rw [hqr, mul_one]
      have hq_le : (q * m : ℕ) ≤ n := by omega
      have hpm_le : (μ.mulConvPow m 1).toReal ≤ 1 := (μ.mulConvPow m).toReal_apply_le_one 1
      have hpow_ge : (μ.mulConvPow m 1).toReal ^ ((n : ℝ) / m) ≤ (μ.mulConvPow m 1).toReal ^ q := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_ge hpm hpm_le ?_
        rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
        exact_mod_cast hq_le
      have ham_pow : (μ.mulConvPow m 1).toReal ^ ((n : ℝ) / m) = (a m) ^ n := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpm.le, inv_mul_eq_div]
      have hprod_le : (a m) ^ n * cmin ≤ (μ.mulConvPow n 1).toReal := by
        rw [← ham_pow]
        exact le_trans (mul_le_mul_of_nonneg_right hpow_ge hcmin_pos.le) hsuper
      have hrpow_le : ((a m) ^ n * cmin) ^ ((n : ℝ)⁻¹) ≤ a n :=
        Real.rpow_le_rpow (mul_nonneg (pow_nonneg ham_pos.le _) hcmin_pos.le) hprod_le
          (by positivity)
      have hsplit : ((a m) ^ n * cmin) ^ ((n : ℝ)⁻¹) = a m * cmin ^ ((n : ℝ)⁻¹) := by
        rw [Real.mul_rpow (pow_nonneg ham_pos.le _) hcmin_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul ham_pos.le, mul_inv_cancel₀ hn_real.ne',
          Real.rpow_one]
      exact hsplit ▸ hrpow_le
    have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have htend_cmin : Tendsto (fun n : ℕ ↦ a m * cmin ^ ((n : ℝ)⁻¹)) atTop (𝓝 (a m * 1)) := by
      refine tendsto_const_nhds.mul ?_
      have hc : Tendsto (fun x : ℝ ↦ cmin ^ x) (𝓝 0) (𝓝 (cmin ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hcmin_pos.ne').tendsto
      rw [Real.rpow_zero] at hc
      exact hc.comp htend_inv
    rw [mul_one] at htend_cmin
    have hev_lt : ∀ᶠ n : ℕ in atTop, l < a m * cmin ^ ((n : ℝ)⁻¹) :=
      htend_cmin.eventually (Ioi_mem_nhds hl)
    filter_upwards [hev_lt, eventually_ge_atTop (n₀ + m)] with n hln hn
    exact lt_of_lt_of_le hln (hbound_n n hn)
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hfreq : ∃ᶠ m : ℕ in atTop, l < a m :=
      frequently_lt_of_lt_limsup μ.isCoboundedUnder_returnProb_rpow_inv hl
    obtain ⟨m, hm, ham⟩ := (frequently_atTop.mp hfreq) n₀
    exact hlim_ge m hm l ham
  · exact eventually_lt_of_limsup_lt hu μ.isBoundedUnder_returnProb_rpow_inv

end SpectralRadius

section ExponentialTilting

variable {G : Type*} [Group G]

/-- Exponential tilt `μ_h` of `μ : PMF G` along a strictly positive homomorphism `h : G →* ℝ`
whose total weight `Z = ∑' g, (μ g).toReal * h g` is finite (`Summable`):
`expTilt μ h hs g = (μ g * ENNReal.ofReal (h g)) / ENNReal.ofReal Z`. -/
def expTilt (μ : PMF G) (h : G →* ℝ) (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) : PMF G :=
  PMF.normalize (fun g : G ↦ μ g * ENNReal.ofReal (h g))
    (by
      intro hzero
      have h1 : μ 1 * ENNReal.ofReal (h 1) = 0 := (tsum_eq_zero_iff.mp hzero) 1
      have hm : (μ : G → ℝ≥0∞) ≠ 0 := fun h0 ↦ by
        have := μ.tsum_coe; simp [h0] at this
      obtain ⟨g, hg⟩ := Function.ne_iff.mp hm
      have hg0 := (tsum_eq_zero_iff.mp hzero) g
      rcases mul_eq_zero.mp hg0 with h_mu | h_h
      · exact hg h_mu
      · rw [ENNReal.ofReal_eq_zero] at h_h
        exact (hpos g).not_ge h_h)
    (by
      have hne_top (g : G) : μ g * ENNReal.ofReal (h g) ≠ ∞ :=
        ENNReal.mul_ne_top (μ.apply_ne_top g) ENNReal.ofReal_ne_top
      have heq : (fun g : G ↦ μ g * ENNReal.ofReal (h g)) =
          fun g : G ↦ ENNReal.ofReal ((μ g).toReal * h g) := by
        funext g
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top g)]
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun g ↦ mul_nonneg ENNReal.toReal_nonneg (hpos g).le) hs]
      exact ENNReal.ofReal_ne_top)

/-- Normalization constant `Z(μ, h) = ∑' g, (μ g).toReal * h g`. -/
def expTiltNorm (μ : PMF G) (h : G →* ℝ) : ℝ :=
  ∑' g : G, (μ g).toReal * h g

/-- Positivity of the normalization constant `expTiltNorm μ h`. -/
theorem expTiltNorm_pos (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) :
    0 < expTiltNorm μ h := by
  obtain ⟨g₀, hg₀⟩ := μ.support_nonempty
  have hg₀_pos : 0 < (μ g₀).toReal * h g₀ :=
    mul_pos ((μ.toReal_apply_pos_iff g₀).mpr hg₀) (hpos g₀)
  exact lt_of_lt_of_le hg₀_pos
    (hs.le_tsum g₀ fun g _ ↦ mul_nonneg ENNReal.toReal_nonneg (hpos g).le)

/-- Real singleton weight of `expTilt μ h hpos hs`:
`((expTilt μ h hpos hs) g).toReal = (μ g).toReal * h g / expTiltNorm μ h`. -/
theorem toReal_expTilt_apply (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) (g : G) :
    ((μ.expTilt h hpos hs) g).toReal = (μ g).toReal * h g / expTiltNorm μ h := by
  have heq : (fun x : G ↦ μ x * ENNReal.ofReal (h x)) =
      fun x : G ↦ ENNReal.ofReal ((μ x).toReal * h x) := by
    funext x
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top x)]
  have htsum : ∑' x : G, μ x * ENNReal.ofReal (h x) = ENNReal.ofReal (expTiltNorm μ h) := by
    rw [heq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hpos x).le)
      hs).symm
  simp only [expTilt, PMF.normalize_apply, htsum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hpos g).le,
    ENNReal.toReal_ofReal (expTiltNorm_pos μ hpos hs).le, div_eq_mul_inv]

/-- Exponential tilting preserves support: `(expTilt μ h hpos hs).support = μ.support`. -/
@[simp]
theorem support_expTilt (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) :
    (μ.expTilt h hpos hs).support = μ.support := by
  ext g
  simp only [← PMF.toReal_apply_pos_iff, toReal_expTilt_apply]
  have hZ := expTiltNorm_pos μ hpos hs
  constructor
  · intro hlt
    have hmul : 0 < (μ g).toReal * h g := (div_pos_iff_of_pos_right hZ).mp hlt
    exact (mul_pos_iff_of_pos_right (hpos g)).mp hmul
  · intro hlt
    exact div_pos (mul_pos hlt (hpos g)) hZ

/-- Exponential tilting preserves non-degeneracy. -/
theorem IsNonDegenerate.expTilt {μ : PMF G} (hμ : μ.IsNonDegenerate)
    {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) :
    (μ.expTilt h hpos hs).IsNonDegenerate := by
  rw [isNonDegenerate_iff, support_expTilt]
  exact hμ

/-- Exact convolution-power scaling under exponential tilting:
`((expTilt μ h hpos hs)^{* n} g).toReal = (expTiltNorm μ h)⁻¹ ^ n * (μ^{* n} g).toReal * h g`. -/
theorem toReal_mulConvPow_expTilt (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) (n : ℕ) (g : G) :
    ((μ.expTilt h hpos hs).mulConvPow n g).toReal =
      (expTiltNorm μ h)⁻¹ ^ n * (μ.mulConvPow n g).toReal * h g := by
  induction n generalizing g with
  | zero =>
    by_cases hg : g = 1
    · subst hg; simp [map_one]
    · simp [hg]
  | succ n ih =>
    have hZ := expTiltNorm_pos μ hpos hs
    rw [toReal_mulConvPow_succ_left, toReal_mulConvPow_succ_left]
    have hstep (s : G) :
        ((μ.expTilt h hpos hs) s).toReal * ((μ.expTilt h hpos hs).mulConvPow n (s⁻¹ * g)).toReal =
          ((expTiltNorm μ h)⁻¹ ^ (n + 1) * h g) *
            ((μ s).toReal * (μ.mulConvPow n (s⁻¹ * g)).toReal) := by
      rw [toReal_expTilt_apply, ih (s⁻¹ * g)]
      have hmul : h (s⁻¹ * g) = (h s)⁻¹ * h g := by
        have h1 : h s * h s⁻¹ = 1 := by rw [← h.map_mul, mul_inv_cancel, h.map_one]
        have hspos : h s ≠ 0 := (hpos s).ne'
        rw [h.map_mul, eq_inv_of_mul_eq_one_right h1]
      rw [hmul, pow_succ']
      have hspos : h s ≠ 0 := (hpos s).ne'
      have hZne : expTiltNorm μ h ≠ 0 := hZ.ne'
      field_simp
    simp_rw [hstep, tsum_mul_left]
    ring

/-- At `g = 1`, `((expTilt μ h hpos hs)^{* n} 1).toReal = Z⁻¹ ^ n * (μ^{* n} 1).toReal`. -/
theorem toReal_mulConvPow_expTilt_one (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) (n : ℕ) :
    ((μ.expTilt h hpos hs).mulConvPow n 1).toReal =
      (expTiltNorm μ h)⁻¹ ^ n * (μ.mulConvPow n 1).toReal := by
  simpa [map_one] using toReal_mulConvPow_expTilt μ hpos hs n 1

/-- Exponential tilting preserves aperiodicity. -/
theorem IsAperiodic.expTilt {μ : PMF G} (hμ : μ.IsAperiodic)
    {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) :
    (μ.expTilt h hpos hs).IsAperiodic := by
  rw [isAperiodic_iff_toReal] at hμ ⊢
  rcases hμ with ⟨n₀, hn₀, hret⟩
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  rw [toReal_mulConvPow_expTilt_one]
  exact mul_pos (pow_pos (inv_pos.mpr (expTiltNorm_pos μ hpos hs)) n) (hret n hn)

/-- Spectral radius scaling under exponential tilting:
`(expTilt μ h hpos hs).spectralRadius = μ.spectralRadius / expTiltNorm μ h`. -/
theorem spectralRadius_expTilt (μ : PMF G) {h : G →* ℝ} (hpos : ∀ g : G, 0 < h g)
    (hs : Summable (fun g : G ↦ (μ g).toReal * h g)) :
    (μ.expTilt h hpos hs).spectralRadius = μ.spectralRadius / expTiltNorm μ h := by
  have hZ := expTiltNorm_pos μ hpos hs
  set c : ℝ := (expTiltNorm μ h)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ
  have hc : 0 ≤ c := hc_pos.le
  set u : ℕ → ℝ := fun n ↦ ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)
  have heq : (fun n : ℕ ↦ (((μ.expTilt h hpos hs).mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) =ᶠ[atTop]
      fun n : ℕ ↦ c * u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [toReal_mulConvPow_expTilt_one, Real.mul_rpow (pow_nonneg hc n) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast c n, ← Real.rpow_mul hc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rw [spectralRadius_def, spectralRadius_def, limsup_congr heq]
  have hcobd_cu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ c * u n) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
      Eventually.of_forall fun (k : ℕ) ↦
        mul_nonneg hc (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hbd_cu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ c * u n) :=
    isBoundedUnder_of_eventually_le (a := c) <|
      Eventually.of_forall fun (k : ℕ) ↦
        mul_le_of_le_one_right hc (rpow_inv_le_one_of_le_one
          ENNReal.toReal_nonneg ((μ.mulConvPow k).toReal_apply_le_one 1) k)
  have hle1 : limsup (fun n : ℕ ↦ c * u n) atTop ≤ c * limsup u atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (limsup u atTop) (div_pos hε hc_pos))
      μ.isBoundedUnder_returnProb_rpow_inv
    have hlim : limsup (fun n : ℕ ↦ c * u n) atTop ≤ c * (limsup u atTop + ε / c) := by
      refine limsup_le_of_le hcobd_cu ?_
      filter_upwards [hev] with n hn
      exact mul_le_mul_of_nonneg_left hn.le hc
    calc limsup (fun n : ℕ ↦ c * u n) atTop
        ≤ c * (limsup u atTop + ε / c) := hlim
      _ = c * limsup u atTop + ε := by field_simp
  have hle2 : c * limsup u atTop ≤ limsup (fun n : ℕ ↦ c * u n) atTop := by
    set L := limsup (fun n : ℕ ↦ c * u n) atTop
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim : limsup u atTop ≤ c⁻¹ * (L + ε) := by
      refine limsup_le_of_le μ.isCoboundedUnder_returnProb_rpow_inv ?_
      have hev' := eventually_lt_of_limsup_lt (lt_add_of_pos_right L hε) hbd_cu
      filter_upwards [hev'] with n hn
      exact (le_inv_mul_iff₀ hc_pos).mpr hn.le
    calc c * limsup u atTop
        ≤ c * (c⁻¹ * (L + ε)) := mul_le_mul_of_nonneg_left hlim hc
      _ = L + ε := mul_inv_cancel_left₀ hc_pos.ne' (L + ε)
  rw [le_antisymm hle1 hle2, div_eq_mul_inv, mul_comm]

end ExponentialTilting

section RandomWalkHarmonic

variable {G : Type*} [Group G]

/-- The random walk averaging operator `(P_μ f)(g) = ∑' s : G, (μ s).toReal * f (g * s)`
for `f : G → ℝ`. -/
def walkOp (μ : PMF G) (f : G → ℝ) (g : G) : ℝ :=
  ∑' s : G, (μ s).toReal * f (g * s)

/-- Definitional unfolding of `PMF.walkOp`. -/
theorem walkOp_def (μ : PMF G) (f : G → ℝ) (g : G) :
    walkOp μ f g = ∑' s : G, (μ s).toReal * f (g * s) := rfl

private lemma summable_mulConvPow_mul_bounded (μ : PMF G) {f : G → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, f x ≤ C) (n : ℕ) (g : G) :
    Summable fun s : G ↦ (μ.mulConvPow n s).toReal * f (g * s) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _))
    (fun _ ↦ mul_le_mul_of_nonneg_left (hC _) ENNReal.toReal_nonneg)
    ((μ.mulConvPow n).summable_toReal.mul_right C)

private lemma walkOp_succ_tsum (μ : PMF G) {f : G → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, f x ≤ C) (n : ℕ) (g : G) :
    (∑' t : G, (μ t).toReal * ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s)) =
      ∑' s : G, (μ.mulConvPow (n + 1) s).toReal * f (g * s) := by
  have h1s : Summable fun t : G ↦
      (μ t).toReal * ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s) := by
    have hinner_le (t : G) : ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s) ≤ C := by
      have h0 : 0 ≤ C := (hf_nn 1).trans (hC 1)
      calc ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s)
          ≤ ∑' s : G, (μ.mulConvPow n s).toReal * C :=
            Summable.tsum_le_tsum
              (fun s ↦ mul_le_mul_of_nonneg_left (hC _) ENNReal.toReal_nonneg)
              (summable_mulConvPow_mul_bounded μ hf_nn hC n (g * t))
              ((μ.mulConvPow n).summable_toReal.mul_right C)
        _ = C := by rw [tsum_mul_right, tsum_toReal_eq_one, one_mul]
    exact Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg
        (tsum_nonneg fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _)))
      (fun t ↦ mul_le_mul_of_nonneg_left (hinner_le t) ENNReal.toReal_nonneg)
      (μ.summable_toReal.mul_right C)
  have h2s : Summable fun u : G ↦ (μ.mulConvPow (n + 1) u).toReal * f (g * u) :=
    summable_mulConvPow_mul_bounded μ hf_nn hC (n + 1) g
  have hLHS_nn : 0 ≤ ∑' t : G, (μ t).toReal * ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s) :=
    tsum_nonneg fun t ↦ mul_nonneg ENNReal.toReal_nonneg
      (tsum_nonneg fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _))
  have hRHS_nn : 0 ≤ ∑' u : G, (μ.mulConvPow (n + 1) u).toReal * f (g * u) :=
    tsum_nonneg fun u ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _)
  have henn :
      ENNReal.ofReal
          (∑' t : G, (μ t).toReal * ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s)) =
        ENNReal.ofReal (∑' u : G, (μ.mulConvPow (n + 1) u).toReal * f (g * u)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg
        (tsum_nonneg fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _))) h1s]
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _)) h2s]
    have hterm1 (t : G) :
        ENNReal.ofReal ((μ t).toReal * ∑' s : G, (μ.mulConvPow n s).toReal * f (g * t * s)) =
          ∑' u : G, μ t * μ.mulConvPow n (t⁻¹ * u) * ENNReal.ofReal (f (g * u)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top t),
        ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _))
          (summable_mulConvPow_mul_bounded μ hf_nn hC n (g * t)),
        ← ENNReal.tsum_mul_left]
      let et : G ≃ G :=
        { toFun := fun u ↦ t⁻¹ * u
          invFun := fun s ↦ t * s
          left_inv := mul_inv_cancel_left t
          right_inv := inv_mul_cancel_left t }
      rw [← Equiv.tsum_eq et]
      refine tsum_congr fun u ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((μ.mulConvPow n).apply_ne_top _)]
      change μ t * ((μ.mulConvPow n) (t⁻¹ * u) * ENNReal.ofReal (f (g * t * (t⁻¹ * u)))) = _
      rw [mul_assoc g t (t⁻¹ * u), mul_inv_cancel_left, ← mul_assoc]
    have hterm2 (u : G) :
        ENNReal.ofReal ((μ.mulConvPow (n + 1) u).toReal * f (g * u)) =
          ∑' t : G, μ t * μ.mulConvPow n (t⁻¹ * u) * ENNReal.ofReal (f (g * u)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((μ.mulConvPow (n + 1)).apply_ne_top u),
        mulConvPow_succ_left, mulConv_apply_eq_tsum, ← ENNReal.tsum_mul_right]
    simp_rw [hterm1, hterm2]
    exact tsum_comm
  have htr := congrArg ENNReal.toReal henn
  rwa [ENNReal.toReal_ofReal hLHS_nn, ENNReal.toReal_ofReal hRHS_nn] at htr

/-- Iterated random walk operator formula for bounded nonnegative `f : G → ℝ`:
`(walkOp μ)^[n] f g = ∑' s : G, (μ.mulConvPow n s).toReal * f (g * s)`. -/
theorem walkOp_iterate_eq_tsum (μ : PMF G) {f : G → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bd : ∃ C : ℝ, ∀ x, f x ≤ C) :
    ∀ (n : ℕ) (g : G), (walkOp μ)^[n] f g = ∑' s : G, (μ.mulConvPow n s).toReal * f (g * s)
  | 0, g => by
    simp only [Function.iterate_zero, id_eq, mulConvPow_zero]
    rw [tsum_eq_single (1 : G)]
    · simp
    · intro s hs
      have hp : (PMF.pure (1 : G) s).toReal = 0 := by
        rw [PMF.pure_apply, ite_eq_right hs, ENNReal.toReal_zero]
      rw [hp, zero_mul]
  | n + 1, g => by
    rcases hf_bd with ⟨C, hC⟩
    rw [Function.iterate_succ_apply']
    have hpt (t : G) :
        (walkOp μ)^[n] f (g * t) = ∑' s : G, (μ.mulConvPow n s).toReal * f ((g * t) * s) :=
      walkOp_iterate_eq_tsum μ hf_nn ⟨C, hC⟩ n (g * t)
    simp_rw [walkOp_def, hpt]
    exact walkOp_succ_tsum μ hf_nn hC n g

/-- A function `f : G → ℝ` is *`c`-harmonic* for `μ` if `walkOp μ f = c • f`. -/
def IsHarmonic (μ : PMF G) (c : ℝ) (f : G → ℝ) : Prop :=
  ∀ g : G, walkOp μ f g = c * f g

/-- Definitional unfolding of `PMF.IsHarmonic`. -/
theorem isHarmonic_def (μ : PMF G) (c : ℝ) (f : G → ℝ) :
    μ.IsHarmonic c f = (∀ g : G, walkOp μ f g = c * f g) := rfl

/-- Iteration of `c`-harmonicity: if `f` is `c`-harmonic, then
`(walkOp μ)^[n] f g = c ^ n * f g` for all `n` and `g`. -/
theorem IsHarmonic.iterate {μ : PMF G} {c : ℝ} {f : G → ℝ} (hf : μ.IsHarmonic c f) :
    ∀ (n : ℕ) (g : G), (walkOp μ)^[n] f g = c ^ n * f g
  | 0, g => by simp
  | n + 1, g => by
    rw [Function.iterate_succ_apply]
    have hstep : walkOp μ f = fun x ↦ c * f x := funext hf
    have hc_hom : ∀ k : ℕ, ∀ (g : G), (walkOp μ)^[k] (fun x ↦ c * f x) g =
        c * ((walkOp μ)^[k] f g) := fun k ↦ by
      induction k with
      | zero => intro _g; rfl
      | succ k ih =>
        intro g'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp_rw [walkOp_def, ih]
        have heq (s : G) : (μ s).toReal * (c * (walkOp μ)^[k] f (g' * s)) =
            c * ((μ s).toReal * (walkOp μ)^[k] f (g' * s)) := by ring
        simp_rw [heq, tsum_mul_left]
    rw [hstep, hc_hom n g, hf.iterate n g, pow_succ']; ring

/-- **Harmonic Spectral-Radius Bound**: if `f : G → ℝ` is strictly positive, bounded, and
`c`-harmonic with `c > 0`, then `μ.spectralRadius ≤ c`. -/
theorem spectralRadius_le_of_isHarmonic {μ : PMF G} {c : ℝ} (hc : 0 < c)
    {f : G → ℝ} (hf_pos : ∀ g, 0 < f g) (hf_bd : ∃ C : ℝ, ∀ g, f g ≤ C)
    (hharm : μ.IsHarmonic c f) : μ.spectralRadius ≤ c := by
  have h1_le (n : ℕ) : (μ.mulConvPow n 1).toReal * f 1 ≤ c ^ n * f 1 := by
    have heq := (walkOp_iterate_eq_tsum μ (fun g ↦ (hf_pos g).le) hf_bd n 1).symm.trans
      (hharm.iterate n 1)
    rcases hf_bd with ⟨C, hC⟩
    have hsum := summable_mulConvPow_mul_bounded μ (fun g ↦ (hf_pos g).le) hC n 1
    have hle := hsum.le_tsum (1 : G) fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_pos _).le
    rw [one_mul] at hle
    exact hle.trans_eq heq
  have hret (n : ℕ) (hn : 1 ≤ n) :
      ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹) ≤ c := by
    have hpow : (μ.mulConvPow n 1).toReal ≤ c ^ n :=
      le_of_mul_le_mul_right (h1_le n) (hf_pos 1)
    have hn_pos : (0 : ℝ) < n := by positivity
    calc ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)
        ≤ (c ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow ENNReal.toReal_nonneg hpow (by positivity)
      _ = c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hn_pos.ne',
            Real.rpow_one]
  exact limsup_le_of_le μ.isCoboundedUnder_returnProb_rpow_inv <|
    (eventually_ge_atTop 1).mono hret

end RandomWalkHarmonic

section BasicWitnesses

/-- Simple symmetric nearest-neighbor random walk on `Multiplicative ℤ` supported at `±1`. -/
def intSimpleWalk : PMF (Multiplicative ℤ) :=
  PMF.ofFinset
    (fun x : Multiplicative ℤ ↦
      if x = Multiplicative.ofAdd (1 : ℤ) ∨ x = Multiplicative.ofAdd (-1 : ℤ) then
        (2⁻¹ : ℝ≥0∞)
      else 0)
    {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}
    (by
      have hne : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (-1 : ℤ) := by decide
      rw [Finset.sum_pair hne]
      simp [ENNReal.inv_two_add_inv_two])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [ite_eq_right (not_or.mpr hx)])

/-- Evaluation of `PMF.intSimpleWalk` in `ℝ`. -/
@[simp]
theorem toReal_intSimpleWalk_apply (x : Multiplicative ℤ) :
    (intSimpleWalk x).toReal =
      if x = Multiplicative.ofAdd (1 : ℤ) ∨ x = Multiplicative.ofAdd (-1 : ℤ) then
        (1 / 2 : ℝ)
      else 0 := by
  simp only [intSimpleWalk, PMF.ofFinset_apply]
  split_ifs <;> norm_num

/-- `intSimpleWalk` is non-degenerate on `Multiplicative ℤ`. -/
theorem isNonDegenerate_intSimpleWalk : intSimpleWalk.IsNonDegenerate := by
  rw [isNonDegenerate_iff, Subsemigroup.eq_top_iff']
  intro x
  have hpos : Multiplicative.ofAdd (1 : ℤ) ∈ intSimpleWalk.support := by
    rw [← PMF.toReal_apply_pos_iff]; simp
  have hneg : Multiplicative.ofAdd (-1 : ℤ) ∈ intSimpleWalk.support := by
    rw [← PMF.toReal_apply_pos_iff]
    have hcond : Multiplicative.ofAdd (-1 : ℤ) = Multiplicative.ofAdd (1 : ℤ) ∨
        Multiplicative.ofAdd (-1 : ℤ) = Multiplicative.ofAdd (-1 : ℤ) := Or.inr rfl
    rw [toReal_intSimpleWalk_apply, ite_eq_left hcond]
    norm_num
  let k : ℤ := Multiplicative.toAdd x
  have hxk : x = Multiplicative.ofAdd k := rfl
  rw [hxk]
  induction k using Int.induction_on with
  | zero =>
    have h0 : Multiplicative.ofAdd (0 : ℤ) =
        Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) := by
      rw [← ofAdd_add]; simp
    rw [h0]
    exact (Subsemigroup.closure intSimpleWalk.support).mul_mem
      (Subsemigroup.subset_closure hpos) (Subsemigroup.subset_closure hneg)
  | succ n ih =>
    rw [ofAdd_add]
    exact (Subsemigroup.closure intSimpleWalk.support).mul_mem ih
      (Subsemigroup.subset_closure hpos)
  | pred n ih =>
    rw [sub_eq_add_neg, ofAdd_add]
    exact (Subsemigroup.closure intSimpleWalk.support).mul_mem ih
      (Subsemigroup.subset_closure hneg)

/-- Negative witness: `PMF.pure (1 : G)` is not non-degenerate on any nontrivial group `G`. -/
theorem not_isNonDegenerate_pure_one {G : Type*} [Group G] [Nontrivial G] :
    ¬ (PMF.pure (1 : G)).IsNonDegenerate := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmem : g ∈ Subsemigroup.closure ({1} : Set G) := by
    have htop : Subsemigroup.closure ({1} : Set G) = ⊤ := by
      simpa [IsNonDegenerate, PMF.support_pure] using h
    rw [htop]
    trivial
  have hsub : Subsemigroup.closure ({1} : Set G) ≤ (⊥ : Subgroup G).toSubsemigroup := by
    rw [Subsemigroup.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ (⊥ : Subgroup G).one_mem
  have hg_mem : g ∈ (⊥ : Subgroup G) := hsub hmem
  exact hg (Subgroup.mem_bot.mp hg_mem)

end BasicWitnesses

end PMF
