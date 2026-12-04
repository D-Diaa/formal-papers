module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Homogeneous Multilinear Chaos, $L^2$ Orthogonality, and Sub-Gaussian Linear Khintchine Bounds

Foundational definitions and moment properties of homogeneous squarefree multilinear chaos of
degree $s$ in real random variables:

- `PaperLib.ProbabilityTheory.strictMonoChaos`: homogeneous degree-$s$ squarefree chaos summed over
  strictly increasing tuples $k : \mathrm{Fin}\,s \to \mathrm{Fin}\,n$, together with boundary
  evaluations ($s = 0$ and $n < s$), $\mathbb{R}$-linearity in the coefficient array,
  measurability, and almost-everywhere congruence.
- `PaperLib.ProbabilityTheory.homogeneousChaos`: subset-indexed homogeneous degree-$s$ chaos over
  $U.\mathrm{powersetCard}\,s$, and its canonical bijection with `strictMonoChaos` on
  $\mathrm{Fin}\,n$ via `Finset.orderEmbOfFin`.
- `PaperLib.ProbabilityTheory.symmChaosCoeff` and `PaperLib.ProbabilityTheory.decoupledChaos`:
  choice-free symmetrized zero-diagonal multilinear coefficients and decoupled multilinear chaos on
  the product sample space $\Omega^s$, including zero-diagonal vanishing on non-injective tuples,
  permutation invariance, restriction to strictly increasing tuples, and exact diagonal recovery
  `decoupledChaos_const`.
- `PaperLib.ProbabilityTheory.memLp_prod_of_injective` and
  `PaperLib.ProbabilityTheory.memLp_strictMonoChaos`: $\mathcal{L}^p$ integrability preservation
  ($0 \le p \le \infty$) for squarefree products and homogeneous chaos of mutually independent
  random variables.
- `PaperLib.ProbabilityTheory.integral_prod_mul_prod_eq_zero_of_strictMono_ne` and
  `PaperLib.ProbabilityTheory.integral_strictMonoChaos_sq`: exact $L^2$ orthogonality of distinct
  squarefree monomials and the second-moment identity for mutually independent centered
  $\mathcal{L}^2$ random variables.
- `PaperLib.ProbabilityTheory.subgaussianLinearConst`,
  `PaperLib.ProbabilityTheory.eLpNorm_sum_mul_le_subgaussianLinearConst`, and
  `PaperLib.ProbabilityTheory.rpow_integral_sum_mul_le_subgaussianLinearConst`: explicit
  sub-Gaussian linear $L^2 \to L^q$ ($q \ge 2$) Khintchine moment comparison for mutually
  independent centered random variables satisfying $|\xi_k| \le M \|\xi_k\|_{L^2}$ almost
  everywhere.

## Main declarations

* `PaperLib.ProbabilityTheory.strictMonoChaos`, `PaperLib.ProbabilityTheory.homogeneousChaos`
* `PaperLib.ProbabilityTheory.strictMonoChaos_eq_homogeneousChaos`,
  `PaperLib.ProbabilityTheory.homogeneousChaos_eq_strictMonoChaos`
* `PaperLib.ProbabilityTheory.symmChaosCoeff`, `PaperLib.ProbabilityTheory.decoupledChaos`,
  `PaperLib.ProbabilityTheory.decoupledChaos_const`
* `PaperLib.ProbabilityTheory.memLp_prod_of_injective`,
  `PaperLib.ProbabilityTheory.memLp_strictMonoChaos`
* `PaperLib.ProbabilityTheory.integral_prod_sq_of_injective`,
  `PaperLib.ProbabilityTheory.integral_prod_mul_prod_eq_zero_of_strictMono_ne`,
  `PaperLib.ProbabilityTheory.integral_strictMonoChaos_sq`
* `PaperLib.ProbabilityTheory.subgaussianLinearConst`,
  `PaperLib.ProbabilityTheory.memLp_sum_mul_of_ae_abs_le_mul_sqrt`,
  `PaperLib.ProbabilityTheory.eLpNorm_sum_mul_le_subgaussianLinearConst`,
  `PaperLib.ProbabilityTheory.rpow_integral_sum_mul_le_subgaussianLinearConst`
* `PaperLib.ProbabilityTheory.eLpNorm_eLpNorm_le_eLpNorm_eLpNorm`,
  `PaperLib.ProbabilityTheory.eLpNorm_decoupledChaos_le_of_linear`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Strictly increasing tuple chaos and subset homogeneous chaos -/

section Algebraic

variable {n s : ℕ} {Ω : Type*}

/-- Homogeneous squarefree multilinear chaos of degree `s` in `n` real random variables `ξ`,
summed over all strictly increasing tuples `k : Fin s → Fin n`. -/
@[expose]
noncomputable def strictMonoChaos (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.univ.filter StrictMono, a k * ∏ r : Fin s, ξ (k r) ω

/-- Defining expansion of `strictMonoChaos` as a sum over strictly increasing tuples. -/
theorem strictMonoChaos_def (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) :
    strictMonoChaos a ξ =
      fun ω ↦ ∑ k ∈ Finset.univ.filter StrictMono, a k * ∏ r : Fin s, ξ (k r) ω :=
  rfl

@[simp, grind =]
theorem strictMonoChaos_apply (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos a ξ ω =
      ∑ k ∈ Finset.univ.filter StrictMono, a k * ∏ r : Fin s, ξ (k r) ω :=
  rfl

/-- At degree `s = 0`, `strictMonoChaos` evaluates to the single constant coefficient on `Fin 0`. -/
theorem strictMonoChaos_zero (a : (Fin 0 → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos a ξ ω = a Fin.elim0 := by
  rw [strictMonoChaos_apply]
  have huniv : (Finset.univ.filter (StrictMono : (Fin 0 → Fin n) → Prop)) = {Fin.elim0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
  rw [huniv, Finset.sum_singleton]
  simp

/-- When the degree `s` exceeds the number of variables `n`, no tuple `Fin s → Fin n` is strictly
increasing, so `strictMonoChaos` vanishes identically. -/
theorem strictMonoChaos_eq_zero_of_lt (hns : n < s) (a : (Fin s → Fin n) → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos a ξ ω = 0 := by
  rw [strictMonoChaos_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  have hcard := Fintype.card_le_of_injective k hk.2.injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- With the identically zero coefficient array, `strictMonoChaos` vanishes identically. -/
theorem strictMonoChaos_zero_coeff (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos (0 : (Fin s → Fin n) → ℝ) ξ ω = 0 := by
  simp [strictMonoChaos]

/-- Pointwise additivity of `strictMonoChaos` in the coefficient array `a`. -/
theorem strictMonoChaos_add (a b : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos (a + b) ξ ω = strictMonoChaos a ξ ω + strictMonoChaos b ξ ω := by
  simp [strictMonoChaos, add_mul, Finset.sum_add_distrib]

/-- Pointwise scalar homogeneity of `strictMonoChaos` in the coefficient array `a`. -/
theorem strictMonoChaos_smul (c : ℝ) (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    strictMonoChaos (c • a) ξ ω = c * strictMonoChaos a ξ ω := by
  simp [strictMonoChaos, mul_assoc, Finset.mul_sum]

/-- Subset-indexed homogeneous squarefree chaos of degree `s` on a finite index set `U`,
summing `a I * ∏ i ∈ I, ξ i ω` over all `s`-element subsets `I ⊆ U`. -/
@[expose]
noncomputable def homogeneousChaos {ι : Type*} (s : ℕ) (U : Finset ι) (a : Finset ι → ℝ)
    (ξ : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ I ∈ U.powersetCard s, a I * ∏ i ∈ I, ξ i ω

/-- Defining expansion of `homogeneousChaos` over `U.powersetCard s`. -/
theorem homogeneousChaos_def {ι : Type*} (s : ℕ) (U : Finset ι) (a : Finset ι → ℝ)
    (ξ : ι → Ω → ℝ) :
    homogeneousChaos s U a ξ = fun ω ↦ ∑ I ∈ U.powersetCard s, a I * ∏ i ∈ I, ξ i ω :=
  rfl

@[simp, grind =]
theorem homogeneousChaos_apply {ι : Type*} (s : ℕ) (U : Finset ι) (a : Finset ι → ℝ)
    (ξ : ι → Ω → ℝ) (ω : Ω) :
    homogeneousChaos s U a ξ ω = ∑ I ∈ U.powersetCard s, a I * ∏ i ∈ I, ξ i ω :=
  rfl

/-- Equivalence from `strictMonoChaos` to `homogeneousChaos` on `Fin n`: summing over strictly
increasing tuples `k : Fin s → Fin n` coincides with summing over `s`-element subsets `I` of
`Fin n` via the canonical increasing bijection `I.orderEmbOfFin`. -/
theorem strictMonoChaos_eq_homogeneousChaos (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ)
    (ω : Ω) :
    strictMonoChaos a ξ ω =
      homogeneousChaos s Finset.univ
        (fun I ↦ if h : I.card = s then a (I.orderEmbOfFin h) else 0) ξ ω := by
  rw [strictMonoChaos_apply, homogeneousChaos_apply]
  refine Finset.sum_bij (fun k _ ↦ Finset.univ.image k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hk.2.injective, Finset.card_univ, Fintype.card_fin]
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter] at hk₁ hk₂
    have hcard₁ : (Finset.univ.image k₁).card = s := by
      rw [Finset.card_image_of_injective _ hk₁.2.injective, Finset.card_univ, Fintype.card_fin]
    have hu₁ : k₁ = (Finset.univ.image k₁).orderEmbOfFin hcard₁ :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun r ↦ Finset.mem_image_of_mem k₁ (Finset.mem_univ r)) hk₁.2
    have hu₂ : k₂ = (Finset.univ.image k₁).orderEmbOfFin hcard₁ :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun r ↦ heq ▸ Finset.mem_image_of_mem k₂ (Finset.mem_univ r)) hk₂.2
    exact hu₁.trans hu₂.symm
  · intro I hI
    rw [Finset.mem_powersetCard] at hI
    refine ⟨I.orderEmbOfFin hI.2, ?_, Finset.image_orderEmbOfFin_univ I hI.2⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (I.orderEmbOfFin hI.2).strictMono⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hcard : (Finset.univ.image k).card = s := by
      rw [Finset.card_image_of_injective _ hk.2.injective, Finset.card_univ, Fintype.card_fin]
    have hk_eq : ⇑((Finset.univ.image k).orderEmbOfFin hcard) = k :=
      (Finset.orderEmbOfFin_unique hcard
        (fun r ↦ Finset.mem_image_of_mem k (Finset.mem_univ r)) hk.2).symm
    rw [dite_eq_left hcard, hk_eq,
      Finset.prod_image (fun x _ y _ hxy ↦ hk.2.injective hxy)]

/-- Equivalence from `homogeneousChaos` on `Fin n` to `strictMonoChaos`: summing over `s`-element
subsets of `Fin n` coincides with `strictMonoChaos` with coefficients
`k ↦ a (Finset.univ.image k)`. -/
theorem homogeneousChaos_eq_strictMonoChaos (a : Finset (Fin n) → ℝ) (ξ : Fin n → Ω → ℝ)
    (ω : Ω) :
    homogeneousChaos s Finset.univ a ξ ω =
      strictMonoChaos (fun k : Fin s → Fin n ↦ a (Finset.univ.image k)) ξ ω := by
  rw [strictMonoChaos_eq_homogeneousChaos]
  rw [homogeneousChaos_apply, homogeneousChaos_apply]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.mem_powersetCard] at hI
  rw [dite_eq_left hI.2, Finset.image_orderEmbOfFin_univ I hI.2]

/-! ### Choice-free symmetrized zero-diagonal coefficients and decoupled chaos -/

/-- Choice-free symmetrized zero-diagonal coefficient array associated to `a : (Fin s → Fin n) → ℝ`,
defined by averaging `(i ∘ σ)` over all permutations `σ : Equiv.Perm (Fin s)` on which `i ∘ σ` is
strictly increasing. -/
@[expose]
noncomputable def symmChaosCoeff (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n) : ℝ :=
  ((Nat.factorial s : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin s), if StrictMono (i ∘ σ) then a (i ∘ σ) else 0

/-- Defining formula for `symmChaosCoeff`. -/
theorem symmChaosCoeff_def (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n) :
    symmChaosCoeff a i =
      ((Nat.factorial s : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin s), if StrictMono (i ∘ σ) then a (i ∘ σ) else 0 :=
  rfl

/-- Zero-diagonal property: `symmChaosCoeff a i` vanishes whenever `i` has repeated indices. -/
theorem symmChaosCoeff_eq_zero_of_not_injective (a : (Fin s → Fin n) → ℝ) {i : Fin s → Fin n}
    (hi : ¬ Function.Injective i) :
    symmChaosCoeff a i = 0 := by
  rw [symmChaosCoeff_def]
  suffices ∑ σ : Equiv.Perm (Fin s), (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun hmono ↦ hi ?_
  intro u v huv
  have h_eq : (i ∘ σ) (σ.symm u) = (i ∘ σ) (σ.symm v) := by
    simpa [Function.comp_apply] using huv
  exact σ.symm.injective (hmono.injective h_eq)

/-- Permutation symmetry: `symmChaosCoeff a` is invariant under precomposition by any permutation
of `Fin s`. -/
@[simp]
theorem symmChaosCoeff_comp_perm (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n)
    (τ : Equiv.Perm (Fin s)) :
    symmChaosCoeff a (i ∘ τ) = symmChaosCoeff a i := by
  rw [symmChaosCoeff_def, symmChaosCoeff_def]
  congr 1
  have h_eq :
      (∑ σ : Equiv.Perm (Fin s), if StrictMono ((i ∘ τ) ∘ σ) then a ((i ∘ τ) ∘ σ) else 0) =
      ∑ σ : Equiv.Perm (Fin s),
        if StrictMono (i ∘ ⇑(τ * σ)) then a (i ∘ ⇑(τ * σ)) else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rfl
  rw [h_eq]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin s) ↦ if StrictMono (i ∘ σ) then a (i ∘ σ) else 0)

/-- On a strictly increasing tuple `k`, only the identity permutation contributes to
`symmChaosCoeff a k`, yielding `(s!)⁻¹ * a k`. -/
theorem symmChaosCoeff_of_strictMono (a : (Fin s → Fin n) → ℝ) {k : Fin s → Fin n}
    (hk : StrictMono k) :
    symmChaosCoeff a k = ((Nat.factorial s : ℝ))⁻¹ * a k := by
  rw [symmChaosCoeff_def]
  congr 1
  have h_only_one : ∀ σ : Equiv.Perm (Fin s), StrictMono (k ∘ σ) ↔ σ = 1 := by
    intro σ
    refine ⟨fun hmono ↦ ?_, fun h1 ↦ by subst h1; simpa using hk⟩
    have hσ_mono : StrictMono σ := fun u v huv ↦ hk.lt_iff_lt.mp (hmono huv)
    have h_emb : ⇑σ = ⇑((Finset.univ : Finset (Fin s)).orderEmbOfFin (by simp)) :=
      Finset.orderEmbOfFin_unique (by simp) (fun _ ↦ Finset.mem_univ _) hσ_mono
    have h_id : (id : Fin s → Fin s) =
        ⇑((Finset.univ : Finset (Fin s)).orderEmbOfFin (by simp)) :=
      Finset.orderEmbOfFin_unique (by simp) (fun _ ↦ Finset.mem_univ _) strictMono_id
    ext x
    exact congrArg Fin.val (congrFun (h_emb.trans h_id.symm) x)
  simp_rw [h_only_one]
  simp

/-- Decoupled homogeneous multilinear chaos of degree `s` evaluated on `s` sample coordinates
`ω : Fin s → Ω`, using the symmetrized zero-diagonal coefficients `symmChaosCoeff a`. -/
@[expose]
noncomputable def decoupledChaos (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ)
    (ω : Fin s → Ω) : ℝ :=
  ∑ i : Fin s → Fin n, symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r)

/-- Defining expansion of `decoupledChaos` on `Fin s → Ω`. -/
theorem decoupledChaos_def (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) :
    decoupledChaos a ξ =
      fun ω ↦ ∑ i : Fin s → Fin n, symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r) :=
  rfl

@[simp, grind =]
theorem decoupledChaos_apply (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (ω : Fin s → Ω) :
    decoupledChaos a ξ ω =
      ∑ i : Fin s → Fin n, symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r) :=
  rfl

/-- Diagonal evaluation identity: restricting `decoupledChaos a ξ` to the constant tuple
`fun _ ↦ x` recovers `strictMonoChaos a ξ x`. -/
theorem decoupledChaos_const (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (x : Ω) :
    decoupledChaos a ξ (fun _ ↦ x) = strictMonoChaos a ξ x := by
  rw [decoupledChaos_apply, strictMonoChaos_apply]
  simp_rw [symmChaosCoeff_def, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin s),
      (∑ i : Fin s → Fin n,
        (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) * ∏ r : Fin s, ξ (i r) x) =
      ∑ k ∈ Finset.univ.filter StrictMono, a k * ∏ r : Fin s, ξ (k r) x := by
    intro σ
    let e : (Fin s → Fin n) ≃ (Fin s → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
    rw [← Equiv.sum_comp e]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkσ : e k ∘ σ = k := by
      ext r
      simp [e, Equiv.arrowCongr]
    rw [hkσ]
    split_ifs with hk
    · congr 1
      have he_apply : (∏ r : Fin s, ξ (e k r) x) = ∏ r : Fin s, ξ (k (σ.symm r)) x := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [e, Equiv.arrowCongr]
      rw [he_apply]
      exact Equiv.prod_comp σ.symm (fun r ↦ ξ (k r) x)
    · simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end Algebraic

/-! ### Measurability, `MemLp` closure, and $L^2$ orthogonality -/

section MeasureAndMoments

variable {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `strictMonoChaos a ξ` is measurable whenever every coordinate `ξ k` is measurable. -/
theorem measurable_strictMonoChaos (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (strictMonoChaos a ξ) := by
  rw [strictMonoChaos_def]
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun r _ ↦ hξ (k r)

/-- `strictMonoChaos a ξ` is `μ`-almost everywhere strongly measurable whenever every coordinate
`ξ k` is `μ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_strictMonoChaos {μ : Measure Ω} (a : (Fin s → Fin n) → ℝ)
    {ξ : Fin n → Ω → ℝ} (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ) :
    AEStronglyMeasurable (strictMonoChaos a ξ) μ := by
  rw [strictMonoChaos_def]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  exact (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ hξ (k r)).const_mul (a k)

/-- Almost-everywhere congruence of `strictMonoChaos` with respect to the coordinate variables `ξ`.
-/
theorem strictMonoChaos_congr_ae {μ : Measure Ω} (a : (Fin s → Fin n) → ℝ)
    {ξ η : Fin n → Ω → ℝ} (h : ∀ k, ξ k =ᵐ[μ] η k) :
    strictMonoChaos a ξ =ᵐ[μ] strictMonoChaos a η := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  simp only [strictMonoChaos_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (a k * ·) ?_
  exact Finset.prod_congr rfl fun r _ ↦ hω (k r)

/-- `decoupledChaos a ξ` is measurable on `Fin s → Ω` whenever every coordinate `ξ k` is
measurable. -/
theorem measurable_decoupledChaos (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (decoupledChaos a ξ) := by
  rw [decoupledChaos_def]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun r _ ↦ (hξ (i r)).comp (measurable_pi_apply r)

/-- `decoupledChaos a ξ` is almost everywhere strongly measurable under `Measure.pi (fun _ ↦ μ)`
whenever every coordinate `ξ k` is `μ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_decoupledChaos {μ : Measure Ω} [IsProbabilityMeasure μ]
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ) :
    AEStronglyMeasurable (decoupledChaos a ξ) (Measure.pi fun _ : Fin s ↦ μ) := by
  rw [decoupledChaos_def]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  refine (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ ?_).const_mul (symmChaosCoeff a i)
  exact (hξ (i r)).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ r)

/-- Squarefree products of mutually independent `MemLp` random variables remain in `MemLp` at the
same exponent `p : ℝ≥0∞`. -/
theorem memLp_prod_of_injective {ι κ : Type*} [Fintype κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_lp : ∀ i, MemLp (ξ i) p μ) {k : κ → ι} (hk : Function.Injective k) :
    MemLp (fun ω ↦ ∏ r : κ, ξ (k r) ω) p μ := by
  have hm_prod : AEStronglyMeasurable (fun ω ↦ ∏ r : κ, ξ (k r) ω) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (h_lp (k r)).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hm_prod
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memLp_top_of_bound hm_prod (∏ r : κ, (eLpNorm (ξ (k r)) ∞ μ).toReal) ?_
    have h_ae : ∀ r : κ, ∀ᵐ ω ∂μ, ‖ξ (k r) ω‖ ≤ (eLpNorm (ξ (k r)) ∞ μ).toReal := fun r ↦ by
      filter_upwards [ae_le_eLpNormEssSup (f := ξ (k r)) (μ := μ)] with ω hω
      rw [← eLpNorm_exponent_top (h_lp (k r)).aestronglyMeasurable] at hω
      rw [← ENNReal.ofReal_le_iff_le_toReal (h_lp (k r)).eLpNorm_ne_top, ofReal_norm]
      exact hω
    filter_upwards [ae_all_iff.mpr h_ae] with ω hω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun r _ ↦ abs_nonneg _) fun r _ ↦ by
      simpa only [Real.norm_eq_abs] using hω r
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hm_prod]
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hind_sub : iIndepFun (fun r ω ↦ ξ (k r) ω) μ := h_indep.precomp hk
    have hm_sub : ∀ r : κ, AEMeasurable (ξ (k r)) μ :=
      fun r ↦ (h_lp (k r)).aestronglyMeasurable.aemeasurable
    have hmap : μ.map (fun ω (r : κ) ↦ ξ (k r) ω) =
        Measure.pi (fun r : κ ↦ μ.map (ξ (k r))) :=
      hind_sub.map_fun_eq_pi_map hm_sub
    let _h_prob_map : ∀ r : κ, IsProbabilityMeasure (μ.map (ξ (k r))) := fun r ↦
      ⟨by rw [Measure.map_apply_of_aemeasurable (hm_sub r) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have h_eq_lintegral :
        (∫⁻ ω, ‖∏ r : κ, ξ (k r) ω‖ₑ ^ p.toReal ∂μ) =
          ∏ r : κ, ∫⁻ ω, ‖ξ (k r) ω‖ₑ ^ p.toReal ∂μ := by
      have hG_meas : Measurable (fun x : κ → ℝ ↦ ∏ r : κ, ‖x r‖ₑ ^ p.toReal) :=
        Finset.measurable_prod _ fun r _ ↦
          ((measurable_pi_apply r).eNorm).pow_const p.toReal
      have h_pt : ∀ ω, ‖∏ r : κ, ξ (k r) ω‖ₑ ^ p.toReal =
          ∏ r : κ, ‖ξ (k r) ω‖ₑ ^ p.toReal := fun ω ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, Finset.abs_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _),
          ← ENNReal.prod_rpow_of_nonneg hr.le]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← Real.norm_eq_abs, ofReal_norm]
      simp_rw [h_pt]
      calc
        (∫⁻ ω, ∏ r : κ, ‖ξ (k r) ω‖ₑ ^ p.toReal ∂μ)
            = ∫⁻ x : κ → ℝ, ∏ r : κ, ‖x r‖ₑ ^ p.toReal ∂μ.map (fun ω r ↦ ξ (k r) ω) :=
          (lintegral_map' hG_meas.aemeasurable (AEMeasurable.of_eval hm_sub)).symm
        _ = ∫⁻ x : κ → ℝ, ∏ r : κ, ‖x r‖ₑ ^ p.toReal ∂Measure.pi (fun r ↦ μ.map (ξ (k r))) := by
          rw [hmap]
        _ = ∏ r : κ, ∫⁻ y : ℝ, ‖y‖ₑ ^ p.toReal ∂(μ.map (ξ (k r))) :=
          TauCeti.lintegral_fintype_prod_eq_prod _ fun _ ↦ measurable_id.eNorm.pow_const p.toReal
        _ = ∏ r : κ, ∫⁻ ω, ‖ξ (k r) ω‖ₑ ^ p.toReal ∂μ := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          exact lintegral_map' (measurable_id.eNorm.pow_const p.toReal).aemeasurable (hm_sub r)
    rw [h_eq_lintegral]
    exact ENNReal.prod_lt_top fun r _ ↦
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
        (h_lp (k r)).aestronglyMeasurable).mp (h_lp (k r)).eLpNorm_lt_top

/-- Homogeneous squarefree chaos `strictMonoChaos a ξ` belongs to `MemLp · p μ` whenever `ξ` has
mutually independent coordinates in `MemLp · p μ`. -/
theorem memLp_strictMonoChaos {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_lp : ∀ k, MemLp (ξ k) p μ) :
    MemLp (strictMonoChaos a ξ) p μ := by
  rw [strictMonoChaos_def]
  refine memLp_finsetSum _ fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact (memLp_prod_of_injective h_indep h_lp hk.2.injective).const_mul (a k)

/-- Decoupled chaos `decoupledChaos a ξ` belongs to `MemLp · p (Measure.pi (fun _ ↦ μ))` whenever
every coordinate `ξ k` belongs to `MemLp · p μ`. -/
theorem memLp_decoupledChaos {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ} (h_lp : ∀ k, MemLp (ξ k) p μ) :
    MemLp (decoupledChaos a ξ) p (Measure.pi fun _ : Fin s ↦ μ) := by
  rw [decoupledChaos_def]
  refine memLp_finsetSum _ fun i _ ↦ ?_
  by_cases hi : Function.Injective i
  · have h_pi_indep : iIndepFun (fun (r : Fin s) (ω : Fin s → Ω) ↦ ξ (i r) (ω r))
        (Measure.pi fun _ : Fin s ↦ μ) :=
      iIndepFun_pi fun r ↦ (h_lp (i r)).aestronglyMeasurable.aemeasurable
    have h_pi_lp : ∀ r : Fin s, MemLp (fun ω : Fin s → Ω ↦ ξ (i r) (ω r)) p
        (Measure.pi fun _ : Fin s ↦ μ) :=
      fun r ↦ (h_lp (i r)).comp_measurePreserving (measurePreserving_eval _ r)
    exact (memLp_prod_of_injective h_pi_indep h_pi_lp Function.injective_id).const_mul
      (symmChaosCoeff a i)
  · simp [symmChaosCoeff_eq_zero_of_not_injective a hi]

/-- Second moment of a squarefree product of mutually independent $\mathcal{L}^2$ random variables:
the expectation of the squared product equals the product of the second moments. -/
theorem integral_prod_sq_of_injective {ι κ : Type*} [Fintype κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_l2 : ∀ i, MemLp (ξ i) 2 μ) {k : κ → ι} (hk : Function.Injective k) :
    ∫ ω, (∏ r : κ, ξ (k r) ω) ^ 2 ∂μ = ∏ r : κ, ∫ ω, (ξ (k r) ω) ^ 2 ∂μ := by
  have hind_sq : iIndepFun (fun r ω ↦ (ξ (k r) ω) ^ 2) μ :=
    (h_indep.precomp hk).comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hm_sq : ∀ r : κ, AEMeasurable (fun ω ↦ (ξ (k r) ω) ^ 2) μ :=
    fun r ↦ ((h_l2 (k r)).aestronglyMeasurable.aemeasurable).pow_const 2
  have hmap : μ.map (fun ω (r : κ) ↦ (ξ (k r) ω) ^ 2) =
      Measure.pi (fun r : κ ↦ μ.map (fun ω ↦ (ξ (k r) ω) ^ 2)) :=
    hind_sq.map_fun_eq_pi_map hm_sq
  have h_pt : ∀ ω, (∏ r : κ, ξ (k r) ω) ^ 2 = ∏ r : κ, (ξ (k r) ω) ^ 2 :=
    fun ω ↦ (Finset.prod_pow _ 2 _).symm
  simp_rw [h_pt]
  have hG_meas : AEStronglyMeasurable (fun x : κ → ℝ ↦ ∏ r : κ, x r)
      (μ.map fun ω (r : κ) ↦ (ξ (k r) ω) ^ 2) :=
    (Finset.measurable_prod _ fun r _ ↦ measurable_pi_apply r).aestronglyMeasurable
  calc
    (∫ ω, ∏ r : κ, (ξ (k r) ω) ^ 2 ∂μ)
        = ∫ x : κ → ℝ, ∏ r : κ, x r ∂μ.map (fun ω r ↦ (ξ (k r) ω) ^ 2) :=
      (integral_map (AEMeasurable.of_eval hm_sq) hG_meas).symm
    _ = ∫ x : κ → ℝ, ∏ r : κ, x r ∂Measure.pi (fun r ↦ μ.map (fun ω ↦ (ξ (k r) ω) ^ 2)) := by
      rw [hmap]
    _ = ∏ r : κ, ∫ y : ℝ, y ∂(μ.map (fun ω ↦ (ξ (k r) ω) ^ 2)) :=
      integral_fintype_prod_eq_prod fun _ y ↦ y
    _ = ∏ r : κ, ∫ ω, (ξ (k r) ω) ^ 2 ∂μ := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact integral_map (hm_sq r) measurable_id.aestronglyMeasurable

/-- Exact $L^2$ orthogonality of distinct strictly increasing squarefree monomials for mutually
independent centered $\mathcal{L}^2$ random variables. -/
theorem integral_prod_mul_prod_eq_zero_of_strictMono_ne {μ : Measure Ω}
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0) {k l : Fin s → Fin n}
    (hk : StrictMono k) (hl : StrictMono l) (hkl : k ≠ l) :
    ∫ ω, (∏ r : Fin s, ξ (k r) ω) * (∏ r : Fin s, ξ (l r) ω) ∂μ = 0 := by
  classical
  -- Pass to measurable representatives of `ξ` so `blockSigma` independence applies cleanly.
  let ξ' : Fin n → Ω → ℝ := fun j ↦ (h_l2 j).aestronglyMeasurable.aemeasurable.mk (ξ j)
  have hξ'_meas : ∀ j, Measurable (ξ' j) :=
    fun j ↦ (h_l2 j).aestronglyMeasurable.aemeasurable.measurable_mk
  have hξ'_ae : ∀ j, ξ j =ᵐ[μ] ξ' j :=
    fun j ↦ (h_l2 j).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have h_indep' : iIndepFun ξ' μ := h_indep.congr hξ'_ae
  have h_zero' : ∀ j, ∫ ω, ξ' j ω ∂μ = 0 :=
    fun j ↦ (integral_congr_ae (hξ'_ae j)).symm.trans (h_zero j)
  have h_congr : (fun ω ↦ (∏ r : Fin s, ξ (k r) ω) * (∏ r : Fin s, ξ (l r) ω)) =ᵐ[μ]
      (fun ω ↦ (∏ r : Fin s, ξ' (k r) ω) * (∏ r : Fin s, ξ' (l r) ω)) := by
    filter_upwards [ae_all_iff.mpr hξ'_ae] with ω hω
    congr 1 <;> exact Finset.prod_congr rfl fun r _ ↦ hω _
  rw [integral_congr_ae h_congr]
  -- Find an index `r₀` where `k r₀ ∉ Finset.univ.image l`.
  have h_im_ne : Finset.univ.image k ≠ Finset.univ.image l := by
    intro him
    have hcard_k : (Finset.univ.image k).card = s := by
      rw [Finset.card_image_of_injective _ hk.injective, Finset.card_univ, Fintype.card_fin]
    have hk_emb : k = (Finset.univ.image k).orderEmbOfFin hcard_k :=
      Finset.orderEmbOfFin_unique hcard_k
        (fun r ↦ Finset.mem_image_of_mem k (Finset.mem_univ r)) hk
    have hl_emb : l = (Finset.univ.image k).orderEmbOfFin hcard_k :=
      Finset.orderEmbOfFin_unique hcard_k
        (fun r ↦ him ▸ Finset.mem_image_of_mem l (Finset.mem_univ r)) hl
    exact hkl (hk_emb.trans hl_emb.symm)
  have h_not_sub : ¬ Finset.univ.image k ⊆ Finset.univ.image l := by
    intro hsub
    apply h_im_ne
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hk.injective,
      Finset.card_image_of_injective _ hl.injective]
  obtain ⟨j₀, hj₀_k, hj₀_not_l⟩ := Finset.not_subset.mp h_not_sub
  obtain ⟨r₀, -, rfl⟩ := Finset.mem_image.mp hj₀_k
  let S : Set (Fin n) := {k r₀}ᶜ
  let W : Ω → ℝ := fun ω ↦
    (∏ r ∈ Finset.univ.erase r₀, ξ' (k r) ω) * (∏ r : Fin s, ξ' (l r) ω)
  have h_split : ∀ ω, (∏ r : Fin s, ξ' (k r) ω) * (∏ r : Fin s, ξ' (l r) ω) =
      ξ' (k r₀) ω * W ω := fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ξ' (k r) ω) (Finset.mem_univ r₀), mul_assoc]
  simp_rw [h_split]
  have hW_block : Measurable[TauCeti.Probability.blockSigma ξ' S] W := by
    have hk_mem : ∀ r ∈ Finset.univ.erase r₀, k r ∈ S := fun r hr heq ↦
      (Finset.ne_of_mem_erase hr) (hk.injective heq)
    have hl_mem : ∀ r : Fin s, l r ∈ S := fun r heq ↦
      hj₀_not_l (heq ▸ Finset.mem_image_of_mem l (Finset.mem_univ r))
    let Φ : (S → ℝ) → ℝ := fun z ↦
      (∏ r ∈ Finset.univ.erase r₀,
          if hr : r ∈ Finset.univ.erase r₀ then z (Subtype.mk (k r) (hk_mem r hr)) else 1) *
        ∏ r : Fin s, z (Subtype.mk (l r) (hl_mem r))
    have hΦ_meas : Measurable Φ :=
      (Finset.measurable_prod _ fun r _ ↦ by
        by_cases hr : r ∈ Finset.univ.erase r₀
        · simp only [dite_eq_left hr]
          exact measurable_pi_apply (Subtype.mk (k r) (hk_mem r hr))
        · simp only [dite_eq_right hr]
          exact measurable_const).mul
        (Finset.measurable_prod _ fun r _ ↦ measurable_pi_apply (Subtype.mk (l r) (hl_mem r)))
    have hW_eq : W = Φ ∘ (fun ω (i : S) ↦ ξ' i.1 ω) := by
      ext ω
      simp only [W, Φ, Function.comp_apply]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [dite_eq_left hr]
    rw [hW_eq, TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact hΦ_meas.comp (Measurable.of_comap_le le_rfl)
  have h_ind_W : IndepFun (ξ' (k r₀)) W μ :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      (S := {k r₀}) (T := S)
      (h_indep'.precomp Subtype.val_injective)
      (fun j _ ↦ hξ'_meas j)
      disjoint_compl_right
      (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton _))
      hW_block
  have hW_meas : AEStronglyMeasurable W μ := by
    refine ((Finset.measurable_prod _ fun r _ ↦ hξ'_meas (k r)).mul
      (Finset.measurable_prod _ fun r _ ↦ hξ'_meas (l r))).aestronglyMeasurable
  rw [h_ind_W.integral_fun_mul_eq_mul_integral (hξ'_meas (k r₀)).aestronglyMeasurable hW_meas,
    h_zero' (k r₀), zero_mul]

/-- Exact second-moment identity for homogeneous squarefree chaos `strictMonoChaos a ξ` of mutually
independent centered $\mathcal{L}^2$ random variables. -/
theorem integral_strictMonoChaos_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_l2 : ∀ k, MemLp (ξ k) 2 μ) (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0) :
    ∫ ω, (strictMonoChaos a ξ ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.univ.filter StrictMono,
        (a k) ^ 2 * ∏ r : Fin s, ∫ ω, (ξ (k r) ω) ^ 2 ∂μ := by
  let I := Finset.univ.filter (StrictMono : (Fin s → Fin n) → Prop)
  let M : (Fin s → Fin n) → Ω → ℝ := fun k ω ↦ a k * ∏ r : Fin s, ξ (k r) ω
  have hM_l2 : ∀ k ∈ I, MemLp (M k) 2 μ := fun k hk ↦ by
    rw [Finset.mem_filter] at hk
    exact (memLp_prod_of_injective h_indep h_l2 hk.2.injective).const_mul (a k)
  have h_expand : ∀ ω, (strictMonoChaos a ξ ω) ^ 2 =
      ∑ k ∈ I, ∑ l ∈ I, M k ω * M l ω := fun ω ↦ by
    change (∑ k ∈ I, M k ω) ^ 2 = ∑ k ∈ I, ∑ l ∈ I, M k ω * M l ω
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum I (fun l ↦ M l ω) (M k ω)
  simp_rw [h_expand]
  rw [integral_finsetSum (f := fun k ω ↦ ∑ l ∈ I, M k ω * M l ω) I
    fun k hk ↦ integrable_finsetSum (f := fun l ω ↦ M k ω * M l ω) I fun l hl ↦
      (hM_l2 k hk).integrable_mul (hM_l2 l hl)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum (f := fun l ω ↦ M k ω * M l ω) I
    fun l hl ↦ (hM_l2 k hk).integrable_mul (hM_l2 l hl)]
  rw [Finset.sum_eq_single k]
  · have h_diag : ∀ ω, M k ω * M k ω = (a k) ^ 2 * (∏ r : Fin s, ξ (k r) ω) ^ 2 :=
      fun ω ↦ by dsimp [M]; ring
    simp_rw [h_diag]
    rw [integral_const_mul]
    rw [Finset.mem_filter] at hk
    rw [integral_prod_sq_of_injective h_indep h_l2 hk.2.injective]
  · intro l hl hlk
    have h_off : ∀ ω, M k ω * M l ω =
        (a k * a l) * ((∏ r : Fin s, ξ (k r) ω) * (∏ r : Fin s, ξ (l r) ω)) :=
      fun ω ↦ by dsimp [M]; ring
    simp_rw [h_off]
    rw [integral_const_mul]
    rw [Finset.mem_filter] at hk hl
    rw [integral_prod_mul_prod_eq_zero_of_strictMono_ne h_indep h_l2 h_zero hk.2 hl.2 hlk.symm,
      mul_zero]
  · intro hk_not
    exact absurd hk hk_not

end MeasureAndMoments

/-! ### Sub-Gaussian linear $L^2 \to L^q$ Khintchine inequality -/

section SubgaussianLinear

/-- Explicit positive constant in the linear $L^2 \to L^q$ sub-Gaussian Khintchine comparison for
mutually independent centered random variables satisfying $|\xi_k| \le M \|\xi_k\|_{L^2}$ a.e.:
`max 1 (M * (2 * exp (1 / 2) * (2 * (⌈q / 2⌉₊ + 1))!) ^ (1 / (2 * (⌈q / 2⌉₊ + 1))))`. -/
@[expose]
noncomputable def subgaussianLinearConst (q M : ℝ) : ℝ :=
  let m : ℕ := Nat.ceil (q / 2) + 1
  max 1 (M * (2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ)))

/-- Defining formula for `subgaussianLinearConst`. -/
theorem subgaussianLinearConst_def (q M : ℝ) :
    subgaussianLinearConst q M =
      max 1 (M * (2 * Real.exp (1 / 2) *
        (Nat.factorial (2 * (Nat.ceil (q / 2) + 1)) : ℝ)) ^
          (1 / ((2 * (Nat.ceil (q / 2) + 1) : ℕ) : ℝ))) :=
  rfl

/-- `subgaussianLinearConst q M` is always at least `1`. -/
theorem one_le_subgaussianLinearConst (q M : ℝ) : 1 ≤ subgaussianLinearConst q M :=
  le_max_left _ _

/-- `subgaussianLinearConst q M` is strictly positive for all `q, M : ℝ`. -/
theorem subgaussianLinearConst_pos (q M : ℝ) : 0 < subgaussianLinearConst q M :=
  zero_lt_one.trans_le (one_le_subgaussianLinearConst q M)

/-- Helper lemma: a random variable `X` with `HasSubgaussianMGF X c μ` on a probability space
satisfies `‖X‖_{L^{2m}(μ)} ≤ (2 * exp(1/2) * (2m)!)^(1/(2m)) * √c` for every `m ≥ 1`. -/
private lemma eLpNorm_even_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {m : ℕ} (hm : 1 ≤ m) :
    eLpNorm X ((2 * m : ℕ) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (((2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) ^
        (1 / ((2 * m : ℕ) : ℝ))) * Real.sqrt (c : ℝ)) := by
  have hm_ne : 2 * m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
  rcases eq_or_lt_of_le (NNReal.coe_nonneg c) with hc0 | hc_pos
  · have hc_zero : c = 0 := NNReal.eq hc0.symm
    subst hc_zero
    have hX0 : X =ᵐ[μ] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [eLpNorm_congr_ae hX0, eLpNorm_zero]
    exact zero_le
  · set σ : ℝ := Real.sqrt (c : ℝ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hc_pos
    have hσ_sq : σ ^ 2 = (c : ℝ) := Real.sq_sqrt hc_pos.le
    set t : ℝ := σ⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hσ_pos
    have h_memLp : MemLp X ((2 * m : ℕ) : ℝ≥0) μ := hX.memLp (2 * m : ℕ)
    have h_int_pow : Integrable (fun ω ↦ |X ω| ^ (2 * m)) μ := by
      have h1 := h_memLp.integrable_norm_rpow (by exact_mod_cast hm_ne) ENNReal.coe_ne_top
      have h_eq : (fun x ↦ ‖X x‖ ^ (((((2 * m : ℕ) : ℝ≥0) : ℝ≥0∞)).toReal)) =
          (fun ω ↦ |X ω| ^ (2 * m)) := by
        ext ω
        rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.norm_eq_abs, Real.rpow_natCast]
      rwa [h_eq] at h1
    have h_pt : ∀ ω, (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
        Real.exp (t * X ω) + Real.exp (-(t * X ω)) := fun ω ↦ by
      have h1 : (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤ Real.exp (t * |X ω|) :=
        Real.pow_div_factorial_le_exp (x := t * |X ω|) (mul_nonneg ht_pos.le (abs_nonneg _)) (2 * m)
      have h2 : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp (-(t * X ω)) := by
        rcases le_total 0 (X ω) with hx | hx
        · rw [abs_of_nonneg hx]
          linarith [Real.exp_pos (-(t * X ω))]
        · rw [abs_of_nonpos hx, mul_neg]
          linarith [Real.exp_pos (t * X ω)]
      exact h1.trans h2
    have h_int_exp_pos : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := hX.integrable_exp_mul t
    have h_int_exp_neg : Integrable (fun ω ↦ Real.exp (-(t * X ω))) μ := by
      simpa [neg_mul] using hX.integrable_exp_mul (-t)
    have h_int_lhs :
        Integrable (fun ω ↦ (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) μ := by
      simp_rw [mul_pow, div_eq_mul_inv]
      exact (h_int_pow.const_mul (t ^ (2 * m))).mul_const _
    have h_int_le :
        (∫ ω, (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ) ≤
          2 * Real.exp (1 / 2) := by
      calc
        (∫ ω, (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ)
            ≤ ∫ ω, (Real.exp (t * X ω) + Real.exp (-(t * X ω))) ∂μ :=
          integral_mono h_int_lhs (h_int_exp_pos.add h_int_exp_neg) h_pt
        _ = mgf X μ t + mgf X μ (-t) := by
          rw [integral_add h_int_exp_pos h_int_exp_neg]
          simp [mgf, neg_mul]
        _ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) + Real.exp ((c : ℝ) * (-t) ^ 2 / 2) :=
          add_le_add (hX.mgf_le t) (hX.mgf_le (-t))
        _ = 2 * Real.exp (1 / 2) := by
          have hct : (c : ℝ) * t ^ 2 = 1 := by
            rw [← hσ_sq, show t = σ⁻¹ from rfl, inv_pow,
              mul_inv_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
          have hct_neg : (c : ℝ) * (-t) ^ 2 = 1 := by rw [neg_sq, hct]
          rw [hct, hct_neg]
          ring
    have h_raw_moment :
        (∫ ω, |X ω| ^ (2 * m) ∂μ) ≤
          (2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) * σ ^ (2 * m) := by
      have h_rewrite :
          (∫ ω, (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ) =
            (t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ∫ ω, |X ω| ^ (2 * m) ∂μ := by
        have h_fn : (fun ω ↦ (t * |X ω|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) =
            fun ω ↦ (t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * |X ω| ^ (2 * m) := by
          ext ω
          rw [mul_pow]
          ring
        rw [h_fn, integral_const_mul]
      rw [h_rewrite] at h_int_le
      have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h_mul := mul_le_mul_of_nonneg_left h_int_le
        (mul_nonneg (pow_nonneg hσ_pos.le (2 * m)) hfac_pos.le)
      have hcancel : (σ ^ (2 * m) * (Nat.factorial (2 * m) : ℝ)) *
          (t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) = 1 := by
        have hst : σ * t = 1 := mul_inv_cancel₀ hσ_pos.ne'
        have hst_pow : σ ^ (2 * m) * t ^ (2 * m) = 1 := by rw [← mul_pow, hst, one_pow]
        field_simp [hfac_pos.ne']
        exact hst_pow
      calc
        (∫ ω, |X ω| ^ (2 * m) ∂μ)
            = ((σ ^ (2 * m) * (Nat.factorial (2 * m) : ℝ)) *
                (t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ))) * ∫ ω, |X ω| ^ (2 * m) ∂μ := by
          rw [hcancel, one_mul]
        _ ≤ (σ ^ (2 * m) * (Nat.factorial (2 * m) : ℝ)) * (2 * Real.exp (1 / 2)) := by
          simpa [mul_assoc] using h_mul
        _ = (2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) * σ ^ (2 * m) := by ring
    have h_eLp_eq := (hX.memLp (2 * m : ℕ)).eLpNorm_eq_integral_rpow_norm
      (by exact_mod_cast hm_ne) ENNReal.coe_ne_top
    have h_eLp_eq' : eLpNorm X ((2 * m : ℕ) : ℝ≥0∞) μ =
        ENNReal.ofReal ((∫ a, |X a| ^ (2 * m) ∂μ) ^ (((2 * m : ℕ) : ℝ)⁻¹)) := by
      have h_int_eq : (∫ a, ‖X a‖ ^ (((((2 * m : ℕ) : ℝ≥0) : ℝ≥0∞)).toReal) ∂μ) =
          ∫ a, |X a| ^ (2 * m) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
        change ‖X a‖ ^ (((((2 * m : ℕ) : ℝ≥0) : ℝ≥0∞)).toReal) = |X a| ^ (2 * m)
        rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.norm_eq_abs, Real.rpow_natCast]
      have h_exp_eq : (((((2 * m : ℕ) : ℝ≥0) : ℝ≥0∞)).toReal)⁻¹ = (((2 * m : ℕ) : ℝ))⁻¹ := by
        rw [ENNReal.coe_toReal, NNReal.coe_natCast]
      have h_coe_eq : ((((2 * m : ℕ) : ℝ≥0) : ℝ≥0∞)) = ((2 * m : ℕ) : ℝ≥0∞) := by simp
      rw [← h_coe_eq, h_eLp_eq, h_int_eq, h_exp_eq]
    rw [h_eLp_eq']
    refine ENNReal.ofReal_le_ofReal ?_
    have h_int_nonneg : 0 ≤ ∫ ω, |X ω| ^ (2 * m) ∂μ :=
      integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) _
    have h_rpow := Real.rpow_le_rpow h_int_nonneg h_raw_moment (inv_nonneg.mpr hm_pos.le)
    have h_rhs_eq :
        ((2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) * σ ^ (2 * m)) ^
            (((2 * m : ℕ) : ℝ)⁻¹) =
          (2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) ^
            (1 / ((2 * m : ℕ) : ℝ)) * σ := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hσ_pos.le _), ← Real.rpow_natCast σ (2 * m),
        ← Real.rpow_mul hσ_pos.le, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one, ← one_div]
    rwa [h_rhs_eq] at h_rpow

/-- Helper lemma: under the bounded-$L^2$-ratio hypotheses, any linear combination
`∑ k, a k * ξ k ω` has a sub-Gaussian MGF with variance proxy
`M^2 * ∑ k, (a k)^2 * ∫ x, (ξ k x)^2 ∂μ`. -/
private lemma hasSubgaussianMGF_sum_mul_of_ae_abs_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
    (a : Fin n → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ k : Fin n, a k * ξ k ω)
      (Real.toNNReal (M ^ 2 * ∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ)) μ := by
  let B : Fin n → ℝ := fun k ↦ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ)
  have hB_nonneg : ∀ k, 0 ≤ B k := fun k ↦ mul_nonneg hM (Real.sqrt_nonneg _)
  have h_subG_coord : ∀ k : Fin n,
      HasSubgaussianMGF (ξ k) (Real.toNNReal ((B k) ^ 2)) μ := fun k ↦ by
    have hIcc : ∀ᵐ ω ∂μ, ξ k ω ∈ Set.Icc (-B k) (B k) := by
      filter_upwards [h_bdd k] with ω hω
      exact abs_le.mp hω
    have h_hoeff := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (h_l2 k).aestronglyMeasurable.aemeasurable hIcc (h_zero k)
    have h_param : (‖B k - -B k‖₊ / 2) ^ 2 = Real.toNNReal ((B k) ^ 2) := by
      apply NNReal.eq
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.coe_toNNReal _ (sq_nonneg _), sub_neg_eq_add, ← two_mul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (hB_nonneg k))]
      ring
    exact h_param ▸ h_hoeff
  have h_indep_scaled : iIndepFun (fun k ω ↦ a k * ξ k ω) μ :=
    h_indep.comp (fun k x ↦ a k * x) (fun k ↦ measurable_const.mul measurable_id)
  have h_subG_scaled : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω ↦ a k * ξ k ω)
        (Real.toNNReal ((a k) ^ 2) * Real.toNNReal ((B k) ^ 2)) μ := fun k _ ↦ by
    have h_cm := (h_subG_coord k).const_mul (a k)
    have h_a_eq : ({ val := (a k) ^ 2, property := sq_nonneg (a k) } : ℝ≥0) =
        Real.toNNReal ((a k) ^ 2) :=
      Subtype.ext (Real.coe_toNNReal ((a k) ^ 2) (sq_nonneg (a k))).symm
    exact h_a_eq ▸ h_cm
  have h_sum := HasSubgaussianMGF.sum_of_iIndepFun h_indep_scaled h_subG_scaled
  have h_sum_param :
      (∑ k : Fin n, Real.toNNReal ((a k) ^ 2) * Real.toNNReal ((B k) ^ 2)) =
        Real.toNNReal (M ^ 2 * ∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ) := by
    apply NNReal.eq
    rw [NNReal.coe_sum, Real.coe_toNNReal _
      (mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sq_nonneg (a k)) (integral_nonneg fun x ↦ sq_nonneg _))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hv_nonneg : 0 ≤ ∫ x, (ξ k x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
    dsimp [B]
    rw [mul_pow, Real.sq_sqrt hv_nonneg]
    ring
  exact h_sum_param ▸ h_sum

/-- Every linear combination `∑ k, a k * ξ k` of mutually independent centered $\mathcal{L}^2$
random variables satisfying `|ξ k ω| ≤ M * √(𝔼[(ξ k)^2])` a.e. belongs to $\mathcal{L}^q(\mu)$
for all `2 ≤ q`. -/
theorem memLp_sum_mul_of_ae_abs_le_mul_sqrt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q M : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
    (a : Fin n → ℝ) :
    MemLp (fun ω ↦ ∑ k : Fin n, a k * ξ k ω) (ENNReal.ofReal q) μ := by
  have hq0 : 0 ≤ q := zero_le_two.trans hq
  have h_subG := hasSubgaussianMGF_sum_mul_of_ae_abs_le hM h_indep h_l2 h_zero h_bdd a
  rw [ENNReal.ofReal_eq_coe_nnreal hq0]
  exact h_subG.memLp ⟨q, hq0⟩

/-- Sub-Gaussian linear $L^2 \to L^q$ Khintchine comparison in `eLpNorm` ($q \ge 2$): for mutually
independent centered random variables satisfying `|ξ k| ≤ M * √(𝔼[(ξ k)^2])` almost everywhere,
`‖∑ k, a k * ξ k‖_{L^q(μ)} ≤ subgaussianLinearConst q M * ‖∑ k, a k * ξ k‖_{L^2(μ)}`. -/
theorem eLpNorm_sum_mul_le_subgaussianLinearConst {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q M : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
    (a : Fin n → ℝ) :
    eLpNorm (fun ω ↦ ∑ k : Fin n, a k * ξ k ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (subgaussianLinearConst q M) *
        eLpNorm (fun ω ↦ ∑ k : Fin n, a k * ξ k ω) (ENNReal.ofReal 2) μ := by
  set S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, a k * ξ k ω
  have h_subG := hasSubgaussianMGF_sum_mul_of_ae_abs_le hM h_indep h_l2 h_zero h_bdd a
  let m : ℕ := Nat.ceil (q / 2) + 1
  have hm1 : 1 ≤ m := by
    have hq_div : 1 ≤ q / 2 := by linarith
    exact Nat.le_add_right_of_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hq_le_2m : ENNReal.ofReal q ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hceil : q / 2 ≤ (Nat.ceil (q / 2) : ℝ) := Nat.le_ceil (q / 2)
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * ((Nat.ceil (q / 2) : ℝ) + 1) := by
      dsimp [m]; push_cast; ring
    linarith
  -- Compute the exact second moment of `S` via degree-1 `strictMonoChaos`.
  have hS_eq_chaos : S = strictMonoChaos (s := 1) (fun k : Fin 1 → Fin n ↦ a (k 0)) ξ := by
    ext ω
    rw [strictMonoChaos_apply]
    exact Finset.sum_bij (fun (j : Fin n) _ ↦ (fun _ : Fin 1 ↦ j))
      (fun j _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i₁ i₂ hlt ↦ absurd (Subsingleton.elim i₁ i₂) hlt.ne⟩)
      (fun j₁ _ j₂ _ heq ↦ congrFun heq 0)
      (fun k _ ↦ ⟨k 0, Finset.mem_univ _, funext fun r ↦ congrArg k (Subsingleton.elim 0 r)⟩)
      (fun j _ ↦ by simp)
  have hS_sq : ∫ ω, (S ω) ^ 2 ∂μ = ∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ := by
    rw [hS_eq_chaos, integral_strictMonoChaos_sq _ h_indep h_l2 h_zero]
    exact (Finset.sum_bij (fun (j : Fin n) _ ↦ (fun _ : Fin 1 ↦ j))
      (fun j _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i₁ i₂ hlt ↦ absurd (Subsingleton.elim i₁ i₂) hlt.ne⟩)
      (fun j₁ _ j₂ _ heq ↦ congrFun heq 0)
      (fun k _ ↦ ⟨k 0, Finset.mem_univ _, funext fun r ↦ congrArg k (Subsingleton.elim 0 r)⟩)
      (fun j _ ↦ by simp)).symm
  have hS_l2 : MemLp S (ENNReal.ofReal 2) μ := by
    simpa [ENNReal.ofReal_ofNat] using h_subG.memLp 2
  have h_eLp2 : eLpNorm S (ENNReal.ofReal 2) μ =
      ENNReal.ofReal (Real.sqrt (∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ)) := by
    rw [hS_l2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    rw [ENNReal.toReal_ofReal zero_le_two]
    have h_abs_sq : (∫ ω, ‖S ω‖ ^ (2 : ℝ) ∂μ) = ∫ ω, (S ω) ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change ‖S ω‖ ^ (2 : ℝ) = (S ω) ^ 2
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h_abs_sq, hS_sq, ← one_div, Real.sqrt_eq_rpow]
  have h_even := eLpNorm_even_le_of_hasSubgaussianMGF h_subG hm1
  have h_var_nn : 0 ≤ M ^ 2 * ∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg (a k)) (integral_nonneg fun x ↦ sq_nonneg _))
  rw [Real.coe_toNNReal _ h_var_nn] at h_even
  calc
    eLpNorm S (ENNReal.ofReal q) μ
        ≤ eLpNorm S ((2 * m : ℕ) : ℝ≥0∞) μ := eLpNorm_le_eLpNorm_of_exponent_le hq_le_2m
    _ ≤ ENNReal.ofReal (((2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) ^
          (1 / ((2 * m : ℕ) : ℝ))) *
          Real.sqrt (M ^ 2 * ∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ)) := h_even
    _ = ENNReal.ofReal ((M * (2 * Real.exp (1 / 2) * (Nat.factorial (2 * m) : ℝ)) ^
          (1 / ((2 * m : ℕ) : ℝ))) *
          Real.sqrt (∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ)) := by
      congr 1
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
      ring
    _ ≤ ENNReal.ofReal (subgaussianLinearConst q M *
          Real.sqrt (∑ k : Fin n, (a k) ^ 2 * ∫ x, (ξ k x) ^ 2 ∂μ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    _ = ENNReal.ofReal (subgaussianLinearConst q M) * eLpNorm S (ENNReal.ofReal 2) μ := by
      rw [ENNReal.ofReal_mul (subgaussianLinearConst_pos q M).le, h_eLp2]

/-- Sub-Gaussian linear $L^2 \to L^q$ Khintchine comparison in real Bochner moment integrals
($q \ge 2$). -/
theorem rpow_integral_sum_mul_le_subgaussianLinearConst {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q M : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
    (a : Fin n → ℝ) :
    (∫ ω, |∑ k : Fin n, a k * ξ k ω| ^ q ∂μ) ^ (1 / q) ≤
      subgaussianLinearConst q M *
        (∫ ω, |∑ k : Fin n, a k * ξ k ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  have hS_lq : MemLp (fun ω ↦ ∑ k : Fin n, a k * ξ k ω) (ENNReal.ofReal q) μ :=
    memLp_sum_mul_of_ae_abs_le_mul_sqrt hq hM h_indep h_l2 h_zero h_bdd a
  have hS_l2 : MemLp (fun ω ↦ ∑ k : Fin n, a k * ξ k ω) (ENNReal.ofReal 2) μ :=
    hS_lq.mono_exponent (ENNReal.ofReal_le_ofReal hq)
  have h_eLp := eLpNorm_sum_mul_le_subgaussianLinearConst hq hM h_indep h_l2 h_zero h_bdd a
  have h_lhs := hS_lq.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top
  have h_rhs := hS_l2.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq_pos.le] at h_lhs
  rw [ENNReal.toReal_ofReal zero_le_two] at h_rhs
  simp only [Real.norm_eq_abs, ← one_div] at h_lhs h_rhs
  rw [h_lhs, h_rhs, ← ENNReal.ofReal_mul (subgaussianLinearConst_pos q M).le] at h_eLp
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (subgaussianLinearConst_pos q M).le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))).mp h_eLp

end SubgaussianLinear

/-! ### Mixed-norm Minkowski integral inequality -/

section MinkowskiMixedNorm

/-- Mixed-norm Minkowski integral inequality for real-valued functions on a product of `SFinite`
measure spaces: for `1 ≤ q₂ ≤ q₁` and an a.e. strongly measurable `F : α × β → ℝ`,
`‖y ↦ ‖x ↦ F (x, y)‖_{L^{q₂}(μ)}‖_{L^{q₁}(ν)} ≤ ‖x ↦ ‖y ↦ F (x, y)‖_{L^{q₁}(ν)}‖_{L^{q₂}(μ)}`. -/
theorem eLpNorm_eLpNorm_le_eLpNorm_eLpNorm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q₁ q₂ : ℝ} (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) {F : α × β → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₂) μ)
      (ENNReal.ofReal q₁) ν ≤
    eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₁) ν)
      (ENNReal.ofReal q₂) μ := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hq₁_pos : 0 < q₁ := hq₂_pos.trans_le hq
  have hq₂_ne0 : ENNReal.ofReal q₂ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos
  have hq₁_ne0 : ENNReal.ofReal q₁ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq₁_pos
  set g : α × β → ℝ≥0∞ := hF.eNorm.mk
  have hg : Measurable g := hF.eNorm.measurable_mk
  have hFg : (fun z ↦ ‖F z‖ₑ) =ᵐ[μ.prod ν] g := hF.eNorm.ae_eq_mk
  have hF_swap : AEStronglyMeasurable (F ∘ Prod.swap) (ν.prod μ) :=
    hF.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hFg_swap : (fun z : β × α ↦ ‖F z.swap‖ₑ) =ᵐ[ν.prod μ] fun z ↦ g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hFg
  have h_lhs_congr :
      (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₂) μ) =ᵐ[ν]
      (fun y ↦ (∫⁻ x, g (x, y) ^ q₂ ∂μ) ^ (1 / q₂)) := by
    filter_upwards [hF_swap.prodMk_left, Measure.ae_ae_of_ae_prod hFg_swap] with y hy hyg
    have hg_sec : AEStronglyMeasurable (fun x ↦ g (x, y)) μ :=
      (hg.comp measurable_prodMk_right).aestronglyMeasurable
    have hy' : AEStronglyMeasurable (fun x ↦ F (x, y)) μ := hy
    have hyg' : (fun x ↦ ‖F (x, y)‖ₑ) =ᵐ[μ] fun x ↦ g (x, y) := hyg
    rw [← eLpNorm_eNorm _ hy', eLpNorm_congr_ae hyg',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₂_ne0 ENNReal.ofReal_ne_top hg_sec]
    simp [ENNReal.toReal_ofReal hq₂_pos.le]
  have h_rhs_congr :
      (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₁) ν) =ᵐ[μ]
      (fun x ↦ (∫⁻ y, g (x, y) ^ q₁ ∂ν) ^ (1 / q₁)) := by
    filter_upwards [hF.prodMk_left, Measure.ae_ae_of_ae_prod hFg] with x hx hxg
    have hg_sec : AEStronglyMeasurable (fun y ↦ g (x, y)) ν :=
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
    rw [← eLpNorm_eNorm _ hx, eLpNorm_congr_ae hxg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁_ne0 ENNReal.ofReal_ne_top hg_sec]
    simp [ENNReal.toReal_ofReal hq₁_pos.le]
  rw [eLpNorm_congr_ae h_lhs_congr, eLpNorm_congr_ae h_rhs_congr]
  have h_meas_lhs : AEStronglyMeasurable (fun y ↦ (∫⁻ x, g (x, y) ^ q₂ ∂μ) ^ (1 / q₂)) ν :=
    ((((hg.comp measurable_swap).pow_const q₂).lintegral_prod_right').pow_const
      (1 / q₂)).aestronglyMeasurable
  have h_meas_rhs : AEStronglyMeasurable (fun x ↦ (∫⁻ y, g (x, y) ^ q₁ ∂ν) ^ (1 / q₁)) μ :=
    (((hg.pow_const q₁).lintegral_prod_right').pow_const (1 / q₁)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁_ne0 ENNReal.ofReal_ne_top h_meas_lhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₂_ne0 ENNReal.ofReal_ne_top h_meas_rhs]
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hq₁_pos.le, ENNReal.toReal_ofReal hq₂_pos.le]
  let p : ℝ := q₁ / q₂
  have hp1 : 1 ≤ p := (one_le_div hq₂_pos).mpr hq
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := μ)
    (f := fun y x ↦ g (x, y) ^ q₂)
    (((hg.comp measurable_swap).pow_const q₂).aemeasurable) hp1
  have h_pow := ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hq₂_pos.le)
  have hL :
      ((∫⁻ y, (∫⁻ x, g (x, y) ^ q₂ ∂μ) ^ p ∂ν) ^ (1 / p)) ^ (1 / q₂) =
        (∫⁻ y, ((∫⁻ x, g (x, y) ^ q₂ ∂μ) ^ (1 / q₂)) ^ q₁ ∂ν) ^ (1 / q₁) := by
    rw [← ENNReal.rpow_mul]
    have hmul1 : (1 / p) * (1 / q₂) = 1 / q₁ := by
      dsimp [p]; field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hmul1]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp [p]; field_simp [hq₂_pos.ne']
  have hR :
      (∫⁻ x, (∫⁻ y, (g (x, y) ^ q₂) ^ p ∂ν) ^ (1 / p) ∂μ) ^ (1 / q₂) =
        (∫⁻ x, ((∫⁻ y, g (x, y) ^ q₁ ∂ν) ^ (1 / q₁)) ^ q₂ ∂μ) ^ (1 / q₂) := by
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have h_in : (∫⁻ y, (g (x, y) ^ q₂) ^ p ∂ν) = ∫⁻ y, g (x, y) ^ q₁ ∂ν := by
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [p]; exact mul_div_cancel₀ q₁ hq₂_pos.ne'
    rw [h_in, ← ENNReal.rpow_mul]
    congr 1
    dsimp [p]; field_simp [hq₁_pos.ne', hq₂_pos.ne']
  rwa [hL, hR] at h_pow

private lemma eLpNorm_multilinearSum_le_of_linear {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q₁ q₂ κ : ℝ}
    (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) (hκ : 0 ≤ κ)
    {ξ : Fin n → Ω → ℝ} (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (h_lin : ∀ b : Fin n → ℝ,
      eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ k x) (ENNReal.ofReal q₁) μ ≤
        ENNReal.ofReal κ *
          eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ k x) (ENNReal.ofReal q₂) μ)
    (c : (Fin s → Fin n) → ℝ) :
    eLpNorm (fun ω : Fin s → Ω ↦ ∑ i : Fin s → Fin n, c i * ∏ r : Fin s, ξ (i r) (ω r))
      (ENNReal.ofReal q₁) (Measure.pi fun _ : Fin s ↦ μ) ≤
    ENNReal.ofReal (κ ^ s) *
      eLpNorm (fun ω : Fin s → Ω ↦ ∑ i : Fin s → Fin n, c i * ∏ r : Fin s, ξ (i r) (ω r))
        (ENNReal.ofReal q₂) (Measure.pi fun _ : Fin s ↦ μ) := by
  let ξ' : Fin n → Ω → ℝ := fun k ↦ (hξ k).aemeasurable.mk (ξ k)
  have hξ'_meas : ∀ k, Measurable (ξ' k) := fun k ↦ (hξ k).aemeasurable.measurable_mk
  have hξ'_ae : ∀ k, ξ k =ᵐ[μ] ξ' k := fun k ↦ (hξ k).aemeasurable.ae_eq_mk
  have h_lin' : ∀ b : Fin n → ℝ,
      eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ' k x) (ENNReal.ofReal q₁) μ ≤
        ENNReal.ofReal κ *
          eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ' k x) (ENNReal.ofReal q₂) μ := fun b ↦ by
    have h_sum_ae : (fun x ↦ ∑ k : Fin n, b k * ξ k x) =ᵐ[μ]
        (fun x ↦ ∑ k : Fin n, b k * ξ' k x) := by
      filter_upwards [ae_all_iff.mpr hξ'_ae] with x hx
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    simpa [eLpNorm_congr_ae h_sum_ae] using h_lin b
  have h_multi_ae : ∀ {m : ℕ} (d : (Fin m → Fin n) → ℝ),
      (fun ω : Fin m → Ω ↦ ∑ i : Fin m → Fin n, d i * ∏ r : Fin m, ξ (i r) (ω r)) =ᵐ[
        Measure.pi fun _ : Fin m ↦ μ]
      (fun ω : Fin m → Ω ↦ ∑ i : Fin m → Fin n, d i * ∏ r : Fin m, ξ' (i r) (ω r)) :=
    fun {m} d ↦ by
      have h_all : ∀ᵐ ω : Fin m → Ω ∂(Measure.pi fun _ : Fin m ↦ μ),
          ∀ (r : Fin m) (k : Fin n), ξ k (ω r) = ξ' k (ω r) := by
        rw [ae_all_iff]
        exact fun r ↦ ae_all_iff.mpr fun k ↦
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ μ) r).ae (hξ'_ae k)
      filter_upwards [h_all] with ω hω
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (d i * ·) ?_
      exact Finset.prod_congr rfl fun r _ ↦ hω r (i r)
  rw [eLpNorm_congr_ae (h_multi_ae c), eLpNorm_congr_ae (h_multi_ae c)]
  induction s with
  | zero =>
    have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
    have hq₁_pos : 0 < q₁ := hq₂_pos.trans_le hq
    have h_pi_ne0 : (Measure.pi fun _ : Fin 0 ↦ μ) ≠ 0 := IsProbabilityMeasure.ne_zero _
    have h_fn :
        (fun ω : Fin 0 → Ω ↦ ∑ i : Fin 0 → Fin n, c i * ∏ r : Fin 0, ξ' (i r) (ω r)) =
          fun _ ↦ c Fin.elim0 := by
      ext ω; rw [Fintype.sum_subsingleton _ Fin.elim0]; simp
    rw [h_fn, pow_zero, ENNReal.ofReal_one, one_mul,
      eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr hq₁_pos) h_pi_ne0,
      eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos) h_pi_ne0]
    simp
  | succ s ih =>
    let ν : Measure (Fin s → Ω) := Measure.pi fun _ : Fin s ↦ μ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ Ω) 0).symm
    have hmp : MeasurePreserving e (μ.prod ν) (Measure.pi fun _ : Fin (s + 1) ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ μ) 0).symm
    let G : (Fin (s + 1) → Ω) → ℝ :=
      fun ω ↦ ∑ i : Fin (s + 1) → Fin n, c i * ∏ r : Fin (s + 1), ξ' (i r) (ω r)
    have hG_meas : Measurable G :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (Finset.measurable_prod _ fun r _ ↦ (hξ'_meas (i r)).comp (measurable_pi_apply r))
    let F : Ω × (Fin s → Ω) → ℝ := G ∘ e
    have hF_meas : Measurable F := hG_meas.comp e.measurable
    have h_norm_eq : ∀ p : ℝ≥0∞,
        eLpNorm G p (Measure.pi fun _ : Fin (s + 1) ↦ μ) = eLpNorm F p (μ.prod ν) := fun p ↦
      (eLpNorm_comp_measurePreserving hG_meas.aestronglyMeasurable hmp).symm
    rw [show (fun ω : Fin (s + 1) → Ω ↦
          ∑ i : Fin (s + 1) → Fin n, c i * ∏ r : Fin (s + 1), ξ' (i r) (ω r)) = G from rfl,
      h_norm_eq (ENNReal.ofReal q₁), h_norm_eq (ENNReal.ofReal q₂)]
    have hF_split : ∀ (x : Ω) (y : Fin s → Ω),
        F (x, y) =
          ∑ k : Fin n, (∑ j : Fin s → Fin n, c (Fin.cons k j) * ∏ r : Fin s, ξ' (j r) (y r)) *
            ξ' k x := fun x y ↦ by
      dsimp [F, G, e]
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      let eqv : (Fin n × (Fin s → Fin n)) ≃ (Fin (s + 1) → Fin n) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun i ↦ (i 0, Fin.tail i)
          left_inv := fun ⟨k, j⟩ ↦ by simp
          right_inv := fun i ↦ Fin.cons_self_tail i }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [eqv]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hF_split_y : ∀ (x : Ω) (y : Fin s → Ω),
        F (x, y) =
          ∑ j : Fin s → Fin n, (∑ k : Fin n, c (Fin.cons k j) * ξ' k x) *
            ∏ r : Fin s, ξ' (j r) (y r) := fun x y ↦ by
      rw [hF_split x y]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hF_swap_meas : Measurable (F ∘ Prod.swap) := hF_meas.comp measurable_swap
    have h_prod_q1 : eLpNorm F (ENNReal.ofReal q₁) (μ.prod ν) =
        eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₁) μ)
          (ENNReal.ofReal q₁) ν := by
      have h1 : eLpNorm F (ENNReal.ofReal q₁) (μ.prod ν) =
          eLpNorm (F ∘ Prod.swap) (ENNReal.ofReal q₁) (ν.prod μ) :=
        (eLpNorm_comp_measurePreserving hF_meas.aestronglyMeasurable
          (Measure.measurePreserving_swap (μ := ν) (ν := μ))).symm
      rw [h1, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF_swap_meas.aestronglyMeasurable]
      rfl
    have h_prod_q2 : eLpNorm F (ENNReal.ofReal q₂) (μ.prod ν) =
        eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₂) ν)
          (ENNReal.ofReal q₂) μ :=
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF_meas.aestronglyMeasurable
    rw [h_prod_q1, h_prod_q2]
    have h_step1 :
        eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₁) μ)
          (ENNReal.ofReal q₁) ν ≤
        ENNReal.ofReal κ *
          eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₂) μ)
            (ENNReal.ofReal q₁) ν := by
      have hm1 : AEStronglyMeasurable
          (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₁) μ) ν :=
        (hF_swap_meas.eNorm.eLpNorm_prod_right).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun y ↦
            eLpNorm_eNorm _ (hF_meas.comp measurable_prodMk_right).aestronglyMeasurable)
      have hm2 : AEStronglyMeasurable
          (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₂) μ) ν :=
        (hF_swap_meas.eNorm.eLpNorm_prod_right).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun y ↦
            eLpNorm_eNorm _ (hF_meas.comp measurable_prodMk_right).aestronglyMeasurable)
      refine (eLpNorm_mono_eNorm hm1 fun y ↦ ?_).trans (eLpNorm_const_mul_ennreal hm2).le
      simp only [eNorm_eq_self]
      have h_sec : (fun x ↦ F (x, y)) =
          fun x ↦ ∑ k : Fin n,
            (∑ j : Fin s → Fin n, c (Fin.cons k j) * ∏ r : Fin s, ξ' (j r) (y r)) * ξ' k x :=
        funext fun x ↦ hF_split x y
      rw [h_sec]
      exact h_lin' (fun k ↦ ∑ j : Fin s → Fin n, c (Fin.cons k j) * ∏ r : Fin s, ξ' (j r) (y r))
    have h_step2 := eLpNorm_eLpNorm_le_eLpNorm_eLpNorm (μ := μ) (ν := ν) hq₂ hq
      hF_meas.aestronglyMeasurable
    have h_step3 :
        eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₁) ν)
          (ENNReal.ofReal q₂) μ ≤
        ENNReal.ofReal (κ ^ s) *
          eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₂) ν)
            (ENNReal.ofReal q₂) μ := by
      have hm1 : AEStronglyMeasurable
          (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₁) ν) μ :=
        (hF_meas.eNorm.eLpNorm_prod_right).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun x ↦
            eLpNorm_eNorm _ (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable)
      have hm2 : AEStronglyMeasurable
          (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₂) ν) μ :=
        (hF_meas.eNorm.eLpNorm_prod_right).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun x ↦
            eLpNorm_eNorm _ (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable)
      refine (eLpNorm_mono_eNorm hm1 fun x ↦ ?_).trans (eLpNorm_const_mul_ennreal hm2).le
      simp only [eNorm_eq_self]
      have h_sec : (fun y ↦ F (x, y)) =
          fun y ↦ ∑ j : Fin s → Fin n,
            (∑ k : Fin n, c (Fin.cons k j) * ξ' k x) * ∏ r : Fin s, ξ' (j r) (y r) :=
        funext fun y ↦ hF_split_y x y
      rw [h_sec]
      exact ih (fun j ↦ ∑ k : Fin n, c (Fin.cons k j) * ξ' k x)
    calc
      eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₁) μ) (ENNReal.ofReal q₁) ν
          ≤ ENNReal.ofReal κ *
              eLpNorm (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal q₂) μ)
                (ENNReal.ofReal q₁) ν := h_step1
      _ ≤ ENNReal.ofReal κ *
            eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₁) ν)
              (ENNReal.ofReal q₂) μ := by gcongr
      _ ≤ ENNReal.ofReal κ *
            (ENNReal.ofReal (κ ^ s) *
              eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₂) ν)
                (ENNReal.ofReal q₂) μ) := by gcongr
      _ = ENNReal.ofReal (κ ^ (s + 1)) *
            eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal q₂) ν)
              (ENNReal.ofReal q₂) μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκ, pow_succ']

/-- Decoupled chaos moment comparison: if `1 ≤ q₂ ≤ q₁`, `0 ≤ κ`, and every linear form in `ξ`
satisfies `‖∑ k, b k * ξ k‖_{L^{q₁}(μ)} ≤ κ * ‖∑ k, b k * ξ k‖_{L^{q₂}(μ)}`, then
`‖decoupledChaos a ξ‖_{L^{q₁}(μ^⊗s)} ≤ κ ^ s * ‖decoupledChaos a ξ‖_{L^{q₂}(μ^⊗s)}`. -/
theorem eLpNorm_decoupledChaos_le_of_linear {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q₁ q₂ κ : ℝ}
    (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) (hκ : 0 ≤ κ)
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (h_lin : ∀ b : Fin n → ℝ,
      eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ k x) (ENNReal.ofReal q₁) μ ≤
        ENNReal.ofReal κ *
          eLpNorm (fun x ↦ ∑ k : Fin n, b k * ξ k x) (ENNReal.ofReal q₂) μ) :
    eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q₁) (Measure.pi fun _ : Fin s ↦ μ) ≤
      ENNReal.ofReal (κ ^ s) *
        eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q₂) (Measure.pi fun _ : Fin s ↦ μ) :=
  eLpNorm_multilinearSum_le_of_linear hq₂ hq hκ hξ h_lin (symmChaosCoeff a)

end MinkowskiMixedNorm

end PaperLib.ProbabilityTheory
