/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.DeformationBridges
public import PaperLib.NumberTheory.ModularityLifting.Patching
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Ultrafilter Patching over Formal Power Series, $R = \mathbb{T}$, and Adjoint Selmer Vanishing

Under standard Lean axioms, this module develops non-principal ultrafilter patching over
multivariate formal power series $S_\infty = \mathcal{O}\llbracket y_1, \dots, y_q \rrbracket$
(`MvPowerSeries (Fin q) O`), minimal and non-minimal commutative-algebraic $R = \mathbb{T}$
isomorphism theorems, generic-fiber adjoint Selmer vanishing, and sharpness counterexamples:

1. **Non-principal ultrafilters on $\mathbb{N}$ and finite-target ultralimit stabilization**:
   `IsNonprincipalNatUltrafilter`, existence via `Filter.atTop`, pushforward invariance, the
   cofinite characterization, `exists_unique_mem_ultrafilter_of_finite`, `ultralimitVal`, tail
   stabilization, and preservation of ring, algebra, and linear maps into finite targets.
2. **Patched Artinian inverse towers and projective-limit descent**: `projectiveLimitSubring`,
   `PatchedArtinianTower`, `patchedRingHom`, multi-step transition compatibility across $M \le M'$,
   and the projective-limit homomorphism `patchedLimitRingHom`.
3. **Diamond power-series patching over $\mathcal{O}\llbracket y_1, \dots, y_q \rrbracket$**:
   `DiamondPatchingModule`, positive-rank $S_\infty$-freeness implying `Module.Finite R_inf M_inf`,
   `FaithfulSMul`, and injectivity of $\iota_S$; minimal $S_\infty \simeq_{\mathcal{O}} R_\infty$
   and $R_0 \simeq_{\mathcal{O}} \mathbb{T}_0$ complete-intersection theorems; and Kisin's
   non-minimal $R_0 / \sqrt{0}_{R_0} \simeq_{\mathcal{O}} \mathbb{T}_0$ and
   $R_0 \simeq_{\mathcal{O}} \mathbb{T}_0$ theorems with generic-fiber adjoint Selmer vanishing.
4. **Concrete witnesses and sharpness counterexamples**: $2$-adic and rank-$2$ $3$-adic
   `PatchedArtinianTower` witnesses (plus `pure 0` incompatibility), minimal and non-minimal
   `DualNumber` `DiamondPatchingModule` witnesses over $\mathbb{Z}$, and the torsion quotient
   $\mathbb{Z}\llbracket X \rrbracket / (X)$ refuting injectivity without $S_\infty$-freeness.

## Main declarations

* `GaloisDeformation.IsNonprincipalNatUltrafilter`, `GaloisDeformation.ultralimitVal`,
  `GaloisDeformation.exists_isNonprincipalNatUltrafilter`,
  `GaloisDeformation.exists_unique_mem_ultrafilter_of_finite`,
  `GaloisDeformation.ultralimitRingHom`, `GaloisDeformation.ultralimitAlgHom`,
  `GaloisDeformation.ultralimitLinearMap`.
* `GaloisDeformation.projectiveLimitSubring`, `GaloisDeformation.PatchedArtinianTower`,
  `GaloisDeformation.PatchedArtinianTower.patchedRingHom`,
  `GaloisDeformation.PatchedArtinianTower.patchedRingHom_comp_ringProjLe`,
  `GaloisDeformation.PatchedArtinianTower.patchedLimitRingHom`.
* `GaloisDeformation.DiamondPatchingModule`,
  `GaloisDeformation.DiamondPatchingModule.injective_diamond_algebraMap`,
  `GaloisDeformation.DiamondPatchingModule.diamondAlgEquiv`,
  `GaloisDeformation.DiamondPatchingModule.minimalDeformationAlgEquiv`,
  `GaloisDeformation.DiamondPatchingModule.minimalPatchingAlgEquiv`,
  `GaloisDeformation.DiamondPatchingModule.kisinPatchingReducedAlgEquiv`,
  `GaloisDeformation.DiamondPatchingModule.kisinPatchingAlgEquiv`,
  `GaloisDeformation.DiamondPatchingModule.selmer_eq_bot_of_injective_reducedTangent`,
  `GaloisDeformation.DiamondPatchingModule.selmer_eq_bot_of_injective_dualNumber_lift`.
* `GaloisDeformation.padicTwoPatchedTower`, `GaloisDeformation.padicThreeRankTwoPatchedTower`,
  `GaloisDeformation.intRankOneDiamondModule`, `GaloisDeformation.intRankTwoDiamondModule`,
  `GaloisDeformation.nonMinimalDualNumberDiamondModule`,
  `GaloisDeformation.TorsionPatchingQuotient`,
  `GaloisDeformation.not_injective_torsionQuotientAlgHom`.

## References

* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) **170**
  (2009), no. 3, 1085–1180, §3.4.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181, §2.6.
* F. Diamond, *The Taylor–Wiles construction and multiplicity one*, Invent. Math. **128** (1997),
  no. 2, 379–391.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553–572.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855–920, §6.
-/

public section

open scoped TensorProduct Pointwise

namespace PaperLib.GaloisDeformation

/-! ### 1. Non-principal ultrafilters on `ℕ` and finite-target ultralimit stabilization -/

section NonprincipalUltrafilter

/-- An ultrafilter `𝔘` on `ℕ` is **non-principal** if its underlying filter refines the Fréchet
tail filter `Filter.atTop` (`↑𝔘 ≤ Filter.atTop`), meaning every tail `{n : ℕ | N ≤ n}` lies in
`𝔘`. -/
@[expose] def IsNonprincipalNatUltrafilter (𝔘 : Ultrafilter ℕ) : Prop :=
  (↑𝔘 : Filter ℕ) ≤ Filter.atTop

/-- Definitional unfolding of `GaloisDeformation.IsNonprincipalNatUltrafilter`. -/
theorem isNonprincipalNatUltrafilter_def (𝔘 : Ultrafilter ℕ) :
    IsNonprincipalNatUltrafilter 𝔘 = ((↑𝔘 : Filter ℕ) ≤ Filter.atTop) := rfl

/-- Equivalence characterization of `GaloisDeformation.IsNonprincipalNatUltrafilter`. -/
@[simp, grind =]
theorem isNonprincipalNatUltrafilter_iff {𝔘 : Ultrafilter ℕ} :
    IsNonprincipalNatUltrafilter 𝔘 ↔ (↑𝔘 : Filter ℕ) ≤ Filter.atTop := Iff.rfl

/-- **Unconditional existence of non-principal ultrafilters on `ℕ`**: under standard Lean axioms,
there exists an ultrafilter on `ℕ` refining `Filter.atTop`. -/
theorem exists_isNonprincipalNatUltrafilter :
    ∃ 𝔘 : Ultrafilter ℕ, IsNonprincipalNatUltrafilter 𝔘 :=
  Ultrafilter.exists_le (Filter.atTop : Filter ℕ)

/-- A canonical non-principal ultrafilter on `ℕ` selected from
`exists_isNonprincipalNatUltrafilter`. -/
@[expose] noncomputable def canonicalNonprincipalNatUltrafilter : Ultrafilter ℕ :=
  Classical.choose exists_isNonprincipalNatUltrafilter

/-- `canonicalNonprincipalNatUltrafilter` is a non-principal ultrafilter on `ℕ`. -/
theorem isNonprincipalNatUltrafilter_canonical :
    IsNonprincipalNatUltrafilter canonicalNonprincipalNatUltrafilter :=
  Classical.choose_spec exists_isNonprincipalNatUltrafilter

/-- Pushing a non-principal ultrafilter on `ℕ` forward along any map `f : ℕ → ℕ` tending to
`Filter.atTop` yields a non-principal ultrafilter. -/
theorem IsNonprincipalNatUltrafilter.map_of_tendsto_atTop {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) {f : ℕ → ℕ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    IsNonprincipalNatUltrafilter (Ultrafilter.map f 𝔘) := by
  rw [isNonprincipalNatUltrafilter_iff, Ultrafilter.coe_map]
  exact (Filter.map_mono h𝔘).trans hf

/-- Translation pushforward `n ↦ n + k` of `canonicalNonprincipalNatUltrafilter`. -/
@[expose] noncomputable def shiftedNonprincipalNatUltrafilter (k : ℕ) : Ultrafilter ℕ :=
  Ultrafilter.map (· + k) canonicalNonprincipalNatUltrafilter

/-- For every shift `k : ℕ`, `shiftedNonprincipalNatUltrafilter k` is non-principal. -/
theorem isNonprincipalNatUltrafilter_shifted (k : ℕ) :
    IsNonprincipalNatUltrafilter (shiftedNonprincipalNatUltrafilter k) := by
  refine isNonprincipalNatUltrafilter_canonical.map_of_tendsto_atTop ?_
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun a hab ↦ ?_⟩
  omega

/-- Every tail `{n : ℕ | N ≤ n}` belongs to any non-principal ultrafilter `𝔘` on `ℕ`. -/
theorem IsNonprincipalNatUltrafilter.tail_mem {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) (N : ℕ) : {n : ℕ | N ≤ n} ∈ 𝔘 :=
  h𝔘 (Filter.mem_atTop N)

/-- Any property holding for all `n ≥ N` defines a member of a non-principal ultrafilter `𝔘`. -/
theorem IsNonprincipalNatUltrafilter.mem_of_forall_ge {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) {P : ℕ → Prop} (N : ℕ) (hP : ∀ n, N ≤ n → P n) :
    {n : ℕ | P n} ∈ 𝔘 :=
  Filter.mem_of_superset (h𝔘.tail_mem N) hP

/-- The complement of any finite subset of `ℕ` belongs to a non-principal ultrafilter `𝔘`. -/
theorem IsNonprincipalNatUltrafilter.compl_mem_of_finite {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) {s : Set ℕ} (hs : s.Finite) : sᶜ ∈ 𝔘 := by
  have hcof : (↑𝔘 : Filter ℕ) ≤ Filter.cofinite := by
    rwa [Nat.cofinite_eq_atTop]
  exact hcof hs.compl_mem_cofinite

/-- No finite subset of `ℕ` belongs to a non-principal ultrafilter `𝔘`. -/
theorem IsNonprincipalNatUltrafilter.notMem_of_finite {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) {s : Set ℕ} (hs : s.Finite) : s ∉ 𝔘 :=
  Ultrafilter.compl_mem_iff_notMem.mp (h𝔘.compl_mem_of_finite hs)

/-- No singleton `{k}` belongs to a non-principal ultrafilter `𝔘` on `ℕ`. -/
theorem IsNonprincipalNatUltrafilter.singleton_notMem {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) (k : ℕ) : ({k} : Set ℕ) ∉ 𝔘 :=
  h𝔘.notMem_of_finite (Set.finite_singleton k)

/-- An ultrafilter on `ℕ` is non-principal if and only if it contains no finite subset of `ℕ`. -/
theorem isNonprincipalNatUltrafilter_iff_forall_finite_notMem {𝔘 : Ultrafilter ℕ} :
    IsNonprincipalNatUltrafilter 𝔘 ↔ ∀ s : Set ℕ, s.Finite → s ∉ 𝔘 := by
  refine ⟨fun h𝔘 s hs ↦ h𝔘.notMem_of_finite hs, fun hfin t ht ↦ ?_⟩
  rw [Filter.mem_atTop_sets] at ht
  obtain ⟨N, hN⟩ := ht
  have hlt_fin : ({n : ℕ | n < N} : Set ℕ).Finite := by
    have heq : ({n : ℕ | n < N} : Set ℕ) = ↑(Finset.range N) := by
      ext n
      simp
    rw [heq]
    exact Finset.finite_toSet (Finset.range N)
  have hcompl : ({n : ℕ | n < N} : Set ℕ)ᶜ ∈ 𝔘 :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hfin _ hlt_fin)
  refine Filter.mem_of_superset hcompl fun n hn ↦ hN n (not_lt.mp hn)

/-- No principal ultrafilter `pure k` on `ℕ` is non-principal. -/
theorem not_isNonprincipalNatUltrafilter_pure (k : ℕ) :
    ¬ IsNonprincipalNatUltrafilter (pure k : Ultrafilter ℕ) := by
  intro h𝔘
  have hmem : ({k} : Set ℕ) ∈ (pure k : Ultrafilter ℕ) := by simp
  exact h𝔘.singleton_notMem k hmem

/-! ### 1b. Finite ultralimit selection and algebraic homomorphism preservation -/

/-- **Finite ultralimit selection theorem**: for any ultrafilter `𝔘` on `ℕ`, any finite type `Y`,
and any sequence `y : ℕ → Y`, there exists a unique `y_inf : Y` such that
`{n : ℕ | y n = y_inf} ∈ 𝔘`. -/
theorem exists_unique_mem_ultrafilter_of_finite (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y]
    (y : ℕ → Y) : ∃! y_inf : Y, {n : ℕ | y n = y_inf} ∈ 𝔘 := by
  have hall : ∀ᶠ n in (↑𝔘 : Filter ℕ), ∃ a : Y, y n = a :=
    Filter.Eventually.of_forall fun n ↦ ⟨y n, rfl⟩
  obtain ⟨y_inf, hy_inf⟩ := (Ultrafilter.eventually_exists_iff (f := 𝔘)).mp hall
  refine ⟨y_inf, hy_inf, fun b hb ↦ ?_⟩
  obtain ⟨n₀, hn₀b, hn₀y⟩ := Filter.nonempty_of_mem (Filter.inter_mem hb hy_inf)
  exact hn₀b.symm.trans hn₀y

/-- The **ultralimit value** `ultralimitVal 𝔘 y : Y` of a sequence `y : ℕ → Y` in a finite type `Y`
along an ultrafilter `𝔘` on `ℕ`. -/
@[expose]
noncomputable def ultralimitVal (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] (y : ℕ → Y) : Y :=
  Classical.choose (exists_unique_mem_ultrafilter_of_finite 𝔘 y)

/-- A sequence `y : ℕ → Y` into a finite type equals `ultralimitVal 𝔘 y` on a member of `𝔘`. -/
theorem mem_ultrafilter_ultralimitVal (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] (y : ℕ → Y) :
    {n : ℕ | y n = ultralimitVal 𝔘 y} ∈ 𝔘 :=
  (Classical.choose_spec (exists_unique_mem_ultrafilter_of_finite 𝔘 y)).1

/-- Uniqueness criterion for `ultralimitVal`: if `{n | y n = c} ∈ 𝔘`, then
`ultralimitVal 𝔘 y = c`. -/
theorem ultralimitVal_eq_of_mem (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] {y : ℕ → Y} {c : Y}
    (hc : {n : ℕ | y n = c} ∈ 𝔘) : ultralimitVal 𝔘 y = c :=
  ((Classical.choose_spec (exists_unique_mem_ultrafilter_of_finite 𝔘 y)).2 c hc).symm

/-- Exact characterization of `ultralimitVal 𝔘 y = c` via fiber membership in `𝔘`. -/
@[simp]
theorem ultralimitVal_eq_iff_mem (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] (y : ℕ → Y) (c : Y) :
    ultralimitVal 𝔘 y = c ↔ {n : ℕ | y n = c} ∈ 𝔘 := by
  refine ⟨fun h ↦ ?_, ultralimitVal_eq_of_mem 𝔘⟩
  rw [← h]
  exact mem_ultrafilter_ultralimitVal 𝔘 y

/-- The ultralimit of a constant sequence `fun _ ↦ c` is `c`. -/
@[simp]
theorem ultralimitVal_const (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] (c : Y) :
    ultralimitVal 𝔘 (fun _ ↦ c) = c :=
  ultralimitVal_eq_of_mem 𝔘 (Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ rfl)

/-- Along a principal ultrafilter `pure k`, `ultralimitVal` evaluates `y` at `k`. -/
@[simp]
theorem ultralimitVal_pure (k : ℕ) {Y : Type*} [Finite Y] (y : ℕ → Y) :
    ultralimitVal (pure k) y = y k := by
  apply ultralimitVal_eq_of_mem
  simp

/-- Two sequences agreeing on a member of `𝔘` have equal finite ultralimits. -/
theorem ultralimitVal_congr (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] {y₁ y₂ : ℕ → Y}
    (h : {n : ℕ | y₁ n = y₂ n} ∈ 𝔘) : ultralimitVal 𝔘 y₁ = ultralimitVal 𝔘 y₂ := by
  apply ultralimitVal_eq_of_mem
  refine Filter.mem_of_superset (Filter.inter_mem h (mem_ultrafilter_ultralimitVal 𝔘 y₂)) ?_
  exact fun _ hn ↦ hn.1.trans hn.2

/-- Along a non-principal ultrafilter `𝔘`, any sequence stabilizing to `c` for all `n ≥ N` has
ultralimit `c`. -/
theorem ultralimitVal_eq_of_forall_ge {𝔘 : Ultrafilter ℕ} (h𝔘 : IsNonprincipalNatUltrafilter 𝔘)
    {Y : Type*} [Finite Y] {y : ℕ → Y} {c : Y} (N : ℕ) (hy : ∀ n, N ≤ n → y n = c) :
    ultralimitVal 𝔘 y = c :=
  ultralimitVal_eq_of_mem 𝔘 (h𝔘.mem_of_forall_ge N hy)

/-- Unary functoriality of `ultralimitVal` along any map `g : Y₁ → Y₂` between finite types. -/
theorem ultralimitVal_comp (𝔘 : Ultrafilter ℕ) {Y₁ Y₂ : Type*} [Finite Y₁] [Finite Y₂]
    (g : Y₁ → Y₂) (y : ℕ → Y₁) : ultralimitVal 𝔘 (fun n ↦ g (y n)) = g (ultralimitVal 𝔘 y) :=
  ultralimitVal_eq_of_mem 𝔘
    (Filter.mem_of_superset (mem_ultrafilter_ultralimitVal 𝔘 y) fun _ hn ↦ congrArg g hn)

/-- Binary functoriality of `ultralimitVal` along any binary operation `F : Y₁ → Y₂ → Y₃` among
finite types. -/
theorem ultralimitVal_map₂ (𝔘 : Ultrafilter ℕ) {Y₁ Y₂ Y₃ : Type*} [Finite Y₁] [Finite Y₂]
    [Finite Y₃] (F : Y₁ → Y₂ → Y₃) (y₁ : ℕ → Y₁) (y₂ : ℕ → Y₂) :
    ultralimitVal 𝔘 (fun n ↦ F (y₁ n) (y₂ n)) = F (ultralimitVal 𝔘 y₁) (ultralimitVal 𝔘 y₂) := by
  apply ultralimitVal_eq_of_mem
  have hinter := Filter.inter_mem (mem_ultrafilter_ultralimitVal 𝔘 y₁)
    (mem_ultrafilter_ultralimitVal 𝔘 y₂)
  refine Filter.mem_of_superset hinter fun n hn ↦ ?_
  change F (y₁ n) (y₂ n) = F (ultralimitVal 𝔘 y₁) (ultralimitVal 𝔘 y₂)
  rw [hn.1, hn.2]

/-- `ultralimitVal` preserves `0` on a finite type with zero. -/
theorem ultralimitVal_zero (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [Zero Y] :
    ultralimitVal 𝔘 (fun _ ↦ (0 : Y)) = 0 := ultralimitVal_const 𝔘 0

/-- `ultralimitVal` preserves `1` on a finite type with one. -/
theorem ultralimitVal_one (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [One Y] :
    ultralimitVal 𝔘 (fun _ ↦ (1 : Y)) = 1 := ultralimitVal_const 𝔘 1

/-- `ultralimitVal` commutes with negation on a finite type. -/
theorem ultralimitVal_neg (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [Neg Y] (y : ℕ → Y) :
    ultralimitVal 𝔘 (fun n ↦ -y n) = -ultralimitVal 𝔘 y :=
  ultralimitVal_comp 𝔘 Neg.neg y

/-- `ultralimitVal` preserves addition on a finite type. -/
theorem ultralimitVal_add (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [Add Y] (y₁ y₂ : ℕ → Y) :
    ultralimitVal 𝔘 (fun n ↦ y₁ n + y₂ n) = ultralimitVal 𝔘 y₁ + ultralimitVal 𝔘 y₂ :=
  ultralimitVal_map₂ 𝔘 HAdd.hAdd y₁ y₂

/-- `ultralimitVal` preserves subtraction on a finite type. -/
theorem ultralimitVal_sub (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [Sub Y] (y₁ y₂ : ℕ → Y) :
    ultralimitVal 𝔘 (fun n ↦ y₁ n - y₂ n) = ultralimitVal 𝔘 y₁ - ultralimitVal 𝔘 y₂ :=
  ultralimitVal_map₂ 𝔘 HSub.hSub y₁ y₂

/-- `ultralimitVal` preserves multiplication on a finite type. -/
theorem ultralimitVal_mul (𝔘 : Ultrafilter ℕ) {Y : Type*} [Finite Y] [Mul Y] (y₁ y₂ : ℕ → Y) :
    ultralimitVal 𝔘 (fun n ↦ y₁ n * y₂ n) = ultralimitVal 𝔘 y₁ * ultralimitVal 𝔘 y₂ :=
  ultralimitVal_map₂ 𝔘 HMul.hMul y₁ y₂

/-- `ultralimitVal` commutes with fixed scalar multiplication `r • ·` on a finite target. -/
theorem ultralimitVal_smul_const (𝔘 : Ultrafilter ℕ) {R Y : Type*} [Finite Y] [SMul R Y] (r : R)
    (y : ℕ → Y) : ultralimitVal 𝔘 (fun n ↦ r • y n) = r • ultralimitVal 𝔘 y :=
  ultralimitVal_comp 𝔘 (fun z ↦ r • z) y

/-- `ultralimitVal` preserves varying scalar multiplication when both scalar and module types are
finite. -/
theorem ultralimitVal_smul (𝔘 : Ultrafilter ℕ) {A Y : Type*} [Finite A] [Finite Y] [SMul A Y]
    (a : ℕ → A) (y : ℕ → Y) :
    ultralimitVal 𝔘 (fun n ↦ a n • y n) = ultralimitVal 𝔘 a • ultralimitVal 𝔘 y :=
  ultralimitVal_map₂ 𝔘 HSMul.hSMul a y

/-- Pointwise ultralimit of a sequence of ring homomorphisms `φ n : R →+* A` into a finite
semiring `A`. -/
@[expose]
noncomputable def ultralimitRingHom (𝔘 : Ultrafilter ℕ) {R A : Type*} [Semiring R] [Semiring A]
    [Finite A] (φ : ℕ → (R →+* A)) : R →+* A where
  toFun r := ultralimitVal 𝔘 (fun n ↦ φ n r)
  map_one' := by simpa only [map_one] using ultralimitVal_one 𝔘
  map_mul' r s := by simpa only [map_mul] using ultralimitVal_mul 𝔘 (fun n ↦ φ n r) (fun n ↦ φ n s)
  map_zero' := by simpa only [map_zero] using ultralimitVal_zero 𝔘
  map_add' r s := by simpa only [map_add] using ultralimitVal_add 𝔘 (fun n ↦ φ n r) (fun n ↦ φ n s)

/-- Evaluation of `ultralimitRingHom 𝔘 φ` at `r : R`. -/
@[simp, grind =]
theorem ultralimitRingHom_apply (𝔘 : Ultrafilter ℕ) {R A : Type*} [Semiring R] [Semiring A]
    [Finite A] (φ : ℕ → (R →+* A)) (r : R) :
    ultralimitRingHom 𝔘 φ r = ultralimitVal 𝔘 (fun n ↦ φ n r) := rfl

/-- Pointwise ultralimit of a sequence of `O`-algebra homomorphisms `φ n : R →ₐ[O] A` into a
finite `O`-algebra `A`. -/
@[expose] noncomputable def ultralimitAlgHom (𝔘 : Ultrafilter ℕ) {O R A : Type*} [CommSemiring O]
    [Semiring R] [Algebra O R] [Semiring A] [Algebra O A] [Finite A]
    (φ : ℕ → (R →ₐ[O] A)) : R →ₐ[O] A where
  toRingHom := ultralimitRingHom 𝔘 (fun n ↦ (φ n).toRingHom)
  commutes' c := by
    change ultralimitVal 𝔘 (fun n ↦ φ n (algebraMap O R c)) = algebraMap O A c
    simpa only [AlgHom.commutes] using ultralimitVal_const 𝔘 (algebraMap O A c)

/-- Evaluation of `ultralimitAlgHom 𝔘 φ` at `r : R`. -/
@[simp, grind =]
theorem ultralimitAlgHom_apply (𝔘 : Ultrafilter ℕ) {O R A : Type*} [CommSemiring O] [Semiring R]
    [Algebra O R] [Semiring A] [Algebra O A] [Finite A] (φ : ℕ → (R →ₐ[O] A)) (r : R) :
    ultralimitAlgHom 𝔘 φ r = ultralimitVal 𝔘 (fun n ↦ φ n r) := rfl

/-- Pointwise ultralimit of a sequence of `R`-linear maps `f n : M₁ →ₗ[R] M₂` into a finite
`R`-module `M₂`. -/
@[expose] noncomputable def ultralimitLinearMap (𝔘 : Ultrafilter ℕ) {R M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [Finite M₂]
    (f : ℕ → (M₁ →ₗ[R] M₂)) : M₁ →ₗ[R] M₂ where
  toFun x := ultralimitVal 𝔘 (fun n ↦ f n x)
  map_add' x y := by simpa only [map_add] using ultralimitVal_add 𝔘 (fun n ↦ f n x) (fun n ↦ f n y)
  map_smul' r x := by
    simpa only [map_smul, RingHom.id_apply] using ultralimitVal_smul_const 𝔘 r (fun n ↦ f n x)

/-- Evaluation of `ultralimitLinearMap 𝔘 f` at `x : M₁`. -/
@[simp, grind =]
theorem ultralimitLinearMap_apply (𝔘 : Ultrafilter ℕ) {R M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [Finite M₂]
    (f : ℕ → (M₁ →ₗ[R] M₂)) (x : M₁) :
    ultralimitLinearMap 𝔘 f x = ultralimitVal 𝔘 (fun n ↦ f n x) := rfl

end NonprincipalUltrafilter

/-! ### 2. Patched Artinian inverse towers and projective-limit descent -/

section PatchedArtinianTower

/-- The **projective-limit subring** `{x : ∀ M, A M | ∀ M, π M (x (M + 1)) = x M}` inside the
product ring `∀ M : ℕ, A M` of an inverse tower of commutative rings `(A M, π M)`. -/
@[expose] def projectiveLimitSubring {A : ℕ → Type*} [∀ M, CommRing (A M)]
    (π : ∀ M : ℕ, A (M + 1) →+* A M) : Subring (∀ M : ℕ, A M) where
  carrier := {x | ∀ M : ℕ, π M (x (M + 1)) = x M}
  mul_mem' {x y} hx hy M := by
    change π M (x (M + 1) * y (M + 1)) = x M * y M
    rw [map_mul, hx M, hy M]
  one_mem' M := map_one (π M)
  add_mem' {x y} hx hy M := by
    change π M (x (M + 1) + y (M + 1)) = x M + y M
    rw [map_add, hx M, hy M]
  zero_mem' M := map_zero (π M)
  neg_mem' {x} hx M := by
    change π M (-x (M + 1)) = -x M
    rw [map_neg, hx M]

/-- Membership criterion for `projectiveLimitSubring π`. -/
@[grind =]
theorem mem_projectiveLimitSubring_iff {A : ℕ → Type*} [∀ M, CommRing (A M)]
    {π : ∀ M : ℕ, A (M + 1) →+* A M} {x : ∀ M : ℕ, A M} :
    x ∈ projectiveLimitSubring π ↔ ∀ M : ℕ, π M (x (M + 1)) = x M := Iff.rfl

/-- A **patched Artinian inverse tower** over `R_inf` with finite commutative ring quotients `A M`
and finite module quotients `H M` (`M : ℕ`), modeling Taylor–Wiles–Scholze finite quotients
$S_\infty / \mathfrak{b}_M \to R_{Q_N} / \mathfrak{c}_M$ acting on $H_N / \mathfrak{b}_M$ with
transition compatibility for all Taylor–Wiles levels $N \ge M + 1$. -/
structure PatchedArtinianTower (R_inf : Type*) [CommRing R_inf] (A : ℕ → Type*)
    [∀ M, CommRing (A M)] [∀ M, Finite (A M)] (H : ℕ → Type*) [∀ M, AddCommGroup (H M)]
    [∀ M, Module (A M) (H M)] [∀ M, Finite (H M)] where
  /-- One-step Artinian ring transition homomorphisms `A (M + 1) →+* A M`. -/
  ringProj : ∀ M : ℕ, A (M + 1) →+* A M
  /-- One-step finite module transition homomorphisms `H (M + 1) →+ H M`. -/
  modProj : ∀ M : ℕ, H (M + 1) →+ H M
  /-- Scalar equivariance of `modProj` along `ringProj`. -/
  modProj_smul : ∀ (M : ℕ) (a : A (M + 1)) (m : H (M + 1)),
    modProj M (a • m) = ringProj M a • modProj M m
  /-- Taylor–Wiles level-`N`, truncation-`M` ring homomorphisms `R_inf →+* A M`. -/
  approxHom : ∀ (_N M : ℕ), R_inf →+* A M
  /-- Compatibility across truncation levels `M + 1 → M` for all Taylor–Wiles indices
  `N ≥ M + 1`. -/
  approxHom_compat : ∀ (N M : ℕ), M + 1 ≤ N →
    (ringProj M).comp (approxHom N (M + 1)) = approxHom N M

namespace PatchedArtinianTower

variable {R_inf : Type*} [CommRing R_inf] {A : ℕ → Type*} [∀ M, CommRing (A M)]
  [∀ M, Finite (A M)] {H : ℕ → Type*} [∀ M, AddCommGroup (H M)] [∀ M, Module (A M) (H M)]
  [∀ M, Finite (H M)]

/-- Multi-step Artinian ring transition homomorphism `A M' →+* A M` for any `M ≤ M'`. -/
@[expose]
def ringProjLe (S : PatchedArtinianTower R_inf A H) : ∀ {M M' : ℕ}, M ≤ M' → (A M' →+* A M)
  | M, 0, h => Nat.eq_zero_of_le_zero h ▸ RingHom.id (A 0)
  | M, k + 1, h =>
    if hk : M ≤ k then
      (ringProjLe S hk).comp (S.ringProj k)
    else
      (show M = k + 1 by omega) ▸ RingHom.id (A (k + 1))

/-- At `M' = M`, `ringProjLe` is the identity ring homomorphism on `A M`. -/
@[simp]
theorem ringProjLe_refl (S : PatchedArtinianTower R_inf A H) {M : ℕ} (h : M ≤ M) :
    S.ringProjLe h = RingHom.id (A M) := by
  cases M with
  | zero => rfl
  | succ k =>
    have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
    simp only [ringProjLe, hnot, ↓reduceDIte]

/-- One-step recursion law `ringProjLe h' = ringProjLe hk ∘ ringProj k` for `M ≤ k`. -/
theorem ringProjLe_step (S : PatchedArtinianTower R_inf A H) {M k : ℕ} (hk : M ≤ k)
    (h' : M ≤ k + 1) : S.ringProjLe h' = (S.ringProjLe hk).comp (S.ringProj k) := by
  simp only [ringProjLe, hk, ↓reduceDIte]

/-- Across a single step `M ≤ M + 1`, `ringProjLe` agrees with `S.ringProj M`. -/
@[simp]
theorem ringProjLe_succ (S : PatchedArtinianTower R_inf A H) (M : ℕ) :
    S.ringProjLe (Nat.le_succ M) = S.ringProj M := by
  rw [S.ringProjLe_step (Nat.le_refl M) (Nat.le_succ M), S.ringProjLe_refl]
  exact RingHom.id_comp (S.ringProj M)

/-- Functorial composition law `π_{M', M} ∘ π_{M'', M'} = π_{M'', M}` for `M ≤ M' ≤ M''`. -/
theorem ringProjLe_comp (S : PatchedArtinianTower R_inf A H) {M M' M'' : ℕ} (h₁ : M ≤ M')
    (h₂ : M' ≤ M'') :
    (S.ringProjLe h₁).comp (S.ringProjLe h₂) = S.ringProjLe (h₁.trans h₂) := by
  induction h₂ with
  | refl => rw [S.ringProjLe_refl, RingHom.comp_id]
  | @step k hk ih =>
    rw [S.ringProjLe_step hk, S.ringProjLe_step (h₁.trans hk), ← RingHom.comp_assoc, ih]

variable (S : PatchedArtinianTower R_inf A H)

/-- The projective-limit additive subgroup `{m : ∀ M, H M | ∀ M, modProj M (m (M + 1)) = m M}`
inside `∀ M, H M`. -/
@[expose] def projectiveLimitAddSubgroup : AddSubgroup (∀ M : ℕ, H M) where
  carrier := {m | ∀ M : ℕ, S.modProj M (m (M + 1)) = m M}
  add_mem' {x y} hx hy M := by
    change S.modProj M (x (M + 1) + y (M + 1)) = x M + y M
    rw [map_add, hx M, hy M]
  zero_mem' M := map_zero (S.modProj M)
  neg_mem' {x} hx M := by
    change S.modProj M (-x (M + 1)) = -x M
    rw [map_neg, hx M]

/-- Canonical module structure of `projectiveLimitSubring S.ringProj` on
`S.projectiveLimitAddSubgroup`. -/
scoped instance instModuleProjectiveLimit :
    Module (projectiveLimitSubring S.ringProj) S.projectiveLimitAddSubgroup where
  smul a m := ⟨fun M ↦ a.1 M • m.1 M, fun M ↦ by rw [S.modProj_smul, a.2 M, m.2 M]⟩
  one_smul m := Subtype.ext (funext fun M ↦ one_smul (A M) (m.1 M))
  mul_smul a b m := Subtype.ext (funext fun M ↦ mul_smul (a.1 M) (b.1 M) (m.1 M))
  smul_zero a := Subtype.ext (funext fun M ↦ smul_zero (a.1 M))
  smul_add a m₁ m₂ := Subtype.ext (funext fun M ↦ smul_add (a.1 M) (m₁.1 M) (m₂.1 M))
  add_smul a b m := Subtype.ext (funext fun M ↦ add_smul (a.1 M) (b.1 M) (m.1 M))
  zero_smul m := Subtype.ext (funext fun M ↦ zero_smul (A M) (m.1 M))

/-- The **ultralimit patched ring homomorphism** `φ_{∞, M} : R_inf →+* A M` at truncation level `M`
along an ultrafilter `𝔘` on `ℕ`. -/
@[expose] noncomputable def patchedRingHom (𝔘 : Ultrafilter ℕ) (M : ℕ) : R_inf →+* A M :=
  ultralimitRingHom 𝔘 (fun N ↦ S.approxHom N M)

/-- Pointwise evaluation of `S.patchedRingHom 𝔘 M` as `ultralimitVal`. -/
@[simp, grind =]
theorem patchedRingHom_apply (𝔘 : Ultrafilter ℕ) (M : ℕ) (r : R_inf) :
    S.patchedRingHom 𝔘 M r = ultralimitVal 𝔘 (fun N ↦ S.approxHom N M r) := rfl

/-- At every truncation level `M`, the ultralimit of the level-`N` scalar actions
`approxHom N M r • m` on `H M` coincides with `patchedRingHom 𝔘 M r • m`. -/
theorem ultralimit_smul_eq_patchedRingHom_smul (𝔘 : Ultrafilter ℕ) (M : ℕ) (r : R_inf)
    (m : H M) :
    ultralimitVal 𝔘 (fun N ↦ S.approxHom N M r • m) = S.patchedRingHom 𝔘 M r • m := by
  rw [patchedRingHom_apply]
  have h := ultralimitVal_smul 𝔘 (fun N ↦ S.approxHom N M r) (fun _ ↦ m)
  rwa [ultralimitVal_const] at h

/-- **One-step inverse-tower compatibility**: along any non-principal ultrafilter `𝔘` on `ℕ`,
`ringProj M ∘ patchedRingHom 𝔘 (M + 1) = patchedRingHom 𝔘 M`. -/
theorem patchedRingHom_comp_ringProj {𝔘 : Ultrafilter ℕ} (h𝔘 : IsNonprincipalNatUltrafilter 𝔘)
    (M : ℕ) : (S.ringProj M).comp (S.patchedRingHom 𝔘 (M + 1)) = S.patchedRingHom 𝔘 M := by
  ext r
  rw [RingHom.comp_apply, patchedRingHom_apply, patchedRingHom_apply,
    ← ultralimitVal_comp 𝔘 (S.ringProj M)]
  refine ultralimitVal_congr 𝔘 (h𝔘.mem_of_forall_ge (M + 1) fun N hN ↦ ?_)
  exact RingHom.congr_fun (S.approxHom_compat N M hN) r

/-- **Multi-step inverse-tower compatibility**: along any non-principal ultrafilter `𝔘` on `ℕ`,
`ringProjLe h ∘ patchedRingHom 𝔘 M' = patchedRingHom 𝔘 M` for all `M ≤ M'`. -/
theorem patchedRingHom_comp_ringProjLe {𝔘 : Ultrafilter ℕ} (h𝔘 : IsNonprincipalNatUltrafilter 𝔘)
    {M M' : ℕ} (h : M ≤ M') :
    (S.ringProjLe h).comp (S.patchedRingHom 𝔘 M') = S.patchedRingHom 𝔘 M := by
  induction h with
  | refl => rw [S.ringProjLe_refl, RingHom.id_comp]
  | @step k hk ih =>
    rw [S.ringProjLe_step hk, RingHom.comp_assoc, S.patchedRingHom_comp_ringProj h𝔘 k, ih]

/-- Module transition maps `modProj M` intertwine the patched `R_inf`-actions at `M + 1` and `M`
along any non-principal ultrafilter `𝔘`. -/
theorem modProj_patchedRingHom_smul {𝔘 : Ultrafilter ℕ} (h𝔘 : IsNonprincipalNatUltrafilter 𝔘)
    (M : ℕ) (r : R_inf) (m : H (M + 1)) :
    S.modProj M (S.patchedRingHom 𝔘 (M + 1) r • m) =
      S.patchedRingHom 𝔘 M r • S.modProj M m := by
  rw [S.modProj_smul]
  have hcomp := RingHom.congr_fun (S.patchedRingHom_comp_ringProj h𝔘 M) r
  rw [RingHom.comp_apply] at hcomp
  rw [hcomp]

/-- **Canonical projective-limit ring homomorphism** `R_inf →+* projectiveLimitSubring S.ringProj`
induced by a non-principal ultrafilter `𝔘` on `ℕ`. -/
@[expose]
noncomputable def patchedLimitRingHom (𝔘 : Ultrafilter ℕ) (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) :
    R_inf →+* projectiveLimitSubring S.ringProj :=
  (RingHom.pi fun M ↦ S.patchedRingHom 𝔘 M).codRestrict (projectiveLimitSubring S.ringProj)
    fun r M ↦ RingHom.congr_fun (S.patchedRingHom_comp_ringProj h𝔘 M) r

/-- The `M`-th coordinate of `S.patchedLimitRingHom 𝔘 h𝔘 r` is `S.patchedRingHom 𝔘 M r`. -/
@[simp, grind =]
theorem patchedLimitRingHom_val_apply (𝔘 : Ultrafilter ℕ) (h𝔘 : IsNonprincipalNatUltrafilter 𝔘)
    (r : R_inf) (M : ℕ) :
    (S.patchedLimitRingHom 𝔘 h𝔘 r).1 M = S.patchedRingHom 𝔘 M r := rfl

end PatchedArtinianTower

end PatchedArtinianTower

/-! ### 3. Diamond power-series patching over `MvPowerSeries (Fin q) O` and `R = T` theorems -/

section DiamondPatching

/-- A **Diamond power-series patching module** over `(O, q)` with
`S_inf = MvPowerSeries (Fin q) O`, bundling:
* `ιS : MvPowerSeries (Fin q) O →ₐ[O] R_inf` acting compatibly on `M_inf`,
* surjective augmentation specialization `π₀ : R_inf →ₐ[O] R₀` with
  `ker π₀ = Ideal.map ιS.toRingHom (MvPowerSeries.augIdeal O q)`,
* surjective Galois-to-Hecke homomorphism `φ₀ : R₀ →ₐ[O] T₀`,
* positive finite `S_inf`-rank `rankInf ≥ 1` and an `S_inf`-basis `basisInf` of `M_inf`, and
* injective equivariant coinvariant map `M_inf ⧸ (ker π₀ • ⊤) →+ M₀` into a faithful `T₀`-module
  `M₀`. -/
structure DiamondPatchingModule (O : Type*) [CommRing O] (q : ℕ)
    (R_inf R₀ T₀ M_inf M₀ : Type*) [CommRing R_inf] [Algebra O R_inf] [CommRing R₀] [Algebra O R₀]
    [CommRing T₀] [Algebra O T₀] [AddCommGroup M_inf] [Module (MvPowerSeries (Fin q) O) M_inf]
    [Module R_inf M_inf] [AddCommGroup M₀] [Module T₀ M₀] where
  /-- Diamond power-series `O`-algebra homomorphism `S_inf →ₐ[O] R_inf`. -/
  ιS : MvPowerSeries (Fin q) O →ₐ[O] R_inf
  /-- Compatibility of the `R_inf`-action and `S_inf`-action on `M_inf`. -/
  smul_compat : ∀ (s : MvPowerSeries (Fin q) O) (m : M_inf), ιS s • m = s • m
  /-- Augmentation specialization `R_inf →ₐ[O] R₀`. -/
  π₀ : R_inf →ₐ[O] R₀
  /-- Surjectivity of `π₀`. -/
  π₀_surjective : Function.Surjective π₀
  /-- Coinvariant kernel identification `ker π₀ = augIdeal · R_inf`. -/
  ker_π₀ : RingHom.ker π₀.toRingHom = Ideal.map ιS.toRingHom (MvPowerSeries.augIdeal O q)
  /-- Galois-to-Hecke `O`-algebra homomorphism `R₀ →ₐ[O] T₀`. -/
  φ₀ : R₀ →ₐ[O] T₀
  /-- Surjectivity of `φ₀`. -/
  φ₀_surjective : Function.Surjective φ₀
  /-- Rank `d ≥ 1` of the patched free `S_inf`-module `M_inf`. -/
  rankInf : ℕ
  /-- Positivity `0 < rankInf` of the `S_inf`-rank of `M_inf`. -/
  rankInf_pos : 0 < rankInf
  /-- Explicit `S_inf`-basis of `M_inf` of positive finite rank `rankInf`. -/
  basisInf : Module.Basis (Fin rankInf) (MvPowerSeries (Fin q) O) M_inf
  /-- Level-`0` coinvariant embedding `M_inf ⧸ (ker π₀ • ⊤) →+ M₀`. -/
  coinvHom : (M_inf ⧸ (RingHom.ker π₀.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₀
  /-- Injectivity of `coinvHom`. -/
  coinvHom_injective : Function.Injective coinvHom
  /-- Hecke equivariance of `coinvHom` along `φ₀ ∘ π₀`. -/
  coinvHom_intertwine : ∀ (x : R_inf) (m : M_inf),
    coinvHom (Submodule.Quotient.mk (x • m)) = φ₀ (π₀ x) • coinvHom (Submodule.Quotient.mk m)
  /-- Faithfulness of the Hecke `T₀`-action on `M₀`. -/
  faithful_M₀ : FaithfulSMul T₀ M₀

namespace DiamondPatchingModule

variable {O : Type*} [CommRing O] {q : ℕ} {R_inf R₀ T₀ M_inf M₀ : Type*}
  [CommRing R_inf] [Algebra O R_inf] [CommRing R₀] [Algebra O R₀] [CommRing T₀] [Algebra O T₀]
  [AddCommGroup M_inf] [Module (MvPowerSeries (Fin q) O) M_inf] [Module R_inf M_inf]
  [AddCommGroup M₀] [Module T₀ M₀]

/-- Scalar tower associativity `(ιS s * r) • m = s • (r • m)` on `M_inf`. -/
theorem diamond_smul_assoc (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (s : MvPowerSeries (Fin q) O) (r : R_inf) (m : M_inf) :
    (D.ιS s * r) • m = s • (r • m) := by
  rw [mul_smul, D.smul_compat]

/-- Finite `S_inf`-freeness and `smul_compat` imply `Module.Finite R_inf M_inf`. -/
theorem moduleFinite_R_inf (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) :
    Module.Finite R_inf M_inf := by
  classical
  refine Module.finite_def.mpr ⟨Finset.univ.image D.basisInf, ?_⟩
  rw [eq_top_iff]
  intro m _
  rw [← D.basisInf.sum_repr m]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← D.smul_compat]
  refine Submodule.smul_mem _ (D.ιS (D.basisInf.repr m i)) (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem D.basisInf (Finset.mem_univ i))

/-- Positive-rank freeness over `S_inf = MvPowerSeries (Fin q) O` forces `S_inf` to act faithfully
on `M_inf`. -/
theorem faithfulSMul_S_inf (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) :
    FaithfulSMul (MvPowerSeries (Fin q) O) M_inf where
  eq_of_smul_eq_smul h := by
    let i₀ : Fin D.rankInf := ⟨0, D.rankInf_pos⟩
    have hi₀ := congrArg (fun m ↦ D.basisInf.repr m i₀) (h (D.basisInf i₀))
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] using hi₀

/-- **Injectivity of the Diamond power-series homomorphism**: `ιS : S_inf →ₐ[O] R_inf` is
unconditionally injective. -/
theorem injective_diamond_algebraMap (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) :
    Function.Injective D.ιS := by
  have : FaithfulSMul (MvPowerSeries (Fin q) O) M_inf := D.faithfulSMul_S_inf
  intro s₁ s₂ hs
  refine eq_of_smul_eq_smul (α := M_inf) fun m ↦ ?_
  rw [← D.smul_compat, ← D.smul_compat, hs]

/-- Equivalent kernel formulation `ker ιS = ⊥` of `injective_diamond_algebraMap`. -/
theorem ker_diamond_algebraMap_eq_bot (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) :
    RingHom.ker D.ιS.toRingHom = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot D.ιS.toRingHom).mp D.injective_diamond_algebraMap

/-- Over an integral domain `O`, `S_inf = MvPowerSeries (Fin q) O` is an integral domain and every
nonzero `s ∈ S_inf` acts without torsion on `M_inf`: `(ιS s) • m ≠ 0` whenever `s ≠ 0` and
`m ≠ 0`. -/
theorem smul_ne_zero_of_ne_zero [IsDomain O] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    {s : MvPowerSeries (Fin q) O} (hs : s ≠ 0) {m : M_inf} (hm : m ≠ 0) :
    D.ιS s • m ≠ 0 := by
  rw [D.smul_compat]
  intro hzero
  have hrepr_ne : D.basisInf.repr m ≠ 0 :=
    fun hrepr ↦ hm (D.basisInf.repr.injective (hrepr.trans (map_zero _).symm))
  have hex : ∃ i : Fin D.rankInf, D.basisInf.repr m i ≠ 0 := by
    by_contra! hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hcoord : D.basisInf.repr (s • m) i = 0 := by rw [hzero, map_zero, Finsupp.zero_apply]
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  exact mul_ne_zero hs hi hcoord

/-! #### 3a. Minimal Diamond–Taylor–Wiles patching (`S_inf ≃ R_inf` and `R₀ ≃ T₀`) -/

/-- **Minimal Diamond power-series isomorphism**: when `ιS` is surjective, it is an `O`-algebra
isomorphism `MvPowerSeries (Fin q) O ≃ₐ[O] R_inf`. -/
@[expose] noncomputable def diamondAlgEquiv (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) : MvPowerSeries (Fin q) O ≃ₐ[O] R_inf :=
  AlgEquiv.ofBijective D.ιS ⟨D.injective_diamond_algebraMap, hsurj⟩

/-- Forward evaluation of `D.diamondAlgEquiv hsurj` agrees with `D.ιS`. -/
@[simp, grind =]
theorem diamondAlgEquiv_apply (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) (s : MvPowerSeries (Fin q) O) :
    D.diamondAlgEquiv hsurj s = D.ιS s := rfl

/-- When `ιS` is surjective, `ker (π₀ ∘ ιS) = MvPowerSeries.augIdeal O q`. -/
theorem ker_comp_ιS_eq_augIdeal (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) :
    RingHom.ker (D.π₀.comp D.ιS).toRingHom = MvPowerSeries.augIdeal O q := by
  let eS := D.diamondAlgEquiv hsurj
  ext s
  change D.π₀ (D.ιS s) = 0 ↔ s ∈ MvPowerSeries.augIdeal O q
  have hmem : (D.π₀ (D.ιS s) = 0) ↔ D.ιS s ∈ RingHom.ker D.π₀.toRingHom := Iff.rfl
  rw [hmem, D.ker_π₀]
  refine ⟨fun hs ↦ ?_, fun hs ↦ Ideal.mem_map_of_mem D.ιS.toRingHom hs⟩
  have hmap := Ideal.mem_map_of_mem eS.symm.toRingHom hs
  have hcomp : eS.symm.toRingHom.comp D.ιS.toRingHom = RingHom.id (MvPowerSeries (Fin q) O) :=
    RingHom.ext fun x ↦ eS.symm_apply_apply x
  have hsymm_s : eS.symm.toRingHom (D.ιS s) = s := eS.symm_apply_apply s
  rw [Ideal.map_map, hcomp, Ideal.map_id, hsymm_s] at hmap
  exact hmap

/-- **Minimal deformation specialization isomorphism**: when `ιS` is surjective, `R₀ ≃ₐ[O] O`. -/
@[expose]
noncomputable def minimalDeformationAlgEquiv (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) : R₀ ≃ₐ[O] O := by
  have hcomp_surj : Function.Surjective (D.π₀.comp D.ιS) := fun r ↦ by
    obtain ⟨x, rfl⟩ := D.π₀_surjective r
    obtain ⟨s, rfl⟩ := hsurj x
    exact ⟨s, rfl⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective hcomp_surj).symm.trans
    ((Ideal.quotientEquivAlgOfEq O (D.ker_comp_ιS_eq_augIdeal hsurj)).trans
      (MvPowerSeries.quotientAugIdealAlgEquiv O q))

/-- Over any nontrivial base ring `O`, minimal patching (`Function.Surjective D.ιS`) implies that
`R₀` is a finite flat relative power-series complete intersection over `O` (`g = 0`). -/
theorem isPowerSeriesCompleteIntersection_minimal [Nontrivial O]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (hsurj : Function.Surjective D.ιS) :
    Algebra.IsPowerSeriesCompleteIntersection O R₀ :=
  Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv (D.minimalDeformationAlgEquiv hsurj).symm

/-- **Minimal `R₀ ≃ₐ[O] T₀` theorem (torsion-free Hecke route)**: over an integral domain `O`, if
`ιS` is surjective and `T₀` is a nontrivial `O`-torsion-free `O`-algebra, then `φ₀` is an
`O`-algebra isomorphism `R₀ ≃ₐ[O] T₀`. -/
@[expose]
noncomputable def minimalPatchingAlgEquiv [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (hsurj : Function.Surjective D.ιS) :
    R₀ ≃ₐ[O] T₀ := by
  refine AlgEquiv.ofBijective D.φ₀ ⟨?_, D.φ₀_surjective⟩
  refine (RingHom.injective_iff_ker_eq_bot D.φ₀.toRingHom).mpr (Submodule.eq_bot_iff _ |>.mpr ?_)
  intro r hr
  let e₀ := D.minimalDeformationAlgEquiv hsurj
  have hr_eq : r = algebraMap O R₀ (e₀ r) :=
    (e₀.symm_apply_apply r).symm.trans (AlgHom.commutes e₀.symm.toAlgHom (e₀ r))
  have hφ0 : D.φ₀ r = 0 := hr
  rw [hr_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at hφ0
  rcases smul_eq_zero.mp hφ0 with he₀ | hone
  · rw [hr_eq, he₀, map_zero]
  · exact False.elim (one_ne_zero hone)

/-- Forward evaluation of `D.minimalPatchingAlgEquiv hsurj` agrees with `D.φ₀`. -/
@[simp, grind =]
theorem minimalPatchingAlgEquiv_apply [IsDomain O] [Nontrivial T₀] [Module.IsTorsionFree O T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (hsurj : Function.Surjective D.ιS)
    (r : R₀) : D.minimalPatchingAlgEquiv hsurj r = D.φ₀ r := rfl

/-- Under `minimalPatchingAlgEquiv`, `T₀` is a finite flat relative power-series complete
intersection over `O`. -/
theorem isPowerSeriesCompleteIntersection_minimal_hecke [IsDomain O] [Nontrivial T₀]
    [Module.IsTorsionFree O T₀] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) : Algebra.IsPowerSeriesCompleteIntersection O T₀ := by
  have : Algebra.IsPowerSeriesCompleteIntersection O R₀ :=
    D.isPowerSeriesCompleteIntersection_minimal hsurj
  exact Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv (D.minimalPatchingAlgEquiv hsurj)

/-- When `ιS` is surjective, `R_inf` acts faithfully on `M_inf` (`ann_{R_inf}(M_inf) = ⊥`). -/
theorem annihilator_eq_bot_of_surjective (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsurj : Function.Surjective D.ιS) : Module.annihilator R_inf M_inf = ⊥ := by
  have : FaithfulSMul (MvPowerSeries (Fin q) O) M_inf := D.faithfulSMul_S_inf
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨s, rfl⟩ := hsurj x
  have hs0 : s = 0 := eq_of_smul_eq_smul (α := M_inf) fun m ↦ by
    rw [← D.smul_compat, Module.mem_annihilator.mp hx m, zero_smul]
  rw [hs0, map_zero]

/-- **Minimal `R₀ ≃ₐ[O] T₀` theorem (reduced Hecke coinvariant route)**: when `ιS` is surjective
and both `O` and `T₀` are reduced, coinvariant descent yields `R₀ ≃ₐ[O] T₀`. -/
@[expose] noncomputable def minimalPatchingAlgEquivOfIsReduced [IsReduced O] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (hsurj : Function.Surjective D.ιS) :
    R₀ ≃ₐ[O] T₀ := by
  have : Module.Finite R_inf M_inf := D.moduleFinite_R_inf
  have : IsReduced R₀ :=
    isReduced_of_injective (D.minimalDeformationAlgEquiv hsurj).toRingHom
      (D.minimalDeformationAlgEquiv hsurj).injective
  have hann : (Module.annihilator R_inf M_inf).map D.π₀.toRingHom ≤ nilradical R₀ := by
    rw [D.annihilator_eq_bot_of_surjective hsurj, Ideal.map_bot]
    exact bot_le
  exact AlgHom.patchingAlgEquivOfIsReduced D.π₀ D.π₀_surjective D.φ₀ D.φ₀_surjective hann
    D.coinvHom D.coinvHom_injective D.coinvHom_intertwine

/-! #### 3b. Non-minimal Kisin crystalline patching and generic-fiber Selmer vanishing -/

/-- **Non-minimal patching kernel identity**: whenever `ann_{R_inf}(M_inf) ≤ nilradical R_inf` and
`T₀` is reduced, `ker φ₀ = nilradical R₀`. -/
theorem ker_φ₀_eq_nilradical [IsReduced T₀] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    RingHom.ker D.φ₀.toRingHom = nilradical R₀ := by
  have : Module.Finite R_inf M_inf := D.moduleFinite_R_inf
  exact AlgHom.patching_ker_eq_nilradical D.π₀ D.π₀_surjective D.φ₀
    (Module.map_annihilator_le_nilradical_of_le_nilradical D.π₀.toRingHom hann)
    D.coinvHom D.coinvHom_injective D.coinvHom_intertwine

/-- Under `ann_{R_inf}(M_inf) ≤ nilradical R_inf` and `[IsReduced T₀]`, an element `r : R₀` acts
trivially on the Hecke module `M₀` via `φ₀ r` if and only if `r ∈ nilradical R₀`. -/
theorem smul_M₀_eq_zero_iff_mem_nilradical [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (r : R₀) :
    (∀ m₀ : M₀, D.φ₀ r • m₀ = 0) ↔ r ∈ nilradical R₀ := by
  have : Module.Finite R_inf M_inf := D.moduleFinite_R_inf
  have : FaithfulSMul T₀ M₀ := D.faithful_M₀
  exact AlgHom.patching_smul_eq_zero_iff_mem_nilradical D.π₀ D.π₀_surjective D.φ₀
    (Module.map_annihilator_le_nilradical_of_le_nilradical D.π₀.toRingHom hann)
    D.coinvHom D.coinvHom_injective D.coinvHom_intertwine r

/-- **Kisin's non-minimal reduced patching isomorphism `R₀ / √0 ≃ₐ[O] T₀`**: whenever
`ann_{R_inf}(M_inf) ≤ nilradical R_inf` and `T₀` is reduced, `φ₀` descends to a canonical
`O`-algebra isomorphism `(R₀ ⧸ nilradical R₀) ≃ₐ[O] T₀`. -/
@[expose] noncomputable def kisinPatchingReducedAlgEquiv [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) : (R₀ ⧸ nilradical R₀) ≃ₐ[O] T₀ :=
  have : Module.Finite R_inf M_inf := D.moduleFinite_R_inf
  AlgHom.patchingReducedAlgEquiv D.π₀ D.π₀_surjective D.φ₀ D.φ₀_surjective
    (Module.map_annihilator_le_nilradical_of_le_nilradical D.π₀.toRingHom hann)
    D.coinvHom D.coinvHom_injective D.coinvHom_intertwine

/-- Action of `D.kisinPatchingReducedAlgEquiv hann` on nilradical quotient classes. -/
@[simp, grind =]
theorem kisinPatchingReducedAlgEquiv_mk [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (r : R₀) :
    D.kisinPatchingReducedAlgEquiv hann (Ideal.Quotient.mk (nilradical R₀) r) = D.φ₀ r := rfl

/-- **Kisin's non-minimal `R₀ ≃ₐ[O] T₀` isomorphism**: when `R₀` and `T₀` are reduced and
`ann_{R_inf}(M_inf) ≤ nilradical R_inf`, `φ₀` is an `O`-algebra isomorphism `R₀ ≃ₐ[O] T₀`. -/
@[expose] noncomputable def kisinPatchingAlgEquiv [IsReduced R₀] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) : R₀ ≃ₐ[O] T₀ :=
  have : Module.Finite R_inf M_inf := D.moduleFinite_R_inf
  AlgHom.patchingAlgEquivOfIsReduced D.π₀ D.π₀_surjective D.φ₀ D.φ₀_surjective
    (Module.map_annihilator_le_nilradical_of_le_nilradical D.π₀.toRingHom hann)
    D.coinvHom D.coinvHom_injective D.coinvHom_intertwine

/-- Forward evaluation of `D.kisinPatchingAlgEquiv hann` agrees with `D.φ₀`. -/
@[simp, grind =]
theorem kisinPatchingAlgEquiv_apply [IsReduced R₀] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (r : R₀) :
    D.kisinPatchingAlgEquiv hann r = D.φ₀ r := rfl

/-- Generic-fiber `E`-algebra isomorphism `(E ⊗[O] R₀) ≃ₐ[E] (E ⊗[O] T₀)` induced by Kisin
patching. -/
@[expose] noncomputable def genericFiberAlgEquiv [IsReduced R₀] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (E : Type*) [CommRing E] [Algebra O E]
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) : (E ⊗[O] R₀) ≃ₐ[E] (E ⊗[O] T₀) :=
  AlgHom.baseChangeAlgEquivOfPatching E (D.kisinPatchingAlgEquiv hann)

/-- Over a fraction ring `E` of `O`, Kisin patching implies reducedness of `E ⊗[O] R₀`. -/
theorem isReduced_genericFiber [IsReduced R₀] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀) (E : Type*) [CommRing E] [Algebra O E]
    [IsFractionRing O E] (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    IsReduced (E ⊗[O] R₀) :=
  AlgHom.isReduced_baseChange_of_algEquiv E (D.kisinPatchingAlgEquiv hann)

/-- **Vanishing of generic-fiber adjoint Bloch–Kato Selmer subspace (reduced-tangent form)**:
for any fraction field `E` of `O` with `FiniteDimensional E (E ⊗[O] T₀)` and any characteristic-`0`
point `x : (E ⊗[O] R₀) →ₐ[E] E`, any `E`-subspace `S ≤ V` injecting `E`-linearly into
`(ker x).ReducedTangent E` vanishes identically (`S = ⊥`). -/
theorem selmer_eq_bot_of_injective_reducedTangent {E V : Type*} [Field E] [Algebra O E]
    [IsFractionRing O E] [IsReduced R₀] [IsReduced T₀] [FiniteDimensional E (E ⊗[O] T₀)]
    [AddCommGroup V] [Module E V] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf)
    (x : (E ⊗[O] R₀) →ₐ[E] E) (S : Submodule E V)
    (f : S →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E) (hf : Function.Injective f) :
    S = ⊥ := by
  have : IsReduced (E ⊗[O] R₀) := D.isReduced_genericFiber E hann
  have : FiniteDimensional E (E ⊗[O] R₀) :=
    Module.Finite.equiv (D.genericFiberAlgEquiv E hann).symm.toLinearEquiv
  exact AlgHom.eq_bot_of_injective_reducedTangent x S f hf

/-- **Vanishing of generic-fiber adjoint Bloch–Kato Selmer subspace (dual-number lift form)**:
under the hypotheses of `selmer_eq_bot_of_injective_reducedTangent`, any `E`-subspace `S ≤ V`
injecting into the set of `E[ε]`-algebra lifts of `x : (E ⊗[O] R₀) →ₐ[E] E` vanishes (`S = ⊥`). -/
theorem selmer_eq_bot_of_injective_dualNumber_lift {E V : Type*} [Field E] [Algebra O E]
    [IsFractionRing O E] [IsReduced R₀] [IsReduced T₀] [FiniteDimensional E (E ⊗[O] T₀)]
    [AddCommGroup V] [Module E V] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf)
    (x : (E ⊗[O] R₀) →ₐ[E] E) (S : Submodule E V)
    (f : S → {xTilde : (E ⊗[O] R₀) →ₐ[E] DualNumber E //
      (TrivSqZeroExt.fstHom E E E).comp xTilde = x})
    (hf : Function.Injective f) : S = ⊥ := by
  have : IsReduced (E ⊗[O] R₀) := D.isReduced_genericFiber E hann
  have : FiniteDimensional E (E ⊗[O] R₀) :=
    Module.Finite.equiv (D.genericFiberAlgEquiv E hann).symm.toLinearEquiv
  exact AlgHom.eq_bot_of_injective_dualNumber_lift x S f hf

/-- Dimension-`0` corollary of `selmer_eq_bot_of_injective_reducedTangent` on any ambient
`E`-vector space `V`. -/
theorem finrank_selmer_eq_zero_of_injective_reducedTangent {E V : Type*} [Field E] [Algebra O E]
    [IsFractionRing O E] [IsReduced R₀] [IsReduced T₀] [FiniteDimensional E (E ⊗[O] T₀)]
    [AddCommGroup V] [Module E V] (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf)
    (x : (E ⊗[O] R₀) →ₐ[E] E) (S : Submodule E V)
    (f : S →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E) (hf : Function.Injective f) :
    Module.finrank E S = 0 := by
  rw [D.selmer_eq_bot_of_injective_reducedTangent hann x S f hf, finrank_bot]

end DiamondPatchingModule

end DiamondPatching

/-! ### 4. Concrete patching witnesses and torsion sharpness counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Divisibility `p ^ (M + 1) ∣ p ^ (M + 2)` for consecutive prime-power Artinian quotients. -/
theorem pow_dvd_pow_succ_nat (p M : ℕ) : p ^ (M + 1) ∣ p ^ (M + 1 + 1) :=
  pow_dvd_pow p (Nat.le_succ (M + 1))

/-- **Concrete witness 1 (`PatchedArtinianTower`)**: `2`-adic Artinian specialization tower
`A_M = H_M = ZMod (2 ^ (M + 1))` over `MvPowerSeries (Fin 1) ℤ`. -/
@[expose] noncomputable def padicTwoPatchedTower :
    PatchedArtinianTower (MvPowerSeries (Fin 1) ℤ)
      (fun M ↦ ZMod (2 ^ (M + 1))) (fun M ↦ ZMod (2 ^ (M + 1))) where
  ringProj M := ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))
  modProj M := (ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))).toAddMonoidHom
  modProj_smul M a m := map_mul (ZMod.castHom (pow_dvd_pow_succ_nat 2 M) (ZMod (2 ^ (M + 1)))) a m
  approxHom _N M := (Int.castRingHom (ZMod (2 ^ (M + 1)))).comp MvPowerSeries.constantCoeff
  approxHom_compat _N M _hN := by
    ext φ
    simp

/-- **Concrete witness 2 (`PatchedArtinianTower`)**: rank-`2` `3`-adic Artinian tower
`A_M = ZMod (3 ^ (M + 1))`, `H_M = Fin 2 → ZMod (3 ^ (M + 1))` over `Polynomial ℤ`, where
`(N, M) = (0, 1)` evaluates at `X ↦ 1` while all `(N, M) ≠ (0, 1)` evaluate at `X ↦ 0`. -/
@[expose] noncomputable def padicThreeRankTwoPatchedTower :
    PatchedArtinianTower (Polynomial ℤ)
      (fun M ↦ ZMod (3 ^ (M + 1))) (fun M ↦ Fin 2 → ZMod (3 ^ (M + 1))) where
  ringProj M := ZMod.castHom (pow_dvd_pow_succ_nat 3 M) (ZMod (3 ^ (M + 1)))
  modProj M :=
    { toFun := fun v i ↦ ZMod.castHom (pow_dvd_pow_succ_nat 3 M) (ZMod (3 ^ (M + 1))) (v i)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun u v ↦ funext fun i ↦ map_add _ (u i) (v i) }
  modProj_smul M a m := funext fun i ↦
    map_mul (ZMod.castHom (pow_dvd_pow_succ_nat 3 M) (ZMod (3 ^ (M + 1)))) a (m i)
  approxHom N M :=
    if N = 0 ∧ M = 1 then
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (3 ^ (M + 1)))) 1
    else
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (3 ^ (M + 1)))) 0
  approxHom_compat N M hN := by
    have hN0 : N ≠ 0 := by omega
    have h1 : ¬ (N = 0 ∧ M + 1 = 1) := fun h ↦ hN0 h.1
    have h2 : ¬ (N = 0 ∧ M = 1) := fun h ↦ hN0 h.1
    simp only [h1, h2, ↓reduceIte]
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [Polynomial.eval₂_X]

/-- Along any non-principal ultrafilter `𝔘` on `ℕ`, `padicThreeRankTwoPatchedTower` sends `X` to
`0` at every truncation level `M`. -/
theorem padicThreeRankTwoPatchedTower_apply_X_nonprincipal {𝔘 : Ultrafilter ℕ}
    (h𝔘 : IsNonprincipalNatUltrafilter 𝔘) (M : ℕ) :
    padicThreeRankTwoPatchedTower.patchedRingHom 𝔘 M Polynomial.X = 0 := by
  rw [PatchedArtinianTower.patchedRingHom_apply]
  refine ultralimitVal_eq_of_forall_ge h𝔘 1 fun N hN ↦ ?_
  have hN0 : N ≠ 0 := by omega
  have hcond : ¬ (N = 0 ∧ M = 1) := fun h ↦ hN0 h.1
  change (if N = 0 ∧ M = 1 then
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (3 ^ (M + 1)))) 1
    else
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (3 ^ (M + 1)))) 0) Polynomial.X = 0
  simp only [hcond, ↓reduceIte, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- **Sharpness of `IsNonprincipalNatUltrafilter` in `patchedRingHom_comp_ringProj`**: along the
principal ultrafilter `pure 0`, `padicThreeRankTwoPatchedTower` fails transition compatibility
between levels `M = 1` and `M = 0`. -/
theorem not_compat_padicThreeRankTwoPatchedTower_pure_zero :
    (padicThreeRankTwoPatchedTower.ringProj 0).comp
        (padicThreeRankTwoPatchedTower.patchedRingHom (pure 0) 1) ≠
      padicThreeRankTwoPatchedTower.patchedRingHom (pure 0) 0 := by
  intro hcomp
  have hval := RingHom.congr_fun hcomp Polynomial.X
  simp only [RingHom.comp_apply, PatchedArtinianTower.patchedRingHom_apply,
    ultralimitVal_pure] at hval
  change (ZMod.castHom (pow_dvd_pow_succ_nat 3 0) (ZMod 3))
      ((Polynomial.eval₂RingHom (Int.castRingHom (ZMod 9)) 1) Polynomial.X) =
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 3)) 0) Polynomial.X at hval
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_one] at hval
  exact one_ne_zero hval

/-! #### 4b. Concrete minimal and non-minimal `DiamondPatchingModule` witnesses over `ℤ` -/

/-- General minimal rank-`d` Diamond patching module over `ℤ` in `q` power-series variables
(`0 < d`), with `R_inf = S_inf = MvPowerSeries (Fin q) ℤ`, `R₀ = T₀ = ℤ`, and `M_inf = S_inf^d`. -/
@[expose] noncomputable def stdPowerSeriesDiamondModule (q d : ℕ) (hd : 0 < d) :
    DiamondPatchingModule ℤ q (MvPowerSeries (Fin q) ℤ) ℤ ℤ
      (Fin d → MvPowerSeries (Fin q) ℤ) (Fin d → ℤ) where
  ιS := AlgHom.id ℤ (MvPowerSeries (Fin q) ℤ)
  smul_compat _ _ := rfl
  π₀ := MvPowerSeries.augAlgHom ℤ q
  π₀_surjective := MvPowerSeries.augAlgHom_surjective ℤ q
  ker_π₀ := by
    rw [← MvPowerSeries.augIdeal_def]
    exact (Ideal.map_id (MvPowerSeries.augIdeal ℤ q)).symm
  φ₀ := AlgHom.id ℤ ℤ
  φ₀_surjective := Function.surjective_id
  rankInf := d
  rankInf_pos := hd
  basisInf := Pi.basisFun (MvPowerSeries (Fin q) ℤ) (Fin d)
  coinvHom :=
    QuotientAddGroup.lift
      (RingHom.ker (MvPowerSeries.augAlgHom ℤ q).toRingHom •
        (⊤ : Submodule (MvPowerSeries (Fin q) ℤ) (Fin d → MvPowerSeries (Fin q) ℤ))).toAddSubgroup
      { toFun := fun f i ↦ MvPowerSeries.constantCoeff (f i)
        map_zero' := funext fun _ ↦ map_zero _
        map_add' := fun f g ↦ funext fun i ↦ map_add _ (f i) (g i) }
      (by
        let K : Submodule (MvPowerSeries (Fin q) ℤ) (Fin d → MvPowerSeries (Fin q) ℤ) :=
          { carrier := {f | ∀ i : Fin d, MvPowerSeries.constantCoeff (f i) = 0}
            add_mem' := fun {f g} hf hg i ↦ by rw [Pi.add_apply, map_add, hf i, hg i, add_zero]
            zero_mem' := fun _ ↦ map_zero _
            smul_mem' := fun c {f} hf i ↦ by
              rw [Pi.smul_apply, smul_eq_mul, map_mul, hf i, mul_zero] }
        have hle :
            RingHom.ker (MvPowerSeries.augAlgHom ℤ q).toRingHom •
              (⊤ : Submodule (MvPowerSeries (Fin q) ℤ) (Fin d → MvPowerSeries (Fin q) ℤ)) ≤ K := by
          rw [Submodule.smul_le]
          intro a ha g _ i
          have ha0 : MvPowerSeries.constantCoeff a = 0 := ha
          rw [Pi.smul_apply, smul_eq_mul, map_mul, ha0, zero_mul]
        intro f hf
        ext i
        exact hle hf i)
  coinvHom_injective := by
    intro x y hxy
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    have hfg : ∀ i : Fin d, MvPowerSeries.constantCoeff ((f - g) i) = 0 := fun i ↦ by
      have hi : MvPowerSeries.constantCoeff (f i) = MvPowerSeries.constantCoeff (g i) :=
        congrFun hxy i
      rw [Pi.sub_apply, map_sub, hi, sub_self]
    have hsum : f - g = ∑ i : Fin d, (f - g) i • Pi.single i (1 : MvPowerSeries (Fin q) ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem_smul (hfg i) Submodule.mem_top
  coinvHom_intertwine x m := by
    ext i
    exact map_mul MvPowerSeries.constantCoeff x (m i)
  faithful_M₀ :=
    { eq_of_smul_eq_smul := fun h ↦ by
        have hval := congrFun (h fun _ ↦ 1) ⟨0, hd⟩
        simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using hval }

/-- **Concrete witness 1 (`DiamondPatchingModule`)**: minimal `(q, d) = (1, 1)` Diamond patching
module over `ℤ`. -/
@[expose] noncomputable def intRankOneDiamondModule :
    DiamondPatchingModule ℤ 1 (MvPowerSeries (Fin 1) ℤ) ℤ ℤ
      (Fin 1 → MvPowerSeries (Fin 1) ℤ) (Fin 1 → ℤ) :=
  stdPowerSeriesDiamondModule 1 1 Nat.one_pos

/-- **Concrete witness 2 (`DiamondPatchingModule`)**: minimal higher-rank `(q, d) = (2, 2)` Diamond
patching module over `ℤ`. -/
@[expose] noncomputable def intRankTwoDiamondModule :
    DiamondPatchingModule ℤ 2 (MvPowerSeries (Fin 2) ℤ) ℤ ℤ
      (Fin 2 → MvPowerSeries (Fin 2) ℤ) (Fin 2 → ℤ) :=
  stdPowerSeriesDiamondModule 2 2 Nat.zero_lt_two

/-- The square-zero ideal `ε · (ℤ⟦y₀⟧)[ε]` inside `DualNumber (MvPowerSeries (Fin 1) ℤ)` serving as
the patched free `ℤ⟦y₀⟧`-module of rank `1` in the non-minimal Kisin patching witness. -/
@[expose] noncomputable def nonMinimalEpsIdeal : Ideal (DualNumber (MvPowerSeries (Fin 1) ℤ)) :=
  RingHom.ker (TrivSqZeroExt.fstHom (MvPowerSeries (Fin 1) ℤ) (MvPowerSeries (Fin 1) ℤ)
    (MvPowerSeries (Fin 1) ℤ)).toRingHom

/-- Scalar inclusion `ℤ`-algebra homomorphism `ℤ⟦y₀⟧ →ₐ[ℤ] (ℤ⟦y₀⟧)[ε]`. -/
@[expose] noncomputable def nonMinimalDualNumberInlAlgHom :
    MvPowerSeries (Fin 1) ℤ →ₐ[ℤ] DualNumber (MvPowerSeries (Fin 1) ℤ) where
  toFun s := TrivSqZeroExt.inl s
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' n := TrivSqZeroExt.ext (by simp) (by simp)

/-- Constant-coefficient specialization `(ℤ⟦y₀⟧)[ε] →ₐ[ℤ] ℤ[ε]` on both `fst` and `snd`. -/
@[expose] noncomputable def dualNumberPowerSeriesAugAlgHom :
    DualNumber (MvPowerSeries (Fin 1) ℤ) →ₐ[ℤ] DualNumber ℤ where
  toFun z := TrivSqZeroExt.inl (MvPowerSeries.constantCoeff z.fst) +
    TrivSqZeroExt.inr (MvPowerSeries.constantCoeff z.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [map_add, map_mul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp [map_add]) (by simp [map_add])
  commutes' n := TrivSqZeroExt.ext (by simp) (by simp)

private lemma finOne_dvd_of_constantCoeff_eq_zero {φ : MvPowerSeries (Fin 1) ℤ}
    (hφ : MvPowerSeries.constantCoeff φ = 0) :
    (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℤ) ∣ φ := by
  rw [MvPowerSeries.X_dvd_iff]
  intro m hm
  have hm_eq : m = Finsupp.single 0 (m 0) := Finsupp.unique_single m
  rw [hm_eq, hm, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hφ

/-- Rank-`1` `ℤ⟦y₀⟧`-basis of `nonMinimalEpsIdeal` generated by `ε = inr 1`. -/
@[expose] noncomputable def nonMinimalEpsBasis :
    Module.Basis (Fin 1) (MvPowerSeries (Fin 1) ℤ) nonMinimalEpsIdeal :=
  Module.Basis.ofEquivFun
    { toFun := fun x _ ↦ x.1.snd
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun s x ↦ funext fun _ ↦ by
        change (s • x.1).snd = s * x.1.snd
        rw [TrivSqZeroExt.snd_smul, smul_eq_mul]
      invFun := fun f ↦ ⟨TrivSqZeroExt.inr (f 0), by simp [nonMinimalEpsIdeal]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hx0 : x.1.fst = 0 := x.2
        exact TrivSqZeroExt.ext (by simp [hx0]) (by simp)
      right_inv := fun f ↦ funext fun i ↦ by
        fin_cases i
        simp }

/-- **Concrete witness 3 (`DiamondPatchingModule`)**: genuinely non-minimal, non-reduced Kisin
patching module over `ℤ` with `R_inf = DualNumber (MvPowerSeries (Fin 1) ℤ)`,
`R₀ = DualNumber ℤ`, `T₀ = ℤ`, and `M_inf = nonMinimalEpsIdeal`. -/
@[expose] noncomputable def nonMinimalDualNumberDiamondModule :
    DiamondPatchingModule ℤ 1 (DualNumber (MvPowerSeries (Fin 1) ℤ)) (DualNumber ℤ) ℤ
      nonMinimalEpsIdeal ℤ where
  ιS := nonMinimalDualNumberInlAlgHom
  smul_compat s m := by
    apply Subtype.ext
    have hm0 : m.1.fst = 0 := m.2
    refine TrivSqZeroExt.ext ?_ ?_
    · change (nonMinimalDualNumberInlAlgHom s * m.1).fst = (s • m.1).fst
      simp [nonMinimalDualNumberInlAlgHom, smul_eq_mul]
    · change (nonMinimalDualNumberInlAlgHom s * m.1).snd = (s • m.1).snd
      simp [nonMinimalDualNumberInlAlgHom, hm0, smul_eq_mul]
  π₀ := dualNumberPowerSeriesAugAlgHom
  π₀_surjective z :=
    ⟨TrivSqZeroExt.inl (MvPowerSeries.C z.fst) + TrivSqZeroExt.inr (MvPowerSeries.C z.snd),
      TrivSqZeroExt.ext (by simp [dualNumberPowerSeriesAugAlgHom])
        (by simp [dualNumberPowerSeriesAugAlgHom])⟩
  ker_π₀ := by
    let ι := nonMinimalDualNumberInlAlgHom.toRingHom
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · have hz_eq : dualNumberPowerSeriesAugAlgHom z = 0 := hz
      have hz1 : MvPowerSeries.constantCoeff z.fst = 0 := by
        simpa [dualNumberPowerSeriesAugAlgHom] using congrArg TrivSqZeroExt.fst hz_eq
      have hz2 : MvPowerSeries.constantCoeff z.snd = 0 := by
        simpa [dualNumberPowerSeriesAugAlgHom] using congrArg TrivSqZeroExt.snd hz_eq
      obtain ⟨a, ha⟩ := finOne_dvd_of_constantCoeff_eq_zero hz1
      obtain ⟨b, hb⟩ := finOne_dvd_of_constantCoeff_eq_zero hz2
      have hzeq : z = ι (MvPowerSeries.X 0) * (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) :=
        TrivSqZeroExt.ext (by simpa [ι, nonMinimalDualNumberInlAlgHom] using ha)
          (by simpa [ι, nonMinimalDualNumberInlAlgHom] using hb)
      rw [hzeq]
      exact Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem ι (MvPowerSeries.X_mem_augIdeal (O := ℤ) 0))
    · rw [Ideal.map_le_iff_le_comap]
      intro s hs
      have hs0 : MvPowerSeries.constantCoeff s = 0 := hs
      exact TrivSqZeroExt.ext
        (by simp [dualNumberPowerSeriesAugAlgHom, nonMinimalDualNumberInlAlgHom, hs0])
        (by simp [dualNumberPowerSeriesAugAlgHom, nonMinimalDualNumberInlAlgHom])
  φ₀ := TrivSqZeroExt.fstHom ℤ ℤ ℤ
  φ₀_surjective n := ⟨TrivSqZeroExt.inl n, by simp⟩
  rankInf := 1
  rankInf_pos := Nat.one_pos
  basisInf := nonMinimalEpsBasis
  coinvHom :=
    QuotientAddGroup.lift
      (RingHom.ker dualNumberPowerSeriesAugAlgHom.toRingHom •
        (⊤ : Submodule (DualNumber (MvPowerSeries (Fin 1) ℤ)) nonMinimalEpsIdeal)).toAddSubgroup
      { toFun := fun m ↦ MvPowerSeries.constantCoeff m.1.snd
        map_zero' := map_zero _
        map_add' := fun x y ↦ map_add _ x.1.snd y.1.snd }
      (by
        let K : Submodule (DualNumber (MvPowerSeries (Fin 1) ℤ)) nonMinimalEpsIdeal :=
          { carrier := {x | MvPowerSeries.constantCoeff x.1.snd = 0}
            add_mem' := fun {x y} hx hy ↦ by
              change MvPowerSeries.constantCoeff (x.1.snd + y.1.snd) = 0
              rw [map_add, hx, hy, add_zero]
            zero_mem' := map_zero _
            smul_mem' := fun r {x} hx ↦ by
              have hx0 : x.1.fst = 0 := x.2
              have hxsnd : MvPowerSeries.constantCoeff x.1.snd = 0 := hx
              change MvPowerSeries.constantCoeff (r * x.1).snd = 0
              simp [hx0, map_mul, hxsnd] }
        have hle :
            RingHom.ker dualNumberPowerSeriesAugAlgHom.toRingHom •
              (⊤ : Submodule (DualNumber (MvPowerSeries (Fin 1) ℤ)) nonMinimalEpsIdeal) ≤ K := by
          rw [Submodule.smul_le]
          intro r hr x _
          have hr_eq : dualNumberPowerSeriesAugAlgHom r = 0 := hr
          have hr1 : MvPowerSeries.constantCoeff r.fst = 0 := by
            simpa [dualNumberPowerSeriesAugAlgHom] using congrArg TrivSqZeroExt.fst hr_eq
          have hx0 : x.1.fst = 0 := x.2
          change MvPowerSeries.constantCoeff (r * x.1).snd = 0
          simp [hx0, map_mul, hr1]
        intro m hm
        exact hle hm)
  coinvHom_injective := by
    intro x y hxy
    obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    have hdiff0 : MvPowerSeries.constantCoeff (m₁ - m₂).1.snd = 0 := by
      have h12 : MvPowerSeries.constantCoeff m₁.1.snd = MvPowerSeries.constantCoeff m₂.1.snd := hxy
      change MvPowerSeries.constantCoeff (m₁.1.snd - m₂.1.snd) = 0
      rw [map_sub, h12, sub_self]
    obtain ⟨g, hg⟩ := finOne_dvd_of_constantCoeff_eq_zero hdiff0
    let rX : DualNumber (MvPowerSeries (Fin 1) ℤ) := TrivSqZeroExt.inl (MvPowerSeries.X 0)
    let mg : nonMinimalEpsIdeal := ⟨TrivSqZeroExt.inr g, by simp [nonMinimalEpsIdeal]⟩
    have hrX_ker : rX ∈ RingHom.ker dualNumberPowerSeriesAugAlgHom.toRingHom :=
      TrivSqZeroExt.ext
        (by simp [rX, dualNumberPowerSeriesAugAlgHom, MvPowerSeries.constantCoeff_X])
        (by simp [rX, dualNumberPowerSeriesAugAlgHom])
    have hsmul_eq : m₁ - m₂ = rX • mg := by
      apply Subtype.ext
      have hm1 : m₁.1.fst = 0 := m₁.2
      have hm2 : m₂.1.fst = 0 := m₂.2
      refine TrivSqZeroExt.ext (by simp [rX, mg, hm1, hm2]) ?_
      simp [rX, mg]
      simpa [mul_comm] using hg
    rw [hsmul_eq]
    exact Submodule.smul_mem_smul hrX_ker Submodule.mem_top
  coinvHom_intertwine z m := by
    have hm0 : m.1.fst = 0 := m.2
    change MvPowerSeries.constantCoeff (z * m.1).snd =
      (TrivSqZeroExt.fstHom ℤ ℤ ℤ) (dualNumberPowerSeriesAugAlgHom z) •
        MvPowerSeries.constantCoeff m.1.snd
    simp [dualNumberPowerSeriesAugAlgHom, hm0, map_mul]
  faithful_M₀ := inferInstance

/-- The non-minimal witness `nonMinimalDualNumberDiamondModule` satisfies Kisin's near-faithfulness
condition `ann_{R_inf}(M_inf) ≤ nilradical R_inf`. -/
theorem nonMinimalDualNumberDiamondModule_annihilator_le_nilradical :
    Module.annihilator (DualNumber (MvPowerSeries (Fin 1) ℤ)) nonMinimalEpsIdeal ≤
      nilradical (DualNumber (MvPowerSeries (Fin 1) ℤ)) := by
  intro z hz
  have hmem := Module.mem_annihilator.mp hz
    ⟨TrivSqZeroExt.inr 1, by simp [nonMinimalEpsIdeal]⟩
  have hzfst : z.fst = 0 := by
    have hsnd := congrArg (fun x : nonMinimalEpsIdeal ↦ x.1.snd) hmem
    change (z * TrivSqZeroExt.inr 1).snd = 0 at hsnd
    simpa using hsnd
  refine mem_nilradical.mpr ⟨2, ?_⟩
  rw [sq]
  exact TrivSqZeroExt.ext (by simp [hzfst]) (by simp [hzfst])

/-- Joint non-degeneracy of `nonMinimalDualNumberDiamondModule`: `ιS` is not surjective, `R₀` is
not reduced, and yet Kisin's patching equivalence identifies `R₀ ⧸ nilradical R₀ ≃ₐ[ℤ] ℤ`. -/
theorem nonMinimalDualNumberDiamondModule_not_surjective_and_not_isReduced :
    ¬ Function.Surjective nonMinimalDualNumberDiamondModule.ιS ∧
      ¬ IsReduced (DualNumber ℤ) ∧
      Nonempty ((DualNumber ℤ ⧸ nilradical (DualNumber ℤ)) ≃ₐ[ℤ] ℤ) := by
  refine ⟨fun hsurj ↦ ?_, DualNumber.not_isReduced,
    ⟨nonMinimalDualNumberDiamondModule.kisinPatchingReducedAlgEquiv
      nonMinimalDualNumberDiamondModule_annihilator_le_nilradical⟩⟩
  obtain ⟨s, hs⟩ := hsurj (TrivSqZeroExt.inr 1)
  have hsnd : (TrivSqZeroExt.inl s : DualNumber (MvPowerSeries (Fin 1) ℤ)).snd =
      (TrivSqZeroExt.inr 1 : DualNumber (MvPowerSeries (Fin 1) ℤ)).snd :=
    congrArg TrivSqZeroExt.snd hs
  simp only [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr] at hsnd
  exact zero_ne_one hsnd

/-! #### 4c. Torsion sharpness counterexample (`PowerSeries ℤ ⧸ Ideal.span {PowerSeries.X}`) -/

/-- The **torsion patching quotient** `PowerSeries ℤ ⧸ Ideal.span {PowerSeries.X}`, serving as the
sharpness counterexample `R_inf = M_inf` where `S_inf = PowerSeries ℤ`-freeness fails. -/
abbrev TorsionPatchingQuotient : Type :=
  PowerSeries ℤ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ)}

/-- Canonical `ℤ`-algebra projection `PowerSeries ℤ →ₐ[ℤ] TorsionPatchingQuotient`. -/
@[expose] noncomputable def torsionQuotientAlgHom : PowerSeries ℤ →ₐ[ℤ] TorsionPatchingQuotient :=
  Ideal.Quotient.mkₐ ℤ (Ideal.span {(PowerSeries.X : PowerSeries ℤ)})

/-- `TorsionPatchingQuotient` is a nontrivial commutative ring (`1 ≠ 0`). -/
theorem nontrivial_torsionPatchingQuotient : Nontrivial TorsionPatchingQuotient := by
  let liftConst : TorsionPatchingQuotient →+* ℤ :=
    Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : PowerSeries ℤ)}) PowerSeries.constantCoeff
      fun φ hφ ↦ by
        rw [Ideal.mem_span_singleton] at hφ
        obtain ⟨ψ, rfl⟩ := hφ
        rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h := congrArg liftConst h10
  rw [map_one, map_zero] at h
  exact one_ne_zero h

/-- The indeterminate `PowerSeries.X` annihilates every element of `TorsionPatchingQuotient`. -/
theorem torsionPatchingQuotient_X_smul_eq_zero (m : TorsionPatchingQuotient) :
    (PowerSeries.X : PowerSeries ℤ) • m = 0 := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective m
  change Ideal.Quotient.mk _ (PowerSeries.X * φ) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr ⟨φ, rfl⟩

/-- `PowerSeries ℤ` does **not** act faithfully on `TorsionPatchingQuotient`. -/
theorem not_faithfulSMul_torsionPatchingQuotient :
    ¬ FaithfulSMul (PowerSeries ℤ) TorsionPatchingQuotient := by
  intro hfaith
  have hX0 : (PowerSeries.X : PowerSeries ℤ) = 0 :=
    hfaith.eq_of_smul_eq_smul fun m ↦ by
      rw [torsionPatchingQuotient_X_smul_eq_zero m, zero_smul]
  have hcoeff := congrArg (PowerSeries.coeff (R := ℤ) 1) hX0
  simp at hcoeff

/-- `TorsionPatchingQuotient` admits no `PowerSeries ℤ`-basis of positive finite rank `d ≥ 1`. -/
theorem no_pos_rank_basis_torsionPatchingQuotient (d : ℕ) (hd : 0 < d) :
    IsEmpty (Module.Basis (Fin d) (PowerSeries ℤ) TorsionPatchingQuotient) := by
  refine ⟨fun b ↦ ?_⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hsmul := torsionPatchingQuotient_X_smul_eq_zero (b i₀)
  have hcoord := congrArg (fun m ↦ b.repr m i₀) hsmul
  rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
    map_zero, Finsupp.zero_apply] at hcoord
  have hcoeff := congrArg (PowerSeries.coeff (R := ℤ) 1) hcoord
  simp at hcoeff

/-- **Sharpness of `S_inf`-freeness**: the `ℤ`-algebra homomorphism
`torsionQuotientAlgHom : PowerSeries ℤ →ₐ[ℤ] TorsionPatchingQuotient` is **not** injective. -/
theorem not_injective_torsionQuotientAlgHom :
    ¬ Function.Injective torsionQuotientAlgHom := by
  intro hinj
  have hmk : torsionQuotientAlgHom PowerSeries.X = torsionQuotientAlgHom 0 := by
    rw [map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(PowerSeries.X : PowerSeries ℤ)})).mpr
      (Ideal.subset_span (Set.mem_singleton _))
  have hX0 := hinj hmk
  have hcoeff := congrArg (PowerSeries.coeff (R := ℤ) 1) hX0
  simp at hcoeff

/-- Equivalent kernel formulation of sharpness: `ker torsionQuotientAlgHom ≠ ⊥`. -/
theorem ker_torsionQuotientAlgHom_ne_bot :
    RingHom.ker torsionQuotientAlgHom.toRingHom ≠ ⊥ := by
  intro hker
  exact not_injective_torsionQuotientAlgHom
    ((RingHom.injective_iff_ker_eq_bot torsionQuotientAlgHom.toRingHom).mpr hker)

end ConcreteWitnessesAndSharpness

end PaperLib.GaloisDeformation
