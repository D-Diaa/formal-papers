/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.FermionicIntegral

import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Iterated Multivariate Kim Fermionic $p$-adic $q$-Integral

For an odd prime $p \neq 2$, an ultrametric normed field extension $K / \mathbb{Q}_p$, a complete
ultrametric normed $K$-vector space $E$, and $q \in K$ with $\lVert q - 1 \rVert < 1$, this module
constructs the $r$-fold iterated Kim fermionic $p$-adic $q$-integral
`PadicInt.iteratedFermionicQIntegral p hp2 q hq r : C(Fin r → ℤ_[p], E) →L[K] E` of norm at most
$1$, extending the univariate integral `PadicInt.fermionicQIntegral` to arbitrary finite arity
$r \in \mathbb{N}$.

## Main declarations

* `PadicInt.iteratedFermionicQIntegral`: $r$-fold iterated Kim fermionic $p$-adic $q$-integral as
  a continuous $K$-linear functional `C(Fin r → ℤ_[p], E) →L[K] E`.
* `PadicInt.iteratedFermionicQIntegral_zero`, `PadicInt.iteratedFermionicQIntegral_succ`,
  `PadicInt.iteratedFermionicQIntegral_one`, `PadicInt.iteratedFermionicQIntegral_two`:
  structural recurrences and univariate / bivariate unfoldings.
* `PadicInt.norm_iteratedFermionicQIntegral_le`,
  `PadicInt.opNorm_iteratedFermionicQIntegral_le`, `PadicInt.iteratedFermionicQIntegral_const`:
  ultrametric contraction bounds and constant evaluation.
* `PadicInt.iteratedFermionicQIntegral_prod`,
  `PadicInt.hasSum_iteratedFermionicQIntegral`,
  `PadicInt.iteratedFermionicQIntegral_tsum`,
  `PadicInt.iteratedFermionicQIntegral_tsum_of_tendsto_norm_zero`,
  `ContinuousLinearMap.map_iteratedFermionicQIntegralₛₗ`,
  `ContinuousLinearMap.map_iteratedFermionicQIntegral`: product factorization, ultrametric termwise
  series integration, and continuous semilinear / linear pushforward.
* `PadicInt.iteratedFermionicQIntegral_prod_three_four`,
  `PadicInt.not_iteratedFermionicQIntegral_two_padic_three`: concrete `ℚ_[3]` witness at `q = 4`,
  `r = 2`, and `p = 2` sharpness obstruction.
-/

public section

open Filter Topology

namespace PadicInt

/-! ### 1. Definition and contractive norm bound of the iterated fermionic $q$-integral -/

section Defs

private lemma continuous_finCons_pair {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Continuous (fun z : ℤ_[p] × (Fin r → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd)
    i

private lemma continuous_finCons_fixed {p : ℕ} [Fact p.Prime] (r : ℕ) (x : ℤ_[p]) :
    Continuous (fun xs : Fin r → ℤ_[p] ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs) :=
  (continuous_finCons_pair r).comp (continuous_const.prodMk continuous_id)

/-- **Iterated (multivariate) Kim fermionic $p$-adic $q$-integral** on `C(Fin r → ℤ_[p], E)` for
odd prime `p ≠ 2` and `‖q - 1‖ < 1`, constructed recursively as a continuous $K$-linear functional
of norm at most `1`. -/
noncomputable def iteratedFermionicQIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (q : K) (hq : ‖q - 1‖ < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    (r : ℕ) : C(Fin r → ℤ_[p], E) →L[K] E :=
  (Nat.rec (motive := fun n ↦ { L : C(Fin n → ℤ_[p], E) →L[K] E // ∀ f, ‖L f‖ ≤ ‖f‖ })
    ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ f Fin.elim0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        f.norm_coe_le_norm Fin.elim0,
      fun f ↦ f.norm_coe_le_norm Fin.elim0⟩
    (fun r ih ↦
      let consMap : C(ℤ_[p] × (Fin r → ℤ_[p]), Fin (r + 1) → ℤ_[p]) :=
        ⟨fun z ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2, continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩
      let slice : C(Fin (r + 1) → ℤ_[p], E) → C(ℤ_[p], C(Fin r → ℤ_[p], E)) :=
        fun f ↦ (f.comp consMap).curry
      let hbd : ∀ f : C(Fin (r + 1) → ℤ_[p], E),
          ‖fermionicQIntegral p hp2 q hq
            ⟨fun x ↦ ih.1 (slice f x), ih.1.continuous.comp (slice f).continuous⟩‖ ≤ ‖f‖ :=
        fun f ↦ (norm_fermionicQIntegral_le hp2 hq _).trans <|
          (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ (ih.2 _).trans <|
            (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun xs ↦
              f.norm_coe_le_norm (Fin.cons (α := fun _ ↦ ℤ_[p]) x xs)
      ⟨LinearMap.mkContinuous
        { toFun := fun f ↦ fermionicQIntegral p hp2 q hq
            ⟨fun x ↦ ih.1 (slice f x), ih.1.continuous.comp (slice f).continuous⟩
          map_add' := fun f g ↦ by
            rw [← map_add]; exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.1 (slice (f + g) x) = ih.1 (slice f x) + ih.1 (slice g x)
              rw [show slice (f + g) x = slice f x + slice g x by ext xs; rfl, map_add]
          map_smul' := fun c f ↦ by
            dsimp only [RingHom.id_apply]; rw [← map_smul]
            exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.1 (slice (c • f) x) = c • ih.1 (slice f x)
              rw [show slice (c • f) x = c • slice f x by ext xs; rfl, map_smul] }
        1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using hbd f,
        hbd⟩) r).1

end Defs

/-! ### 2. Structural equations, reductions, and norm bounds -/

section API
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Base case `r = 0`: `iteratedFermionicQIntegral` evaluates at `Fin.elim0`. -/
@[simp, grind =]
theorem iteratedFermionicQIntegral_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Fin 0 → ℤ_[p], E)) :
    iteratedFermionicQIntegral p hp2 q hq 0 f = f Fin.elim0 := by rfl

/-- Recursive step: `iteratedFermionicQIntegral` at `r + 1` integrates out the first coordinate
after applying `iteratedFermionicQIntegral` at `r` to each `Fin.cons x` slice. -/
theorem iteratedFermionicQIntegral_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (r : ℕ)
    (f : C(Fin (r + 1) → ℤ_[p], E)) :
    iteratedFermionicQIntegral p hp2 q hq (r + 1) f =
      fermionicQIntegral p hp2 q hq
        ⟨fun x ↦ iteratedFermionicQIntegral p hp2 q hq r
            (f.comp ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
              continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩),
          (iteratedFermionicQIntegral p hp2 q hq r).continuous.comp
            (f.comp ⟨fun z : ℤ_[p] × (Fin r → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2,
              continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩).curry.continuous⟩ := by rfl

/-- One-variable case `r = 1`: `iteratedFermionicQIntegral` reduces to `fermionicQIntegral`. -/
@[simp, grind =]
theorem iteratedFermionicQIntegral_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Fin 1 → ℤ_[p], E)) :
    iteratedFermionicQIntegral p hp2 q hq 1 f =
      fermionicQIntegral p hp2 q hq (f.comp ⟨fun x _ ↦ x, by fun_prop⟩) := by
  rw [iteratedFermionicQIntegral_succ]; congr 1; ext x
  simp only [ContinuousMap.coe_mk, iteratedFermionicQIntegral_zero, ContinuousMap.comp_apply]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- Two-variable case `r = 2`: `iteratedFermionicQIntegral` unfolds to nested univariate
`fermionicQIntegral` applications on `f ![x₀, x₁]`. -/
theorem iteratedFermionicQIntegral_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Fin 2 → ℤ_[p], E)) :
    iteratedFermionicQIntegral p hp2 q hq 2 f =
      fermionicQIntegral p hp2 q hq
        ⟨fun x₀ ↦ fermionicQIntegral p hp2 q hq
            ⟨fun x₁ ↦ f ![x₀, x₁],
              f.continuous.comp (continuous_pi fun i ↦ by
                fin_cases i <;> [exact continuous_const; exact continuous_id])⟩,
          (fermionicQIntegral p hp2 q hq).continuous.comp
            (ContinuousMap.curry ⟨fun z : ℤ_[p] × ℤ_[p] ↦ f ![z.1, z.2],
              f.continuous.comp (continuous_pi fun i ↦ by
                fin_cases i <;> [exact continuous_fst; exact continuous_snd])⟩).continuous⟩ := by
  rw [iteratedFermionicQIntegral_succ]
  refine congrArg (fermionicQIntegral p hp2 q hq) <| ContinuousMap.ext fun x₀ ↦ ?_
  rw [ContinuousMap.coe_mk, iteratedFermionicQIntegral_one]
  refine congrArg (fermionicQIntegral p hp2 q hq) <| ContinuousMap.ext fun x₁ ↦ ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 1; ext i; fin_cases i <;> rfl

/-- Contractive norm bound `‖iteratedFermionicQIntegral p hp2 q hq r f‖ ≤ ‖f‖` for every `r`. -/
theorem norm_iteratedFermionicQIntegral_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    ∀ (r : ℕ) (f : C(Fin r → ℤ_[p], E)),
      ‖iteratedFermionicQIntegral p hp2 q hq r f‖ ≤ ‖f‖
  | 0, f => f.norm_coe_le_norm Fin.elim0
  | r + 1, f => by
    rw [iteratedFermionicQIntegral_succ]
    refine (norm_fermionicQIntegral_le hp2 hq _).trans <|
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
        (norm_iteratedFermionicQIntegral_le hp2 hq r _).trans <|
          (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun xs ↦
            f.norm_coe_le_norm (Fin.cons (α := fun _ ↦ ℤ_[p]) x xs)

/-- On constant functions, `iteratedFermionicQIntegral p hp2 q hq r` returns the constant. -/
@[simp, grind =]
theorem iteratedFermionicQIntegral_const (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (c : E) :
    ∀ (r : ℕ), iteratedFermionicQIntegral p hp2 q hq r (ContinuousMap.const _ c) = c
  | 0 => by rfl
  | r + 1 => by
    rw [iteratedFermionicQIntegral_succ]
    refine Eq.trans (congrArg _ <| ContinuousMap.ext fun x ↦ ?_)
      (fermionicQIntegral_const hp2 hq c)
    change iteratedFermionicQIntegral p hp2 q hq r _ = c
    rw [show (ContinuousMap.const (Fin (r + 1) → ℤ_[p]) c).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_finCons_fixed r x⟩ =
        ContinuousMap.const (Fin r → ℤ_[p]) c by ext; rfl,
      iteratedFermionicQIntegral_const hp2 hq c r]

/-- **Product factorization (multivariate Fubini)**: for `g : Fin r → C(ℤ_[p], K)`, the iterated
fermionic $q$-integral of `xs ↦ ∏ j, g j (xs j)` equals `∏ j, I_{-q}(g j)`. -/
theorem iteratedFermionicQIntegral_prod (hp2 : p ≠ 2) [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) :
    ∀ (r : ℕ) (g : Fin r → C(ℤ_[p], K)),
      iteratedFermionicQIntegral p hp2 q hq r
          ⟨fun xs ↦ ∏ j : Fin r, g j (xs j),
            continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ =
        ∏ j : Fin r, fermionicQIntegral p hp2 q hq (g j)
  | 0, _ => by simp
  | r + 1, g => by
    rw [iteratedFermionicQIntegral_succ, Fin.prod_univ_succ]
    set tail : K := ∏ j : Fin r, fermionicQIntegral p hp2 q hq (g j.succ)
    rw [mul_comm (fermionicQIntegral p hp2 q hq (g 0)) tail, ← smul_eq_mul, ← map_smul]
    refine congrArg _ <| ContinuousMap.ext fun x ↦ ?_
    change iteratedFermionicQIntegral p hp2 q hq r _ = tail * g 0 x
    have hslice : (⟨fun xs ↦ ∏ j : Fin (r + 1), g j (xs j),
          continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ :
          C(Fin (r + 1) → ℤ_[p], K)).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_finCons_fixed r x⟩ =
        (g 0 x) • ⟨fun xs ↦ ∏ j : Fin r, g j.succ (xs j), continuous_finsetProd _ fun j _ ↦
          (g j.succ).continuous.comp (continuous_apply j)⟩ :=
      ContinuousMap.ext fun xs ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hslice, map_smul, smul_eq_mul,
      iteratedFermionicQIntegral_prod hp2 hq r (fun j ↦ g j.succ), mul_comm]

/-- `iteratedFermionicQIntegral` preserves convergent `HasSum` series in `C(Fin r → ℤ_[p], E)`. -/
theorem hasSum_iteratedFermionicQIntegral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (r : ℕ)
    {ι : Type*} {g : ι → C(Fin r → ℤ_[p], E)} {f : C(Fin r → ℤ_[p], E)} (hg : HasSum g f) :
    HasSum (fun i ↦ iteratedFermionicQIntegral p hp2 q hq r (g i))
      (iteratedFermionicQIntegral p hp2 q hq r f) :=
  (iteratedFermionicQIntegral p hp2 q hq r).hasSum hg

/-- Termwise iterated fermionic $q$-integration of any summable family in
`C(Fin r → ℤ_[p], E)`. -/
theorem iteratedFermionicQIntegral_tsum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (r : ℕ)
    {ι : Type*} {g : ι → C(Fin r → ℤ_[p], E)} (hg : Summable g) :
    iteratedFermionicQIntegral p hp2 q hq r (∑' i, g i) =
      ∑' i, iteratedFermionicQIntegral p hp2 q hq r (g i) :=
  (iteratedFermionicQIntegral p hp2 q hq r).map_tsum hg

/-- Ultrametric termwise integration criterion for `iteratedFermionicQIntegral`: if
`g : ℕ → C(Fin r → ℤ_[p], E)` satisfies `‖g n‖ → 0`, then `g` and `I_{-q}^{(r)} ∘ g` are
summable, `xs ↦ ∑' n, g n xs` is continuous, and
`I_{-q}^{(r)}(xs ↦ ∑' n, g n xs) = ∑' n, I_{-q}^{(r)}(g n)`. -/
theorem iteratedFermionicQIntegral_tsum_of_tendsto_norm_zero (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (r : ℕ) {g : ℕ → C(Fin r → ℤ_[p], E)}
    (hg : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0)) :
    Summable g ∧ Summable (fun n ↦ iteratedFermionicQIntegral p hp2 q hq r (g n)) ∧
      ∃ hc : Continuous (fun xs : Fin r → ℤ_[p] ↦ ∑' n, g n xs),
        iteratedFermionicQIntegral p hp2 q hq r ⟨fun xs ↦ ∑' n, g n xs, hc⟩ =
          ∑' n, iteratedFermionicQIntegral p hp2 q hq r (g n) := by
  have hsum : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rwa [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have hpt : ∀ xs : Fin r → ℤ_[p], (∑' n, g n) xs = ∑' n, g n xs :=
    fun xs ↦ (ContinuousMap.evalCLM K xs).map_tsum hsum
  have hc : Continuous (fun xs : Fin r → ℤ_[p] ↦ ∑' n, g n xs) :=
    (funext fun xs ↦ (hpt xs).symm) ▸ (∑' n, g n).continuous
  refine ⟨hsum, (hasSum_iteratedFermionicQIntegral hp2 hq r hsum.hasSum).summable, hc, ?_⟩
  rw [show (⟨fun xs ↦ ∑' n, g n xs, hc⟩ : C(Fin r → ℤ_[p], E)) = ∑' n, g n from
    ContinuousMap.ext fun xs ↦ (hpt xs).symm, iteratedFermionicQIntegral_tsum hp2 hq r hsum]

end API

section OpNorm
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Operator norm bound `‖iteratedFermionicQIntegral p hp2 q hq r‖ ≤ 1` for every `r : ℕ`. -/
theorem opNorm_iteratedFermionicQIntegral_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (r : ℕ) :
    ‖iteratedFermionicQIntegral p hp2 q hq r (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_iteratedFermionicQIntegral_le hp2 hq r f

end OpNorm

end PadicInt

/-! ### 3. Continuous semilinear pushforward -/

private lemma map_fermionicQIntegralₛₗ_aux
    {p : ℕ} [Fact p.Prime] {K K' : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [NormedField K'] [IsUltrametricDist K'] [NormedAlgebra ℚ_[p] K'] {σ : K →+* K'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K' F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →SL[σ] F) (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (hq' : ‖σ q - 1‖ < 1)
    (f : C(ℤ_[p], E)) :
    L (PadicInt.fermionicQIntegral p hp2 q hq f) =
      PadicInt.fermionicQIntegral p hp2 (σ q) hq'
        ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩ :=
  tendsto_nhds_unique
    (((L.continuous.tendsto _).comp (PadicInt.tendsto_fermionicQSum hp2 hq f)).congr fun N ↦ by
      simp only [Function.comp_apply, PadicInt.fermionicQSum_def, map_smulₛₗ, map_div₀, map_add,
        map_one, map_pow, map_sum, map_neg, ContinuousMap.coe_mk])
    (PadicInt.tendsto_fermionicQSum hp2 hq' _)

/-- Any continuous semilinear map `L : E →SL[σ] F` commutes with
`PadicInt.iteratedFermionicQIntegral`. -/
theorem ContinuousLinearMap.map_iteratedFermionicQIntegralₛₗ
    {p : ℕ} [Fact p.Prime] {K K' : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [NormedField K'] [IsUltrametricDist K'] [NormedAlgebra ℚ_[p] K'] {σ : K →+* K'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K' F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →SL[σ] F) (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (hq' : ‖σ q - 1‖ < 1) :
    ∀ (r : ℕ) (f : C(Fin r → ℤ_[p], E)),
      L (PadicInt.iteratedFermionicQIntegral p hp2 q hq r f) =
        PadicInt.iteratedFermionicQIntegral p hp2 (σ q) hq' r
          ⟨fun xs ↦ L (f xs), L.continuous.comp f.continuous⟩
  | 0, _ => by rfl
  | r + 1, f => by
    rw [PadicInt.iteratedFermionicQIntegral_succ, PadicInt.iteratedFermionicQIntegral_succ,
      map_fermionicQIntegralₛₗ_aux L hp2 hq hq']
    refine congrArg (PadicInt.fermionicQIntegral p hp2 (σ q) hq') <| ContinuousMap.ext fun x ↦ ?_
    exact L.map_iteratedFermionicQIntegralₛₗ hp2 hq hq' r _

/-- Any continuous $K$-linear map `L : E →L[K] F` commutes with
`PadicInt.iteratedFermionicQIntegral`. -/
theorem ContinuousLinearMap.map_iteratedFermionicQIntegral
    {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →L[K] F) (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (r : ℕ)
    (f : C(Fin r → ℤ_[p], E)) :
    L (PadicInt.iteratedFermionicQIntegral p hp2 q hq r f) =
      PadicInt.iteratedFermionicQIntegral p hp2 q hq r
        ⟨fun xs ↦ L (f xs), L.continuous.comp f.continuous⟩ :=
  L.map_iteratedFermionicQIntegralₛₗ hp2 hq hq r f

namespace PadicInt

/-! ### 4. Nontrivial $3$-adic witness and $p = 2$ obstruction -/

section Witnesses

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma fermionicQIntegral_id_three_four_aux :
    fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three
        ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x,
          TauCeti.continuous_padicIntAlgebraMap⟩ = -4 / 5 := by
  set id3 : C(ℤ_[3], ℚ_[3]) :=
    ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x, TauCeti.continuous_padicIntAlgebraMap⟩
  have hshift := fermionicQIntegral_shift_eq (p := 3) (by decide) norm_four_sub_one_padic_three id3
  have hcomp : id3.comp ⟨fun x ↦ x + 1, by fun_prop⟩ = id3 + ContinuousMap.const ℤ_[3] 1 := by
    ext x
    simp only [id3, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.const_apply, map_add, map_one]
  have h0 : id3 0 = 0 := by simp [id3]
  rw [hcomp, map_add, fermionicQIntegral_const, h0, smul_zero, smul_eq_mul] at hshift
  linear_combination (1 / 5 : ℚ_[3]) * hshift

/-- Positive `ℚ_[3]` witness: `∫∫_{ℤ_3^2} x₀ x₁ dμ_{-4}(x₀) dμ_{-4}(x₁) = 16 / 25 ≠ 0`. -/
theorem iteratedFermionicQIntegral_prod_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      iteratedFermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq 2
          ⟨fun xs : Fin 2 → ℤ_[3] ↦
            TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 0) *
              TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 1),
            (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 0)).mul
              (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 1))⟩ = 16 / 25 ∧
        iteratedFermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq 2
          ⟨fun xs : Fin 2 → ℤ_[3] ↦
            TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 0) *
              TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 1),
            (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 0)).mul
              (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 1))⟩ ≠ 0 := by
  have hq := norm_four_sub_one_padic_three
  have hid := fermionicQIntegral_id_three_four_aux
  let id3 : C(ℤ_[3], ℚ_[3]) :=
    ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x, TauCeti.continuous_padicIntAlgebraMap⟩
  have hprod := iteratedFermionicQIntegral_prod (p := 3) (by decide) hq 2 (fun _ ↦ id3)
  rw [Fin.prod_univ_two] at hprod
  have heq : (⟨fun xs : Fin 2 → ℤ_[3] ↦
        TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 0) * TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 1),
      (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 0)).mul
        (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 1))⟩ :
      C(Fin 2 → ℤ_[3], ℚ_[3])) =
      ⟨fun xs : Fin 2 → ℤ_[3] ↦ ∏ j : Fin 2, id3 (xs j),
        continuous_finsetProd _ fun j _ ↦ id3.continuous.comp (continuous_apply j)⟩ :=
    ContinuousMap.ext fun xs ↦ by simp [id3, Fin.prod_univ_two]
  have hval : iteratedFermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq 2
      ⟨fun xs : Fin 2 → ℤ_[3] ↦
        TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 0) * TauCeti.padicIntAlgebraMap 3 ℚ_[3] (xs 1),
        (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 0)).mul
          (TauCeti.continuous_padicIntAlgebraMap.comp (continuous_apply 1))⟩ = 16 / 25 := by
    rw [heq, hprod, hid]; norm_num
  exact ⟨hq, hval, by rw [hval]; norm_num⟩

/-- Sharpness at `p = 2`: `‖(3 : ℚ_[2]) - 1‖ < 1` holds, yet `‖1 + (3 : ℚ_[2]) ^ 2‖ = 1 / 2 < 1`
(breaking the odd-prime denominator unit bound `‖1 + q ^ m‖ = 1`). -/
theorem not_iteratedFermionicQIntegral_two_padic_three :
    ‖(3 : ℚ_[2]) - 1‖ < 1 ∧ ‖1 + (3 : ℚ_[2]) ^ 2‖ < 1 := by
  refine ⟨?_, ?_⟩
  · rw [show (3 : ℚ_[2]) - 1 = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
  · rw [show 1 + (3 : ℚ_[2]) ^ 2 = ((2 : ℕ) : ℚ_[2]) * ((5 : ℕ) : ℚ_[2]) by norm_num, norm_mul,
      Padic.norm_p]
    have h5 : ‖((5 : ℕ) : ℚ_[2])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[2] 5
    norm_num at h5 ⊢
    linarith

end Witnesses

end PadicInt
