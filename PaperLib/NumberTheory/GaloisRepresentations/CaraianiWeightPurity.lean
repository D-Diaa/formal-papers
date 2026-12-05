module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Deligne Monodromy Weight Filtrations and Caraiani Purity Rigidity

Deligne's monodromy weight filtration, existence and uniqueness in ground regimes, and Caraiani's
Frobenius-monodromy weight-purity rigidity theorems.

## Main declarations

* `GaloisRepresentations.CaraianiWeightPurity.MonodromyFiltration`, `zeroMonodromyFiltration`,
  `twoStepMonodromyFiltration`, `unique_of_sq_eq_zero`, `jordanChainMonodromyFiltration`.
* `GaloisRepresentations.CaraianiWeightPurity.WeilWeightScale`, `padicWeilWeightScale`,
  `twoPowerScale`, `monodromy_shifts_eigenweight_by_two`, `equal_eigenweights_force_zero_monodromy`.
* `GaloisRepresentations.CaraianiWeightPurity.PureJordanDecomposition`,
  `caraiani_monodromy_rank_from_weights`, `steinberg_eigenvalues_impure_with_zero_monodromy`,
  `non_centered_filtration_fails_hard_lefschetz`.

## Source correspondence

* P. Deligne (1980), *La conjecture de Weil, II*, Publ. Math. IHES 52, Section 1.6.
* A. Caraiani (2012), *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. 161, 2311-2413, Sections 2.2 and 4-6.
-/

@[expose] public section

namespace GaloisRepresentations.CaraianiWeightPurity

section MonodromyFiltrations

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Iterating `N` shifting `step` down by `2` maps `step i` into `step (i - 2 * k)`. -/
theorem pow_mem_step_shift (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) :
    ∀ (k : ℕ) (i : ℤ) {v : V}, v ∈ step i → (N ^ k) v ∈ step (i - 2 * (k : ℤ))
  | 0, _, _, hv => by simpa using hv
  | k + 1, i, v, hv => by
    have hstep := hshift (i - 2 * (k : ℤ))
      (Submodule.mem_map_of_mem (pow_mem_step_shift N step hshift k i hv))
    have heq : (N ^ (k + 1)) v = N ((N ^ k) v) := by
      rw [pow_succ']
      rfl
    have hidx : i - 2 * ((k + 1 : ℕ) : ℤ) = i - 2 * (k : ℤ) - 2 := by omega
    rwa [heq, hidx]

/-- Restricted `k`-th power `N ^ k : step k →ₗ[K] step (-k)` of a `(-2)`-shifted filtration. -/
def stepPowMap (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) (k : ℕ) :
    step (k : ℤ) →ₗ[K] step (-(k : ℤ)) where
  toFun x := ⟨(N ^ k) x.1, by
    have h := pow_mem_step_shift N step hshift k (k : ℤ) x.2
    have hidx : (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) := by ring
    rwa [hidx] at h⟩
  map_add' x y := Subtype.ext (map_add (N ^ k) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (N ^ k) c x.1)

/-- Compatibility of `stepPowMap` with the `(k - 1)` and `(-k - 1)` filtration steps. -/
theorem comap_stepPowMap_le (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) (k : ℕ) :
    Submodule.comap (step (k : ℤ)).subtype (step ((k : ℤ) - 1)) ≤
      Submodule.comap (stepPowMap N step hshift k)
        (Submodule.comap (step (-(k : ℤ))).subtype (step (-(k : ℤ) - 1))) := fun x hx ↦ by
  change (N ^ k) x.1 ∈ step (-(k : ℤ) - 1)
  have h := pow_mem_step_shift N step hshift k ((k : ℤ) - 1) hx
  have hidx : (k : ℤ) - 1 - 2 * (k : ℤ) = -(k : ℤ) - 1 := by ring
  rwa [hidx] at h

/-- Canonical graded map `Gr_k →ₗ[K] Gr_{-k}` induced by `N ^ k` on a `(-2)`-shifted filtration. -/
def filtrationGradedPow (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) (k : ℕ) :
    (step (k : ℤ) ⧸ Submodule.comap (step (k : ℤ)).subtype (step ((k : ℤ) - 1))) →ₗ[K]
      (step (-(k : ℤ)) ⧸
        Submodule.comap (step (-(k : ℤ))).subtype (step (-(k : ℤ) - 1))) :=
  Submodule.mapQ
    (Submodule.comap (step (k : ℤ)).subtype (step ((k : ℤ) - 1)))
    (Submodule.comap (step (-(k : ℤ))).subtype (step (-(k : ℤ) - 1)))
    (stepPowMap N step hshift k) (comap_stepPowMap_le N step hshift k)

@[scoped simp]
theorem filtrationGradedPow_zero (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) :
    filtrationGradedPow N step hshift 0 = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

private lemma bijective_of_subsingleton_modules {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) [Subsingleton A] [Subsingleton B] : Function.Bijective f :=
  ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim (f 0) y⟩⟩

/-- Outside the amplitude `bound`, both `Gr_k` and `Gr_{-k}` vanish, so `filtrationGradedPow` is
bijective for every `k > bound`. -/
theorem filtrationGradedPow_bijective_of_gt_bound (N : V →ₗ[K] V) (step : ℤ → Submodule K V)
    (hmono : Monotone step) (bound : ℕ)
    (hbot : step (-(bound : ℤ) - 1) = ⊥) (htop : step (bound : ℤ) = ⊤)
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) {k : ℕ} (hk : bound < k) :
    Function.Bijective (filtrationGradedPow N step hshift k) := by
  have hdom : Subsingleton
      (step (k : ℤ) ⧸ Submodule.comap (step (k : ℤ)).subtype (step ((k : ℤ) - 1))) := ⟨fun a b ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨xa, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨xb, rfl⟩
    rw [Submodule.Quotient.eq]
    change (xa - xb).1 ∈ step ((k : ℤ) - 1)
    have htop' : step ((k : ℤ) - 1) = ⊤ := top_unique (htop ▸ hmono (by omega))
    rw [htop']
    trivial⟩
  have hcod_sub : Subsingleton (step (-(k : ℤ))) := ⟨fun a b ↦ Subtype.ext (by
    have hbot' : step (-(k : ℤ)) = ⊥ := eq_bot_iff.mpr (hbot ▸ hmono (by omega))
    have ha : a.1 ∈ (⊥ : Submodule K V) := hbot' ▸ a.2
    have hb : b.1 ∈ (⊥ : Submodule K V) := hbot' ▸ b.2
    rw [(Submodule.mem_bot K).mp ha, (Submodule.mem_bot K).mp hb])⟩
  have hcod : Subsingleton
      (step (-(k : ℤ)) ⧸ Submodule.comap (step (-(k : ℤ))).subtype (step (-(k : ℤ) - 1))) :=
    ⟨fun a b ↦ by
      rcases Submodule.Quotient.mk_surjective _ a with ⟨xa, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨xb, rfl⟩
      exact congrArg Submodule.Quotient.mk (Subsingleton.elim xa xb)⟩
  exact bijective_of_subsingleton_modules (filtrationGradedPow N step hshift k).toAddMonoidHom

end MonodromyFiltrations

/-- Deligne's ascending monodromy filtration `M_•` associated to `N : V →ₗ[K] V`, characterized by
`N(M_i) ≤ M_{i - 2}` and Hard Lefschetz bijectivity of `N ^ k : Gr^M_k → Gr^M_{-k}`. -/
structure MonodromyFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) where
  /-- The `i`-th submodule `M_i` of the ascending monodromy filtration. -/
  step : ℤ → Submodule K V
  /-- Monotonicity `i ≤ j → M_i ≤ M_j`. -/
  step_mono : Monotone step
  /-- Finite amplitude bound controlling separatedness and exhaustion. -/
  bound : ℕ
  /-- Separatedness below `-bound`: `M_{-bound - 1} = ⊥`. -/
  bot_below : step (-(bound : ℤ) - 1) = ⊥
  /-- Exhaustion at `bound`: `M_{bound} = ⊤`. -/
  top_above : step (bound : ℤ) = ⊤
  /-- Monodromy degree-`(-2)` shift law `N(M_i) ≤ M_{i - 2}`. -/
  map_shift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)
  /-- Hard Lefschetz property: `N ^ k` induces a bijection `Gr^M_k → Gr^M_{-k}` for all `k : ℕ`. -/
  hard_lefschetz : ∀ k : ℕ, Function.Bijective (filtrationGradedPow N step map_shift k)

section MonodromyFiltrationAPI
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The graded quotient map `Gr^M_k →ₗ[K] Gr^M_{-k}` induced by `N ^ k` on `M`. -/
def MonodromyFiltration.gradedPow {N : V →ₗ[K] V} (M : MonodromyFiltration K V N) (k : ℕ) :
    (M.step k ⧸ Submodule.comap (M.step k).subtype (M.step ((k : ℤ) - 1))) →ₗ[K]
      (M.step (-(k : ℤ)) ⧸
        Submodule.comap (M.step (-(k : ℤ))).subtype (M.step (-(k : ℤ) - 1))) :=
  filtrationGradedPow N M.step M.map_shift k

@[scoped simp]
theorem MonodromyFiltration.gradedPow_zero {N : V →ₗ[K] V} (M : MonodromyFiltration K V N) :
    M.gradedPow 0 = LinearMap.id := filtrationGradedPow_zero N M.step M.map_shift

/-- Bijectivity of `M.gradedPow k` for every `k : ℕ`. -/
theorem MonodromyFiltration.gradedPow_bijective {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) (k : ℕ) : Function.Bijective (M.gradedPow k) :=
  M.hard_lefschetz k

/-- Bundled Hard Lefschetz linear isomorphism `Gr^M_k ≃ₗ[K] Gr^M_{-k}` induced by `N ^ k`. -/
noncomputable def MonodromyFiltration.gradedEquiv {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) (k : ℕ) :
    (M.step k ⧸ Submodule.comap (M.step k).subtype (M.step ((k : ℤ) - 1))) ≃ₗ[K]
      (M.step (-(k : ℤ)) ⧸
        Submodule.comap (M.step (-(k : ℤ))).subtype (M.step (-(k : ℤ) - 1))) :=
  LinearEquiv.ofBijective (M.gradedPow k) (M.gradedPow_bijective k)

/-- Below `-(M.bound : ℤ) - 1`, every filtration step vanishes. -/
theorem MonodromyFiltration.step_eq_bot_of_le {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) {i : ℤ} (hi : i ≤ -(M.bound : ℤ) - 1) : M.step i = ⊥ :=
  eq_bot_iff.mpr (M.bot_below ▸ M.step_mono hi)

/-- Above `(M.bound : ℤ)`, every filtration step equals `⊤`. -/
theorem MonodromyFiltration.step_eq_top_of_ge {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) {i : ℤ} (hi : (M.bound : ℤ) ≤ i) : M.step i = ⊤ :=
  top_unique (M.top_above ▸ M.step_mono hi)

/-- Every operator admitting a `MonodromyFiltration` satisfies `N ^ (M.bound + 1) = 0`. -/
theorem MonodromyFiltration.pow_bound_succ_eq_zero {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) : N ^ (M.bound + 1) = 0 := by
  ext v
  have hpow := pow_mem_step_shift N M.step M.map_shift (M.bound + 1) (M.bound : ℤ)
    (M.top_above.symm ▸ trivial : v ∈ M.step (M.bound : ℤ))
  rw [M.step_eq_bot_of_le (by omega)] at hpow
  exact (Submodule.mem_bot K).mp hpow

end MonodromyFiltrationAPI

/-- Filtration step function for `N = 0`, placing `V` purely in degree `0`. -/
def zeroFiltrationStep (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (i : ℤ) : Submodule K V := if i < 0 then ⊥ else ⊤

@[scoped simp]
theorem zeroFiltrationStep_of_neg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {i : ℤ} (hi : i < 0) : zeroFiltrationStep K V i = ⊥ := by
  simp only [zeroFiltrationStep, hi, ↓reduceIte]

@[scoped simp]
theorem zeroFiltrationStep_of_nonneg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {i : ℤ} (hi : 0 ≤ i) : zeroFiltrationStep K V i = ⊤ := by
  simp only [zeroFiltrationStep, not_lt.mpr hi, ↓reduceIte]

/-- Monotonicity of `zeroFiltrationStep K V`. -/
theorem zeroFiltrationStep_mono (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Monotone (zeroFiltrationStep K V) := fun i j hij ↦ by
  by_cases hj : j < 0
  · rw [zeroFiltrationStep_of_neg (lt_of_le_of_lt hij hj), zeroFiltrationStep_of_neg hj]
  · rw [zeroFiltrationStep_of_nonneg (not_lt.mp hj)]
    exact le_top

/-- Canonical monodromy filtration associated to `N = 0` on an arbitrary vector space `V`. -/
def zeroMonodromyFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    MonodromyFiltration K V (0 : V →ₗ[K] V) where
  step := zeroFiltrationStep K V
  step_mono := zeroFiltrationStep_mono K V
  bound := 0
  bot_below := by simp [zeroFiltrationStep]
  top_above := by simp [zeroFiltrationStep]
  map_shift _ := by simp
  hard_lefschetz k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [filtrationGradedPow_zero]
      exact Function.bijective_id
    · exact filtrationGradedPow_bijective_of_gt_bound 0 (zeroFiltrationStep K V)
        (zeroFiltrationStep_mono K V) 0 (by simp [zeroFiltrationStep])
        (by simp [zeroFiltrationStep]) _ hk

section MonodromyFiltrations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Filtration step function for `N^2 = 0`: `⊥` up to `-2`, `range N` at `-1`, `ker N` at `0`. -/
def twoStepFiltrationStep (N : V →ₗ[K] V) (i : ℤ) : Submodule K V :=
  if i ≤ -2 then ⊥ else if i = -1 then LinearMap.range N else if i = 0 then LinearMap.ker N else ⊤

theorem twoStepFiltrationStep_of_le_neg_two (N : V →ₗ[K] V) {i : ℤ} (hi : i ≤ -2) :
    twoStepFiltrationStep N i = ⊥ := by simp only [twoStepFiltrationStep, hi, ↓reduceIte]

@[scoped simp]
theorem twoStepFiltrationStep_neg_one (N : V →ₗ[K] V) :
    twoStepFiltrationStep N (-1) = LinearMap.range N := by simp [twoStepFiltrationStep]

@[scoped simp]
theorem twoStepFiltrationStep_zero (N : V →ₗ[K] V) :
    twoStepFiltrationStep N 0 = LinearMap.ker N := by simp [twoStepFiltrationStep]

theorem twoStepFiltrationStep_of_one_le (N : V →ₗ[K] V) {i : ℤ} (hi : 1 ≤ i) :
    twoStepFiltrationStep N i = ⊤ := by
  have h1 : ¬ i ≤ -2 := by omega
  have h2 : i ≠ -1 := by omega
  have h3 : i ≠ 0 := by omega
  simp only [twoStepFiltrationStep, h1, h2, h3, ↓reduceIte]

/-- Monotonicity of `twoStepFiltrationStep` whenever `N.comp N = 0`. -/
theorem twoStepFiltrationStep_mono {N : V →ₗ[K] V} (hN2 : N.comp N = 0) :
    Monotone (twoStepFiltrationStep N) := fun i j hij ↦ by
  by_cases hi2 : i ≤ -2
  · rw [twoStepFiltrationStep_of_le_neg_two N hi2]
    exact bot_le
  · by_cases hj1 : 1 ≤ j
    · rw [twoStepFiltrationStep_of_one_le N hj1]
      exact le_top
    · by_cases heq : i = j
      · exact heq ▸ le_rfl
      · have hi : i = -1 := by omega
        have hj : j = 0 := by omega
        rw [hi, hj, twoStepFiltrationStep_neg_one, twoStepFiltrationStep_zero]
        rintro _ ⟨v, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hN2 v)

/-- Degree-`(-2)` shift property for `twoStepFiltrationStep` under `N.comp N = 0`. -/
theorem twoStepFiltrationStep_map_shift {N : V →ₗ[K] V} (hN2 : N.comp N = 0) (i : ℤ) :
    Submodule.map N (twoStepFiltrationStep N i) ≤ twoStepFiltrationStep N (i - 2) := by
  by_cases hi : i ≤ 0
  · have hle : twoStepFiltrationStep N i ≤ LinearMap.ker N := by
      simpa using twoStepFiltrationStep_mono hN2 hi
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker.mp (hle hv)]
    exact zero_mem _
  · have hle : LinearMap.range N ≤ twoStepFiltrationStep N (i - 2) := by
      simpa using twoStepFiltrationStep_mono hN2 (show (-1 : ℤ) ≤ i - 2 by omega)
    rintro _ ⟨v, _, rfl⟩
    exact hle (LinearMap.mem_range_self N v)

/-- First-isomorphism factorization proving bijectivity of `filtrationGradedPow` at `k = 1` on
`twoStepFiltrationStep N` via `LinearMap.quotKerEquivRange N`. -/
theorem twoStepFiltrationStep_bijective_one {N : V →ₗ[K] V} (hN2 : N.comp N = 0) :
    Function.Bijective
      (filtrationGradedPow N (twoStepFiltrationStep N)
        (twoStepFiltrationStep_map_shift hN2) 1) := by
  let S₁ := twoStepFiltrationStep N (1 : ℤ)
  let P₁ := Submodule.comap S₁.subtype (twoStepFiltrationStep N ((1 : ℤ) - 1))
  let S_neg₁ := twoStepFiltrationStep N (-(1 : ℤ))
  let P_neg₁ := Submodule.comap S_neg₁.subtype (twoStepFiltrationStep N (-(1 : ℤ) - 1))
  have hS₁ : S₁ = ⊤ := twoStepFiltrationStep_of_one_le N (le_refl 1)
  have hstep0 : twoStepFiltrationStep N ((1 : ℤ) - 1) = LinearMap.ker N :=
    twoStepFiltrationStep_zero N
  have hS_neg₁ : S_neg₁ = LinearMap.range N := twoStepFiltrationStep_neg_one N
  have hstep_neg2 : twoStepFiltrationStep N (-(1 : ℤ) - 1) = ⊥ :=
    twoStepFiltrationStep_of_le_neg_two N (le_refl (-2))
  let toQuotKer : (S₁ ⧸ P₁) →ₗ[K] (V ⧸ LinearMap.ker N) :=
    Submodule.mapQ P₁ (LinearMap.ker N) S₁.subtype (fun _ hx ↦ by simpa [P₁, hstep0] using hx)
  let rangeToStep : LinearMap.range N →ₗ[K] S_neg₁ :=
    { toFun := fun y ↦ ⟨y.1, hS_neg₁.symm ▸ y.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let fromRange : LinearMap.range N →ₗ[K] (S_neg₁ ⧸ P_neg₁) :=
    (Submodule.mkQ P_neg₁).comp rangeToStep
  have hto_bij : Function.Bijective toQuotKer := ⟨fun a b hab ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨xa, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨xb, rfl⟩
    rw [Submodule.Quotient.eq]
    change xa.1 - xb.1 ∈ twoStepFiltrationStep N ((1 : ℤ) - 1)
    rw [hstep0]
    exact (Submodule.Quotient.eq (LinearMap.ker N)).mp hab, fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨v, hS₁.symm ▸ trivial⟩, rfl⟩⟩
  have hfrom_bij : Function.Bijective fromRange := ⟨fun a b hab ↦ by
    have hdiff : (⟨a.1, hS_neg₁.symm ▸ a.2⟩ : S_neg₁) - ⟨b.1, hS_neg₁.symm ▸ b.2⟩ ∈ P_neg₁ :=
      (Submodule.Quotient.eq P_neg₁).mp hab
    change a.1 - b.1 ∈ twoStepFiltrationStep N (-(1 : ℤ) - 1) at hdiff
    rw [hstep_neg2] at hdiff
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot K).mp hdiff)), fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
    exact ⟨⟨y.1, hS_neg₁ ▸ y.2⟩, rfl⟩⟩
  have hcomp : filtrationGradedPow N (twoStepFiltrationStep N)
      (twoStepFiltrationStep_map_shift hN2) 1 =
      fromRange.comp (N.quotKerEquivRange.toLinearMap.comp toQuotKer) := by
    ext ⟨v, hv⟩
    rfl
  rw [hcomp]
  exact hfrom_bij.comp (N.quotKerEquivRange.bijective.comp hto_bij)

/-- Universal monodromy filtration for any square-zero linear operator `N` (`N.comp N = 0`). -/
def twoStepMonodromyFiltration (N : V →ₗ[K] V) (hN2 : N.comp N = 0) :
    MonodromyFiltration K V N where
  step := twoStepFiltrationStep N
  step_mono := twoStepFiltrationStep_mono hN2
  bound := 1
  bot_below := twoStepFiltrationStep_of_le_neg_two N (le_refl (-2))
  top_above := twoStepFiltrationStep_of_one_le N (le_refl 1)
  map_shift := twoStepFiltrationStep_map_shift hN2
  hard_lefschetz k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [filtrationGradedPow_zero]
      exact Function.bijective_id
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact twoStepFiltrationStep_bijective_one hN2
      · exact filtrationGradedPow_bijective_of_gt_bound N (twoStepFiltrationStep N)
          (twoStepFiltrationStep_mono hN2) 1
          (twoStepFiltrationStep_of_le_neg_two N (le_refl (-2)))
          (twoStepFiltrationStep_of_one_le N (le_refl 1))
          (twoStepFiltrationStep_map_shift hN2) (by omega)

/-- Uniqueness of the `N^2 = 0` monodromy filtration: any `MonodromyFiltration K V N` of bound at
most `1` when `N.comp N = 0` satisfies `M.step (-1) = range N` and `M.step 0 = ker N`. -/
theorem unique_of_sq_eq_zero {N : V →ₗ[K] V} (M : MonodromyFiltration K V N)
    (hb : M.bound ≤ 1) (hN2 : N.comp N = 0) :
    M.step (-1) = LinearMap.range N ∧ M.step 0 = LinearMap.ker N ∧
      ∀ i : ℤ, M.step i = (twoStepMonodromyFiltration N hN2).step i := by
  have hstep1 : M.step 1 = ⊤ := M.step_eq_top_of_ge (by omega)
  have hker_ge : M.step 0 ≤ LinearMap.ker N := fun v hv ↦ by
    have hmap : N v ∈ M.step (0 - 2) := M.map_shift 0 (Submodule.mem_map_of_mem hv)
    rw [M.step_eq_bot_of_le (by omega)] at hmap
    exact LinearMap.mem_ker.mpr ((Submodule.mem_bot K).mp hmap)
  have hrange_le : LinearMap.range N ≤ M.step (-1) := by
    rintro _ ⟨v, rfl⟩
    simpa using M.map_shift 1 (Submodule.mem_map_of_mem (hstep1.symm ▸ trivial : v ∈ M.step 1))
  have hker_le : LinearMap.ker N ≤ M.step 0 := fun v hv ↦ by
    let P₁ := Submodule.comap (M.step (1 : ℤ)).subtype (M.step ((1 : ℤ) - 1))
    let x : M.step (1 : ℤ) := ⟨v, hstep1.symm ▸ trivial⟩
    have himg : M.gradedPow 1 (Submodule.Quotient.mk x) = 0 := by
      change Submodule.Quotient.mk (stepPowMap N M.step M.map_shift 1 x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (N ^ 1) v ∈ M.step (-(1 : ℤ) - 1)
      rw [pow_one, LinearMap.mem_ker.mp hv]
      exact zero_mem _
    have hx0 : (Submodule.Quotient.mk x : M.step (1 : ℤ) ⧸ P₁) = 0 :=
      (M.gradedPow_bijective 1).1 (by rw [himg, map_zero])
    have hmem : v ∈ M.step ((1 : ℤ) - 1) := (Submodule.Quotient.mk_eq_zero P₁).mp hx0
    simpa using hmem
  have hstep0 : M.step 0 = LinearMap.ker N := le_antisymm hker_ge hker_le
  have hrange_ge : M.step (-1) ≤ LinearMap.range N := fun w hw ↦ by
    let P_neg₁ := Submodule.comap (M.step (-(1 : ℤ))).subtype (M.step (-(1 : ℤ) - 1))
    rcases (M.gradedPow_bijective 1).2 (Submodule.Quotient.mk ⟨w, hw⟩) with ⟨q, hq⟩
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    have hdiff : (N ^ 1) x.1 - w ∈ M.step (-(1 : ℤ) - 1) :=
      (Submodule.Quotient.eq P_neg₁).mp hq
    rw [pow_one, M.step_eq_bot_of_le (by omega)] at hdiff
    exact ⟨x.1, sub_eq_zero.mp ((Submodule.mem_bot K).mp hdiff)⟩
  have hstep_neg1 : M.step (-1) = LinearMap.range N := le_antisymm hrange_ge hrange_le
  refine ⟨hstep_neg1, hstep0, fun i ↦ ?_⟩
  change M.step i = twoStepFiltrationStep N i
  by_cases hi2 : i ≤ -2
  · exact (M.step_eq_bot_of_le (by omega)).trans (twoStepFiltrationStep_of_le_neg_two N hi2).symm
  · by_cases hi1 : i = -1
    · rw [hi1, twoStepFiltrationStep_neg_one, hstep_neg1]
    · by_cases hi0 : i = 0
      · rw [hi0, twoStepFiltrationStep_zero, hstep0]
      · exact (M.step_eq_top_of_ge (by omega)).trans
          (twoStepFiltrationStep_of_one_le N (by omega)).symm

end MonodromyFiltrations

/-- The standard `m × m` upper Jordan shift block `N_m` on `Fin m → K`. -/
def monodromyJordanShift (K : Type*) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun v i := if h : (i : ℕ) + 1 < m then v ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' u v := funext fun i ↦
    if h : (i : ℕ) + 1 < m then by simp [h] else by simp [h]
  map_smul' c v := funext fun i ↦
    if h : (i : ℕ) + 1 < m then by simp [h] else by simp [h]

/-- Explicit coordinate formula for the `k`-th iterate `(monodromyJordanShift K m ^ k)`. -/
theorem monodromyJordanShift_pow_apply {K : Type*} [Field K] (m k : ℕ) (v : Fin m → K) (i : Fin m) :
    ((monodromyJordanShift K m ^ k) v) i =
      if h : (i : ℕ) + k < m then v ⟨(i : ℕ) + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hpow : (monodromyJordanShift K m ^ (k + 1)) v =
        monodromyJordanShift K m ((monodromyJordanShift K m ^ k) v) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    change (if h1 : (i : ℕ) + 1 < m then
      ((monodromyJordanShift K m ^ k) v) ⟨(i : ℕ) + 1, h1⟩ else 0) = _
    by_cases h1 : (i : ℕ) + 1 < m
    · simp only [h1, ↓reduceDIte, ih ⟨(i : ℕ) + 1, h1⟩]
      by_cases h2 : (i : ℕ) + 1 + k < m
      · have h3 : (i : ℕ) + (k + 1) < m := by omega
        simp only [h2, h3, ↓reduceDIte]
        apply congrArg v
        apply Fin.ext
        change (i : ℕ) + 1 + k = (i : ℕ) + (k + 1)
        omega
      · have h3 : ¬ (i : ℕ) + (k + 1) < m := by omega
        simp only [h2, h3, ↓reduceDIte]
    · have h3 : ¬ (i : ℕ) + (k + 1) < m := by omega
      simp only [h1, h3, ↓reduceDIte]

/-- Pure monodromy weight `2 * j - (m - 1)` of standard basis vector `Pi.single j 1`. -/
def jordanBasisWeight (m : ℕ) (j : Fin m) : ℤ := 2 * (j : ℤ) - ((m : ℤ) - 1)

/-- On the order-reversed basis `e'_j = Pi.single j.rev 1`, vector `j : Fin m` has weight
`(m - 1) - 2 * j`, and `monodromyJordanShift K m ^ k` maps `e'_j` to `e'_{j + k}`. -/
theorem jordanShift_pow_rev_single {K : Type*} [Field K] {m k : ℕ} (j : Fin m)
    (hjk : (j : ℕ) + k < m) (c : K) :
    jordanBasisWeight m j.rev = ((m : ℤ) - 1) - 2 * (j : ℤ) ∧
      (monodromyJordanShift K m ^ k) (Pi.single j.rev c) =
        Pi.single (⟨(j : ℕ) + k, hjk⟩ : Fin m).rev c := by
  refine ⟨by
    simp only [jordanBasisWeight, Fin.val_rev]
    omega, ?_⟩
  ext i
  rw [monodromyJordanShift_pow_apply]
  by_cases hi : (i : ℕ) + k < m
  · simp only [hi, ↓reduceDIte]
    by_cases heq : (i : ℕ) + k = m - ((j : ℕ) + 1)
    · have h1 : (⟨(i : ℕ) + k, hi⟩ : Fin m) = j.rev := Fin.ext (by simpa [Fin.val_rev] using heq)
      have h2 : i = (⟨(j : ℕ) + k, hjk⟩ : Fin m).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
    · have h1 : (⟨(i : ℕ) + k, hi⟩ : Fin m) ≠ j.rev := fun hcon ↦
        heq (by simpa [Fin.val_rev] using congrArg Fin.val hcon)
      have h2 : i ≠ (⟨(j : ℕ) + k, hjk⟩ : Fin m).rev := fun hcon ↦ by
        have hv := congrArg Fin.val hcon
        simp only [Fin.val_rev] at hv
        omega
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · simp only [hi, ↓reduceDIte]
    have h2 : i ≠ (⟨(j : ℕ) + k, hjk⟩ : Fin m).rev := fun hcon ↦ by
      have hv := congrArg Fin.val hcon
      simp only [Fin.val_rev] at hv
      omega
    rw [Pi.single_eq_of_ne h2]

/-- Ascending monodromy filtration step on `Fin m → K` for `monodromyJordanShift K m`. -/
def jordanFiltrationStep (K : Type*) [Field K] (m : ℕ) (r : ℤ) : Submodule K (Fin m → K) where
  carrier := {v | ∀ j : Fin m, r < jordanBasisWeight m j → v j = 0}
  add_mem' {u v} hu hv j hj := by
    change u j + v j = 0
    rw [hu j hj, hv j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by
    change c * v j = 0
    rw [hv j hj, mul_zero]

/-- Degree-`(-2)` shift law `N_m(M_r) ≤ M_{r - 2}` for `jordanFiltrationStep`. -/
theorem jordanFiltrationStep_map_shift {K : Type*} [Field K] (m : ℕ) (r : ℤ) :
    Submodule.map (monodromyJordanShift K m) (jordanFiltrationStep K m r) ≤
      jordanFiltrationStep K m (r - 2) := by
  rintro _ ⟨v, hv, rfl⟩ j hj
  change (if h : (j : ℕ) + 1 < m then v ⟨(j : ℕ) + 1, h⟩ else 0) = 0
  by_cases h : (j : ℕ) + 1 < m
  · simp only [h, ↓reduceDIte]
    apply hv ⟨(j : ℕ) + 1, h⟩
    simp only [jordanBasisWeight] at hj ⊢
    omega
  · simp only [h, ↓reduceDIte]

private lemma jordanFiltration_quotient_eq_zero_iff {K : Type*} [Field K] {m : ℕ} {r : ℤ}
    (x : jordanFiltrationStep K m r) :
    (Submodule.Quotient.mk x : jordanFiltrationStep K m r ⧸
        Submodule.comap (jordanFiltrationStep K m r).subtype
          (jordanFiltrationStep K m (r - 1))) = 0 ↔
      ∀ j : Fin m, jordanBasisWeight m j = r → x.1 j = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  change (∀ j : Fin m, r - 1 < jordanBasisWeight m j → x.1 j = 0) ↔ _
  refine ⟨fun h j hj ↦ h j (by omega), fun h j hj ↦ ?_⟩
  by_cases heq : jordanBasisWeight m j = r
  · exact h j heq
  · exact x.2 j (by omega)

/-- Canonical `0`-axiom monodromy filtration on `Fin m → K` for `monodromyJordanShift K m`. -/
def jordanChainMonodromyFiltration (K : Type*) [Field K] (m : ℕ) :
    MonodromyFiltration K (Fin m → K) (monodromyJordanShift K m) where
  step := jordanFiltrationStep K m
  step_mono _ _ hle _ hv j hj := hv j (lt_of_le_of_lt hle hj)
  bound := m - 1
  bot_below := eq_bot_iff.mpr fun v hv ↦ funext fun j ↦ hv j (by
    have := j.2
    simp only [jordanBasisWeight]
    omega)
  top_above := top_unique fun v _ j hj ↦ by
    have := j.2
    simp only [jordanBasisWeight] at hj
    omega
  map_shift := jordanFiltrationStep_map_shift m
  hard_lefschetz k := ⟨fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub] at hab
    rcases Submodule.Quotient.mk_surjective _ (a - b) with ⟨x, hx⟩
    rw [← hx] at hab
    apply sub_eq_zero.mp
    rw [← hx, jordanFiltration_quotient_eq_zero_iff]
    have himg0 := (jordanFiltration_quotient_eq_zero_iff
      (stepPowMap (monodromyJordanShift K m) (jordanFiltrationStep K m)
        (jordanFiltrationStep_map_shift m) k x)).mp hab
    intro j hj
    have hjlt : j.1 < m := j.2
    simp only [jordanBasisWeight] at hj
    let i : Fin m := ⟨m - 1 - j.1, by omega⟩
    have hi_wt : jordanBasisWeight m i = -(k : ℤ) := by
      simp only [jordanBasisWeight, i]
      omega
    have hval : ((monodromyJordanShift K m ^ k) x.1) i = 0 := himg0 i hi_wt
    have hik : (i : ℕ) + k < m := by
      simp only [i]
      omega
    rw [monodromyJordanShift_pow_apply] at hval
    simp only [hik, ↓reduceDIte] at hval
    have hfin : (⟨(i : ℕ) + k, hik⟩ : Fin m) = j := by
      apply Fin.ext
      simp only [i]
      omega
    rwa [hfin] at hval, fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
    let xfun : Fin m → K := fun j ↦
      if jordanBasisWeight m j = (k : ℤ) then
        y.1 ⟨m - 1 - j.1, by
          have := j.2
          omega⟩
      else 0
    have hxfun : xfun ∈ jordanFiltrationStep K m (k : ℤ) := fun j hj ↦ by
      have hne : jordanBasisWeight m j ≠ (k : ℤ) := by omega
      simp only [xfun, hne, ↓reduceIte]
    refine ⟨Submodule.Quotient.mk ⟨xfun, hxfun⟩, ?_⟩
    rw [← sub_eq_zero]
    change (Submodule.Quotient.mk (stepPowMap (monodromyJordanShift K m) (jordanFiltrationStep K m)
      (jordanFiltrationStep_map_shift m) k ⟨xfun, hxfun⟩ - y)) = 0
    rw [jordanFiltration_quotient_eq_zero_iff]
    intro i hi
    have hilt : i.1 < m := i.2
    simp only [jordanBasisWeight] at hi
    change ((monodromyJordanShift K m ^ k) xfun) i - y.1 i = 0
    have hik : (i : ℕ) + k < m := by omega
    rw [monodromyJordanShift_pow_apply]
    simp only [hik, ↓reduceDIte]
    let j : Fin m := ⟨(i : ℕ) + k, hik⟩
    have hjwt : jordanBasisWeight m j = (k : ℤ) := by
      simp only [jordanBasisWeight, j]
      omega
    change (if jordanBasisWeight m j = (k : ℤ) then _ else 0) - y.1 i = 0
    simp only [hjwt, ↓reduceIte]
    have hfin : (⟨m - 1 - j.1, by omega⟩ : Fin m) = i := by
      apply Fin.ext
      simp only [j]
      omega
    rw [hfin, sub_self]⟩

section WeilWeightsAndPurity

/-- An integer-valued Weil weight scale on `Kˣ`, carrying a residue norm unit `qUnit : Kˣ` and an
additive weight homomorphism `wt : Kˣ → ℤ` normalized by `wt qUnit = 2`. -/
structure WeilWeightScale (K : Type*) [Field K] where
  /-- Distinguished nonzero scalar representing the local residue cardinality `q`. -/
  qUnit : Kˣ
  /-- Additive integer Weil weight valuation on nonzero scalars `Kˣ`. -/
  wt : Kˣ → ℤ
  /-- Multiplicativity-to-additivity law `wt (a * b) = wt a + wt b`. -/
  wt_mul : ∀ a b : Kˣ, wt (a * b) = wt a + wt b
  /-- Normalization `wt qUnit = 2` assigning motivic weight `2` to `q`. -/
  wt_q : wt qUnit = 2

@[scoped simp]
theorem WeilWeightScale.wt_one {K : Type*} [Field K] (S : WeilWeightScale K) : S.wt 1 = 0 := by
  have h := S.wt_mul 1 1
  rw [one_mul] at h
  omega

@[scoped simp]
theorem WeilWeightScale.wt_inv {K : Type*} [Field K] (S : WeilWeightScale K) (a : Kˣ) :
    S.wt a⁻¹ = -S.wt a := by
  have h := S.wt_mul a a⁻¹
  rw [mul_inv_cancel, S.wt_one] at h
  omega

@[scoped simp]
theorem WeilWeightScale.wt_qUnit {K : Type*} [Field K] (S : WeilWeightScale K) :
    S.wt S.qUnit = 2 := S.wt_q

private lemma WeilWeightScale.wt_pow {K : Type*} [Field K] (S : WeilWeightScale K) (a : Kˣ) :
    ∀ n : ℕ, S.wt (a ^ n) = (n : ℤ) * S.wt a
  | 0 => by
    rw [pow_zero, S.wt_one]
    simp
  | n + 1 => by
    rw [pow_succ', S.wt_mul, S.wt_pow a n]
    push_cast
    ring

/-- Weight of `qUnit ^ n * a` shifts `S.wt a` upward by `2 * n`. -/
theorem WeilWeightScale.wt_qUnit_pow_mul {K : Type*} [Field K] (S : WeilWeightScale K) (n : ℕ)
    (a : Kˣ) : S.wt (S.qUnit ^ n * a) = 2 * (n : ℤ) + S.wt a := by
  rw [S.wt_mul, S.wt_pow, S.wt_qUnit]
  ring

/-- Canonical `p`-adic Weil weight scale on `ℚ` (`qUnit = p` and `wt u = 2 * padicValRat p u`). -/
noncomputable def padicWeilWeightScale (p : ℕ) [Fact (Nat.Prime p)] : WeilWeightScale ℚ where
  qUnit := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  wt u := 2 * padicValRat p (u : ℚ)
  wt_mul a b := by
    change 2 * padicValRat p ((a : ℚ) * (b : ℚ)) =
      2 * padicValRat p (a : ℚ) + 2 * padicValRat p (b : ℚ)
    rw [padicValRat.mul a.ne_zero b.ne_zero]
    ring
  wt_q := by
    change 2 * padicValRat p (p : ℚ) = 2
    rw [padicValRat.self (Fact.out : Nat.Prime p).one_lt]
    ring

/-- Concrete `2`-adic Weil weight scale on `ℚ` with `qUnit = 2`, `wt 2 = 2`, and `wt 1 = 0`. -/
noncomputable def twoPowerScale : WeilWeightScale ℚ := @padicWeilWeightScale 2 ⟨Nat.prime_two⟩

@[scoped simp]
theorem twoPowerScale_qUnit_val : (twoPowerScale.qUnit : ℚ) = 2 := rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Local Weil-Deligne commutation relation `Φ ∘ N = q • (N ∘ Φ)`. -/
def IsFrobeniusMonodromyPair (S : WeilWeightScale K) (Φ N : V →ₗ[K] V) : Prop :=
  Φ.comp N = (S.qUnit : K) • (N.comp Φ)

private lemma IsFrobeniusMonodromyPair.apply_eq {S : WeilWeightScale K} {Φ N : V →ₗ[K] V}
    (hΦN : IsFrobeniusMonodromyPair S Φ N) (v : V) : Φ (N v) = (S.qUnit : K) • N (Φ v) :=
  LinearMap.congr_fun hΦN v

/-- Every Frobenius-monodromy pair `(Φ, N)` with `N ∘ N = 0` leaves `twoStepMonodromyFiltration`
invariant under `Φ`. -/
theorem IsFrobeniusMonodromyPair.twoStep_invariant {S : WeilWeightScale K} {Φ N : V →ₗ[K] V}
    (hΦN : IsFrobeniusMonodromyPair S Φ N) (hN2 : N.comp N = 0) (i : ℤ) :
    Submodule.map Φ ((twoStepMonodromyFiltration N hN2).step i) ≤
      (twoStepMonodromyFiltration N hN2).step i := by
  change Submodule.map Φ (twoStepFiltrationStep N i) ≤ twoStepFiltrationStep N i
  by_cases hi2 : i ≤ -2
  · rw [twoStepFiltrationStep_of_le_neg_two N hi2, Submodule.map_bot]
  · by_cases hi1 : i = -1
    · rw [hi1, twoStepFiltrationStep_neg_one]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨(S.qUnit : K) • Φ v, by rw [map_smul, ← hΦN.apply_eq v]⟩
    · by_cases hi0 : i = 0
      · rw [hi0, twoStepFiltrationStep_zero]
        rintro _ ⟨v, hv, rfl⟩
        have hzero : (S.qUnit : K) • N (Φ v) = 0 := by
          rw [← hΦN.apply_eq v, LinearMap.mem_ker.mp hv, map_zero]
        exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hzero).resolve_left S.qUnit.ne_zero)
      · rw [twoStepFiltrationStep_of_one_le N (by omega)]
        exact le_top

/-- Caraiani's Frobenius-monodromy eigenweight shift lemma: if `Φ v = α • v`,
`Φ (N v) = q • N (Φ v)`, and `N v ≠ 0`, then `N v` has eigenvalue `q * α` of weight `wt α + 2`. -/
theorem monodromy_shifts_eigenweight_by_two (S : WeilWeightScale K) (Φ N : V →ₗ[K] V)
    {v : V} {α : Kˣ} (hv : Φ v = (α : K) • v)
    (hΦN : Φ (N v) = (S.qUnit : K) • N (Φ v)) (hNv : N v ≠ 0) :
    Module.End.HasEigenvector Φ ((S.qUnit * α : Kˣ) : K) (N v) ∧
      S.wt (S.qUnit * α) = S.wt α + 2 := by
  have heig : Φ (N v) = ((S.qUnit * α : Kˣ) : K) • N v := by
    rw [hΦN, hv, map_smul, smul_smul]
    rfl
  refine ⟨⟨Module.End.mem_eigenspace_iff.mpr heig, hNv⟩, ?_⟩
  rw [S.wt_mul, S.wt_qUnit]
  ring

/-- The Frobenius Weil-weight `w` subspace of `V`, as the supremum of weight-`w` `Φ`-eigenspaces. -/
def weightSubspace (S : WeilWeightScale K) (Φ : V →ₗ[K] V) (w : ℤ) : Submodule K V :=
  ⨆ (α : Kˣ) (_ : S.wt α = w), Module.End.eigenspace Φ (α : K)

/-- Any `Φ`-eigenvector of eigenvalue `α : Kˣ` with `S.wt α = w` lies in `weightSubspace S Φ w`. -/
theorem mem_weightSubspace_of_eigenvector (S : WeilWeightScale K) (Φ : V →ₗ[K] V)
    {α : Kˣ} {w : ℤ} (hwt : S.wt α = w) {v : V} (hv : Φ v = (α : K) • v) :
    v ∈ weightSubspace S Φ w :=
  Submodule.mem_iSup_of_mem α
    (Submodule.mem_iSup_of_mem hwt (Module.End.mem_eigenspace_iff.mpr hv))

private lemma eq_zero_of_sum_eigenvectors_ne_eigenvalue :
    ∀ (n : ℕ) (Φ : V →ₗ[K] V) (u : V) (lam : K) (μ : Fin n → K) (x : Fin n → V),
      u = ∑ i : Fin n, x i → Φ u = lam • u →
      (∀ i : Fin n, Φ (x i) = μ i • x i) → (∀ i : Fin n, μ i ≠ lam) → u = 0
  | 0, _, u, _, _, _, hu, _, _, _ => by simpa using hu
  | n + 1, Φ, u, lam, μ, x, hu, hΦu, hx, hne => by
    let u' : V := (lam - μ 0) • u
    let x' : Fin n → V := fun i ↦ (μ i.succ - μ 0) • x i.succ
    have hu' : u' = ∑ i : Fin n, x' i := by
      have hcalc : Φ u - μ 0 • u = (lam - μ 0) • u := by rw [hΦu, sub_smul]
      dsimp only [u']
      rw [← hcalc, hu, Fin.sum_univ_succ, map_add, map_sum, smul_add, Finset.smul_sum]
      have hhead : Φ (x 0) - μ 0 • x 0 = 0 := by rw [hx 0, sub_self]
      have htail :
          (∑ i : Fin n, Φ (x i.succ)) - ∑ i : Fin n, μ 0 • x i.succ = ∑ i : Fin n, x' i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [x', hx i.succ, sub_smul]
      rw [add_sub_add_comm, hhead, zero_add, htail]
    have hΦu' : Φ u' = lam • u' := by
      dsimp only [u']
      rw [map_smul, hΦu, smul_comm]
    have hx' : ∀ i : Fin n, Φ (x' i) = μ i.succ • x' i := fun i ↦ by
      dsimp only [x']
      rw [map_smul, hx i.succ, smul_comm]
    exact (smul_eq_zero.mp (eq_zero_of_sum_eigenvectors_ne_eigenvalue n Φ u' lam
      (fun i ↦ μ i.succ) x' hu' hΦu' hx' (fun i ↦ hne i.succ))).resolve_left
      (sub_ne_zero.mpr (Ne.symm (hne 0)))

/-- Any `Φ`-eigenvector of weight `S.wt β ≠ w₁` inside `weightSubspace S Φ w₁` must vanish. -/
theorem eq_zero_of_mem_weightSubspace_of_wt_ne (S : WeilWeightScale K) (Φ : V →ₗ[K] V)
    {w₁ : ℤ} {β : Kˣ} (hne : w₁ ≠ S.wt β) {u : V}
    (hu : u ∈ weightSubspace S Φ w₁) (hΦu : Φ u = (β : K) • u) : u = 0 := by
  have hle : weightSubspace S Φ w₁ ≤
      Submodule.span K {x : V | ∃ α : Kˣ, S.wt α = w₁ ∧ Φ x = (α : K) • x} :=
    iSup_le fun α ↦ iSup_le fun hwt _ hx ↦
      Submodule.subset_span ⟨α, hwt, Module.End.mem_eigenspace_iff.mp hx⟩
  rcases Submodule.mem_span_set.mp (hle hu) with ⟨c, hsupp, rfl⟩
  classical
  let e := c.support.equivFin
  let x : Fin c.support.card → V := fun i ↦ c (e.symm i).1 • (e.symm i).1
  let μ : Fin c.support.card → K := fun i ↦ ((hsupp (e.symm i).2).choose : K)
  have hsum : (∑ v ∈ c.support, c v • v) = ∑ i : Fin c.support.card, x i :=
    Finset.sum_bij (fun v hv ↦ e ⟨v, hv⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext_iff.mp (e.injective heq))
      (fun i _ ↦ ⟨(e.symm i).1, (e.symm i).2, e.apply_symm_apply i⟩)
      (fun _ _ ↦ by
        dsimp only [x]
        rw [e.symm_apply_apply])
  have hx : ∀ i : Fin c.support.card, Φ (x i) = μ i • x i := fun i ↦
    calc
      Φ (x i) = c (e.symm i).1 • Φ (e.symm i).1 := map_smul Φ _ _
      _ = c (e.symm i).1 • (μ i • (e.symm i).1) :=
        congrArg (c (e.symm i).1 • ·) (hsupp (e.symm i).2).choose_spec.2
      _ = μ i • x i := smul_comm _ _ _
  have hμne : ∀ i : Fin c.support.card, μ i ≠ (β : K) := fun i hcon ↦
    hne ((hsupp (e.symm i).2).choose_spec.1.symm.trans (congrArg S.wt (Units.ext hcon)))
  exact eq_zero_of_sum_eigenvectors_ne_eigenvalue c.support.card Φ
    (∑ v ∈ c.support, c v • v) (β : K) μ x hsum hΦu hx hμne

/-- Purity forces zero monodromy when all Frobenius eigenweights equal `w`: if `V` is spanned by
`Φ`-eigenvectors of weight `w` and `Φ ∘ N = q • (N ∘ Φ)`, then `N = 0`. -/
theorem equal_eigenweights_force_zero_monodromy (S : WeilWeightScale K) {Φ N : V →ₗ[K] V}
    (w : ℤ) (hspan : weightSubspace S Φ w = ⊤) (hΦN : IsFrobeniusMonodromyPair S Φ N) :
    N = 0 := by
  have hker : weightSubspace S Φ w ≤ LinearMap.ker N :=
    iSup_le fun α ↦ iSup_le fun hwt v hv ↦ LinearMap.mem_ker.mpr <| by
      have hNv_eq : Φ (N v) = ((S.qUnit * α : Kˣ) : K) • N v := by
        rw [hΦN.apply_eq v, Module.End.mem_eigenspace_iff.mp hv, map_smul, smul_smul]
        rfl
      have hwt_ne : w ≠ S.wt (S.qUnit * α) := by
        rw [S.wt_mul, S.wt_qUnit, hwt]
        omega
      exact eq_zero_of_mem_weightSubspace_of_wt_ne S Φ hwt_ne (hspan.symm ▸ trivial) hNv_eq
  ext v
  exact LinearMap.mem_ker.mp (hker (hspan.symm ▸ trivial))

end WeilWeightsAndPurity

/-- Weight-`w` pure decomposition of `(Φ, N)` on `V` into generalized Steinberg Jordan strings
`⨁_b Sp(m_b)(α_b)` of positive length `blockLen b = m_b` and centered weights. -/
structure PureJordanDecomposition (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (S : WeilWeightScale K) (Φ N : V →ₗ[K] V) (w : ℤ) where
  /-- Number of indecomposable Jordan blocks in the decomposition. -/
  numBlocks : ℕ
  /-- Length `m_b ≥ 1` of the `b`-th Jordan block. -/
  blockLen : Fin numBlocks → ℕ
  /-- Positivity `0 < blockLen b` for every Jordan block. -/
  blockLen_pos : ∀ b : Fin numBlocks, 0 < blockLen b
  /-- Frobenius eigenvalue `α_b` on the cyclic top generator of block `b`. -/
  topEigenvalue : Fin numBlocks → Kˣ
  /-- Weight-`w` purity centering condition `wt α_b = w - (m_b - 1)`. -/
  topEigenvalue_wt : ∀ b : Fin numBlocks, S.wt (topEigenvalue b) = w - ((blockLen b : ℤ) - 1)
  /-- Linear isomorphism identifying the block-indexed coordinate model with `V`. -/
  basisEquiv : ((b : Fin numBlocks) → Fin (blockLen b) → K) ≃ₗ[K] V
  /-- Intertwining of `N` with `monodromyJordanShift K (blockLen b)` on each block. -/
  intertwine_monodromy :
    ∀ (f : (b : Fin numBlocks) → Fin (blockLen b) → K) (b : Fin numBlocks),
      basisEquiv.symm (N (basisEquiv f)) b = monodromyJordanShift K (blockLen b) (f b)
  /-- Intertwining of `Φ` with diagonal multiplication by `q ^ (m_b - 1 - j) * α_b`. -/
  intertwine_frobenius :
    ∀ (f : (b : Fin numBlocks) → Fin (blockLen b) → K) (b : Fin numBlocks)
      (j : Fin (blockLen b)),
      basisEquiv.symm (Φ (basisEquiv f)) b j =
        ((S.qUnit ^ (blockLen b - 1 - (j : ℕ)) * topEigenvalue b : Kˣ) : K) * f b j

section WeilWeightsAndPurity
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Frobenius eigenvalue `q ^ (m_b - 1 - j) * α_b` at block `b` and coordinate `j`. -/
def PureJordanDecomposition.coordEigenvalue {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ}
    (D : PureJordanDecomposition K V S Φ N w) (b : Fin D.numBlocks)
    (j : Fin (D.blockLen b)) : Kˣ :=
  S.qUnit ^ (D.blockLen b - 1 - (j : ℕ)) * D.topEigenvalue b

/-- Exact Weil weight `w + (m_b - 1) - 2 * j` of `D.coordEigenvalue b j`. -/
theorem PureJordanDecomposition.wt_coordEigenvalue {S : WeilWeightScale K} {Φ N : V →ₗ[K] V}
    {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) (b : Fin D.numBlocks)
    (j : Fin (D.blockLen b)) :
    S.wt (D.coordEigenvalue b j) = w + ((D.blockLen b : ℤ) - 1) - 2 * (j : ℤ) := by
  unfold PureJordanDecomposition.coordEigenvalue
  rw [S.wt_qUnit_pow_mul, D.topEigenvalue_wt b]
  have := j.2
  omega

/-- Iterating `N ^ k` in block coordinates applies `monodromyJordanShift` per block. -/
theorem PureJordanDecomposition.intertwine_monodromy_pow {S : WeilWeightScale K}
    {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) (k : ℕ)
    (f : (b : Fin D.numBlocks) → Fin (D.blockLen b) → K) (b : Fin D.numBlocks) :
    D.basisEquiv.symm ((N ^ k) (D.basisEquiv f)) b =
      (monodromyJordanShift K (D.blockLen b) ^ k) (f b) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hpow : (N ^ (k + 1)) (D.basisEquiv f) = N ((N ^ k) (D.basisEquiv f)) := by
      rw [pow_succ']
      rfl
    rw [hpow, (D.basisEquiv.apply_symm_apply ((N ^ k) (D.basisEquiv f))).symm,
      D.intertwine_monodromy, ih f, pow_succ']
    rfl

private def blockSingle {B : ℕ} {L : Fin B → ℕ} (b : Fin B) (j : Fin (L b)) (c : K) :
    (b' : Fin B) → Fin (L b') → K :=
  fun b' j' ↦ if hb : b' = b then if hb ▸ j' = j then c else 0 else 0

private lemma blockSingle_self {B : ℕ} {L : Fin B → ℕ} (b : Fin B) (j : Fin (L b)) (c : K) :
    blockSingle b j c b j = c := by simp [blockSingle]

private lemma blockSingle_of_ne {B : ℕ} {L : Fin B → ℕ} {b b' : Fin B}
    {j : Fin (L b)} {j' : Fin (L b')} (c : K)
    (hne : (⟨b', j'⟩ : (x : Fin B) × Fin (L x)) ≠ ⟨b, j⟩) : blockSingle b j c b' j' = 0 := by
  dsimp only [blockSingle]
  by_cases hb : b' = b
  · subst hb
    have hj : j' ≠ j := fun h ↦ hne (congrArg (Sigma.mk b') h)
    simp only [↓reduceDIte, hj, ↓reduceIte]
  · simp only [hb, ↓reduceDIte]

private lemma sum_blockSingle_eq {B : ℕ} {L : Fin B → ℕ} (f : (b : Fin B) → Fin (L b) → K) :
    (∑ p : (b : Fin B) × Fin (L b), blockSingle p.1 p.2 (f p.1 p.2)) = f := by
  ext b j
  rw [Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single (⟨b, j⟩ : (x : Fin B) × Fin (L x))]
  · exact blockSingle_self b j (f b j)
  · exact fun p _ hp ↦ blockSingle_of_ne (f p.1 p.2) hp.symm
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

private def sigmaSubtypeEquiv {α : Type*} {β : α → Type*} (P : (a : α) × β a → Prop) :
    {p : (a : α) × β a // P p} ≃ (a : α) × {b : β a // P ⟨a, b⟩} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finrank_coordSubmodule {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ}
    (D : PureJordanDecomposition K V S Φ N w) (U : Submodule K V)
    (P : (b : Fin D.numBlocks) × Fin (D.blockLen b) → Prop) [DecidablePred P]
    (hmem : ∀ v : V, v ∈ U ↔ ∀ (b : Fin D.numBlocks) (j : Fin (D.blockLen b)),
      ¬ P ⟨b, j⟩ → D.basisEquiv.symm v b j = 0) :
    Module.finrank K U = Fintype.card {p : (b : Fin D.numBlocks) × Fin (D.blockLen b) // P p} := by
  let Idx := {p : (b : Fin D.numBlocks) × Fin (D.blockLen b) // P p}
  let toFunLin : U →ₗ[K] (Idx → K) :=
    { toFun := fun x p ↦ D.basisEquiv.symm x.1 p.1.1 p.1.2
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let invFunRaw : (Idx → K) → V := fun g ↦
    D.basisEquiv (fun b j ↦ if h : P ⟨b, j⟩ then g ⟨⟨b, j⟩, h⟩ else 0)
  have hinv_mem : ∀ g : Idx → K, invFunRaw g ∈ U := fun g ↦ (hmem _).mpr fun b j hnot ↦ by
    dsimp only [invFunRaw]
    rw [D.basisEquiv.symm_apply_apply]
    simp only [hnot, ↓reduceDIte]
  let e : U ≃ₗ[K] (Idx → K) := LinearEquiv.ofBijective toFunLin ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · exact Module.finrank_eq_card_basis ((Pi.basisFun K Idx).map e.symm)
  · apply Subtype.ext
    apply D.basisEquiv.symm.injective
    ext b j
    by_cases h : P ⟨b, j⟩
    · exact congrFun hxy ⟨⟨b, j⟩, h⟩
    · rw [(hmem x.1).mp x.2 b j h, (hmem y.1).mp y.2 b j h]
  · refine ⟨⟨invFunRaw g, hinv_mem g⟩, funext fun ⟨⟨b, j⟩, h⟩ ↦ ?_⟩
    dsimp only [toFunLin, LinearMap.coe_mk, AddHom.coe_mk, invFunRaw]
    rw [D.basisEquiv.symm_apply_apply]
    simp only [h, ↓reduceDIte]

/-- Dimension of `weightSubspace S Φ u` equals the number of block coordinates of weight `u`. -/
theorem PureJordanDecomposition.finrank_weightSubspace {S : WeilWeightScale K}
    {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) (u : ℤ) :
    Module.finrank K (weightSubspace S Φ u) =
      Fintype.card {p : (b : Fin D.numBlocks) × Fin (D.blockLen b) //
        w + ((D.blockLen p.1 : ℤ) - 1) - 2 * (p.2 : ℤ) = u} := by
  classical
  refine finrank_coordSubmodule D (weightSubspace S Φ u)
    (fun p ↦ w + ((D.blockLen p.1 : ℤ) - 1) - 2 * (p.2 : ℤ) = u) fun v ↦ ⟨fun hv b₀ j₀ hne ↦ ?_,
      fun hcoord ↦ ?_⟩
  · have hwt_ne : S.wt (D.coordEigenvalue b₀ j₀) ≠ u := by rwa [D.wt_coordEigenvalue]
    let proj : V →ₗ[K] K :=
      { toFun := fun x ↦ D.basisEquiv.symm x b₀ j₀, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
    have hle : weightSubspace S Φ u ≤ LinearMap.ker proj :=
      iSup_le fun α ↦ iSup_le fun hwt x hx ↦ LinearMap.mem_ker.mpr <| by
        have h1 : proj (Φ x) = (α : K) * proj x := by
          rw [Module.End.mem_eigenspace_iff.mp hx, map_smul, smul_eq_mul]
        have h2 : proj (Φ x) = (D.coordEigenvalue b₀ j₀ : K) * proj x := by
          dsimp only [proj]
          conv_lhs => rw [(D.basisEquiv.apply_symm_apply x).symm]
          exact D.intertwine_frobenius (D.basisEquiv.symm x) b₀ j₀
        have hdiff : ((α : K) - (D.coordEigenvalue b₀ j₀ : K)) * proj x = 0 := by
          rw [sub_mul, ← h1, h2, sub_self]
        exact (mul_eq_zero.mp hdiff).resolve_left fun hzero ↦
          hwt_ne (Units.ext (sub_eq_zero.mp hzero) ▸ hwt)
    exact LinearMap.mem_ker.mp (hle hv)
  · rw [(D.basisEquiv.apply_symm_apply v).symm, ← sum_blockSingle_eq (D.basisEquiv.symm v), map_sum]
    refine Submodule.sum_mem _ fun ⟨b₀, j₀⟩ _ ↦ ?_
    by_cases hp : w + ((D.blockLen b₀ : ℤ) - 1) - 2 * (j₀ : ℤ) = u
    · have hp' : S.wt (D.coordEigenvalue b₀ j₀) = u := by rwa [D.wt_coordEigenvalue]
      refine mem_weightSubspace_of_eigenvector S Φ hp' (D.basisEquiv.symm.injective ?_)
      ext b j
      rw [D.intertwine_frobenius, map_smul, D.basisEquiv.symm_apply_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      change (D.coordEigenvalue b j : K) * blockSingle b₀ j₀ (D.basisEquiv.symm v b₀ j₀) b j =
        (D.coordEigenvalue b₀ j₀ : K) * blockSingle b₀ j₀ (D.basisEquiv.symm v b₀ j₀) b j
      by_cases hbj : (⟨b, j⟩ : (x : Fin D.numBlocks) × Fin (D.blockLen x)) = ⟨b₀, j₀⟩
      · cases hbj
        rfl
      · rw [blockSingle_of_ne _ hbj, mul_zero, mul_zero]
    · have hbs0 : blockSingle b₀ j₀ (D.basisEquiv.symm v b₀ j₀) = 0 := by
        ext b j
        by_cases hbj : (⟨b, j⟩ : (x : Fin D.numBlocks) × Fin (D.blockLen x)) = ⟨b₀, j₀⟩
        · cases hbj
          exact (blockSingle_self _ _ _).trans (hcoord _ _ hp)
        · exact blockSingle_of_ne _ hbj
      rw [hbs0, map_zero]
      exact zero_mem _

/-- Exact rank formula `finrank (range (N ^ k)) = ∑_b (blockLen b - k)`. -/
theorem PureJordanDecomposition.finrank_range_pow {S : WeilWeightScale K}
    {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) (k : ℕ) :
    Module.finrank K (LinearMap.range (N ^ k)) =
      ∑ b : Fin D.numBlocks, (D.blockLen b - k) := by
  classical
  have hmem : ∀ v : V, v ∈ LinearMap.range (N ^ k) ↔
      ∀ (b : Fin D.numBlocks) (i : Fin (D.blockLen b)),
        ¬ ((i : ℕ) + k < D.blockLen b) → D.basisEquiv.symm v b i = 0 := fun v ↦
    ⟨by
      rintro ⟨x, rfl⟩ b i hnot
      rw [(D.basisEquiv.apply_symm_apply x).symm, D.intertwine_monodromy_pow k _ b,
        monodromyJordanShift_pow_apply]
      simp only [hnot, ↓reduceDIte], fun hvanish ↦ by
      let pre : (b : Fin D.numBlocks) → Fin (D.blockLen b) → K := fun b j ↦
        if k ≤ (j : ℕ) then
          D.basisEquiv.symm v b ⟨(j : ℕ) - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        else 0
      refine ⟨D.basisEquiv pre, D.basisEquiv.symm.injective (funext fun b ↦ funext fun i ↦ ?_)⟩
      rw [D.intertwine_monodromy_pow k pre b, monodromyJordanShift_pow_apply]
      by_cases hik : (i : ℕ) + k < D.blockLen b
      · simp only [hik, ↓reduceDIte]
        have hle : k ≤ (i : ℕ) + k := by omega
        change (if k ≤ (i : ℕ) + k then _ else 0) = D.basisEquiv.symm v b i
        simp only [hle, ↓reduceIte]
        exact congrArg (D.basisEquiv.symm v b) (Fin.ext (Nat.add_sub_cancel _ _))
      · simp only [hik, ↓reduceDIte]
        exact (hvanish b i hik).symm⟩
  rw [finrank_coordSubmodule D (LinearMap.range (N ^ k))
    (fun p ↦ (p.2 : ℕ) + k < D.blockLen p.1) hmem,
    Fintype.card_congr (sigmaSubtypeEquiv _), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let eFin : {i : Fin (D.blockLen b) // (i : ℕ) + k < D.blockLen b} ≃ Fin (D.blockLen b - k) :=
    { toFun := fun i ↦ ⟨i.1.1, Nat.lt_sub_of_add_lt i.2⟩
      invFun := fun j ↦
        ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩, Nat.add_lt_of_lt_sub j.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [Fintype.card_congr eFin, Fintype.card_fin]

private lemma card_block_weight_indicator (m : ℕ) (w : ℤ) (r : ℕ) :
    Fintype.card {j : Fin m // w + ((m : ℤ) - 1) - 2 * (j : ℤ) = w + (r : ℤ)} =
      if r + 1 ≤ m ∧ (m - 1 - r) % 2 = 0 then 1 else 0 := by
  classical
  by_cases h : r + 1 ≤ m ∧ (m - 1 - r) % 2 = 0
  · simp only [h, and_self, ↓reduceIte]
    let j₀ : Fin m := ⟨(m - 1 - r) / 2, by omega⟩
    refine Fintype.card_eq_one_iff.mpr ⟨⟨j₀, by
      simp only [j₀]
      omega⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext (by
      simp only [j₀]
      omega))⟩
  · simp only [h, ↓reduceIte]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨j, hj⟩ ↦ ?_⟩
    have := j.2
    omega

private lemma indicator_step_two {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (if r + 1 ≤ m ∧ (m - 1 - r) % 2 = 0 then 1 else 0) =
      (if (r + 2) + 1 ≤ m ∧ (m - 1 - (r + 2)) % 2 = 0 then 1 else 0) +
        (if m = r + 1 then 1 else 0) := by
  by_cases h1 : r + 1 ≤ m ∧ (m - 1 - r) % 2 = 0
  · by_cases h2 : (r + 2) + 1 ≤ m ∧ (m - 1 - (r + 2)) % 2 = 0
    · have hne : m ≠ r + 1 := by omega
      simp only [h1, h2, hne, and_self, ↓reduceIte]
    · have heq : m = r + 1 := by omega
      have h2' : ¬ ((r + 2) + 1 ≤ r + 1 ∧ (r + 1 - 1 - (r + 2)) % 2 = 0) := by omega
      subst heq
      simp only [h1, h2', and_self, ↓reduceIte]
  · have h2 : ¬ ((r + 2) + 1 ≤ m ∧ (m - 1 - (r + 2)) % 2 = 0) := by omega
    have hne : m ≠ r + 1 := by omega
    simp only [h1, h2, hne, ↓reduceIte]

/-- Multiplicity difference `(w + r)` minus `(w + r + 2)` counts blocks of length `r + 1`. -/
theorem PureJordanDecomposition.finrank_weightSubspace_sub_step_two {S : WeilWeightScale K}
    {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) (r : ℕ) :
    Module.finrank K (weightSubspace S Φ (w + (r : ℤ))) -
        Module.finrank K (weightSubspace S Φ (w + (r : ℤ) + 2)) =
      Fintype.card {b : Fin D.numBlocks // D.blockLen b = r + 1} := by
  classical
  have hadd : ∀ t : ℕ, Module.finrank K (weightSubspace S Φ (w + (t : ℤ))) =
      ∑ b : Fin D.numBlocks,
        (if t + 1 ≤ D.blockLen b ∧ (D.blockLen b - 1 - t) % 2 = 0 then 1 else 0) := fun t ↦ by
    rw [D.finrank_weightSubspace, Fintype.card_congr (sigmaSubtypeEquiv _), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun b _ ↦ card_block_weight_indicator (D.blockLen b) w t
  have hidx : w + (r : ℤ) + 2 = w + ((r + 2 : ℕ) : ℤ) := by omega
  rw [hidx, hadd r, hadd (r + 2)]
  have hsplit : (∑ b : Fin D.numBlocks,
      (if r + 1 ≤ D.blockLen b ∧ (D.blockLen b - 1 - r) % 2 = 0 then 1 else 0)) =
      (∑ b : Fin D.numBlocks,
        (if (r + 2) + 1 ≤ D.blockLen b ∧ (D.blockLen b - 1 - (r + 2)) % 2 = 0 then 1 else 0)) +
      ∑ b : Fin D.numBlocks, (if D.blockLen b = r + 1 then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ indicator_step_two (D.blockLen_pos b) r
  rw [hsplit, Nat.add_sub_cancel_left, Fintype.card_subtype]
  simp

private lemma sum_sub_k_eq_sum_block_counts {B : ℕ} (L : Fin B → ℕ) (k M : ℕ)
    (hM : ∀ b : Fin B, L b < M) :
    (∑ b : Fin B, (L b - k)) =
      ∑ r ∈ Finset.range M, ((r + 1 - k) * Fintype.card {b : Fin B // L b = r + 1}) := by
  classical
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin B)), L b ∈ Finset.range (M + 1) := fun b _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (hM b))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ']
  have hzero : ∑ x ∈ Finset.filter (fun b : Fin B ↦ L b = 0) Finset.univ, (L x - k) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, Nat.zero_sub]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ x ∈ Finset.filter (fun b : Fin B ↦ L b = r + 1) Finset.univ, (L x - k) =
      ∑ _x ∈ Finset.filter (fun b : Fin B ↦ L b = r + 1) Finset.univ, (r + 1 - k) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_subtype]

/-- Caraiani's nearby-cycle monodromy reconstruction theorem: equal Frobenius weight multiplicities
on weight-`w` pure Jordan decompositions force identical block counts and `range (N ^ k)` ranks. -/
theorem caraiani_monodromy_rank_from_weights {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {Φ₂ N₂ : V₂ →ₗ[K] V₂} {w : ℤ}
    (D : PureJordanDecomposition K V S Φ N w) (D₂ : PureJordanDecomposition K V₂ S Φ₂ N₂ w)
    (hsame : ∀ u : ℤ,
      Module.finrank K (weightSubspace S Φ u) = Module.finrank K (weightSubspace S Φ₂ u)) :
    (∀ r : ℕ, Module.finrank K (weightSubspace S Φ (w + (r : ℤ))) -
        Module.finrank K (weightSubspace S Φ (w + (r : ℤ) + 2)) =
      Fintype.card {b : Fin D.numBlocks // D.blockLen b = r + 1}) ∧
    (∀ r : ℕ, Fintype.card {b : Fin D.numBlocks // D.blockLen b = r + 1} =
      Fintype.card {b : Fin D₂.numBlocks // D₂.blockLen b = r + 1}) ∧
    (∀ k : ℕ, Module.finrank K (LinearMap.range (N ^ k)) =
      Module.finrank K (LinearMap.range (N₂ ^ k))) := by
  have hcounts : ∀ r : ℕ, Fintype.card {b : Fin D.numBlocks // D.blockLen b = r + 1} =
      Fintype.card {b : Fin D₂.numBlocks // D₂.blockLen b = r + 1} := fun r ↦ by
    rw [← D.finrank_weightSubspace_sub_step_two r, ← D₂.finrank_weightSubspace_sub_step_two r,
      hsame (w + (r : ℤ)), hsame (w + (r : ℤ) + 2)]
  refine ⟨D.finrank_weightSubspace_sub_step_two, hcounts, fun k ↦ ?_⟩
  rw [D.finrank_range_pow k, D₂.finrank_range_pow k]
  let M := max (1 + ∑ b : Fin D.numBlocks, D.blockLen b)
    (1 + ∑ b : Fin D₂.numBlocks, D₂.blockLen b)
  have hM1 : ∀ b : Fin D.numBlocks, D.blockLen b < M := fun b ↦ by
    have hle := Finset.single_le_sum (f := D.blockLen) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hM2 : ∀ b : Fin D₂.numBlocks, D₂.blockLen b < M := fun b ↦ by
    have hle := Finset.single_le_sum (f := D₂.blockLen)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    exact lt_of_lt_of_le (by omega) (le_max_right _ _)
  rw [sum_sub_k_eq_sum_block_counts D.blockLen k M hM1,
      sum_sub_k_eq_sum_block_counts D₂.blockLen k M hM2]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hcounts r]

end WeilWeightsAndPurity

section SharpnessCounterexamples

/-- Induced Frobenius operator on `Gr^M_i` of a `Φ`-invariant `MonodromyFiltration`. -/
def gradedFrobenius {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {N : V →ₗ[K] V}
    (M : MonodromyFiltration K V N) (Φ : V →ₗ[K] V)
    (hΦ : ∀ i : ℤ, Submodule.map Φ (M.step i) ≤ M.step i) (i : ℤ) :
    (M.step i ⧸ Submodule.comap (M.step i).subtype (M.step (i - 1))) →ₗ[K]
      (M.step i ⧸ Submodule.comap (M.step i).subtype (M.step (i - 1))) :=
  Submodule.mapQ
    (Submodule.comap (M.step i).subtype (M.step (i - 1)))
    (Submodule.comap (M.step i).subtype (M.step (i - 1)))
    { toFun := fun x ↦ ⟨Φ x.1, hΦ i (Submodule.mem_map_of_mem x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c x.1) }
    (fun _ hx ↦ hΦ (i - 1) (Submodule.mem_map_of_mem hx))

/-- Weight-`w` monodromy purity of `(Φ, M)`: each `Gr^M_i` has Weil weight `w - i`. -/
def IsPureOfWeight {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : WeilWeightScale K) (Φ : V →ₗ[K] V) {N : V →ₗ[K] V} (M : MonodromyFiltration K V N)
    (hΦ : ∀ i : ℤ, Submodule.map Φ (M.step i) ≤ M.step i) (w : ℤ) : Prop :=
  ∀ i : ℤ, weightSubspace S (gradedFrobenius M Φ hΦ i) (w - i) = ⊤

/-- Every linear operator `Φ` preserves `zeroMonodromyFiltration K V`. -/
theorem zeroMonodromyFiltration_invariant {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Φ : V →ₗ[K] V) (i : ℤ) :
    Submodule.map Φ ((zeroMonodromyFiltration K V).step i) ≤
      (zeroMonodromyFiltration K V).step i := by
  change Submodule.map Φ (zeroFiltrationStep K V i) ≤ zeroFiltrationStep K V i
  by_cases hi : i < 0
  · rw [zeroFiltrationStep_of_neg hi, Submodule.map_bot]
  · rw [zeroFiltrationStep_of_nonneg (not_lt.mp hi)]
    exact le_top

/-- Concrete Steinberg Frobenius `Φ = diag(2, 1)` on `Fin 2 → ℚ`. -/
def steinbergFrobenius : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(2 : ℚ), 0], ![0, 1]])

private lemma steinbergFrobenius_apply (v : Fin 2 → ℚ) :
    steinbergFrobenius v = ![2 * v 0, v 1] := by
  ext i
  fin_cases i
  · simp [steinbergFrobenius, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  · simp [steinbergFrobenius, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Concrete Steinberg monodromy operator `N = ![![0, 1], ![0, 0]]` on `Fin 2 → ℚ`. -/
def steinbergMonodromyOperator : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(0 : ℚ), 1], ![0, 0]])

private lemma steinbergMonodromy_apply (v : Fin 2 → ℚ) :
    steinbergMonodromyOperator v = ![v 1, 0] := by
  ext i
  fin_cases i
  · simp [steinbergMonodromyOperator, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  · simp [steinbergMonodromyOperator, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- `steinbergMonodromyOperator` equals `monodromyJordanShift ℚ 2`, has `N^2 = 0`, and pairs. -/
theorem steinbergMonodromy_properties :
    steinbergMonodromyOperator = monodromyJordanShift ℚ 2 ∧
    steinbergMonodromyOperator.comp steinbergMonodromyOperator = 0 ∧
    IsFrobeniusMonodromyPair twoPowerScale steinbergFrobenius steinbergMonodromyOperator := by
  refine ⟨LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ by simp [steinbergMonodromy_apply],
    LinearMap.ext fun v ↦ ?_⟩
  · rw [steinbergMonodromy_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, twoPowerScale_qUnit_val,
      steinbergMonodromy_apply, steinbergFrobenius_apply]
    ext i
    fin_cases i
    · simp
    · simp

/-- Weight-`1` `PureJordanDecomposition` of `(steinbergFrobenius, steinbergMonodromyOperator)`. -/
noncomputable def steinbergPureJordanDecomposition :
    PureJordanDecomposition ℚ (Fin 2 → ℚ) twoPowerScale
      steinbergFrobenius steinbergMonodromyOperator 1 where
  numBlocks := 1
  blockLen _ := 2
  blockLen_pos _ := by decide
  topEigenvalue _ := 1
  topEigenvalue_wt _ := by
    rw [WeilWeightScale.wt_one]
    norm_num
  basisEquiv :=
    { toFun := fun f ↦ f 0, invFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl,
      left_inv := fun f ↦ funext fun b ↦ by
        fin_cases b
        rfl }
  intertwine_monodromy f b := by
    fin_cases b
    rw [steinbergMonodromy_properties.1]
    rfl
  intertwine_frobenius f b j := by
    fin_cases b
    change (steinbergFrobenius (f 0)) j = _
    rw [steinbergFrobenius_apply]
    fin_cases j
    · simp [twoPowerScale_qUnit_val]
    · simp

private lemma steinberg_range_and_ker (w : Fin 2 → ℚ) :
    (w ∈ LinearMap.range steinbergMonodromyOperator ↔ w 1 = 0) ∧
      (w ∈ LinearMap.ker steinbergMonodromyOperator ↔ w 1 = 0) := by
  refine ⟨⟨?_, fun hw ↦ ⟨![0, w 0], ?_⟩⟩, ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    rw [steinbergMonodromy_apply]
    rfl
  · rw [steinbergMonodromy_apply]
    ext j
    fin_cases j
    · rfl
    · exact hw.symm
  · have h0 := LinearMap.mem_ker.mp hw
    rw [steinbergMonodromy_apply] at h0
    exact congrFun h0 0
  · rw [LinearMap.mem_ker, steinbergMonodromy_apply, hw]
    ext j
    fin_cases j
    · rfl
    · rfl

private lemma steinberg_zero_graded_eig {v : Fin 2 → ℚ} {u : ℚˣ} (hv : v ≠ 0)
    (hΦ : steinbergFrobenius v = (u : ℚ) • v) :
    let M0 := zeroMonodromyFiltration ℚ (Fin 2 → ℚ)
    let P0 := Submodule.comap (M0.step 0).subtype (M0.step (0 - 1))
    let qv : M0.step 0 ⧸ P0 := Submodule.Quotient.mk ⟨v, by simp [M0, zeroMonodromyFiltration]⟩
    qv ≠ 0 ∧ gradedFrobenius M0 steinbergFrobenius
      (zeroMonodromyFiltration_invariant steinbergFrobenius) 0 qv = (u : ℚ) • qv := by
  let M0 := zeroMonodromyFiltration ℚ (Fin 2 → ℚ)
  let P0 := Submodule.comap (M0.step 0).subtype (M0.step (0 - 1))
  have hbot0 : M0.step (0 - 1) = ⊥ :=
    M0.step_eq_bot_of_le (by simp [M0, zeroMonodromyFiltration])
  refine ⟨fun hcon ↦ ?_, (Submodule.Quotient.eq P0).mpr ?_⟩
  · have hm : v ∈ M0.step (0 - 1) := (Submodule.Quotient.mk_eq_zero P0).mp hcon
    exact hv ((Submodule.mem_bot ℚ).mp (hbot0 ▸ hm))
  · change steinbergFrobenius v - (u : ℚ) • v ∈ M0.step (0 - 1)
    rw [hΦ, sub_self]
    exact zero_mem _

/-- Sharpness theorem for Steinberg eigenvalues `{2, 1}`: pairing `Φ = diag(2, 1)` with `N = 0`
violates purity for every `w`, whereas `N = ![![0, 1], ![0, 0]]` is pure of weight `1`. -/
theorem steinberg_eigenvalues_impure_with_zero_monodromy :
    IsFrobeniusMonodromyPair twoPowerScale steinbergFrobenius 0 ∧
    (∀ w : ℤ, ¬ IsPureOfWeight twoPowerScale steinbergFrobenius
      (zeroMonodromyFiltration ℚ (Fin 2 → ℚ))
      (zeroMonodromyFiltration_invariant steinbergFrobenius) w) ∧
    IsFrobeniusMonodromyPair twoPowerScale steinbergFrobenius steinbergMonodromyOperator ∧
    IsPureOfWeight twoPowerScale steinbergFrobenius
      (twoStepMonodromyFiltration steinbergMonodromyOperator steinbergMonodromy_properties.2.1)
      (steinbergMonodromy_properties.2.2.twoStep_invariant
        steinbergMonodromy_properties.2.1) 1 := by
  have himpure : ∀ w : ℤ, ¬ IsPureOfWeight twoPowerScale steinbergFrobenius
      (zeroMonodromyFiltration ℚ (Fin 2 → ℚ))
      (zeroMonodromyFiltration_invariant steinbergFrobenius) w := fun w hpure ↦ by
    let G0 := gradedFrobenius (zeroMonodromyFiltration ℚ (Fin 2 → ℚ)) steinbergFrobenius
      (zeroMonodromyFiltration_invariant steinbergFrobenius) 0
    have h0 : weightSubspace twoPowerScale G0 w = ⊤ := by simpa [G0] using hpure 0
    have he0 := steinberg_zero_graded_eig (v := ![1, 0]) (u := twoPowerScale.qUnit)
      (fun h ↦ one_ne_zero (congrFun h 0)) (by
        rw [steinbergFrobenius_apply, twoPowerScale_qUnit_val]
        ext j
        fin_cases j
        · norm_num
        · norm_num)
    have he1 := steinberg_zero_graded_eig (v := ![0, 1]) (u := 1)
      (fun h ↦ one_ne_zero (congrFun h 1)) (by
        rw [steinbergFrobenius_apply]
        ext j
        fin_cases j
        · norm_num
        · norm_num)
    by_cases hw2 : w = 2
    · subst hw2
      have hne1 : (2 : ℤ) ≠ twoPowerScale.wt 1 := by
        rw [WeilWeightScale.wt_one]
        omega
      exact he1.1 (eq_zero_of_mem_weightSubspace_of_wt_ne twoPowerScale G0 hne1
        (h0.symm ▸ trivial) he1.2)
    · have hne2 : w ≠ twoPowerScale.wt twoPowerScale.qUnit := by
        rw [twoPowerScale.wt_q]
        exact hw2
      exact he0.1 (eq_zero_of_mem_weightSubspace_of_wt_ne twoPowerScale G0 hne2
        (h0.symm ▸ trivial) he0.2)
  refine ⟨LinearMap.ext fun _ ↦ by simp, himpure, steinbergMonodromy_properties.2.2, fun i ↦ ?_⟩
  let M := twoStepMonodromyFiltration steinbergMonodromyOperator steinbergMonodromy_properties.2.1
  let Pi_sub := Submodule.comap (M.step i).subtype (M.step (i - 1))
  apply top_unique
  intro q _
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  by_cases hi_neg1 : i = -1
  · subst hi_neg1
    have hwt2 : twoPowerScale.wt twoPowerScale.qUnit = 1 - (-1 : ℤ) := by
      rw [twoPowerScale.wt_q]
      norm_num
    refine mem_weightSubspace_of_eigenvector twoPowerScale _ hwt2
      ((Submodule.Quotient.eq Pi_sub).mpr ?_)
    change steinbergFrobenius x.1 - (twoPowerScale.qUnit : ℚ) • x.1 ∈ M.step (-1 - 1)
    rw [twoPowerScale_qUnit_val]
    have hx_mem : x.1 1 = 0 := (steinberg_range_and_ker x.1).1.mp
      (twoStepFiltrationStep_neg_one steinbergMonodromyOperator ▸ x.2)
    have hdiff : steinbergFrobenius x.1 - (2 : ℚ) • x.1 = 0 := by
      rw [steinbergFrobenius_apply]
      ext j
      fin_cases j
      · simp
      · simp [hx_mem]
    exact hdiff.symm ▸ zero_mem _
  · by_cases hi1 : i = 1
    · subst hi1
      have hwt1 : twoPowerScale.wt (1 : ℚˣ) = 1 - (1 : ℤ) := by
        rw [WeilWeightScale.wt_one]
        norm_num
      refine mem_weightSubspace_of_eigenvector twoPowerScale _ hwt1
        ((Submodule.Quotient.eq Pi_sub).mpr ?_)
      change steinbergFrobenius x.1 - (1 : ℚ) • x.1 ∈
        twoStepFiltrationStep steinbergMonodromyOperator (1 - 1)
      have h1m1 : (1 : ℤ) - 1 = 0 := by norm_num
      rw [h1m1, twoStepFiltrationStep_zero, (steinberg_range_and_ker _).2,
        Pi.sub_apply, steinbergFrobenius_apply]
      simp
    · have hzero_q : (Submodule.Quotient.mk x : M.step i ⧸ Pi_sub) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        change x.1 ∈ twoStepFiltrationStep steinbergMonodromyOperator (i - 1)
        by_cases hi2 : i ≤ -2
        · have hx0 : x.1 = 0 := (Submodule.mem_bot ℚ).mp
            (twoStepFiltrationStep_of_le_neg_two steinbergMonodromyOperator hi2 ▸ x.2)
          exact hx0.symm ▸ zero_mem _
        · by_cases hi0 : i = 0
          · subst hi0
            have h0m1 : (0 : ℤ) - 1 = -1 := by norm_num
            rw [h0m1, twoStepFiltrationStep_neg_one, (steinberg_range_and_ker _).1]
            exact (steinberg_range_and_ker x.1).2.mp
              (twoStepFiltrationStep_zero steinbergMonodromyOperator ▸ x.2)
          · rw [twoStepFiltrationStep_of_one_le steinbergMonodromyOperator (by omega)]
            trivial
      exact hzero_q.symm ▸ zero_mem _

/-- Shifting any ascending filtration step by `+1` (`step' i = step (i + 1)`). -/
def shiftedFiltrationStep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (step : ℤ → Submodule K V) (i : ℤ) : Submodule K V := step (i + 1)

/-- Shifting `step` by `+1` preserves the monodromy `(-2)`-shift law. -/
theorem shiftedFiltrationStep_map_shift {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : V →ₗ[K] V} {step : ℤ → Submodule K V}
    (hshift : ∀ i : ℤ, Submodule.map N (step i) ≤ step (i - 2)) (i : ℤ) :
    Submodule.map N (shiftedFiltrationStep step i) ≤ shiftedFiltrationStep step (i - 2) := by
  unfold shiftedFiltrationStep
  have hidx : i + 1 - 2 = i - 2 + 1 := by ring
  rw [← hidx]
  exact hshift (i + 1)

/-- Sharpness of centering in Hard Lefschetz: shifting `step` by `+1` preserves monotonicity and
`N(M'_i) ≤ M'_{i - 2}`, yet breaks `Function.Bijective` at `k = 1` (`dim Gr'_1 ≠ dim Gr'_{-1}`). -/
theorem non_centered_filtration_fails_hard_lefschetz :
    let M := zeroMonodromyFiltration ℚ (Fin 2 → ℚ)
    let step' := shiftedFiltrationStep M.step
    let hshift' := shiftedFiltrationStep_map_shift M.map_shift
    Monotone step' ∧
    Module.finrank ℚ
        (step' (1 : ℤ) ⧸ Submodule.comap (step' (1 : ℤ)).subtype (step' ((1 : ℤ) - 1))) = 0 ∧
    0 < Module.finrank ℚ
        (step' (-(1 : ℤ)) ⧸
          Submodule.comap (step' (-(1 : ℤ))).subtype (step' (-(1 : ℤ) - 1))) ∧
    ¬ Function.Bijective (filtrationGradedPow 0 step' hshift' 1) := by
  intro M step' hshift'
  have hdom_sub : Subsingleton
      (step' (1 : ℤ) ⧸ Submodule.comap (step' (1 : ℤ)).subtype (step' ((1 : ℤ) - 1))) :=
    ⟨fun a b ↦ by
      rcases Submodule.Quotient.mk_surjective _ a with ⟨xa, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨xb, rfl⟩
      rw [Submodule.Quotient.eq]
      change (xa - xb).1 ∈ zeroFiltrationStep ℚ (Fin 2 → ℚ) ((1 : ℤ) - 1 + 1)
      rw [zeroFiltrationStep_of_nonneg (by omega)]
      trivial⟩
  have hw : (![1, 0] : Fin 2 → ℚ) ∈ step' (-(1 : ℤ)) := by
    change (![1, 0] : Fin 2 → ℚ) ∈ zeroFiltrationStep ℚ (Fin 2 → ℚ) (-1 + 1)
    rw [zeroFiltrationStep_of_nonneg (by omega)]
    trivial
  let P_neg1 := Submodule.comap (step' (-(1 : ℤ))).subtype (step' (-(1 : ℤ) - 1))
  let q_nz : step' (-(1 : ℤ)) ⧸ P_neg1 := Submodule.Quotient.mk ⟨![1, 0], hw⟩
  have hq_nz : q_nz ≠ 0 := fun hcon ↦ by
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ zeroFiltrationStep ℚ (Fin 2 → ℚ) (-(1 : ℤ) - 1 + 1) :=
      (Submodule.Quotient.mk_eq_zero P_neg1).mp hcon
    rw [zeroFiltrationStep_of_neg (by omega)] at hmem
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).mp hmem) 0)
  have hcod_nontriv : Nontrivial (step' (-(1 : ℤ)) ⧸ P_neg1) := ⟨⟨q_nz, 0, hq_nz⟩⟩
  refine ⟨fun _ _ hij ↦ M.step_mono (by omega), Module.finrank_zero_of_subsingleton,
    Module.finrank_pos, fun hbij ↦ ?_⟩
  rcases hbij.2 q_nz with ⟨x, hx⟩
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact hq_nz hx.symm

end SharpnessCounterexamples

/-- Concrete rank-two monodromy filtration on `Fin 2 → ℚ` for `steinbergMonodromyOperator`. -/
def ratSteinbergTwoFiltration :
    MonodromyFiltration ℚ (Fin 2 → ℚ) steinbergMonodromyOperator :=
  twoStepMonodromyFiltration steinbergMonodromyOperator steinbergMonodromy_properties.2.1

/-- Concrete rank-three Jordan-chain monodromy filtration on `Fin 3 → ℚ`. -/
def ratJordanThreeFiltration :
    MonodromyFiltration ℚ (Fin 3 → ℚ) (monodromyJordanShift ℚ 3) :=
  jordanChainMonodromyFiltration ℚ 3

/-- Concrete `3`-adic Weil weight scale on `ℚ` with `qUnit = 3` and `wt(3) = 2`. -/
noncomputable def threePowerScale : WeilWeightScale ℚ :=
  @padicWeilWeightScale 3 ⟨by decide⟩

/-- Concrete rank-three weight-`0` unramified `PureJordanDecomposition` on `Fin 3 → ℚ`. -/
noncomputable def unramifiedThreePureDecomposition :
    PureJordanDecomposition ℚ (Fin 3 → ℚ) twoPowerScale LinearMap.id 0 0 where
  numBlocks := 3
  blockLen _ := 1
  blockLen_pos _ := by decide
  topEigenvalue _ := 1
  topEigenvalue_wt _ := WeilWeightScale.wt_one twoPowerScale
  basisEquiv :=
    { toFun := fun f i ↦ f i 0
      invFun := fun v b _ ↦ v b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun _ ↦ funext fun j ↦ Subsingleton.elim j 0 ▸ rfl
      right_inv := fun _ ↦ rfl }
  intertwine_monodromy _ _ := funext fun j ↦ Subsingleton.elim j 0 ▸ rfl
  intertwine_frobenius f b j := by simp [Subsingleton.elim j 0]

end GaloisRepresentations.CaraianiWeightPurity
