module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.NewtonEndpoint
public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration

/-!
# Filtered $(\varphi, N)$-Modules, Tensor Products, and Weak Admissibility

This module defines Fontaine's category of filtered $(\varphi, N)$-modules over
$(p, K_0, \sigma, K)$ together with $(\varphi, N)$-stable subobjects and weak admissibility,
constructs tensor products of finite-dimensional filtered $(\varphi, N)$-modules, and proves
closure of weak admissibility under strict short exact extensions.

## Main declarations

* `FilteredPhiNModule`, `FilteredPhiNModule.newtonEndpoint`, `FilteredPhiNModule.hodgeEndpoint`:
  filtered $(\varphi, N)$-modules and their Newton and Hodge endpoints.
* `FilteredPhiNModule.IsPhiNStable`, `FilteredPhiNModule.map_frobenius_eq_self`,
  `FilteredPhiNModule.restrictFrobenius`, `FilteredPhiNModule.subobject`: $(\varphi, N)$-stable
  subspaces and induced filtered $(\varphi, N)$-subobjects.
* `FilteredPhiNModule.IsWeaklyAdmissible`, `FilteredPhiNModule.isWeaklyAdmissible_iff`:
  Fontaine's weak admissibility predicate.
* `FilteredPhiNModule.tensorProduct`, `FilteredPhiNModule.newtonEndpoint_tensorProduct`,
  `FilteredPhiNModule.hodgeEndpoint_tensorProduct`: tensor product of finite-dimensional filtered
  $(\varphi, N)$-modules and its Newton and Hodge endpoint formulas.
* `FilteredPhiNModule.isWeaklyAdmissible_of_strict_exact`: closure of weak admissibility under
  strict short exact extensions.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Filtered $(\varphi, N)$-modules, subobjects, and weak admissibility -/

/-- A **filtered $(\varphi, N)$-module** over $(p, K_0, \sigma, K)$ on a $K_0$-vector space $D$,
consisting of a $\sigma$-semilinear Frobenius bijection $\varphi : D \simeq_\sigma D$, a nilpotent
$K_0$-linear monodromy endomorphism $N : D \to D$ satisfying $N(\varphi(x)) = p\,\varphi(N(x))$, and
an exhaustive separated decreasing $K$-filtration on the scalar extension $K \otimes_{K_0} D$. -/
@[ext]
structure FilteredPhiNModule (p : ℕ) (K₀ : Type*) [Field K₀] (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (D : Type*) [AddCommGroup D] [Module K₀ D] where
  /-- The $\sigma$-semilinear Frobenius bijection $\varphi : D \simeq_\sigma D$. -/
  frobenius : D ≃ₛₗ[σ.toRingHom] D
  /-- The $K_0$-linear monodromy endomorphism $N : D \to D$. -/
  monodromy : D →ₗ[K₀] D
  /-- The Hodge $K$-filtration $\mathrm{Fil}^\bullet(K \otimes_{K_0} D)$ on $K \otimes_{K_0} D$. -/
  filtration : ℤ → Submodule K (K ⊗[K₀] D)
  /-- Nilpotency of the monodromy endomorphism $N$. -/
  monodromy_nilpotent : IsNilpotent monodromy
  /-- The Frobenius–monodromy commutation law $N(\varphi(x)) = p \cdot \varphi(N(x))$. -/
  monodromy_frobenius : ∀ x : D, monodromy (frobenius x) = (p : K₀) • frobenius (monodromy x)
  /-- Exhaustiveness, separatedness, and antitonicity of the Hodge $K$-filtration. -/
  filtration_exhaustiveSeparatedDecreasing : Submodule.IsExhaustiveSeparatedDecreasing filtration

namespace FilteredPhiNModule

section BasicAPI
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- The Newton endpoint $t_{N, v}(\underline{D}) = t_{N, v}(\varphi) \in \mathbb{Z}$ of a
finite-dimensional filtered $(\varphi, N)$-module relative to $v$. -/
noncomputable def newtonEndpoint [FiniteDimensional K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) : ℤ :=
  M.frobenius.newtonEndpoint v

/-- Unfolded definition of `FilteredPhiNModule.newtonEndpoint`. -/
theorem newtonEndpoint_def [FiniteDimensional K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.newtonEndpoint v = M.frobenius.newtonEndpoint v := rfl

/-- The Hodge endpoint $t_H(\underline{D}) = t_H(\mathrm{Fil}^\bullet D_K) \in \mathbb{Z}$ of a
filtered $(\varphi, N)$-module. -/
noncomputable def hodgeEndpoint (M : FilteredPhiNModule p K₀ σ K D) : ℤ :=
  Submodule.hodgeEndpoint M.filtration

/-- Unfolded definition of `FilteredPhiNModule.hodgeEndpoint`. -/
theorem hodgeEndpoint_def (M : FilteredPhiNModule p K₀ σ K D) :
    M.hodgeEndpoint = Submodule.hodgeEndpoint M.filtration := rfl

/-- A $K_0$-subspace $D' \le D$ is $(\varphi, N)$-**stable** in $M$ if $\varphi(D') \subseteq D'$
and $N(D') \subseteq D'$. -/
def IsPhiNStable (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D) : Prop :=
  (∀ x ∈ D', M.frobenius x ∈ D') ∧ (∀ x ∈ D', M.monodromy x ∈ D')

/-- Unfolded definition of `FilteredPhiNModule.IsPhiNStable`. -/
theorem isPhiNStable_def (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D) :
    M.IsPhiNStable D' = ((∀ x ∈ D', M.frobenius x ∈ D') ∧ (∀ x ∈ D', M.monodromy x ∈ D')) := rfl

/-- Equivalence characterization of `FilteredPhiNModule.IsPhiNStable`. -/
@[simp, grind =]
theorem isPhiNStable_iff {M : FilteredPhiNModule p K₀ σ K D} {D' : Submodule K₀ D} :
    M.IsPhiNStable D' ↔ (∀ x ∈ D', M.frobenius x ∈ D') ∧ (∀ x ∈ D', M.monodromy x ∈ D') :=
  Iff.rfl

/-- The zero subspace $\bot \le D$ is $(\varphi, N)$-stable. -/
theorem isPhiNStable_bot (M : FilteredPhiNModule p K₀ σ K D) :
    M.IsPhiNStable ⊥ := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The full space $\top \le D$ is $(\varphi, N)$-stable. -/
theorem isPhiNStable_top (M : FilteredPhiNModule p K₀ σ K D) :
    M.IsPhiNStable ⊤ :=
  ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

private lemma injective_baseChange_of_injective {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂]
    {f : E₁ →ₗ[K₀] E₂} (hf : Function.Injective f) :
    Function.Injective (f.baseChange K) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hcomp : (r.baseChange K).comp (f.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

section FiniteDimensional
variable [FiniteDimensional K₀ D]

/-- On a finite-dimensional $K_0$-vector space $D$, injectivity of $\varphi$ and equality of finite
$K_0$-dimensions force $\varphi(D') = D'$ for every $(\varphi, N)$-stable subspace $D' \le D$. -/
theorem map_frobenius_eq_self (M : FilteredPhiNModule p K₀ σ K D) {D' : Submodule K₀ D}
    (hD' : M.IsPhiNStable D') :
    D'.map M.frobenius.toLinearMap = D' := by
  have hle : D'.map M.frobenius.toLinearMap ≤ D' := Submodule.map_le_iff_le_comap.mpr hD'.1
  have hfr : Module.finrank K₀ D' = Module.finrank K₀ ↥(D'.map M.frobenius.toLinearMap) :=
    (M.frobenius.submoduleMap D').finrank_eqₛₗ
  exact Submodule.eq_of_le_of_finrank_eq hle hfr.symm

/-- Restriction of the $\sigma$-semilinear Frobenius bijection $\varphi$ to a $(\varphi, N)$-stable
subspace $D' \le D$. -/
noncomputable def restrictFrobenius (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') : D' ≃ₛₗ[σ.toRingHom] D' :=
  (M.frobenius.submoduleMap D').trans (LinearEquiv.ofEq _ _ (M.map_frobenius_eq_self hD'))

/-- Coercion of `M.restrictFrobenius D' hD' x` to $D$ agrees with `M.frobenius x`. -/
@[simp, grind =]
theorem coe_restrictFrobenius (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') (x : D') :
    (M.restrictFrobenius D' hD' x : D) = M.frobenius x := rfl

/-- The induced filtered $(\varphi, N)$-module structure on a $(\varphi, N)$-stable subspace
$D' \le D$, equipped with $\varphi|_{D'}$, $N|_{D'}$, and the pullback filtration along
$\mathrm{id}_K \otimes \iota_{D'} : K \otimes_{K_0} D' \to K \otimes_{K_0} D$. -/
noncomputable def subobject (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') : FilteredPhiNModule p K₀ σ K D' where
  frobenius := M.restrictFrobenius D' hD'
  monodromy := M.monodromy.restrict hD'.2
  filtration := Submodule.pullbackZFiltration (D'.subtype.baseChange K) M.filtration
  monodromy_nilpotent := by
    obtain ⟨m, hm⟩ := M.monodromy_nilpotent
    refine ⟨m, ?_⟩
    have hpow : ∀ k : ℕ, ∀ x : D', ((M.monodromy.restrict hD'.2 ^ k) x : D) =
        (M.monodromy ^ k) x := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg M.monodromy (ih x)
    ext x
    change ((M.monodromy.restrict hD'.2 ^ m) x : D) = 0
    rw [hpow m x, hm, LinearMap.zero_apply]
  monodromy_frobenius x := Subtype.ext (M.monodromy_frobenius x.1)
  filtration_exhaustiveSeparatedDecreasing := by
    exact M.filtration_exhaustiveSeparatedDecreasing.pullback_of_injective
      (injective_baseChange_of_injective (K := K) D'.injective_subtype)

/-- The Frobenius bijection on `M.subobject D' hD'` is `M.restrictFrobenius D' hD'`. -/
@[simp]
theorem subobject_frobenius (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') :
    (M.subobject D' hD').frobenius = M.restrictFrobenius D' hD' := rfl

/-- The Hodge filtration on `M.subobject D' hD'` is the pullback of `M.filtration` along
$\mathrm{id}_K \otimes \iota_{D'}$. -/
@[simp]
theorem subobject_filtration (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') :
    (M.subobject D' hD').filtration =
      Submodule.pullbackZFiltration (D'.subtype.baseChange K) M.filtration := rfl

/-- A finite-dimensional filtered $(\varphi, N)$-module $\underline{D}$ is **weakly admissible**
relative to $v$ if $t_{N, v}(\underline{D}) = t_H(\underline{D})$ and
$t_H(\underline{D}') \le t_{N, v}(\underline{D}')$ for every $(\varphi, N)$-stable $K_0$-subspace
$D' \le D$. -/
def IsWeaklyAdmissible (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  M.newtonEndpoint v = M.hodgeEndpoint ∧
    ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      (M.subobject D' hD').hodgeEndpoint ≤ (M.subobject D' hD').newtonEndpoint v

/-- Unfolded definition of `FilteredPhiNModule.IsWeaklyAdmissible`. -/
theorem isWeaklyAdmissible_def (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) :
    M.IsWeaklyAdmissible v =
      (M.newtonEndpoint v = M.hodgeEndpoint ∧
        ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
          (M.subobject D' hD').hodgeEndpoint ≤ (M.subobject D' hD').newtonEndpoint v) := rfl

/-- Equivalence characterization of `FilteredPhiNModule.IsWeaklyAdmissible`. -/
@[simp, grind =]
theorem isWeaklyAdmissible_iff {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} :
    M.IsWeaklyAdmissible v ↔
      M.newtonEndpoint v = M.hodgeEndpoint ∧
        ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
          (M.subobject D' hD').hodgeEndpoint ≤ (M.subobject D' hD').newtonEndpoint v := Iff.rfl

end FiniteDimensional

end BasicAPI

/-! ### 2. Tensor products and closure of weak admissibility under strict exact extensions -/

section TensorProduct
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
  [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]

/-- The **tensor product** $\underline{D}_1 \otimes \underline{D}_2$ of two finite-dimensional
filtered $(\varphi, N)$-modules over $(p, K_0, \sigma, K)$, equipped with
$\varphi_1 \otimes \varphi_2$, the derivation monodromy
$N_1 \otimes \mathrm{id}_{D_2} + \mathrm{id}_{D_1} \otimes N_2$, and the Cauchy tensor filtration
pulled back along $K \otimes_{K_0} (D_1 \otimes_{K_0} D_2) \simeq_K (K \otimes_{K_0} D_1) \otimes_K
(K \otimes_{K_0} D_2)$. -/
noncomputable def tensorProduct (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    FilteredPhiNModule p K₀ σ K (D₁ ⊗[K₀] D₂) where
  frobenius := LinearEquiv.semilinearTensorCongr M₁.frobenius M₂.frobenius
  monodromy := M₁.monodromy.rTensor D₂ + M₂.monodromy.lTensor D₁
  filtration := Submodule.pullbackZFiltration
    (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D₁ D₂).toLinearMap
    (Submodule.cauchyTensorZFiltration M₁.filtration M₂.filtration)
  monodromy_nilpotent := by
    have hcomm : Commute (M₁.monodromy.rTensor D₂) (M₂.monodromy.lTensor D₁) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hrpow : ∀ k : ℕ, (M₁.monodromy.rTensor D₂) ^ k = (M₁.monodromy ^ k).rTensor D₂ :=
      fun k ↦ by
        induction k with
        | zero => exact (LinearMap.rTensor_id (R := K₀) (M := D₂) (N := D₁)).symm
        | succ k ih =>
          rw [pow_succ', pow_succ', ih]
          exact (LinearMap.rTensor_comp D₂ M₁.monodromy (M₁.monodromy ^ k)).symm
    have hlpow : ∀ k : ℕ, (M₂.monodromy.lTensor D₁) ^ k = (M₂.monodromy ^ k).lTensor D₁ :=
      fun k ↦ by
        induction k with
        | zero => exact (LinearMap.lTensor_id (R := K₀) (M := D₁) (N := D₂)).symm
        | succ k ih =>
          rw [pow_succ', pow_succ', ih]
          exact (LinearMap.lTensor_comp D₁ M₂.monodromy (M₂.monodromy ^ k)).symm
    obtain ⟨m₁, hm₁⟩ := M₁.monodromy_nilpotent
    obtain ⟨m₂, hm₂⟩ := M₂.monodromy_nilpotent
    have h1 : (M₁.monodromy.rTensor D₂) ^ m₁ = 0 := by rw [hrpow, hm₁, LinearMap.rTensor_zero]
    have h2 : (M₂.monodromy.lTensor D₁) ^ m₂ = 0 := by rw [hlpow, hm₂, LinearMap.lTensor_zero]
    exact hcomm.isNilpotent_add ⟨m₁, h1⟩ ⟨m₂, h2⟩
  monodromy_frobenius z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearEquiv.semilinearTensorCongr_tmul, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, M₁.monodromy_frobenius x,
        M₂.monodromy_frobenius y, TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add,
        smul_add]
    | add u v ihu ihv =>
      simp only [map_add, ihu, ihv, smul_add]
  filtration_exhaustiveSeparatedDecreasing :=
    (M₁.filtration_exhaustiveSeparatedDecreasing.cauchyTensorZFiltration
      M₂.filtration_exhaustiveSeparatedDecreasing).pullback_linearEquiv
      (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D₁ D₂)

/-- The Frobenius bijection on `M₁.tensorProduct M₂` is `M₁.frobenius ⊗ M₂.frobenius`. -/
@[simp]
theorem tensorProduct_frobenius (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (M₁.tensorProduct M₂).frobenius =
      LinearEquiv.semilinearTensorCongr M₁.frobenius M₂.frobenius := rfl

/-- The Hodge filtration on `M₁.tensorProduct M₂` is the pullback of the Cauchy tensor filtration
along the base-change distributivity equivalence. -/
@[simp]
theorem tensorProduct_filtration (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (M₁.tensorProduct M₂).filtration =
      Submodule.pullbackZFiltration
        (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D₁ D₂).toLinearMap
        (Submodule.cauchyTensorZFiltration M₁.filtration M₂.filtration) := rfl

/-- Newton endpoint formula for `M₁.tensorProduct M₂` under a $\sigma$-invariant valuation $v$. -/
theorem newtonEndpoint_tensorProduct (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) :
    (M₁.tensorProduct M₂).newtonEndpoint v =
      (Module.finrank K₀ D₂ : ℤ) * M₁.newtonEndpoint v +
        (Module.finrank K₀ D₁ : ℤ) * M₂.newtonEndpoint v :=
  LinearEquiv.newtonEndpoint_semilinearTensorCongr hv M₁.frobenius M₂.frobenius

/-- Hodge endpoint formula for `M₁.tensorProduct M₂`. -/
theorem hodgeEndpoint_tensorProduct (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (M₁.tensorProduct M₂).hodgeEndpoint =
      (Module.finrank K₀ D₂ : ℤ) * M₁.hodgeEndpoint +
        (Module.finrank K₀ D₁ : ℤ) * M₂.hodgeEndpoint := by
  have hpull :=
    @Submodule.hodgeEndpoint_pullback_linearEquiv K
      ((K ⊗[K₀] D₁) ⊗[K] (K ⊗[K₀] D₂))
      (K ⊗[K₀] (D₁ ⊗[K₀] D₂))
      _ _ _ _ _
      (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D₁ D₂)
      (Submodule.cauchyTensorZFiltration M₁.filtration M₂.filtration)
  have hcauchy :=
    Submodule.hodgeEndpoint_cauchyTensorZFiltration M₁.filtration_exhaustiveSeparatedDecreasing
      M₂.filtration_exhaustiveSeparatedDecreasing
  rw [hodgeEndpoint_def, tensorProduct_filtration, hpull, hcauchy,
    Module.finrank_baseChange, Module.finrank_baseChange, hodgeEndpoint_def, hodgeEndpoint_def]

end TensorProduct

section StrictExactExtension
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D₁ D D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
  [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
  [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]

/-- **Closure of weak admissibility under strict short exact extensions**: given a short exact
sequence $0 \to D_1 \xrightarrow{\iota} D \xrightarrow{\pi} D_2 \to 0$ of finite-dimensional
filtered $(\varphi, N)$-modules intertwining $(\varphi_1, \varphi, \varphi_2)$ and $(N_1, N, N_2)$
whose scalar extension to $K$ is strict on Hodge filtrations, if $M_1$ and $M_2$ are weakly
admissible relative to a $\sigma$-invariant valuation $v$, then $M$ is weakly admissible relative
to $v$. -/
theorem isWeaklyAdmissible_of_strict_exact {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M : FilteredPhiNModule p K₀ σ K D}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hιφ : ∀ x, M.frobenius (ι x) = ι (M₁.frobenius x))
    (hπφ : ∀ x, π (M.frobenius x) = M₂.frobenius (π x))
    (hιN : ∀ x, M.monodromy (ι x) = ι (M₁.monodromy x))
    (hπN : ∀ x, π (M.monodromy x) = M₂.monodromy (π x))
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i)
    (hM₁ : M₁.IsWeaklyAdmissible v) (hM₂ : M₂.IsWeaklyAdmissible v) :
    M.IsWeaklyAdmissible v := by
  have hιK : Function.Injective (ι.baseChange K) := injective_baseChange_of_injective (K := K) hι
  have hπK : Function.Surjective (π.baseChange K) := LinearMap.lTensor_surjective K hπ
  have hexK : Function.Exact (ι.baseChange K) (π.baseChange K) := lTensor_exact K hex hπ
  have hN_add : M.newtonEndpoint v = M₁.newtonEndpoint v + M₂.newtonEndpoint v :=
    LinearEquiv.newtonEndpoint_eq_add_of_exact hv hι hπ hex hιφ hπφ
  have hH_add : M.hodgeEndpoint = M₁.hodgeEndpoint + M₂.hodgeEndpoint :=
    Submodule.hodgeEndpoint_eq_add_of_strict_exact hιK hπK hexK
      M₁.filtration_exhaustiveSeparatedDecreasing
      M.filtration_exhaustiveSeparatedDecreasing
      M₂.filtration_exhaustiveSeparatedDecreasing hfil_comap hfil_map
  refine ⟨by rw [hN_add, hH_add, hM₁.1, hM₂.1], fun D' hD' ↦ ?_⟩
  let D'₁ : Submodule K₀ D₁ := D'.comap ι
  let D'₂ : Submodule K₀ D₂ := D'.map π
  have hD'₁ : M₁.IsPhiNStable D'₁ :=
    ⟨fun x hx ↦ Submodule.mem_comap.mpr ((hιφ x).symm ▸ hD'.1 (ι x) (Submodule.mem_comap.mp hx)),
     fun x hx ↦ Submodule.mem_comap.mpr ((hιN x).symm ▸ hD'.2 (ι x) (Submodule.mem_comap.mp hx))⟩
  have hD'₂ : M₂.IsPhiNStable D'₂ :=
    ⟨by rintro _ ⟨w, hw, rfl⟩; exact ⟨M.frobenius w, hD'.1 w hw, hπφ w⟩,
     by rintro _ ⟨w, hw, rfl⟩; exact ⟨M.monodromy w, hD'.2 w hw, hπN w⟩⟩
  let ι' : D'₁ →ₗ[K₀] D' := (ι.comp D'₁.subtype).codRestrict D' fun ⟨_, hx⟩ ↦ hx
  let π' : D' →ₗ[K₀] D'₂ := (π.comp D'.subtype).codRestrict D'₂ fun ⟨w, hw⟩ ↦ ⟨w, hw, rfl⟩
  have hι' : Function.Injective ι' := fun x y hxy ↦ Subtype.ext (hι (congr_arg Subtype.val hxy))
  have hπ' : Function.Surjective π' := by rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have hex' : Function.Exact ι' π' := fun ⟨w, hw⟩ ↦
    ⟨fun h0 ↦ by obtain ⟨x, rfl⟩ := (hex w).mp (congr_arg Subtype.val h0); exact ⟨⟨x, hw⟩, rfl⟩,
     fun ⟨⟨x, _⟩, hEq⟩ ↦ by
       have hwEq : ι x = w := congr_arg Subtype.val hEq
       subst hwEq
       exact Subtype.ext ((hex (ι x)).mpr ⟨x, rfl⟩)⟩
  have hι'φ : ∀ x, (M.subobject D' hD').frobenius (ι' x) =
      ι' ((M₁.subobject D'₁ hD'₁).frobenius x) := fun x ↦ Subtype.ext (hιφ x.1)
  have hπ'φ : ∀ x, π' ((M.subobject D' hD').frobenius x) =
      (M₂.subobject D'₂ hD'₂).frobenius (π' x) := fun x ↦ Subtype.ext (hπφ x.1)
  have hN'_add : (M.subobject D' hD').newtonEndpoint v =
      (M₁.subobject D'₁ hD'₁).newtonEndpoint v + (M₂.subobject D'₂ hD'₂).newtonEndpoint v :=
    LinearEquiv.newtonEndpoint_eq_add_of_exact hv hι' hπ' hex' hι'φ hπ'φ
  have hι'K : Function.Injective (ι'.baseChange K) := injective_baseChange_of_injective (K := K) hι'
  have hπ'K : Function.Surjective (π'.baseChange K) := LinearMap.lTensor_surjective K hπ'
  have hex'K : Function.Exact (ι'.baseChange K) (π'.baseChange K) := lTensor_exact K hex' hπ'
  have hcomm_ι : D'.subtype.baseChange K ∘ₗ ι'.baseChange K =
      ι.baseChange K ∘ₗ D'₁.subtype.baseChange K := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange K) (by ext; rfl)
  have hcomm_π : D'₂.subtype.baseChange K ∘ₗ π'.baseChange K =
      π.baseChange K ∘ₗ D'.subtype.baseChange K := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange K) (by ext; rfl)
  have hsub_comap : ∀ i,
      ((M.subobject D' hD').filtration i).comap (ι'.baseChange K) =
        (M₁.subobject D'₁ hD'₁).filtration i := fun i ↦ by
    ext z
    have hz := LinearMap.congr_fun hcomm_ι z
    simp only [LinearMap.comp_apply] at hz
    simp only [subobject_filtration, Submodule.pullbackZFiltration_apply, Submodule.mem_comap,
      ← hfil_comap i, hz]
  have hsub_map : ∀ i,
      ((M.subobject D' hD').filtration i).map (π'.baseChange K) ≤
        (M₂.subobject D'₂ hD'₂).filtration i := fun i ↦ by
    rw [Submodule.map_le_iff_le_comap]
    intro z hz
    have hEq := LinearMap.congr_fun hcomm_π z
    simp only [LinearMap.comp_apply] at hEq
    simp only [subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap] at hz ⊢
    rw [hEq, ← hfil_map i]
    exact Submodule.mem_map_of_mem hz
  have hH'_le : (M.subobject D' hD').hodgeEndpoint ≤
      (M₁.subobject D'₁ hD'₁).hodgeEndpoint + (M₂.subobject D'₂ hD'₂).hodgeEndpoint :=
    Submodule.hodgeEndpoint_le_add_of_exact hι'K hπ'K hex'K
      (M₁.subobject D'₁ hD'₁).filtration_exhaustiveSeparatedDecreasing
      (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing
      (M₂.subobject D'₂ hD'₂).filtration_exhaustiveSeparatedDecreasing
      hsub_comap hsub_map
  have h1 := hM₁.2 D'₁ hD'₁
  have h2 := hM₂.2 D'₂ hD'₂
  omega

end StrictExactExtension

/-- Non-tautology witness for `FilteredPhiNModule.IsPhiNStable`: on the nontrivial
$2$-dimensional $\mathbb{Q}_p$-vector space $\mathbb{Q}_p^2$ equipped with the coordinate-swap
Frobenius $\varphi(x, y) = (y, x)$ and zero monodromy, the first coordinate line
$\{(x, 0) \mid x \in \mathbb{Q}_p\}$ is not $(\varphi, N)$-stable. -/
theorem exists_not_isPhiNStable (p : ℕ) [Fact p.Prime] :
    ∃ (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]))
      (D' : Submodule ℚ_[p] (Fin 2 → ℚ_[p])), ¬ M.IsPhiNStable D' := by
  let M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) :=
    { frobenius :=
        { toFun := fun v ↦ ![v 1, v 0]
          invFun := fun v ↦ ![v 1, v 0]
          left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp }
      monodromy := 0
      filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0
      monodromy_nilpotent := ⟨1, by simp⟩
      monodromy_frobenius := fun _ ↦ by
        ext i; fin_cases i <;> (change (0 : ℚ_[p]) = (p : ℚ_[p]) * 0; simp)
      filtration_exhaustiveSeparatedDecreasing :=
        Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 0 }
  let D' : Submodule ℚ_[p] (Fin 2 → ℚ_[p]) :=
    LinearMap.ker (LinearMap.proj (R := ℚ_[p]) (φ := fun _ : Fin 2 ↦ ℚ_[p]) 1)
  refine ⟨M, D', fun h ↦ ?_⟩
  have hmem : (![1, 0] : Fin 2 → ℚ_[p]) ∈ D' := rfl
  have hswap : M.frobenius ![1, 0] ∈ D' := h.1 ![1, 0] hmem
  change (1 : ℚ_[p]) = 0 at hswap
  exact one_ne_zero hswap

end FilteredPhiNModule
