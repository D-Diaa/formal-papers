module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Borcherds–Zhang Weak-to-Strong Cycle Modularity and Cohomological Descent

This module formalizes the linear-algebraic weak-to-strong cycle modularity machinery underlying
the modularity theorems of Borcherds, Wei Zhang, Yuan–Zhang–Zhang, and Feng–Yun–Zhang, together
with formal Fourier annihilator vanishing, cohomological cycle-class descent, and sharpness
witnesses. (Multi-leg corank excess virtual cycles, rationalized Chow $0$-cycle degree
functoriality, and numerical/curve-intersection detection live in the companion module
`PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.CycleDetection`.)

Given a commutative ring $R$, an index type $\mathcal{I}$, an $R$-module $W$, and an $R$-submodule
$A \le (\mathcal{I} \to R)$ of scalar coefficient functions:
1. **Coefficient tensor evaluation and strong vs. weak modularity**:
   `PaperLib.AlgebraicGeometry.HigherTheta.coeffTensorEval` defines the canonical $R$-linear map
   $A \otimes_R W \to (\mathcal{I} \to W)$ sending $f \otimes w$ to $T \mapsto f(T) \cdot w$,
   whose image defines `PaperLib.AlgebraicGeometry.HigherTheta.IsStronglyModular` and
   `PaperLib.AlgebraicGeometry.HigherTheta.stronglyModularSubmodule`. Against a family
   $\Lambda \subseteq \mathrm{Hom}_R(W, R)$ of $R$-linear functionals
   (`PaperLib.AlgebraicGeometry.HigherTheta.IsSeparatingDualSet`), pointwise scalar membership
   defines `PaperLib.AlgebraicGeometry.HigherTheta.IsWeaklyModular` and
   `PaperLib.AlgebraicGeometry.HigherTheta.weaklyModularSubmodule`.
2. **Functoriality and Fourier annihilator vanishing**:
   finite-sum characterization of strong modularity, submodule closure, pushforward/pullback
   functoriality along $R$-linear maps, and vanishing of formal Fourier annihilator combinations
   `PaperLib.AlgebraicGeometry.HigherTheta.finsupp_sum_eq_zero_of_isWeaklyModular`.
3. **Borcherds–Zhang weak-to-strong modularity and cohomological descent**:
   over a field $K$ for `[FiniteDimensional K A]`, existence of an evaluation-dual interpolation
   basis (`PaperLib.AlgebraicGeometry.HigherTheta.exists_eval_dual_basis`), equivalence of weak and
   strong modularity against any separating dual family
   (`PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_iff_isWeaklyModular`), automatic
   finite-dimensionality and `Module.finrank` bound $\dim_K \mathrm{span}_K(\mathrm{range}\,F) \le
   \dim_K A$ (`PaperLib.AlgebraicGeometry.HigherTheta.finrank_span_range_le_of_isWeaklyModular`),
   and injective cycle-class descent
   (`PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_iff_cohomological_isWeaklyModular`).
4. **Explicit modularity witnesses and sharpness counterexamples**:
   domain-authentic witnesses over $\mathbb{Q}$ for affine-linear sequences in $\mathbb{Q} \times
   \mathbb{Q}$, necessity of `[FiniteDimensional K A]` on $\mathbb{N} \to_0 \mathbb{Q}$, and
   necessity of `PaperLib.AlgebraicGeometry.HigherTheta.IsSeparatingDualSet` on $\mathbb{Q} \times
   \mathbb{Q}$.

## Main definitions

* `PaperLib.AlgebraicGeometry.HigherTheta.coeffTensorEval`,
  `PaperLib.AlgebraicGeometry.HigherTheta.IsStronglyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.stronglyModularSubmodule`: coefficient tensor evaluation
  $(A \otimes_R W) \to_R (\mathcal{I} \to W)$ and strong $A$-modularity.
* `PaperLib.AlgebraicGeometry.HigherTheta.IsSeparatingDualSet`,
  `PaperLib.AlgebraicGeometry.HigherTheta.IsWeaklyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.weaklyModularSubmodule`: point-separating dual families
  and weak $(A, \Lambda)$-modularity.
* `PaperLib.AlgebraicGeometry.HigherTheta.affineLinearRatSubmodule`,
  `PaperLib.AlgebraicGeometry.HigherTheta.prodCoordDualSet`,
  `PaperLib.AlgebraicGeometry.HigherTheta.affineLinearPosSeries`,
  `PaperLib.AlgebraicGeometry.HigherTheta.quadraticNegSeries`,
  `PaperLib.AlgebraicGeometry.HigherTheta.constRatSubmodule`: explicit rational sequence subspaces
  and positive/negative witness series.

## Main results

* `PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_iff_exists_fin_sum`,
  `PaperLib.AlgebraicGeometry.HigherTheta.finsupp_sum_eq_zero_of_isWeaklyModular`: finite tensor
  expansion and Fourier annihilator vanishing.
* `PaperLib.AlgebraicGeometry.HigherTheta.exists_eval_dual_basis`,
  `PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_iff_isWeaklyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.exists_eval_expansion_of_isWeaklyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.finiteDimensional_span_range_of_isWeaklyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.finrank_span_range_le_of_isWeaklyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_iff_cohomological_isWeaklyModular`:
  Borcherds–Zhang modularity theorem, cycle span finiteness, and cohomological descent.
* `PaperLib.AlgebraicGeometry.HigherTheta.exists_isStronglyModular_and_not_isStronglyModular`,
  `PaperLib.AlgebraicGeometry.HigherTheta.not_isStronglyModular_finsuppSingle`,
  `PaperLib.AlgebraicGeometry.HigherTheta.not_isStronglyModular_fst_pair`: explicit witnesses and
  sharpness counterexamples for both Borcherds–Zhang hypotheses.

## References

* Richard E. Borcherds, *The Gross-Kohnen-Zagier theorem in higher dimensions*,
  Duke Mathematical Journal (1999), doi:10.1215/s0012-7094-99-09710-7.
* Jan Hendrik Bruinier, Gerard van der Geer, Günter Harder, and Don Zagier,
  *The 1-2-3 of Modular Forms*, Springer, 2008, doi:10.1007/978-3-540-74119-0.
-/

public section

open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.HigherTheta

/-! ### Strong modularity and weak functional modularity -/

section Definitions

variable {R : Type*} [CommRing R] {ℐ : Type*}

/-- Coefficient tensor evaluation homomorphism
$\mathrm{ev}_{A, W} : (A \otimes_R W) \to_R (\mathcal{I} \to W)$ sending each pure tensor
$f \otimes w$ to $T \mapsto f(T) \cdot w$. -/
@[expose]
def coeffTensorEval (A : Submodule R (ℐ → R)) (W : Type*) [AddCommGroup W] [Module R W] :
    (A ⊗[R] W) →ₗ[R] (ℐ → W) :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun (f : A) (w : W) (T : ℐ) ↦ (f : ℐ → R) T • w)
    (fun f₁ f₂ w ↦ funext fun T ↦ add_smul ((f₁ : ℐ → R) T) ((f₂ : ℐ → R) T) w)
    (fun r f w ↦ funext fun T ↦ mul_smul r ((f : ℐ → R) T) w)
    (fun f w₁ w₂ ↦ funext fun T ↦ smul_add ((f : ℐ → R) T) w₁ w₂)
    (fun r f w ↦ funext fun T ↦ smul_comm ((f : ℐ → R) T) r w)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.coeffTensorEval`. -/
theorem coeffTensorEval_def (A : Submodule R (ℐ → R)) (W : Type*) [AddCommGroup W] [Module R W] :
    coeffTensorEval A W =
      TensorProduct.lift (LinearMap.mk₂ R (fun (f : A) (w : W) (T : ℐ) ↦ (f : ℐ → R) T • w)
        (fun f₁ f₂ w ↦ funext fun T ↦ add_smul ((f₁ : ℐ → R) T) ((f₂ : ℐ → R) T) w)
        (fun r f w ↦ funext fun T ↦ mul_smul r ((f : ℐ → R) T) w)
        (fun f w₁ w₂ ↦ funext fun T ↦ smul_add ((f : ℐ → R) T) w₁ w₂)
        (fun r f w ↦ funext fun T ↦ smul_comm ((f : ℐ → R) T) r w)) :=
  rfl

/-- The $R$-submodule of $(\mathcal{I} \to W)$ consisting of strongly $A$-modular series, equal to
`LinearMap.range (coeffTensorEval A W)`. -/
@[expose]
def stronglyModularSubmodule (A : Submodule R (ℐ → R)) (W : Type*)
    [AddCommGroup W] [Module R W] : Submodule R (ℐ → W) :=
  LinearMap.range (coeffTensorEval A W)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.stronglyModularSubmodule`. -/
theorem stronglyModularSubmodule_def (A : Submodule R (ℐ → R)) (W : Type*)
    [AddCommGroup W] [Module R W] :
    stronglyModularSubmodule A W = LinearMap.range (coeffTensorEval A W) :=
  rfl

variable {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- Action of `coeffTensorEval A W` on a pure tensor $f \otimes w$. -/
@[simp, grind =]
theorem coeffTensorEval_tmul (A : Submodule R (ℐ → R)) (f : A) (w : W) :
    coeffTensorEval A W (f ⊗ₜ[R] w) = fun T ↦ (f : ℐ → R) T • w :=
  rfl

/-- Pointwise evaluation of `coeffTensorEval A W` on a pure tensor $f \otimes w$ at $T$. -/
@[simp]
theorem coeffTensorEval_tmul_apply (A : Submodule R (ℐ → R)) (f : A) (w : W) (T : ℐ) :
    coeffTensorEval A W (f ⊗ₜ[R] w) T = (f : ℐ → R) T • w :=
  rfl

/-- A vector-valued series $F : \mathcal{I} \to W$ is **strongly $A$-modular** if $F$ lies in the
range of `PaperLib.AlgebraicGeometry.HigherTheta.coeffTensorEval A W`. -/
@[expose]
def IsStronglyModular (A : Submodule R (ℐ → R)) (F : ℐ → W) : Prop :=
  F ∈ LinearMap.range (coeffTensorEval A W)

/-- Characterization of `IsStronglyModular A F` as membership in
`LinearMap.range (coeffTensorEval A W)`. -/
@[grind =]
theorem isStronglyModular_iff {A : Submodule R (ℐ → R)} {F : ℐ → W} :
    IsStronglyModular A F ↔ F ∈ LinearMap.range (coeffTensorEval A W) :=
  Iff.rfl

/-- Membership in `stronglyModularSubmodule A W` is equivalent to `IsStronglyModular A F`. -/
@[simp, grind =]
theorem mem_stronglyModularSubmodule_iff {A : Submodule R (ℐ → R)} {F : ℐ → W} :
    F ∈ stronglyModularSubmodule A W ↔ IsStronglyModular A F :=
  Iff.rfl

/-- A set $\Lambda \subseteq \mathrm{Hom}_R(W, R)$ of $R$-linear functionals **separates points** of
$W$ if $\ell(w) = 0$ for all $\ell \in \Lambda$ implies $w = 0$. -/
@[expose]
def IsSeparatingDualSet (Λ : Set (Module.Dual R W)) : Prop :=
  ∀ w : W, (∀ ℓ ∈ Λ, ℓ w = 0) → w = 0

/-- Characterization of `IsSeparatingDualSet Λ` by pointwise vanishing of all functionals in
$\Lambda$. -/
@[grind =]
theorem isSeparatingDualSet_iff {Λ : Set (Module.Dual R W)} :
    IsSeparatingDualSet Λ ↔ ∀ w : W, (∀ ℓ ∈ Λ, ℓ w = 0) → w = 0 :=
  Iff.rfl

/-- A vector-valued series $F : \mathcal{I} \to W$ is **weakly $(A, \Lambda)$-modular** if for every
functional $\ell \in \Lambda$, the scalar coefficient function $T \mapsto \ell(F(T))$ belongs to
$A$. -/
@[expose]
def IsWeaklyModular (A : Submodule R (ℐ → R)) (Λ : Set (Module.Dual R W)) (F : ℐ → W) : Prop :=
  ∀ ℓ ∈ Λ, (fun T ↦ ℓ (F T)) ∈ A

/-- Characterization of `IsWeaklyModular A Λ F` by scalar membership for every
$\ell \in \Lambda$. -/
@[grind =]
theorem isWeaklyModular_iff {A : Submodule R (ℐ → R)} {Λ : Set (Module.Dual R W)} {F : ℐ → W} :
    IsWeaklyModular A Λ F ↔ ∀ ℓ ∈ Λ, (fun T ↦ ℓ (F T)) ∈ A :=
  Iff.rfl

/-- The $R$-submodule of $(\mathcal{I} \to W)$ consisting of weakly $(A, \Lambda)$-modular
series. -/
@[expose]
def weaklyModularSubmodule (A : Submodule R (ℐ → R))
    (Λ : Set (Module.Dual R W)) : Submodule R (ℐ → W) where
  carrier := {F | IsWeaklyModular A Λ F}
  zero_mem' ℓ _ := by
    have h0 : (fun T : ℐ ↦ ℓ ((0 : ℐ → W) T)) = 0 := funext fun _ ↦ map_zero ℓ
    rw [h0]
    exact A.zero_mem
  add_mem' {F G} hF hG ℓ hℓ := by
    have hsum : (fun T ↦ ℓ (F T + G T)) = (fun T ↦ ℓ (F T)) + fun T ↦ ℓ (G T) :=
      funext fun T ↦ map_add ℓ (F T) (G T)
    rw [Pi.add_def]
    simpa only [hsum] using A.add_mem (hF ℓ hℓ) (hG ℓ hℓ)
  smul_mem' r {F} hF ℓ hℓ := by
    have hsmul : (fun T ↦ ℓ (r • F T)) = r • fun T ↦ ℓ (F T) :=
      funext fun T ↦ by simp
    rw [Pi.smul_def]
    simpa only [hsmul] using A.smul_mem r (hF ℓ hℓ)

/-- Membership in `weaklyModularSubmodule A Λ` is equivalent to `IsWeaklyModular A Λ F`. -/
@[simp, grind =]
theorem mem_weaklyModularSubmodule_iff {A : Submodule R (ℐ → R)}
    {Λ : Set (Module.Dual R W)} {F : ℐ → W} :
    F ∈ weaklyModularSubmodule A Λ ↔ IsWeaklyModular A Λ F :=
  Iff.rfl

/-! ### Functoriality of strong and weak modularity and Fourier annihilator vanishing -/

/-- A series $F : \mathcal{I} \to W$ is strongly $A$-modular if and only if $F$ is a finite sum
$T \mapsto \sum_{j = 0}^{n - 1} f_j(T) \cdot w_j$ with $f_j \in A$ and $w_j \in W$. -/
theorem isStronglyModular_iff_exists_fin_sum {A : Submodule R (ℐ → R)} {F : ℐ → W} :
    IsStronglyModular A F ↔
      ∃ (n : ℕ) (f : Fin n → A) (w : Fin n → W),
        ∀ T : ℐ, F T = ∑ j : Fin n, (f j : ℐ → R) T • w j := by
  rw [isStronglyModular_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    suffices ∀ x : A ⊗[R] W,
        ∃ (n : ℕ) (f : Fin n → A) (w : Fin n → W),
          ∀ T : ℐ, coeffTensorEval A W x T = ∑ j : Fin n, (f j : ℐ → R) T • w j from this t
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f₀ w₀ =>
      exact ⟨1, fun _ ↦ f₀, fun _ ↦ w₀, fun T ↦ by simp⟩
    | add x₁ x₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, f₁, w₁, h₁⟩
      rcases ih₂ with ⟨n₂, f₂, w₂, h₂⟩
      refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append w₁ w₂, fun T ↦ ?_⟩
      rw [map_add, Pi.add_apply, h₁ T, h₂ T, Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  · rintro ⟨n, f, w, hF⟩
    refine ⟨∑ j : Fin n, f j ⊗ₜ[R] w j, funext fun T ↦ ?_⟩
    rw [map_sum, Finset.sum_apply, hF T]
    exact Finset.sum_congr rfl fun j _ ↦ rfl

/-- The zero series is strongly $A$-modular. -/
theorem IsStronglyModular.zero (A : Submodule R (ℐ → R)) :
    IsStronglyModular A (0 : ℐ → W) :=
  (stronglyModularSubmodule A W).zero_mem

/-- Strongly $A$-modular series are closed under pointwise addition. -/
theorem IsStronglyModular.add {A : Submodule R (ℐ → R)} {F G : ℐ → W}
    (hF : IsStronglyModular A F) (hG : IsStronglyModular A G) :
    IsStronglyModular A (F + G) :=
  (stronglyModularSubmodule A W).add_mem hF hG

/-- Strongly $A$-modular series are closed under $R$-scalar multiplication. -/
theorem IsStronglyModular.smul {A : Submodule R (ℐ → R)} {F : ℐ → W}
    (r : R) (hF : IsStronglyModular A F) :
    IsStronglyModular A (r • F) :=
  (stronglyModularSubmodule A W).smul_mem r hF

/-- Strongly $A$-modular series are closed under pointwise negation. -/
theorem IsStronglyModular.neg {A : Submodule R (ℐ → R)} {F : ℐ → W}
    (hF : IsStronglyModular A F) :
    IsStronglyModular A (-F) :=
  (stronglyModularSubmodule A W).neg_mem hF

/-- Strongly $A$-modular series are closed under pointwise subtraction. -/
theorem IsStronglyModular.sub {A : Submodule R (ℐ → R)} {F G : ℐ → W}
    (hF : IsStronglyModular A F) (hG : IsStronglyModular A G) :
    IsStronglyModular A (F - G) :=
  (stronglyModularSubmodule A W).sub_mem hF hG

/-- The zero series is weakly $(A, \Lambda)$-modular. -/
theorem IsWeaklyModular.zero (A : Submodule R (ℐ → R)) (Λ : Set (Module.Dual R W)) :
    IsWeaklyModular A Λ (0 : ℐ → W) :=
  (weaklyModularSubmodule A Λ).zero_mem

/-- Weakly $(A, \Lambda)$-modular series are closed under pointwise addition. -/
theorem IsWeaklyModular.add {A : Submodule R (ℐ → R)} {Λ : Set (Module.Dual R W)}
    {F G : ℐ → W} (hF : IsWeaklyModular A Λ F) (hG : IsWeaklyModular A Λ G) :
    IsWeaklyModular A Λ (F + G) :=
  (weaklyModularSubmodule A Λ).add_mem hF hG

/-- Weakly $(A, \Lambda)$-modular series are closed under $R$-scalar multiplication. -/
theorem IsWeaklyModular.smul {A : Submodule R (ℐ → R)} {Λ : Set (Module.Dual R W)}
    {F : ℐ → W} (r : R) (hF : IsWeaklyModular A Λ F) :
    IsWeaklyModular A Λ (r • F) :=
  (weaklyModularSubmodule A Λ).smul_mem r hF

/-- Weakly $(A, \Lambda)$-modular series are closed under pointwise negation. -/
theorem IsWeaklyModular.neg {A : Submodule R (ℐ → R)} {Λ : Set (Module.Dual R W)}
    {F : ℐ → W} (hF : IsWeaklyModular A Λ F) :
    IsWeaklyModular A Λ (-F) :=
  (weaklyModularSubmodule A Λ).neg_mem hF

/-- Weakly $(A, \Lambda)$-modular series are closed under pointwise subtraction. -/
theorem IsWeaklyModular.sub {A : Submodule R (ℐ → R)} {Λ : Set (Module.Dual R W)}
    {F G : ℐ → W} (hF : IsWeaklyModular A Λ F) (hG : IsWeaklyModular A Λ G) :
    IsWeaklyModular A Λ (F - G) :=
  (weaklyModularSubmodule A Λ).sub_mem hF hG

/-- Every strongly $A$-modular series is weakly $(A, \Lambda)$-modular for every subset
$\Lambda \subseteq \mathrm{Hom}_R(W, R)$. -/
theorem IsStronglyModular.isWeaklyModular {A : Submodule R (ℐ → R)} {F : ℐ → W}
    (hF : IsStronglyModular A F) (Λ : Set (Module.Dual R W)) :
    IsWeaklyModular A Λ F := by
  rcases isStronglyModular_iff_exists_fin_sum.mp hF with ⟨n, f, w, hsum⟩
  intro ℓ _
  have heq : (fun T ↦ ℓ (F T)) = ∑ j : Fin n, ℓ (w j) • (f j : ℐ → R) := by
    ext T
    rw [hsum T, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [heq]
  exact A.sum_mem fun j _ ↦ A.smul_mem (ℓ (w j)) (f j).2

/-- Postcomposing a strongly $A$-modular series with an $R$-linear map $u : W \to_R W'$ preserves
strong $A$-modularity. -/
theorem IsStronglyModular.comp_linearMap {A : Submodule R (ℐ → R)} {F : ℐ → W}
    (hF : IsStronglyModular A F) (u : W →ₗ[R] W') :
    IsStronglyModular A (u ∘ F) := by
  rcases isStronglyModular_iff_exists_fin_sum.mp hF with ⟨n, f, w, hsum⟩
  refine isStronglyModular_iff_exists_fin_sum.mpr ⟨n, f, fun j ↦ u (w j), fun T ↦ ?_⟩
  simp [Function.comp_apply, hsum T, map_sum]

/-- For any $R$-linear map $u : W \to_R W'$ and dual subset $\Lambda' \subseteq
\mathrm{Hom}_R(W', R)$, $u \circ F$ is weakly $(A, \Lambda')$-modular if and only if $F$ is weakly
$(A, u^*(\Lambda'))$-modular. -/
theorem isWeaklyModular_comp_linearMap_iff {A : Submodule R (ℐ → R)} (u : W →ₗ[R] W')
    (Λ' : Set (Module.Dual R W')) (F : ℐ → W) :
    IsWeaklyModular A Λ' (u ∘ F) ↔
      IsWeaklyModular A ((fun ℓ' : Module.Dual R W' ↦ ℓ'.comp u) '' Λ') F := by
  simp [IsWeaklyModular]

/-- **Fourier annihilator vanishing**: if $\Lambda$ separates points of $W$ and $F : \mathcal{I} \to
W$ is weakly $(A, \Lambda)$-modular, then every finitely supported formal combination $c :
\mathcal{I} \to_0 R$ annihilating $A$ also annihilates $F$. -/
theorem finsupp_sum_eq_zero_of_isWeaklyModular {A : Submodule R (ℐ → R)}
    {Λ : Set (Module.Dual R W)} {F : ℐ → W}
    (hΛ : IsSeparatingDualSet Λ) (hF : IsWeaklyModular A Λ F)
    (c : ℐ →₀ R) (hc : ∀ f ∈ A, c.sum (fun T a ↦ a * f T) = 0) :
    c.sum (fun T a ↦ a • F T) = 0 := by
  refine hΛ _ fun ℓ hℓ ↦ ?_
  rw [Finsupp.sum, map_sum]
  have hmem := hc (fun T ↦ ℓ (F T)) (hF ℓ hℓ)
  simpa [Finsupp.sum, smul_eq_mul] using hmem

end Definitions

/-! ### The Borcherds–Zhang modularity theorem and cohomological descent -/

section BorcherdsZhang

variable {K : Type*} [Field K] {ℐ : Type*} {W H : Type*}
  [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]

private theorem exists_eval_dual_basis_aux :
    ∀ (d : ℕ) (A : Submodule K (ℐ → K)) [FiniteDimensional K A],
      Module.finrank K A = d →
      ∃ (pts : Fin d → ℐ) (basisFuns : Fin d → A),
        (∀ j k : Fin d, (basisFuns j : ℐ → K) (pts k) = if j = k then 1 else 0) ∧
          ∀ (f : A) (T : ℐ),
            (f : ℐ → K) T = ∑ j : Fin d, (f : ℐ → K) (pts j) * (basisFuns j : ℐ → K) T
  | 0, A, _, hd => by
    refine ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun f T ↦ ?_⟩
    have hA : A = ⊥ := Submodule.finrank_eq_zero.mp hd
    have hf : f = 0 := Subtype.ext (by simpa [hA] using f.2)
    simp [hf]
  | d + 1, A, _, hd => by
    have hpos : 0 < Module.finrank K A := by omega
    obtain ⟨g, hg0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hg_fn : (g : ℐ → K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
    have hpt : ∃ T : ℐ, (g : ℐ → K) T ≠ 0 := by
      by_contra! h
      exact hg_fn (funext h)
    obtain ⟨Td, hTd⟩ := hpt
    let hd_fun : A := ((g : ℐ → K) Td)⁻¹ • g
    have hhd_Td : (hd_fun : ℐ → K) Td = 1 := inv_mul_cancel₀ hTd
    let evTd : A →ₗ[K] K :=
      { toFun := fun f ↦ (f : ℐ → K) Td
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev_surj : Function.Surjective evTd := fun c ↦
      ⟨c • hd_fun, by change c * (hd_fun : ℐ → K) Td = c; rw [hhd_Td, mul_one]⟩
    have h_rn := LinearMap.finrank_range_add_finrank_ker evTd
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self, hd] at h_rn
    have hd_ker : Module.finrank K (LinearMap.ker evTd) = d := by omega
    let A₁ : Submodule K (ℐ → K) := (LinearMap.ker evTd).map A.subtype
    have h_equiv : LinearMap.ker evTd ≃ₗ[K] A₁ :=
      (LinearMap.ker evTd).equivMapOfInjective A.subtype Subtype.val_injective
    have : FiniteDimensional K A₁ := Module.Finite.equiv h_equiv
    have hd₁ : Module.finrank K A₁ = d := by rw [← h_equiv.finrank_eq, hd_ker]
    obtain ⟨pts', funs', hdelta', hexp'⟩ := exists_eval_dual_basis_aux d A₁ hd₁
    have hA₁_le : A₁ ≤ A := Submodule.map_subtype_le A (LinearMap.ker evTd)
    have hfuns'_Td : ∀ j : Fin d, (funs' j : ℐ → K) Td = 0 := by
      intro j
      rcases (funs' j).2 with ⟨f₀, hf₀_ker, hf₀_eq⟩
      rw [← hf₀_eq]
      exact hf₀_ker
    let fd : A := hd_fun - ∑ j : Fin d, (hd_fun : ℐ → K) (pts' j) •
      ⟨(funs' j : ℐ → K), hA₁_le (funs' j).2⟩
    let pts : Fin (d + 1) → ℐ := Fin.snoc pts' Td
    let basisFuns : Fin (d + 1) → A :=
      Fin.snoc (fun j ↦ ⟨(funs' j : ℐ → K), hA₁_le (funs' j).2⟩) fd
    refine ⟨pts, basisFuns, ?_, ?_⟩
    · intro j k
      induction j using Fin.lastCases with
      | last =>
        simp only [basisFuns, Fin.snoc_last]
        induction k using Fin.lastCases with
        | last =>
          simp only [pts, Fin.snoc_last, ↓reduceIte, fd, Submodule.coe_sub, Submodule.coe_sum,
            Submodule.coe_smul_of_tower, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hhd_Td, hfuns'_Td, mul_zero, Finset.sum_const_zero, sub_zero]
        | cast k₀ =>
          have hne : Fin.last d ≠ k₀.castSucc := (Fin.castSucc_lt_last k₀).ne'
          simp only [pts, Fin.snoc_castSucc, hne, ↓reduceIte, fd, Submodule.coe_sub,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Pi.sub_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, hdelta']
          simp
      | cast j₀ =>
        simp only [basisFuns, Fin.snoc_castSucc]
        induction k using Fin.lastCases with
        | last =>
          have hne : j₀.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last j₀).ne
          simp [pts, hne, hfuns'_Td]
        | cast k₀ =>
          simp [pts, Fin.castSucc_inj, hdelta']
    · intro f T
      let r : A := f - (f : ℐ → K) Td • hd_fun
      have hr_Td : evTd r = 0 := by
        change (f : ℐ → K) Td - (f : ℐ → K) Td * (hd_fun : ℐ → K) Td = 0
        rw [hhd_Td, mul_one, sub_self]
      have hr_mem : (r : ℐ → K) ∈ A₁ := ⟨r, hr_Td, rfl⟩
      have hr_exp := hexp' ⟨(r : ℐ → K), hr_mem⟩ T
      change (r : ℐ → K) T = ∑ j : Fin d, (r : ℐ → K) (pts' j) * (funs' j : ℐ → K) T at hr_exp
      have hr_eval : ∀ S : ℐ,
          (r : ℐ → K) S = (f : ℐ → K) S - (f : ℐ → K) Td * (hd_fun : ℐ → K) S :=
        fun _ ↦ rfl
      rw [Fin.sum_univ_castSucc]
      simp only [pts, basisFuns, Fin.snoc_castSucc, Fin.snoc_last]
      have hfd_T : (fd : ℐ → K) T = (hd_fun : ℐ → K) T -
          ∑ j : Fin d, (hd_fun : ℐ → K) (pts' j) * (funs' j : ℐ → K) T := by
        simp [fd, Finset.sum_apply]
      rw [hfd_T]
      simp only [hr_eval] at hr_exp
      have hsub :
          ∑ j : Fin d, ((f : ℐ → K) (pts' j) - (f : ℐ → K) Td * (hd_fun : ℐ → K) (pts' j)) *
              (funs' j : ℐ → K) T =
            (∑ j : Fin d, (f : ℐ → K) (pts' j) * (funs' j : ℐ → K) T) -
              (f : ℐ → K) Td * ∑ j : Fin d, (hd_fun : ℐ → K) (pts' j) * (funs' j : ℐ → K) T := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub] at hr_exp
      calc
        (f : ℐ → K) T =
            ((f : ℐ → K) T - (f : ℐ → K) Td * (hd_fun : ℐ → K) T) +
              (f : ℐ → K) Td * (hd_fun : ℐ → K) T := by ring
        _ = (∑ j : Fin d, (f : ℐ → K) (pts' j) * (funs' j : ℐ → K) T -
              (f : ℐ → K) Td * ∑ j : Fin d, (hd_fun : ℐ → K) (pts' j) * (funs' j : ℐ → K) T) +
              (f : ℐ → K) Td * (hd_fun : ℐ → K) T := by rw [hr_exp]
        _ = ∑ j : Fin d, (f : ℐ → K) (pts' j) * (funs' j : ℐ → K) T +
              (f : ℐ → K) Td *
                ((hd_fun : ℐ → K) T -
                  ∑ j : Fin d, (hd_fun : ℐ → K) (pts' j) * (funs' j : ℐ → K) T) := by ring

/-- **Evaluation-dual interpolation basis**: every finite-dimensional subspace
$A \le (\mathcal{I} \to K)$ over a field $K$ admits $d = \dim_K A$ evaluation indices
$\mathrm{pts} : \mathrm{Fin}\,d \to \mathcal{I}$ and functions $\mathrm{basisFuns} :
\mathrm{Fin}\,d \to A$ satisfying $f_j(T_k) = \delta_{j, k}$ and $f(T) = \sum_j f(T_j) f_j(T)$ for
all $f \in A$ and $T \in \mathcal{I}$. -/
theorem exists_eval_dual_basis (A : Submodule K (ℐ → K)) [FiniteDimensional K A] :
    ∃ (pts : Fin (Module.finrank K A) → ℐ) (basisFuns : Fin (Module.finrank K A) → A),
      (∀ j k : Fin (Module.finrank K A),
        (basisFuns j : ℐ → K) (pts k) = if j = k then 1 else 0) ∧
        ∀ (f : A) (T : ℐ),
          (f : ℐ → K) T =
            ∑ j : Fin (Module.finrank K A),
              (f : ℐ → K) (pts j) * (basisFuns j : ℐ → K) T :=
  exists_eval_dual_basis_aux (Module.finrank K A) A rfl

/-- **Evaluation interpolation of weakly modular series**: if $A \le (\mathcal{I} \to K)$ is
finite-dimensional and $\Lambda$ separates points of $W$, then there exist $d = \dim_K A$
evaluation indices $\mathrm{pts}$ and dual basis functions $\mathrm{basisFuns}$ in $A$ such that
every weakly $(A, \Lambda)$-modular series $F : \mathcal{I} \to W$ expands as
$F(T) = \sum_{j = 0}^{d - 1} f_j(T) \cdot F(T_j)$. -/
theorem exists_eval_expansion_of_isWeaklyModular (A : Submodule K (ℐ → K))
    [FiniteDimensional K A] {Λ : Set (Module.Dual K W)} (hΛ : IsSeparatingDualSet Λ) :
    ∃ (pts : Fin (Module.finrank K A) → ℐ) (basisFuns : Fin (Module.finrank K A) → A),
      (∀ j k : Fin (Module.finrank K A),
        (basisFuns j : ℐ → K) (pts k) = if j = k then 1 else 0) ∧
        ∀ {F : ℐ → W}, IsWeaklyModular A Λ F →
          ∀ T : ℐ, F T =
            ∑ j : Fin (Module.finrank K A), (basisFuns j : ℐ → K) T • F (pts j) := by
  obtain ⟨pts, basisFuns, hdelta, hexp⟩ := exists_eval_dual_basis A
  refine ⟨pts, basisFuns, hdelta, fun {F} hF T ↦ ?_⟩
  suffices F T - ∑ j : Fin (Module.finrank K A), (basisFuns j : ℐ → K) T • F (pts j) = 0 from
    sub_eq_zero.mp this
  refine hΛ _ fun ℓ hℓ ↦ ?_
  rw [map_sub, map_sum]
  have hℓF := hexp ⟨fun S ↦ ℓ (F S), hF ℓ hℓ⟩ T
  change ℓ (F T) =
    ∑ j : Fin (Module.finrank K A), ℓ (F (pts j)) * (basisFuns j : ℐ → K) T at hℓF
  rw [hℓF, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Borcherds–Zhang weak-to-strong modularity**: when $A \le (\mathcal{I} \to K)$ is
finite-dimensional over $K$ and $\Lambda \subseteq \mathrm{Hom}_K(W, K)$ separates points of $W$,
a series $F : \mathcal{I} \to W$ is strongly $A$-modular if and only if $F$ is weakly
$(A, \Lambda)$-modular. -/
theorem isStronglyModular_iff_isWeaklyModular (A : Submodule K (ℐ → K))
    [FiniteDimensional K A] {Λ : Set (Module.Dual K W)} (hΛ : IsSeparatingDualSet Λ)
    (F : ℐ → W) :
    IsStronglyModular A F ↔ IsWeaklyModular A Λ F := by
  refine ⟨fun h ↦ h.isWeaklyModular Λ, fun hF ↦ ?_⟩
  obtain ⟨pts, basisFuns, _, hexp⟩ := exists_eval_expansion_of_isWeaklyModular A hΛ
  exact isStronglyModular_iff_exists_fin_sum.mpr
    ⟨Module.finrank K A, basisFuns, fun j ↦ F (pts j), hexp hF⟩

/-- **Cycle span finite-dimensionality**: if $A \le (\mathcal{I} \to K)$ is finite-dimensional,
$\Lambda$ separates points of $W$, and $F : \mathcal{I} \to W$ is weakly $(A, \Lambda)$-modular,
then the $K$-span of the coefficients $\{F(T) \mid T \in \mathcal{I}\}$ in $W$ is
finite-dimensional. -/
theorem finiteDimensional_span_range_of_isWeaklyModular {A : Submodule K (ℐ → K)}
    [FiniteDimensional K A] {Λ : Set (Module.Dual K W)} {F : ℐ → W}
    (hΛ : IsSeparatingDualSet Λ) (hF : IsWeaklyModular A Λ F) :
    FiniteDimensional K (Submodule.span K (Set.range F)) := by
  obtain ⟨pts, basisFuns, _, hexp⟩ := exists_eval_expansion_of_isWeaklyModular A hΛ
  have hspan_eq : Submodule.span K (Set.range F) = Submodule.span K (Set.range (F ∘ pts)) := by
    refine le_antisymm ?_ (Submodule.span_mono (Set.range_comp_subset_range pts F))
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    rw [hexp hF T]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan_eq]
  exact FiniteDimensional.span_of_finite K (Set.finite_range (F ∘ pts))

/-- **Cycle span dimension bound**: under the hypotheses of Borcherds–Zhang modularity, the
$K$-dimension of $\mathrm{span}_K(\mathrm{range}\,F)$ is at most $\dim_K A$. -/
theorem finrank_span_range_le_of_isWeaklyModular {A : Submodule K (ℐ → K)}
    [FiniteDimensional K A] {Λ : Set (Module.Dual K W)} {F : ℐ → W}
    (hΛ : IsSeparatingDualSet Λ) (hF : IsWeaklyModular A Λ F) :
    Module.finrank K (Submodule.span K (Set.range F)) ≤ Module.finrank K A := by
  classical
  obtain ⟨pts, basisFuns, _, hexp⟩ := exists_eval_expansion_of_isWeaklyModular A hΛ
  have hspan_eq : Submodule.span K (Set.range F) = Submodule.span K (Set.range (F ∘ pts)) := by
    refine le_antisymm ?_ (Submodule.span_mono (Set.range_comp_subset_range pts F))
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    rw [hexp hF T]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan_eq]
  calc
    Module.finrank K (Submodule.span K (Set.range (F ∘ pts)))
      ≤ (Set.range (F ∘ pts)).toFinset.card := finrank_span_le_card (Set.range (F ∘ pts))
    _ = Fintype.card (Set.range (F ∘ pts)) := Set.toFinset_card (Set.range (F ∘ pts))
    _ ≤ Fintype.card (Fin (Module.finrank K A)) := Fintype.card_range_le (F ∘ pts)
    _ = Module.finrank K A := Fintype.card_fin (Module.finrank K A)

/-- **Cohomological cycle-class descent of modularity**: let $W_0 \le W$ be a $K$-subspace
containing every coefficient $F(T)$, let $\mathrm{cl} : W \to_K H$ be injective on $W_0$, and let
$\Lambda_H \subseteq \mathrm{Hom}_K(H, K)$ separate points on $\mathrm{cl}(W_0)$. When $A \le
(\mathcal{I} \to K)$ is finite-dimensional, $\mathrm{cl} \circ F$ is weakly
$(A, \Lambda_H)$-modular if and only if $F$ is strongly $A$-modular. -/
theorem isStronglyModular_iff_cohomological_isWeaklyModular (A : Submodule K (ℐ → K))
    [FiniteDimensional K A] (W₀ : Submodule K W) {F : ℐ → W} (hF₀ : ∀ T : ℐ, F T ∈ W₀)
    (cl : W →ₗ[K] H) (hcl : Set.InjOn cl W₀) (Λ_H : Set (Module.Dual K H))
    (hΛ_H : ∀ y ∈ cl '' (W₀ : Set W), (∀ ℓ ∈ Λ_H, ℓ y = 0) → y = 0) :
    IsWeaklyModular A Λ_H (cl ∘ F) ↔ IsStronglyModular A F := by
  constructor
  · intro hw
    let F₀ : ℐ → W₀ := fun T ↦ ⟨F T, hF₀ T⟩
    let Λ₀ : Set (Module.Dual K W₀) :=
      (fun ℓ_H : Module.Dual K H ↦ ℓ_H.comp (cl.comp W₀.subtype)) '' Λ_H
    have hsep₀ : IsSeparatingDualSet Λ₀ := by
      intro w₀ hw₀
      have hcl_mem : cl (w₀ : W) ∈ cl '' (W₀ : Set W) := ⟨w₀, w₀.2, rfl⟩
      have hcl_zero : cl (w₀ : W) = 0 := hΛ_H (cl (w₀ : W)) hcl_mem fun ℓ_H hℓ_H ↦
        hw₀ (ℓ_H.comp (cl.comp W₀.subtype)) ⟨ℓ_H, hℓ_H, rfl⟩
      have hw_zero : (w₀ : W) = 0 :=
        hcl w₀.2 W₀.zero_mem (hcl_zero.trans (map_zero cl).symm)
      exact Subtype.ext hw_zero
    have hw₀ : IsWeaklyModular A Λ₀ F₀ := by
      rintro _ ⟨ℓ_H, hℓ_H, rfl⟩
      exact hw ℓ_H hℓ_H
    have hstrong₀ : IsStronglyModular A F₀ :=
      (isStronglyModular_iff_isWeaklyModular A hsep₀ F₀).mpr hw₀
    have hF_eq : W₀.subtype ∘ F₀ = F := rfl
    rw [← hF_eq]
    exact hstrong₀.comp_linearMap W₀.subtype
  · intro hs
    exact (hs.comp_linearMap cl).isWeaklyModular Λ_H

end BorcherdsZhang

/-! ### Explicit modularity witnesses and sharpness of Borcherds–Zhang hypotheses -/

section SharpnessWitnesses

/-- The $2$-dimensional $\mathbb{Q}$-subspace $\mathrm{span}_{\mathbb{Q}}\{1, n \mapsto n\} \le
(\mathbb{N} \to \mathbb{Q})$ of affine-linear rational sequences. -/
@[expose]
def affineLinearRatSubmodule : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ {(1 : ℕ → ℚ), fun n : ℕ ↦ (n : ℚ)}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.affineLinearRatSubmodule`. -/
theorem affineLinearRatSubmodule_def :
    affineLinearRatSubmodule = Submodule.span ℚ {(1 : ℕ → ℚ), fun n : ℕ ↦ (n : ℚ)} :=
  rfl

/-- Membership in `affineLinearRatSubmodule` means being a $\mathbb{Q}$-linear combination of
`1` and `n ↦ (n : ℚ)`. -/
@[grind =]
theorem mem_affineLinearRatSubmodule_iff {f : ℕ → ℚ} :
    f ∈ affineLinearRatSubmodule ↔
      ∃ a b : ℚ, a • (1 : ℕ → ℚ) + b • (fun n : ℕ ↦ (n : ℚ)) = f :=
  Submodule.mem_span_pair

/-- The pair of coordinate projections $\{\mathrm{pr}_1, \mathrm{pr}_2\}$ on
$\mathbb{Q} \times \mathbb{Q}$. -/
@[expose]
def prodCoordDualSet : Set (Module.Dual ℚ (ℚ × ℚ)) :=
  {LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.prodCoordDualSet`. -/
theorem prodCoordDualSet_def :
    prodCoordDualSet = {LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ} :=
  rfl

/-- Membership in `prodCoordDualSet` means being either `LinearMap.fst` or `LinearMap.snd`. -/
@[grind =]
theorem mem_prodCoordDualSet_iff {ℓ : Module.Dual ℚ (ℚ × ℚ)} :
    ℓ ∈ prodCoordDualSet ↔ ℓ = LinearMap.fst ℚ ℚ ℚ ∨ ℓ = LinearMap.snd ℚ ℚ ℚ :=
  Iff.rfl

/-- The coordinate projections $\{\mathrm{pr}_1, \mathrm{pr}_2\}$ separate points of
$\mathbb{Q} \times \mathbb{Q}$. -/
theorem isSeparatingDualSet_prodCoordDualSet :
    IsSeparatingDualSet prodCoordDualSet := by
  rintro ⟨x, y⟩ h
  have hx : x = 0 := h (LinearMap.fst ℚ ℚ ℚ) (Set.mem_insert _ _)
  have hy : y = 0 := h (LinearMap.snd ℚ ℚ ℚ) (Set.mem_insert_of_mem _ rfl)
  exact Prod.ext hx hy

/-- Positive witness series $F_+(n) := (2 n + 1, 3 - n)$ in $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose]
def affineLinearPosSeries (n : ℕ) : ℚ × ℚ :=
  (2 * (n : ℚ) + 1, 3 - (n : ℚ))

/-- Function-level unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.affineLinearPosSeries`. -/
theorem affineLinearPosSeries_def :
    affineLinearPosSeries = fun n : ℕ ↦ (2 * (n : ℚ) + 1, 3 - (n : ℚ)) :=
  rfl

/-- Pointwise evaluation of `affineLinearPosSeries` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem affineLinearPosSeries_apply (n : ℕ) :
    affineLinearPosSeries n = (2 * (n : ℚ) + 1, 3 - (n : ℚ)) :=
  rfl

/-- `affineLinearPosSeries` is weakly `(affineLinearRatSubmodule, prodCoordDualSet)`-modular. -/
theorem isWeaklyModular_affineLinearPosSeries :
    IsWeaklyModular affineLinearRatSubmodule prodCoordDualSet affineLinearPosSeries := by
  have h1 : (1 : ℕ → ℚ) ∈ affineLinearRatSubmodule :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hn : (fun n : ℕ ↦ (n : ℚ)) ∈ affineLinearRatSubmodule :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  rintro ℓ (rfl | rfl)
  · have heq : (fun n : ℕ ↦ LinearMap.fst ℚ ℚ ℚ (affineLinearPosSeries n)) =
        (2 : ℚ) • (fun n : ℕ ↦ (n : ℚ)) + (1 : ℕ → ℚ) := by
      ext n
      simp [affineLinearPosSeries]
    rw [heq]
    exact affineLinearRatSubmodule.add_mem (affineLinearRatSubmodule.smul_mem 2 hn) h1
  · have heq : (fun n : ℕ ↦ LinearMap.snd ℚ ℚ ℚ (affineLinearPosSeries n)) =
        (3 : ℚ) • (1 : ℕ → ℚ) - (fun n : ℕ ↦ (n : ℚ)) := by
      ext n
      simp [affineLinearPosSeries]
    rw [heq]
    exact affineLinearRatSubmodule.sub_mem (affineLinearRatSubmodule.smul_mem 3 h1) hn

/-- `affineLinearPosSeries` is strongly `affineLinearRatSubmodule`-modular. -/
theorem isStronglyModular_affineLinearPosSeries :
    IsStronglyModular affineLinearRatSubmodule affineLinearPosSeries := by
  have h1 : (1 : ℕ → ℚ) ∈ affineLinearRatSubmodule :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hn : (fun n : ℕ ↦ (n : ℚ)) ∈ affineLinearRatSubmodule :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  refine isStronglyModular_iff_exists_fin_sum.mpr
    ⟨2, ![⟨1, h1⟩, ⟨fun n : ℕ ↦ (n : ℚ), hn⟩], ![(1, 3), (2, -1)], fun n ↦ ?_⟩
  rw [Fin.sum_univ_two]
  ext <;> simp [affineLinearPosSeries] <;> ring

/-- Negative witness series $F_-(n) := (n^2, 0)$ in $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose]
def quadraticNegSeries (n : ℕ) : ℚ × ℚ :=
  ((n : ℚ) ^ 2, 0)

/-- Function-level unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.quadraticNegSeries`. -/
theorem quadraticNegSeries_def :
    quadraticNegSeries = fun n : ℕ ↦ ((n : ℚ) ^ 2, (0 : ℚ)) :=
  rfl

/-- Pointwise evaluation of `quadraticNegSeries` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem quadraticNegSeries_apply (n : ℕ) :
    quadraticNegSeries n = ((n : ℚ) ^ 2, 0) :=
  rfl

private theorem sq_notMem_affineLinearRatSubmodule :
    (fun n : ℕ ↦ (n : ℚ) ^ 2) ∉ affineLinearRatSubmodule := by
  intro hmem
  rw [affineLinearRatSubmodule, Submodule.mem_span_pair] at hmem
  rcases hmem with ⟨a, b, hab⟩
  have h0 := congr_fun hab 0
  have h1 := congr_fun hab 1
  have h2 := congr_fun hab 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  norm_num at h0 h1 h2
  have ha : a = 0 := h0
  have hb : b = 1 := by rw [ha, zero_add] at h1; exact h1
  rw [ha, hb] at h2
  norm_num at h2

/-- `quadraticNegSeries` is not weakly `(affineLinearRatSubmodule, prodCoordDualSet)`-modular. -/
theorem not_isWeaklyModular_quadraticNegSeries :
    ¬ IsWeaklyModular affineLinearRatSubmodule prodCoordDualSet quadraticNegSeries := by
  intro h
  exact sq_notMem_affineLinearRatSubmodule (h (LinearMap.fst ℚ ℚ ℚ) (Set.mem_insert _ _))

/-- `quadraticNegSeries` is not strongly `affineLinearRatSubmodule`-modular. -/
theorem not_isStronglyModular_quadraticNegSeries :
    ¬ IsStronglyModular affineLinearRatSubmodule quadraticNegSeries :=
  fun h ↦ not_isWeaklyModular_quadraticNegSeries (h.isWeaklyModular prodCoordDualSet)

/-- Combined non-vacuity and non-tautology witness on $\mathbb{Q} \times \mathbb{Q}$ for
`IsStronglyModular` and `IsWeaklyModular`. -/
theorem exists_isStronglyModular_and_not_isStronglyModular :
    (∃ F : ℕ → ℚ × ℚ, IsStronglyModular affineLinearRatSubmodule F ∧
      IsWeaklyModular affineLinearRatSubmodule prodCoordDualSet F) ∧
      ∃ G : ℕ → ℚ × ℚ, ¬ IsStronglyModular affineLinearRatSubmodule G ∧
        ¬ IsWeaklyModular affineLinearRatSubmodule prodCoordDualSet G :=
  ⟨⟨affineLinearPosSeries, isStronglyModular_affineLinearPosSeries,
      isWeaklyModular_affineLinearPosSeries⟩,
    ⟨quadraticNegSeries, not_isStronglyModular_quadraticNegSeries,
      not_isWeaklyModular_quadraticNegSeries⟩⟩

/-- Every nonzero element of $\mathbb{N} \to_0 \mathbb{Q}$ is detected by the full algebraic dual
`Set.univ`. -/
theorem isSeparatingDualSet_univ_finsupp :
    IsSeparatingDualSet (Set.univ : Set (Module.Dual ℚ (ℕ →₀ ℚ))) := by
  intro w hw
  ext n
  exact hw (Finsupp.lapply n) (Set.mem_univ _)

/-- With $A = \top \le (\mathbb{N} \to \mathbb{Q})$, the standard basis series
$n \mapsto e_n \in (\mathbb{N} \to_0 \mathbb{Q})$ is weakly $(A, \mathrm{Hom}_{\mathbb{Q}}(W,
\mathbb{Q}))$-modular. -/
theorem isWeaklyModular_finsuppSingle :
    IsWeaklyModular (⊤ : Submodule ℚ (ℕ → ℚ)) Set.univ
      (fun n : ℕ ↦ Finsupp.single n (1 : ℚ)) :=
  fun _ _ ↦ Submodule.mem_top

/-- **Sharpness of `[FiniteDimensional K A]`**: even though `Set.univ` separates points of
$\mathbb{N} \to_0 \mathbb{Q}$ and $n \mapsto e_n$ is weakly $(\top, \mathrm{Set.univ})$-modular,
$n \mapsto e_n$ is **not** strongly $\top$-modular in $\top \otimes_{\mathbb{Q}}
(\mathbb{N} \to_0 \mathbb{Q})$. -/
theorem not_isStronglyModular_finsuppSingle :
    ¬ IsStronglyModular (⊤ : Submodule ℚ (ℕ → ℚ))
        (fun n : ℕ ↦ Finsupp.single n (1 : ℚ)) := by
  intro hs
  rcases isStronglyModular_iff_exists_fin_sum.mp hs with ⟨m, f, w, hw⟩
  let S : Finset ℕ := Finset.univ.biUnion fun j : Fin m ↦ (w j).support
  let N : ℕ := S.sup id + 1
  have hN_notMem : ∀ j : Fin m, N ∉ (w j).support := by
    intro j hj
    have hle : N ≤ S.sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    omega
  have evalN := congr_arg (Finsupp.lapply N (R := ℚ)) (hw N)
  rw [Finsupp.lapply_apply, Finsupp.single_eq_same, map_sum] at evalN
  have hzero : ∑ j : Fin m, (Finsupp.lapply N (R := ℚ)) ((f j : ℕ → ℚ) N • w j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.notMem_support_iff.mp (hN_notMem j), smul_zero]
  rw [hzero] at evalN
  exact one_ne_zero evalN

/-- The $1$-dimensional subspace $\mathrm{span}_{\mathbb{Q}}\{1\} \le (\mathbb{N} \to \mathbb{Q})$
of constant rational sequences. -/
@[expose]
def constRatSubmodule : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ {(1 : ℕ → ℚ)}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.constRatSubmodule`. -/
theorem constRatSubmodule_def :
    constRatSubmodule = Submodule.span ℚ {(1 : ℕ → ℚ)} :=
  rfl

/-- Membership in `constRatSubmodule` means being a scalar multiple of the constant sequence `1`. -/
@[grind =]
theorem mem_constRatSubmodule_iff {f : ℕ → ℚ} :
    f ∈ constRatSubmodule ↔ ∃ c : ℚ, c • (1 : ℕ → ℚ) = f :=
  Submodule.mem_span_singleton

/-- `constRatSubmodule` is finite-dimensional over $\mathbb{Q}$. -/
scoped instance finiteDimensional_constRatSubmodule : FiniteDimensional ℚ constRatSubmodule :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_singleton (1 : ℕ → ℚ))

/-- Against the non-separating singleton dual set $\{\mathrm{pr}_1\}$, the series
$n \mapsto (1, n)$ in $\mathbb{Q} \times \mathbb{Q}$ is weakly `constRatSubmodule`-modular. -/
theorem isWeaklyModular_fst_pair :
    IsWeaklyModular constRatSubmodule {LinearMap.fst ℚ ℚ ℚ}
      (fun n : ℕ ↦ ((1 : ℚ), (n : ℚ))) := by
  rintro _ rfl
  exact Submodule.subset_span (Set.mem_singleton _)

/-- **Sharpness of `IsSeparatingDualSet`**: although `constRatSubmodule` is finite-dimensional and
$n \mapsto (1, n)$ is weakly `(constRatSubmodule, {pr₁})`-modular, it is **not** strongly
`constRatSubmodule`-modular. -/
theorem not_isStronglyModular_fst_pair :
    ¬ IsStronglyModular constRatSubmodule (fun n : ℕ ↦ ((1 : ℚ), (n : ℚ))) := by
  intro hs
  have hw2 : (fun n : ℕ ↦ LinearMap.snd ℚ ℚ ℚ ((1 : ℚ), (n : ℚ))) ∈ constRatSubmodule :=
    hs.isWeaklyModular {LinearMap.snd ℚ ℚ ℚ} (LinearMap.snd ℚ ℚ ℚ) rfl
  rw [constRatSubmodule, Submodule.mem_span_singleton] at hw2
  rcases hw2 with ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, LinearMap.snd_apply,
    Nat.cast_zero, Nat.cast_one] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

end SharpnessWitnesses

end PaperLib.AlgebraicGeometry.HigherTheta
