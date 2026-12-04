module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Basis.Filtration

/-!
# Decreasing $\mathbb{Z}$-Filtrations, Adapted Bases, and Hodge Endpoints

This module develops decreasing $\mathbb{Z}$-indexed submodule filtrations
$F : \mathbb{Z} \to \mathrm{Submodule}\,K\,V$, their associated graded pieces and graded dimensions,
exhaustive separated decreasing filtrations, step filtrations, linear pullbacks and pushforwards,
Cauchy tensor-product filtrations, adapted weighted bases, and the Hodge endpoint
$t_H(F) = \sum_{i \in \mathbb{Z}} i \cdot \dim_K \mathrm{gr}^i_F V$.

On finite-dimensional vector spaces, we establish finite two-sided stabilization, the discrete
summation-by-parts formula for $t_H(F)$, subadditivity on filtered short exact sequences with
equality in the strict case, existence of adapted weighted bases, evaluation of $t_H(F)$ as the
sum of basis weights, and the Leibniz tensor-product identity
$t_H(F_1 \otimes F_2) = (\dim_K V_2)\,t_H(F_1) + (\dim_K V_1)\,t_H(F_2)$.

## Main declarations

* `Submodule.zGradedPiece`, `Submodule.quotInfEquivZGradedPiece`, `Submodule.zGradedDim`:
  associated graded piece $F(i) / (F(i + 1) \cap F(i))$ and its $K$-dimension.
* `Submodule.IsExhaustiveSeparatedDecreasing`: predicate for antitone $\mathbb{Z}$-filtrations with
  $\bigsqcup_i F(i) = \top$ and $\bigsqcap_i F(i) = \bot$.
* `Submodule.stepZFiltration`, `Submodule.pullbackZFiltration`,
  `Submodule.pushforwardZFiltration`, `Submodule.cauchyTensorZFiltration`: canonical step,
  pullback, pushforward, and Cauchy tensor $\mathbb{Z}$-filtrations.
* `Submodule.IsAdaptedZBasis`: predicate for a basis $b$ and weight function $w : I \to \mathbb{Z}$
  satisfying $F(i) = \mathrm{span}_K \{b_s \mid i \le w(s)\}$.
* `Submodule.hodgeEndpoint`: Hodge endpoint
  $t_H(F) = \sum^{\mathrm{fin}}_{i \in \mathbb{Z}} i \cdot \mathrm{zGradedDim}\,F\,i$.
* `Submodule.IsExhaustiveSeparatedDecreasing.exists_stabilization`,
  `Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_Ico`,
  `Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range`: finite stabilization and summation by
  parts.
* `Submodule.hodgeEndpoint_le_add_of_exact`, `Submodule.hodgeEndpoint_eq_add_of_strict_exact`:
  subadditivity and strict additivity of Hodge endpoints on short exact sequences.
* `Submodule.IsExhaustiveSeparatedDecreasing.exists_isAdaptedZBasis`,
  `Submodule.IsAdaptedZBasis.hodgeEndpoint_eq_sum`,
  `Submodule.IsExhaustiveSeparatedDecreasing.cauchyTensorZFiltration`,
  `Submodule.hodgeEndpoint_cauchyTensorZFiltration`: adapted-basis existence, weight-sum formula,
  and tensor-product Hodge endpoint identity.
-/

@[expose] public section

open scoped TensorProduct

namespace Submodule

/-! ### 1. Associated graded pieces and graded dimensions -/

section GradedPieceRing
variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- The $i$-th associated graded piece $\mathrm{gr}^i_F V = F(i) / (F(i + 1) \cap F(i))$ of a
$\mathbb{Z}$-indexed submodule family $F : \mathbb{Z} \to \mathrm{Submodule}\,K\,V$, realized as
$F(i) \mathbin{/\!\!/} F(i + 1).\mathrm{comap}\,(F(i).\mathrm{subtype})$. -/
abbrev zGradedPiece (F : ℤ → Submodule K V) (i : ℤ) : Type _ :=
  (F i) ⧸ ((F (i + 1)).comap (F i).subtype)

/-- Inside $F(i)$, pulling back $F(i + 1) \cap F(i)$ along the inclusion $F(i) \hookrightarrow V$
agrees with pulling back $F(i + 1)$. -/
theorem comap_inf_subtype_eq (F : ℤ → Submodule K V) (i : ℤ) :
    (F (i + 1) ⊓ F i).comap (F i).subtype = (F (i + 1)).comap (F i).subtype := by
  ext ⟨x, hx⟩; simp

/-- Canonical $K$-linear equivalence between the literal intersection quotient
$F(i) / (F(i + 1) \cap F(i))$ and `Submodule.zGradedPiece F i`. -/
def quotInfEquivZGradedPiece (F : ℤ → Submodule K V) (i : ℤ) :
    ((F i) ⧸ ((F (i + 1) ⊓ F i).comap (F i).subtype)) ≃ₗ[K] zGradedPiece F i :=
  Submodule.quotEquivOfEq _ _ (comap_inf_subtype_eq F i)

/-- Action of `quotInfEquivZGradedPiece` on quotient classes. -/
@[grind =]
theorem quotInfEquivZGradedPiece_mk (F : ℤ → Submodule K V) (i : ℤ) (x : F i) :
    quotInfEquivZGradedPiece F i (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- Action of `(quotInfEquivZGradedPiece F i).symm` on quotient classes. -/
@[grind =]
theorem quotInfEquivZGradedPiece_symm_mk (F : ℤ → Submodule K V) (i : ℤ) (x : F i) :
    (quotInfEquivZGradedPiece F i).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- The $K$-dimension $\mathrm{finrank}_K(\mathrm{gr}^i_F V) \in \mathbb{N}$ of the $i$-th
associated graded piece of $F$. -/
noncomputable def zGradedDim (F : ℤ → Submodule K V) (i : ℤ) : ℕ :=
  Module.finrank K (zGradedPiece F i)

/-- Unfolded definition of `Submodule.zGradedDim`. -/
theorem zGradedDim_def (F : ℤ → Submodule K V) (i : ℤ) :
    zGradedDim F i = Module.finrank K (zGradedPiece F i) := rfl

end GradedPieceRing

section GradedDimDivisionRing
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- When the $i$-th associated graded piece `zGradedPiece F i` is not finitely generated over a
division ring $K$, `zGradedDim F i` takes the totalized value $0$. -/
theorem zGradedDim_of_not_finite {F : ℤ → Submodule K V} {i : ℤ}
    (h : ¬ Module.Finite K (zGradedPiece F i)) :
    zGradedDim F i = 0 :=
  Module.finrank_of_not_finite h

section FiniteDimensional

variable [FiniteDimensional K V]

/-- On a finite-dimensional $K$-vector space, if $F(i + 1) \le F(i)$, then
$\dim_K F(i + 1) + \dim_K \mathrm{gr}^i_F V = \dim_K F(i)$. -/
theorem finrank_succ_add_zGradedDim {F : ℤ → Submodule K V} {i : ℤ} (h : F (i + 1) ≤ F i) :
    Module.finrank K (F (i + 1)) + zGradedDim F i = Module.finrank K (F i) := by
  rw [zGradedDim_def, add_comm]
  have hq := Submodule.finrank_quotient_add_finrank ((F (i + 1)).comap (F i).subtype)
  have hc : Module.finrank K ((F (i + 1)).comap (F i).subtype) = Module.finrank K (F (i + 1)) := by
    have hm := Submodule.finrank_map_subtype_eq (F i) ((F (i + 1)).comap (F i).subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr h] at hm
    exact hm.symm
  rwa [hc] at hq

/-- On a finite-dimensional $K$-vector space, if $F(i + 1) \le F(i)$, then
$\dim_K \mathrm{gr}^i_F V = \dim_K F(i) - \dim_K F(i + 1)$. -/
theorem zGradedDim_eq_sub {F : ℤ → Submodule K V} {i : ℤ} (h : F (i + 1) ≤ F i) :
    zGradedDim F i = Module.finrank K (F i) - Module.finrank K (F (i + 1)) :=
  eq_tsub_of_add_eq (by rw [add_comm, finrank_succ_add_zGradedDim h])

end FiniteDimensional

end GradedDimDivisionRing

/-! ### 2. Exhaustive separated decreasing filtrations, step filtrations, and functoriality -/

section SemiringFiltration
variable {K V W U : Type*} [Semiring K]
  [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W]
  [AddCommMonoid U] [Module K U]

/-- A $\mathbb{Z}$-indexed submodule family $F : \mathbb{Z} \to \mathrm{Submodule}\,K\,V$ is an
**exhaustive separated decreasing filtration** if $F$ is antitone,
$\bigsqcup_{i \in \mathbb{Z}} F(i) = \top$, and $\bigsqcap_{i \in \mathbb{Z}} F(i) = \bot$. -/
def IsExhaustiveSeparatedDecreasing (F : ℤ → Submodule K V) : Prop :=
  Antitone F ∧ (⨆ i : ℤ, F i) = ⊤ ∧ (⨅ i : ℤ, F i) = ⊥

/-- Unfolded definition of `Submodule.IsExhaustiveSeparatedDecreasing`. -/
theorem isExhaustiveSeparatedDecreasing_def (F : ℤ → Submodule K V) :
    IsExhaustiveSeparatedDecreasing F =
      (Antitone F ∧ (⨆ i : ℤ, F i) = ⊤ ∧ (⨅ i : ℤ, F i) = ⊥) := rfl

/-- Equivalence characterization of `Submodule.IsExhaustiveSeparatedDecreasing`. -/
@[simp, grind =]
theorem isExhaustiveSeparatedDecreasing_iff {F : ℤ → Submodule K V} :
    IsExhaustiveSeparatedDecreasing F ↔
      Antitone F ∧ (⨆ i : ℤ, F i) = ⊤ ∧ (⨅ i : ℤ, F i) = ⊥ := Iff.rfl

namespace IsExhaustiveSeparatedDecreasing

/-- An exhaustive separated decreasing filtration is antitone. -/
theorem antitone {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    Antitone F := hF.1

/-- An exhaustive separated decreasing filtration has supremum $\top$. -/
theorem iSup_eq_top {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    (⨆ i : ℤ, F i) = ⊤ := hF.2.1

/-- An exhaustive separated decreasing filtration has infimum $\bot$. -/
theorem iInf_eq_bot {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    (⨅ i : ℤ, F i) = ⊥ := hF.2.2

end IsExhaustiveSeparatedDecreasing

variable (K V) in
/-- The decreasing **step filtration** concentrated in degree $k \in \mathbb{Z}$, equal to $\top$
for $i \le k$ and $\bot$ for $i > k$. -/
def stepZFiltration (k : ℤ) : ℤ → Submodule K V :=
  fun i ↦ if i ≤ k then ⊤ else ⊥

variable (K V) in
/-- Unfolded definition of `Submodule.stepZFiltration`. -/
theorem stepZFiltration_def (k : ℤ) :
    stepZFiltration K V k = fun i ↦ if i ≤ k then ⊤ else ⊥ := rfl

/-- Evaluation of `Submodule.stepZFiltration` at degree $i \in \mathbb{Z}$. -/
@[simp, grind =]
theorem stepZFiltration_apply (k i : ℤ) :
    stepZFiltration K V k i = if i ≤ k then ⊤ else ⊥ := rfl

/-- `stepZFiltration K V k i` equals $\top$ when $i \le k$. -/
theorem stepZFiltration_of_le {k i : ℤ} (h : i ≤ k) :
    stepZFiltration K V k i = ⊤ := by simp [h]

/-- `stepZFiltration K V k i` equals $\bot$ when $k < i$. -/
theorem stepZFiltration_of_gt {k i : ℤ} (h : k < i) :
    stepZFiltration K V k i = ⊥ := by simp [not_le.mpr h]

/-- For every integer $k$, the step filtration `stepZFiltration K V k` is an exhaustive separated
decreasing filtration. -/
theorem isExhaustiveSeparatedDecreasing_stepZFiltration (k : ℤ) :
    IsExhaustiveSeparatedDecreasing (stepZFiltration K V k) := by
  refine ⟨fun i j hij ↦ ?_,
    top_unique ((stepZFiltration_of_le le_rfl).symm.trans_le (le_iSup (stepZFiltration K V k) k)),
    bot_unique ((iInf_le (stepZFiltration K V k) (k + 1)).trans_eq
      (stepZFiltration_of_gt (by omega)))⟩
  simp only [stepZFiltration_apply]
  split_ifs with hjk hik
  · exact le_rfl
  · exact absurd (hij.trans hjk) hik
  · exact bot_le
  · exact le_rfl

/-- The **pullback** of a $\mathbb{Z}$-indexed submodule family $F$ on $V$ along a $K$-linear map
$f : W \to V$, with $i$-th step $(F\,i).\mathrm{comap}\,f$. -/
def pullbackZFiltration (f : W →ₗ[K] V) (F : ℤ → Submodule K V) : ℤ → Submodule K W :=
  fun i ↦ (F i).comap f

/-- Unfolded definition of `Submodule.pullbackZFiltration`. -/
theorem pullbackZFiltration_def (f : W →ₗ[K] V) (F : ℤ → Submodule K V) :
    pullbackZFiltration f F = fun i ↦ (F i).comap f := rfl

/-- Evaluation of `Submodule.pullbackZFiltration` at degree $i \in \mathbb{Z}$. -/
@[simp, grind =]
theorem pullbackZFiltration_apply (f : W →ₗ[K] V) (F : ℤ → Submodule K V) (i : ℤ) :
    pullbackZFiltration f F i = (F i).comap f := rfl

/-- Membership criterion for `Submodule.pullbackZFiltration`. -/
@[grind =]
theorem mem_pullbackZFiltration_iff {f : W →ₗ[K] V} {F : ℤ → Submodule K V} {i : ℤ} {w : W} :
    w ∈ pullbackZFiltration f F i ↔ f w ∈ F i := Iff.rfl

/-- The **pushforward** of a $\mathbb{Z}$-indexed submodule family $F$ on $V$ along a $K$-linear map
$g : V \to U$, with $i$-th step $(F\,i).\mathrm{map}\,g$. -/
def pushforwardZFiltration (g : V →ₗ[K] U) (F : ℤ → Submodule K V) : ℤ → Submodule K U :=
  fun i ↦ (F i).map g

/-- Unfolded definition of `Submodule.pushforwardZFiltration`. -/
theorem pushforwardZFiltration_def (g : V →ₗ[K] U) (F : ℤ → Submodule K V) :
    pushforwardZFiltration g F = fun i ↦ (F i).map g := rfl

/-- Evaluation of `Submodule.pushforwardZFiltration` at degree $i \in \mathbb{Z}$. -/
@[simp, grind =]
theorem pushforwardZFiltration_apply (g : V →ₗ[K] U) (F : ℤ → Submodule K V) (i : ℤ) :
    pushforwardZFiltration g F i = (F i).map g := rfl

/-- Membership criterion for `Submodule.pushforwardZFiltration`. -/
@[grind =]
theorem mem_pushforwardZFiltration_iff {g : V →ₗ[K] U} {F : ℤ → Submodule K V} {i : ℤ} {u : U} :
    u ∈ pushforwardZFiltration g F i ↔ ∃ v ∈ F i, g v = u := Iff.rfl

/-- Pulling back an exhaustive separated decreasing filtration along an injective $K$-linear map
preserves `IsExhaustiveSeparatedDecreasing`. -/
theorem IsExhaustiveSeparatedDecreasing.pullback_of_injective {f : W →ₗ[K] V}
    (hf : Function.Injective f) {F : ℤ → Submodule K V}
    (hF : IsExhaustiveSeparatedDecreasing F) :
    IsExhaustiveSeparatedDecreasing (pullbackZFiltration f F) := by
  refine ⟨fun i j hij ↦ Submodule.comap_mono (hF.antitone hij), eq_top_iff.mpr fun w _ ↦ ?_,
    eq_bot_iff.mpr fun w hw ↦ ?_⟩
  · have hdir : Directed (· ≤ ·) F :=
      fun i j ↦ ⟨min i j, hF.antitone (min_le_left i j), hF.antitone (min_le_right i j)⟩
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed F hdir).mp
      (by rw [hF.iSup_eq_top]; trivial : f w ∈ ⨆ i : ℤ, F i)
    exact Submodule.mem_iSup_of_mem i hi
  · rw [Submodule.mem_bot]
    have hfw : f w ∈ ⨅ i : ℤ, F i :=
      (Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mp hw i
    rw [hF.iInf_eq_bot, Submodule.mem_bot] at hfw
    exact hf (by simpa using hfw)

/-- Pushing forward an exhaustive separated decreasing filtration along a $K$-linear equivalence
preserves `IsExhaustiveSeparatedDecreasing`. -/
theorem IsExhaustiveSeparatedDecreasing.pushforward_linearEquiv (e : V ≃ₗ[K] W)
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    IsExhaustiveSeparatedDecreasing (pushforwardZFiltration e.toLinearMap F) := by
  have hEq : pushforwardZFiltration e.toLinearMap F = pullbackZFiltration e.symm.toLinearMap F :=
    funext fun i ↦ (Submodule.comap_equiv_eq_map_symm e.symm (F i)).symm
  exact hEq ▸ hF.pullback_of_injective e.symm.injective

/-- Pulling back an exhaustive separated decreasing filtration along a $K$-linear equivalence
preserves `IsExhaustiveSeparatedDecreasing`. -/
theorem IsExhaustiveSeparatedDecreasing.pullback_linearEquiv (e : W ≃ₗ[K] V)
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    IsExhaustiveSeparatedDecreasing (pullbackZFiltration e.toLinearMap F) :=
  hF.pullback_of_injective e.injective

/-- Pushforward along a $K$-linear equivalence preserves and reflects
`IsExhaustiveSeparatedDecreasing`. -/
theorem isExhaustiveSeparatedDecreasing_pushforward_linearEquiv_iff (e : V ≃ₗ[K] W)
    {F : ℤ → Submodule K V} :
    IsExhaustiveSeparatedDecreasing (pushforwardZFiltration e.toLinearMap F) ↔
      IsExhaustiveSeparatedDecreasing F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pushforward_linearEquiv e⟩
  convert h.pushforward_linearEquiv e.symm using 1
  funext i; ext x; simp

/-- Pullback along a $K$-linear equivalence preserves and reflects
`IsExhaustiveSeparatedDecreasing`. -/
theorem isExhaustiveSeparatedDecreasing_pullback_linearEquiv_iff (e : W ≃ₗ[K] V)
    {F : ℤ → Submodule K V} :
    IsExhaustiveSeparatedDecreasing (pullbackZFiltration e.toLinearMap F) ↔
      IsExhaustiveSeparatedDecreasing F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback_linearEquiv e⟩
  convert h.pullback_linearEquiv e.symm using 1
  funext i; ext x; simp

end SemiringFiltration

section FiltrationWitnesses
/-- Non-vacuity witness: on the nontrivial $\mathbb{Q}$-vector space $\mathbb{Q}$, the step
filtration in degree $0$ is an exhaustive separated decreasing filtration. -/
theorem exists_isExhaustiveSeparatedDecreasing_rat :
    ∃ F : ℤ → Submodule ℚ ℚ, IsExhaustiveSeparatedDecreasing F :=
  ⟨stepZFiltration ℚ ℚ 0, isExhaustiveSeparatedDecreasing_stepZFiltration 0⟩

/-- Non-tautology witness: on the nontrivial $\mathbb{Q}$-vector space $\mathbb{Q}$, the constant
$\top$ filtration is not separated, hence fails `IsExhaustiveSeparatedDecreasing`. -/
theorem exists_not_isExhaustiveSeparatedDecreasing_rat :
    ∃ F : ℤ → Submodule ℚ ℚ, ¬ IsExhaustiveSeparatedDecreasing F := by
  refine ⟨fun _ ↦ ⊤, fun h ↦ ?_⟩
  have hbot := h.iInf_eq_bot
  rw [iInf_const] at hbot
  exact (top_ne_bot (α := Submodule ℚ ℚ)) hbot

end FiltrationWitnesses

/-! ### 3. Cauchy tensor filtration -/

section CauchyTensor
variable {K V₁ V₂ : Type*} [CommSemiring K]
  [AddCommMonoid V₁] [Module K V₁]
  [AddCommMonoid V₂] [Module K V₂]

/-- The **Cauchy tensor filtration** on $V_1 \otimes_K V_2$ induced by $\mathbb{Z}$-indexed
submodule families $F_1$ on $V_1$ and $F_2$ on $V_2$:
$(F_1 \otimes F_2)(m) = \bigsqcup_{i \in \mathbb{Z}}
\mathrm{range}(\mathrm{map}\,(F_1(i).\mathrm{subtype})\,(F_2(m - i).\mathrm{subtype}))$. -/
def cauchyTensorZFiltration (F₁ : ℤ → Submodule K V₁) (F₂ : ℤ → Submodule K V₂) :
    ℤ → Submodule K (V₁ ⊗[K] V₂) :=
  fun m ↦ ⨆ i : ℤ, LinearMap.range (TensorProduct.map (F₁ i).subtype (F₂ (m - i)).subtype)

/-- Unfolded definition of `Submodule.cauchyTensorZFiltration`. -/
theorem cauchyTensorZFiltration_def (F₁ : ℤ → Submodule K V₁) (F₂ : ℤ → Submodule K V₂) :
    cauchyTensorZFiltration F₁ F₂ =
      fun m ↦ ⨆ i : ℤ, LinearMap.range (TensorProduct.map (F₁ i).subtype (F₂ (m - i)).subtype) :=
  rfl

/-- Evaluation of `Submodule.cauchyTensorZFiltration` at degree $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem cauchyTensorZFiltration_apply (F₁ : ℤ → Submodule K V₁) (F₂ : ℤ → Submodule K V₂)
    (m : ℤ) :
    cauchyTensorZFiltration F₁ F₂ m =
      ⨆ i : ℤ, LinearMap.range (TensorProduct.map (F₁ i).subtype (F₂ (m - i)).subtype) := rfl

/-- Universal property of `Submodule.cauchyTensorZFiltration` with respect to pure tensors. -/
@[grind =]
theorem cauchyTensorZFiltration_le_iff {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    {m : ℤ} {P : Submodule K (V₁ ⊗[K] V₂)} :
    cauchyTensorZFiltration F₁ F₂ m ≤ P ↔
      ∀ i : ℤ, ∀ x ∈ F₁ i, ∀ y ∈ F₂ (m - i), x ⊗ₜ[K] y ∈ P := by
  simp only [cauchyTensorZFiltration_apply, iSup_le_iff, TensorProduct.range_map,
    Submodule.range_subtype, Submodule.map₂_le, TensorProduct.mk_apply]

/-- Pure tensors $x \otimes y$ with $x \in F_1(i)$ and $y \in F_2(m - i)$ lie in
`cauchyTensorZFiltration F₁ F₂ m`. -/
theorem tmul_mem_cauchyTensorZFiltration {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    {i m : ℤ} {x : V₁} {y : V₂} (hx : x ∈ F₁ i) (hy : y ∈ F₂ (m - i)) :
    x ⊗ₜ[K] y ∈ cauchyTensorZFiltration F₁ F₂ m :=
  cauchyTensorZFiltration_le_iff.mp le_rfl i x hx y hy

end CauchyTensor

/-! ### 4. Adapted weighted bases and Hodge endpoints -/

section AdaptedBasisSemiring
variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- A $K$-basis $b$ of $V$ indexed by $I$ together with a weight function $w : I \to \mathbb{Z}$ is
**adapted** to $F : \mathbb{Z} \to \mathrm{Submodule}\,K\,V$ if every filtration step $F(i)$ is
spanned by the basis vectors of weight at least $i$. -/
def IsAdaptedZBasis (F : ℤ → Submodule K V) {I : Type*} (b : Module.Basis I K V) (w : I → ℤ) :
    Prop :=
  ∀ i : ℤ, F i = Submodule.span K (b '' {s : I | i ≤ w s})

/-- Unfolded definition of `Submodule.IsAdaptedZBasis`. -/
theorem isAdaptedZBasis_def (F : ℤ → Submodule K V) {I : Type*} (b : Module.Basis I K V)
    (w : I → ℤ) :
    IsAdaptedZBasis F b w = ∀ i : ℤ, F i = Submodule.span K (b '' {s : I | i ≤ w s}) := rfl

/-- Equivalence characterization of `Submodule.IsAdaptedZBasis`. -/
@[simp, grind =]
theorem isAdaptedZBasis_iff {F : ℤ → Submodule K V} {I : Type*} {b : Module.Basis I K V}
    {w : I → ℤ} :
    IsAdaptedZBasis F b w ↔ ∀ i : ℤ, F i = Submodule.span K (b '' {s : I | i ≤ w s}) := Iff.rfl

/-- Coordinate characterization of `IsAdaptedZBasis`: a basis $b$ with weights $w$ is adapted to $F$
if and only if membership $x \in F(i)$ is equivalent to the vanishing of all coordinates
`b.repr x s` of weight $w(s) < i$. -/
theorem isAdaptedZBasis_iff_repr {F : ℤ → Submodule K V} {I : Type*}
    (b : Module.Basis I K V) (w : I → ℤ) :
    IsAdaptedZBasis F b w ↔ ∀ i x, x ∈ F i ↔ ∀ s, w s < i → b.repr x s = 0 := by
  simp only [IsAdaptedZBasis, Submodule.ext_iff, b.mem_span_image, Finsupp.support_subset_iff,
    Set.mem_ofPred_eq, not_le]

/-- Any $\mathbb{Z}$-filtration admitting an adapted $K$-basis is automatically exhaustive,
separated, and decreasing (over any semiring, without finiteness hypotheses). -/
theorem IsAdaptedZBasis.isExhaustiveSeparatedDecreasing {F : ℤ → Submodule K V} {I : Type*}
    {b : Module.Basis I K V} {w : I → ℤ} (h : IsAdaptedZBasis F b w) :
    IsExhaustiveSeparatedDecreasing F := by
  refine ⟨fun i j hij ↦ ?_, ?_, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · rw [h i, h j]
    exact Submodule.span_mono (Set.image_mono fun s hs ↦ hij.trans hs)
  · rw [Submodule.eq_top_iff_forall_basis_mem (b := b)]
    exact fun s ↦ Submodule.mem_iSup_of_mem (w s)
      (h (w s) ▸ Submodule.subset_span (Set.mem_image_of_mem b (le_refl (w s))))
  · rw [Submodule.mem_bot]
    refine b.ext_elem fun s ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    exact ((isAdaptedZBasis_iff_repr b w).mp h (w s + 1) x).mp
      ((Submodule.mem_iInf _).mp hx (w s + 1)) s (by omega)

end AdaptedBasisSemiring

section AdaptedBasisTensor

variable {K V₁ V₂ I₁ I₂ : Type*} [CommSemiring K]
  [AddCommMonoid V₁] [Module K V₁]
  [AddCommMonoid V₂] [Module K V₂]

/-- If $(b_1, w_1)$ is adapted to $F_1$ and $(b_2, w_2)$ is adapted to $F_2$, then the tensor basis
$b_1 \otimes b_2$ with summed weights $(s, t) \mapsto w_1(s) + w_2(t)$ is adapted to
`cauchyTensorZFiltration F₁ F₂`. -/
theorem IsAdaptedZBasis.cauchyTensor {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    {b₁ : Module.Basis I₁ K V₁} {w₁ : I₁ → ℤ} {b₂ : Module.Basis I₂ K V₂} {w₂ : I₂ → ℤ}
    (h₁ : IsAdaptedZBasis F₁ b₁ w₁) (h₂ : IsAdaptedZBasis F₂ b₂ w₂) :
    IsAdaptedZBasis (cauchyTensorZFiltration F₁ F₂) (b₁.tensorProduct b₂)
      (fun p : I₁ × I₂ ↦ w₁ p.1 + w₂ p.2) := by
  intro m
  apply le_antisymm
  · refine cauchyTensorZFiltration_le_iff.mpr fun i x hx y hy ↦ ?_
    have hsub : Submodule.map₂ (TensorProduct.mk K V₁ V₂) (F₁ i) (F₂ (m - i)) ≤
        Submodule.span K ((b₁.tensorProduct b₂) '' {p : I₁ × I₂ | m ≤ w₁ p.1 + w₂ p.2}) := by
      rw [h₁ i, h₂ (m - i), Submodule.map₂_span_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(s, t), by simp only [Set.mem_ofPred_eq] at hs ht ⊢; omega,
        by simp [Module.Basis.tensorProduct_apply]⟩
    exact hsub (Submodule.apply_mem_map₂ (TensorProduct.mk K V₁ V₂) hx hy)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨s, t⟩, hst, rfl⟩
    simp only [Set.mem_ofPred_eq] at hst
    have hs : b₁ s ∈ F₁ (w₁ s) :=
      h₁ (w₁ s) ▸ Submodule.subset_span (Set.mem_image_of_mem b₁ (le_refl (w₁ s)))
    have htw : m - w₁ s ≤ w₂ t := by omega
    have ht : b₂ t ∈ F₂ (m - w₁ s) :=
      h₂ (m - w₁ s) ▸ Submodule.subset_span (Set.mem_image_of_mem b₂ htw)
    rw [Module.Basis.tensorProduct_apply]
    exact tmul_mem_cauchyTensorZFiltration hs ht

end AdaptedBasisTensor

section AdaptedBasisWitnesses
/-- Non-vacuity witness: on the $2$-dimensional $\mathbb{Q}$-vector space $\mathrm{Fin}\,2 \to
\mathbb{Q}$, the standard basis with weights $(0, 1)$ is adapted to its span filtration. -/
theorem exists_isAdaptedZBasis_fin_two_rat :
    ∃ (F : ℤ → Submodule ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
      (w : Fin 2 → ℤ), IsAdaptedZBasis F b w := by
  let b := Pi.basisFun ℚ (Fin 2)
  let w : Fin 2 → ℤ := ![0, 1]
  exact ⟨fun i ↦ Submodule.span ℚ (b '' {s : Fin 2 | i ≤ w s}), b, w, fun _ ↦ rfl⟩

/-- Non-tautology witness: on $\mathrm{Fin}\,2 \to \mathbb{Q}$, the constant $\top$ filtration
admits no adapted basis. -/
theorem exists_not_isAdaptedZBasis_fin_two_rat :
    ∃ (F : ℤ → Submodule ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
      (w : Fin 2 → ℤ), ¬ IsAdaptedZBasis F b w := by
  refine ⟨fun _ ↦ ⊤, Pi.basisFun ℚ (Fin 2), ![0, 1], fun h ↦ ?_⟩
  have hbot := h.isExhaustiveSeparatedDecreasing.iInf_eq_bot
  rw [iInf_const] at hbot
  exact (top_ne_bot (α := Submodule ℚ (Fin 2 → ℚ))) hbot

end AdaptedBasisWitnesses

section HodgeEndpointRing

variable {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The **Hodge endpoint** $t_H(F) = \sum_{i \in \mathbb{Z}} i \cdot \dim_K \mathrm{gr}^i_F V \in
\mathbb{Z}$ of a $\mathbb{Z}$-indexed submodule family $F$, defined via `finsum` (hence equal to $0$
if the support $\{i \mid i \cdot \mathrm{zGradedDim}\,F\,i \ne 0\}$ is infinite). -/
noncomputable def hodgeEndpoint (F : ℤ → Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * (zGradedDim F i : ℤ)

/-- Unfolded definition of `Submodule.hodgeEndpoint`. -/
theorem hodgeEndpoint_def (F : ℤ → Submodule K V) :
    hodgeEndpoint F = ∑ᶠ i : ℤ, i * (zGradedDim F i : ℤ) := rfl

/-- Pushing forward a $\mathbb{Z}$-filtration along a $K$-linear equivalence preserves each
associated graded piece up to $K$-linear equivalence. -/
def zGradedPiecePushforwardEquiv (e : V ≃ₗ[K] W) (F : ℤ → Submodule K V) (i : ℤ) :
    zGradedPiece F i ≃ₗ[K] zGradedPiece (pushforwardZFiltration e.toLinearMap F) i :=
  Submodule.Quotient.equiv
    ((F (i + 1)).comap (F i).subtype)
    (((pushforwardZFiltration e.toLinearMap F) (i + 1)).comap
      ((pushforwardZFiltration e.toLinearMap F) i).subtype)
    (e.submoduleMap (F i))
    (by
      ext ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := hw
      simp only [pushforwardZFiltration_apply]
      exact ⟨fun ⟨⟨v', _⟩, hv'1, hEq⟩ ↦
          ⟨v, (e.injective (congr_arg Subtype.val hEq)) ▸ hv'1, rfl⟩,
        fun ⟨v', hv'1, hEq⟩ ↦ ⟨⟨v, hv⟩, (e.injective hEq) ▸ hv'1, rfl⟩⟩)

/-- Pushing forward a $\mathbb{Z}$-filtration along a linear equivalence preserves `zGradedDim`. -/
@[simp]
theorem zGradedDim_pushforward_linearEquiv (e : V ≃ₗ[K] W) (F : ℤ → Submodule K V) (i : ℤ) :
    zGradedDim (pushforwardZFiltration e.toLinearMap F) i = zGradedDim F i :=
  (zGradedPiecePushforwardEquiv e F i).symm.finrank_eq

/-- Pulling back a $\mathbb{Z}$-filtration along a linear equivalence preserves `zGradedDim`. -/
@[simp]
theorem zGradedDim_pullback_linearEquiv (e : W ≃ₗ[K] V) (F : ℤ → Submodule K V) (i : ℤ) :
    zGradedDim (pullbackZFiltration e.toLinearMap F) i = zGradedDim F i := by
  have hEq : pullbackZFiltration e.toLinearMap F = pushforwardZFiltration e.symm.toLinearMap F :=
    funext fun j ↦ Submodule.comap_equiv_eq_map_symm e (F j)
  rw [hEq, zGradedDim_pushforward_linearEquiv]

/-- Pushing forward a $\mathbb{Z}$-filtration along a $K$-linear equivalence preserves
`hodgeEndpoint`. -/
@[simp]
theorem hodgeEndpoint_pushforward_linearEquiv (e : V ≃ₗ[K] W) (F : ℤ → Submodule K V) :
    hodgeEndpoint (pushforwardZFiltration e.toLinearMap F) = hodgeEndpoint F := by
  simp only [hodgeEndpoint_def, zGradedDim_pushforward_linearEquiv]

/-- Pulling back a $\mathbb{Z}$-filtration along a $K$-linear equivalence preserves
`hodgeEndpoint`. -/
@[simp]
theorem hodgeEndpoint_pullback_linearEquiv (e : W ≃ₗ[K] V) (F : ℤ → Submodule K V) :
    hodgeEndpoint (pullbackZFiltration e.toLinearMap F) = hodgeEndpoint F := by
  simp only [hodgeEndpoint_def, zGradedDim_pullback_linearEquiv]

end HodgeEndpointRing

section StepHodgeEndpoint

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional $K$-vector space $V$, the step filtration concentrated in degree $k$
has Hodge endpoint $k \cdot \dim_K V$. -/
@[simp]
theorem hodgeEndpoint_stepZFiltration (k : ℤ) :
    hodgeEndpoint (stepZFiltration K V k) = k * (Module.finrank K V : ℤ) := by
  rw [hodgeEndpoint_def]
  have hanti := (isExhaustiveSeparatedDecreasing_stepZFiltration (K := K) (V := V) k).antitone
  have hne : ∀ i : ℤ, i ≠ k → zGradedDim (stepZFiltration K V k) i = 0 := fun i hik ↦ by
    rw [zGradedDim_eq_sub (hanti (by omega))]
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rw [stepZFiltration_of_le (le_of_lt hlt), stepZFiltration_of_le (by omega), tsub_self]
    · exact absurd rfl hik
    · rw [stepZFiltration_of_gt hgt, stepZFiltration_of_gt (by omega), tsub_self]
  have hk : zGradedDim (stepZFiltration K V k) k = Module.finrank K V := by
    rw [zGradedDim_eq_sub (hanti (by omega)), stepZFiltration_of_le le_rfl,
      stepZFiltration_of_gt (by omega), finrank_top, finrank_bot, tsub_zero]
  rw [finsum_eq_single _ k (fun i hik ↦ by rw [hne i hik, Nat.cast_zero, mul_zero]), hk]

end StepHodgeEndpoint

/-! ### 5. Finite stabilization and summation by parts -/

section StabilizationAndSummationByParts

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma sum_parts_tele (a : ℤ) (f : ℕ → ℤ) (L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), (a + (m : ℤ)) * (f m - f (m + 1)) =
      a * f 0 - (a + (L : ℤ)) * f (L + 1) + ∑ m ∈ Finset.range L, f (m + 1) := by
  induction L with
  | zero => rw [Finset.sum_range_one, Finset.sum_range_zero]; ring
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

/-- **Finite stabilization of exhaustive separated decreasing filtrations**: on a finite-dimensional
$K$-vector space $V$, any exhaustive separated decreasing filtration $F$ stabilizes to $\top$ below
$-N$ and to $\bot$ from $N + 1$ onward for some integer $N \ge 1$. -/
theorem IsExhaustiveSeparatedDecreasing.exists_stabilization {F : ℤ → Submodule K V}
    (hF : IsExhaustiveSeparatedDecreasing F) :
    ∃ N : ℤ, 1 ≤ N ∧ (∀ i ≤ -N, F i = ⊤) ∧ (∀ i ≥ N + 1, F i = ⊥) := by
  have hex : ∃ j₀ : ℤ, F j₀ = ⊤ := by
    let b := Module.finBasis K V
    have hdir : Directed (· ≤ ·) F :=
      fun i j ↦ ⟨min i j, hF.antitone (min_le_left i j), hF.antitone (min_le_right i j)⟩
    have hmem : ∀ s : Fin (Module.finrank K V), ∃ i : ℤ, b s ∈ F i := fun s ↦
      (Submodule.mem_iSup_of_directed F hdir).mp (by rw [hF.iSup_eq_top]; trivial)
    choose idx hidx using hmem
    let stepIdx : Fin (Module.finrank K V + 1) → ℤ :=
      fun n ↦ if h : n.1 < Module.finrank K V then idx ⟨n.1, h⟩ else 0
    let j₀ : ℤ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ stepIdx
    refine ⟨j₀, Submodule.eq_top_iff_forall_basis_mem (b := b).mpr fun s ↦ ?_⟩
    have hm : (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : Fin (Module.finrank K V + 1)) ∈ Finset.univ :=
      Finset.mem_univ _
    exact hF.antitone (by simpa [stepIdx, s.2, j₀] using Finset.inf'_le stepIdx hm) (hidx s)
  have hsep : ∃ j₁ : ℤ, F j₁ = ⊥ := by
    suffices ∀ d : ℕ, ∀ m : ℤ, Module.finrank K (F m) ≤ d → ∃ j₁ : ℤ, m ≤ j₁ ∧ F j₁ = ⊥ by
      obtain ⟨j₁, _, hj₁⟩ := this (Module.finrank K (F 0)) 0 le_rfl
      exact ⟨j₁, hj₁⟩
    intro d
    induction d with
    | zero =>
      exact fun m hm ↦ ⟨m, le_rfl, Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm)⟩
    | succ d ih =>
      intro m hm
      by_cases hconst : ∀ k ≥ m, F k = F m
      · refine ⟨m, le_rfl, ?_⟩
        rw [← hF.iInf_eq_bot]
        refine le_antisymm (le_iInf fun k ↦ ?_) (iInf_le F m)
        rcases le_or_gt m k with hmk | hmk
        · rw [hconst k hmk]
        · exact hF.antitone (le_of_lt hmk)
      · push Not at hconst
        obtain ⟨k, hmk, hne⟩ := hconst
        have hfr : Module.finrank K (F k) < Module.finrank K (F m) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hF.antitone hmk) hne)
        obtain ⟨j₁, hkj, hj₁⟩ := ih k (by omega)
        exact ⟨j₁, hmk.trans hkj, hj₁⟩
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨j₁, hj₁⟩ := hsep
  refine ⟨max 1 (max (-j₀) j₁), le_max_left _ _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hbound : -j₀ ≤ max 1 (max (-j₀) j₁) := (le_max_left _ _).trans (le_max_right _ _)
    exact top_unique (hj₀ ▸ hF.antitone (by omega))
  · have hbound : j₁ ≤ max 1 (max (-j₀) j₁) := (le_max_right _ _).trans (le_max_right _ _)
    exact bot_unique (hj₁ ▸ hF.antitone (by omega))

/-- **Summation by parts for Hodge endpoints** (`ℕ`-bound form): if $F$ is antitone on a
finite-dimensional $K$-vector space $V$ with $F(i) = \top$ for $i \le -N$ and $F(i) = \bot$ for
$i \ge N + 1$ ($N : \mathbb{N}$), then
$t_H(F) = -N \dim_K V + \sum_{m \in \mathrm{range}(2N)} \dim_K F(-N + m + 1)$. -/
theorem hodgeEndpoint_eq_neg_mul_finrank_add_sum_range {F : ℤ → Submodule K V} (hF : Antitone F)
    (N : ℕ) (htop : ∀ i ≤ -(N : ℤ), F i = ⊤) (hbot : ∀ i ≥ (N : ℤ) + 1, F i = ⊥) :
    hodgeEndpoint F =
      -(N : ℤ) * (Module.finrank K V : ℤ) +
        ∑ m ∈ Finset.range (2 * N), (Module.finrank K (F (-(N : ℤ) + (m : ℤ) + 1)) : ℤ) := by
  rw [hodgeEndpoint_def]
  let g : ℤ → ℤ := fun i ↦ i * (zGradedDim F i : ℤ)
  have hd : ∀ i : ℤ,
      (zGradedDim F i : ℤ) = (Module.finrank K (F i) : ℤ) - (Module.finrank K (F (i + 1)) : ℤ) := by
    intro i
    have hadd := finrank_succ_add_zGradedDim (hF (show i ≤ i + 1 by omega))
    omega
  have hsupp : Function.support g ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
    intro i hi
    simp only [Function.mem_support, g, hd] at hi
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    rcases not_and_or.mp hnot with h1 | h2 <;> push Not at *
    · rw [htop i (by omega), htop (i + 1) (by omega), sub_self, mul_zero] at hi; exact hi rfl
    · rw [hbot i (by omega), hbot (i + 1) (by omega), sub_self, mul_zero] at hi; exact hi rfl
  rw [finsum_eq_sum_of_support_subset g hsupp]
  have hbij : ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g i =
      ∑ m ∈ Finset.range (2 * N + 1), g (-(N : ℤ) + (m : ℤ)) := by
    refine Finset.sum_bij (fun i _ ↦ (i + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨-(N : ℤ) + (m : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega
  rw [hbij]
  let f : ℕ → ℤ := fun m ↦ (Module.finrank K (F (-(N : ℤ) + (m : ℤ))) : ℤ)
  have hterm : ∀ m : ℕ, g (-(N : ℤ) + (m : ℤ)) =
      (-(N : ℤ) + (m : ℤ)) * (f m - f (m + 1)) := by
    intro m; dsimp only [g, f]
    rw [hd, show -(N : ℤ) + (m : ℤ) + 1 = -(N : ℤ) + ((m + 1 : ℕ) : ℤ) by omega]
  simp_rw [hterm]
  rw [sum_parts_tele (-(N : ℤ)) f (2 * N)]
  have hf0 : f 0 = (Module.finrank K V : ℤ) := by
    dsimp only [f]; rw [Nat.cast_zero, add_zero, htop (-(N : ℤ)) le_rfl, finrank_top]
  have hfend : f (2 * N + 1) = 0 := by
    dsimp only [f]; rw [hbot _ (by omega), finrank_bot, Nat.cast_zero]
  rw [hf0, hfend, mul_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [f]
  rw [show -(N : ℤ) + ((m + 1 : ℕ) : ℤ) = -(N : ℤ) + (m : ℤ) + 1 by omega]

/-- **Summation by parts for Hodge endpoints** (`ℤ`-bound form): for any integer $N \ge 0$ and
antitone filtration $F$ on a finite-dimensional $K$-vector space $V$ satisfying $F(i) = \top$ for
$i \le -N$ and $F(i) = \bot$ for $i \ge N + 1$,
$t_H(F) = -N \dim_K V + \sum_{m \in [0, 2N)} \dim_K F(-N + m + 1)$. -/
theorem hodgeEndpoint_eq_neg_mul_finrank_add_sum_Ico {F : ℤ → Submodule K V} (hF : Antitone F)
    (N : ℤ) (hN : 0 ≤ N) (htop : ∀ i ≤ -N, F i = ⊤) (hbot : ∀ i ≥ N + 1, F i = ⊥) :
    hodgeEndpoint F =
      -N * (Module.finrank K V : ℤ) +
        ∑ m ∈ Finset.Ico (0 : ℤ) (2 * N), (Module.finrank K (F (-N + m + 1)) : ℤ) := by
  lift N to ℕ using hN
  rw [hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF N htop hbot]
  congr 1
  refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
  · intro m₁ _ m₂ _ h; exact Int.ofNat.inj h
  · intro m hm; rw [Finset.mem_Ico] at hm
    exact ⟨m.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hm.1⟩
  · intro _ _; rfl

end StabilizationAndSummationByParts

/-! ### 6. Short exact sequence subadditivity and strict additivity -/

section ShortExactSequences

private lemma finrank_ses_step {K W₁ W W₂ : Type*} [DivisionRing K]
    [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup W₂] [Module K W₂]
    {ι : W₁ →ₗ[K] W} {π : W →ₗ[K] W₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    {P₁ : Submodule K W₁} {P : Submodule K W} (hcomap : P.comap ι = P₁) :
    Module.finrank K W = Module.finrank K W₁ + Module.finrank K W₂ ∧
      Module.finrank K P = Module.finrank K P₁ + Module.finrank K (P.map π) := by
  have hW : Module.finrank K W = Module.finrank K W₁ + Module.finrank K W₂ := by
    have hrn := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hex.linearMap_ker_eq,
      LinearMap.finrank_range_of_inj hι, add_comm] at hrn
    exact hrn.symm
  have hP : Module.finrank K P = Module.finrank K P₁ + Module.finrank K (P.map π) := by
    let f : P →ₗ[K] W₂ := π.comp P.subtype
    have hrn := f.finrank_range_add_finrank_ker
    have hrange : LinearMap.range f = P.map π := by simp [f, LinearMap.range_comp]
    let g : P₁ →ₗ[K] P := (ι.comp P₁.subtype).codRestrict P fun ⟨x, hx⟩ ↦
      Submodule.mem_comap.mp (hcomap ▸ hx)
    have hginj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (hι (congr_arg Subtype.val hxy))
    have hgrange : LinearMap.range g = LinearMap.ker f := by
      ext ⟨w, hw⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker, f, LinearMap.comp_apply,
        Submodule.coe_subtype, hex w, Set.mem_range]
      exact ⟨fun ⟨⟨x, _⟩, hgx⟩ ↦ ⟨x, congr_arg Subtype.val hgx⟩,
        fun ⟨x, hx⟩ ↦ ⟨⟨x, hcomap ▸ Submodule.mem_comap.mpr (hx.symm ▸ hw)⟩, Subtype.ext hx⟩⟩
    rw [hrange, ← hgrange, LinearMap.finrank_range_of_inj hginj, add_comm] at hrn
    exact hrn.symm
  exact ⟨hW, hP⟩

variable {K W₁ W W₂ : Type*} [DivisionRing K]
  [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]

private lemma hodgeEndpoint_sub_add_of_exact {ι : W₁ →ₗ[K] W} {π : W →ₗ[K] W₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    {F₁ : ℤ → Submodule K W₁} {F : ℤ → Submodule K W} {F₂ : ℤ → Submodule K W₂}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁)
    (hF : IsExhaustiveSeparatedDecreasing F)
    (hF₂ : IsExhaustiveSeparatedDecreasing F₂)
    (hcomap : ∀ i : ℤ, (F i).comap ι = F₁ i) :
    ∃ N : ℕ,
      hodgeEndpoint F - (hodgeEndpoint F₁ + hodgeEndpoint F₂) =
        ∑ m ∈ Finset.range (2 * N),
          ((Module.finrank K ((F (-(N : ℤ) + (m : ℤ) + 1)).map π) : ℤ) -
            (Module.finrank K (F₂ (-(N : ℤ) + (m : ℤ) + 1)) : ℤ)) := by
  obtain ⟨N₁, hN₁_pos, htop₁, hbot₁⟩ := hF₁.exists_stabilization
  obtain ⟨N₀, hN₀_pos, htop₀, hbot₀⟩ := hF.exists_stabilization
  obtain ⟨N₂, hN₂_pos, htop₂, hbot₂⟩ := hF₂.exists_stabilization
  let Mz : ℤ := max N₀ (max N₁ N₂)
  let M : ℕ := Mz.toNat
  have hM : (M : ℤ) = Mz := Int.toNat_of_nonneg (by dsimp only [Mz]; omega)
  refine ⟨M, ?_⟩
  have h0M : N₀ ≤ (M : ℤ) := hM ▸ le_max_left _ _
  have h1M : N₁ ≤ (M : ℤ) := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h2M : N₂ ≤ (M : ℤ) := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hF_eq := hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF.antitone M
    (fun i hi ↦ htop₀ i (by omega)) (fun i hi ↦ hbot₀ i (by omega))
  have hF₁_eq := hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₁.antitone M
    (fun i hi ↦ htop₁ i (by omega)) (fun i hi ↦ hbot₁ i (by omega))
  have hF₂_eq := hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₂.antitone M
    (fun i hi ↦ htop₂ i (by omega)) (fun i hi ↦ hbot₂ i (by omega))
  have hW : Module.finrank K W = Module.finrank K W₁ + Module.finrank K W₂ :=
    (finrank_ses_step hι hπ hex (hcomap 0)).1
  have hstep : ∀ m : ℕ,
      (Module.finrank K (F (-(M : ℤ) + (m : ℤ) + 1)) : ℤ) =
        (Module.finrank K (F₁ (-(M : ℤ) + (m : ℤ) + 1)) : ℤ) +
          (Module.finrank K ((F (-(M : ℤ) + (m : ℤ) + 1)).map π) : ℤ) := fun m ↦ by
    exact_mod_cast (finrank_ses_step hι hπ hex (hcomap (-(M : ℤ) + (m : ℤ) + 1))).2
  rw [hF_eq, hF₁_eq, hF₂_eq, hW, Nat.cast_add]
  simp_rw [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Subadditivity of Hodge endpoints on short exact sequences**: if
$0 \to W_1 \xrightarrow{\iota} W \xrightarrow{\pi} W_2 \to 0$ is a short exact sequence of
finite-dimensional $K$-vector spaces with exhaustive separated decreasing filtrations satisfying
$\iota^{-1}(F(i)) = F_1(i)$ and $\pi(F(i)) \le F_2(i)$ for all $i \in \mathbb{Z}$, then
$t_H(F) \le t_H(F_1) + t_H(F_2)$. -/
theorem hodgeEndpoint_le_add_of_exact {ι : W₁ →ₗ[K] W} {π : W →ₗ[K] W₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    {F₁ : ℤ → Submodule K W₁} {F : ℤ → Submodule K W} {F₂ : ℤ → Submodule K W₂}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁)
    (hF : IsExhaustiveSeparatedDecreasing F)
    (hF₂ : IsExhaustiveSeparatedDecreasing F₂)
    (hcomap : ∀ i : ℤ, (F i).comap ι = F₁ i)
    (hmap : ∀ i : ℤ, (F i).map π ≤ F₂ i) :
    hodgeEndpoint F ≤ hodgeEndpoint F₁ + hodgeEndpoint F₂ := by
  obtain ⟨N, hdiff⟩ := hodgeEndpoint_sub_add_of_exact hι hπ hex hF₁ hF hF₂ hcomap
  suffices hle : hodgeEndpoint F - (hodgeEndpoint F₁ + hodgeEndpoint F₂) ≤ 0 by omega
  rw [hdiff]
  refine Finset.sum_nonpos fun m _ ↦ ?_
  have hmono := Submodule.finrank_mono (hmap (-(N : ℤ) + (m : ℤ) + 1))
  omega

/-- **Strict additivity of Hodge endpoints on strict short exact sequences**: if
$0 \to W_1 \xrightarrow{\iota} W \xrightarrow{\pi} W_2 \to 0$ is a short exact sequence of
finite-dimensional $K$-vector spaces with exhaustive separated decreasing filtrations satisfying
$\iota^{-1}(F(i)) = F_1(i)$ and $\pi(F(i)) = F_2(i)$ for all $i \in \mathbb{Z}$, then
$t_H(F) = t_H(F_1) + t_H(F_2)$. -/
theorem hodgeEndpoint_eq_add_of_strict_exact {ι : W₁ →ₗ[K] W} {π : W →ₗ[K] W₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    {F₁ : ℤ → Submodule K W₁} {F : ℤ → Submodule K W} {F₂ : ℤ → Submodule K W₂}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁)
    (hF : IsExhaustiveSeparatedDecreasing F)
    (hF₂ : IsExhaustiveSeparatedDecreasing F₂)
    (hcomap : ∀ i : ℤ, (F i).comap ι = F₁ i)
    (hmap : ∀ i : ℤ, (F i).map π = F₂ i) :
    hodgeEndpoint F = hodgeEndpoint F₁ + hodgeEndpoint F₂ := by
  obtain ⟨N, hdiff⟩ := hodgeEndpoint_sub_add_of_exact hι hπ hex hF₁ hF hF₂ hcomap
  have hzero : hodgeEndpoint F - (hodgeEndpoint F₁ + hodgeEndpoint F₂) = 0 := by
    rw [hdiff]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [hmap (-(N : ℤ) + (m : ℤ) + 1), sub_self]
  omega

end ShortExactSequences

/-! ### 7. Adapted bases and tensor-product Hodge endpoint -/

section AdaptedBasisEndpoint
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Existence of adapted weighted bases**: every exhaustive separated decreasing filtration $F$
on a finite-dimensional vector space $V$ over a division ring $K$ admits an adapted $K$-basis
indexed by `Fin (Module.finrank K V)`. -/
theorem IsExhaustiveSeparatedDecreasing.exists_isAdaptedZBasis [FiniteDimensional K V]
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (w : Fin (Module.finrank K V) → ℤ),
      IsAdaptedZBasis F b w := by
  obtain ⟨N₀, hN₀_pos, htop, hbot⟩ := hF.exists_stabilization
  lift N₀ to ℕ using (by omega)
  let G : ℕ → Submodule K V := fun k ↦ F (-(N₀ : ℤ) + (k : ℤ))
  have hG : Antitone G := fun a b hab ↦ hF.antitone (by omega)
  have hG0 : G 0 = ⊤ := by simpa [G] using htop (-(N₀ : ℤ)) le_rfl
  have hGN : G (2 * N₀ + 1) = ⊥ := by
    dsimp only [G]
    rw [show -(N₀ : ℤ) + ((2 * N₀ + 1 : ℕ) : ℤ) = (N₀ : ℤ) + 1 by omega]
    exact hbot ((N₀ : ℤ) + 1) le_rfl
  obtain ⟨b, w₀, hw₀, hmem⟩ :=
    TauCeti.exists_basis_weight_of_antitone G hG hG0 (2 * N₀ + 1) hGN
  refine ⟨b, fun s ↦ -(N₀ : ℤ) + (w₀ s : ℤ) - 1, ?_⟩
  rw [isAdaptedZBasis_iff_repr]
  intro i x
  rcases lt_or_ge i (-(N₀ : ℤ)) with hi | hi
  · rw [htop i (le_of_lt hi)]
    exact ⟨fun _ s hs ↦ absurd (hw₀ s).1 (by omega), fun _ ↦ trivial⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(N₀ : ℤ) + (k : ℤ) := ⟨(i + (N₀ : ℤ)).toNat, by omega⟩
    change x ∈ G k ↔ _
    rw [hmem k x]
    exact forall_congr' fun s ↦ by
      rw [show (w₀ s ≤ k) = (-(N₀ : ℤ) + (w₀ s : ℤ) - 1 < -(N₀ : ℤ) + (k : ℤ)) from
        propext (by omega)]

/-- If $(b, w)$ is a finite basis adapted to $F$, then the $K$-dimension of each step $F(j)$ equals
the cardinality of $\{s : I \mid j \le w(s)\}$. -/
theorem IsAdaptedZBasis.finrank_eq_card {F : ℤ → Submodule K V} {I : Type*} [Finite I]
    {b : Module.Basis I K V} {w : I → ℤ} (h : IsAdaptedZBasis F b w) (j : ℤ) :
    Module.finrank K (F j) = Nat.card {s : I // j ≤ w s} := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hli : LinearIndependent K (fun s : {s : I // j ≤ w s} ↦ b s.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : b '' {s : I | j ≤ w s} = Set.range (fun s : {s : I // j ≤ w s} ↦ b s.1) := by
    ext x; simp
  rw [h j, himg, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- **Weight-sum formula for the Hodge endpoint**: for any finite $K$-basis $(b, w)$ adapted to
$F$, the Hodge endpoint $t_H(F)$ equals the sum $\sum_{s : I} w(s)$ of the basis weights. -/
theorem IsAdaptedZBasis.hodgeEndpoint_eq_sum {F : ℤ → Submodule K V} {I : Type*} [Fintype I]
    {b : Module.Basis I K V} {w : I → ℤ} (h : IsAdaptedZBasis F b w) :
    hodgeEndpoint F = ∑ s : I, w s := by
  classical
  have hFD : FiniteDimensional K V := Module.Finite.of_basis b
  let N : ℕ := (Finset.univ.sup fun s : I ↦ (w s).natAbs) + 1
  have hbound : ∀ s : I, (w s).natAbs ≤ Finset.univ.sup (fun t : I ↦ (w t).natAbs) :=
    fun s ↦ Finset.le_sup (f := fun t : I ↦ (w t).natAbs) (Finset.mem_univ s)
  have htop : ∀ i ≤ -(N : ℤ), F i = ⊤ := fun i hi ↦ by
    rw [Submodule.eq_top_iff_forall_basis_mem (b := b)]
    intro s
    have hws : i ≤ w s := by have := hbound s; dsimp only [N] at hi; omega
    rw [h i]
    exact Submodule.subset_span (Set.mem_image_of_mem b hws)
  have hbot : ∀ i ≥ (N : ℤ) + 1, F i = ⊥ := fun i hi ↦ by
    rw [h i, Submodule.span_eq_bot]
    rintro _ ⟨s, hs, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs
    have := hbound s; dsimp only [N] at hi; omega
  rw [hodgeEndpoint_eq_neg_mul_finrank_add_sum_range h.isExhaustiveSeparatedDecreasing.antitone
    N htop hbot]
  have hfinrankV : Module.finrank K V = Fintype.card I := Module.finrank_eq_card_basis b
  have hfinrankF : ∀ j : ℤ, (Module.finrank K (F j) : ℤ) =
      ∑ s : I, (if j ≤ w s then (1 : ℤ) else 0) := fun j ↦ by
    rw [h.finrank_eq_card j, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  simp_rw [hfinrankF]
  rw [Finset.sum_comm]
  have hinner : ∀ s : I,
      ∑ m ∈ Finset.range (2 * N), (if -(N : ℤ) + (m : ℤ) + 1 ≤ w s then (1 : ℤ) else 0) =
        w s + (N : ℤ) := fun s ↦ by
    have hbs := hbound s
    let k : ℕ := (w s + (N : ℤ)).toNat
    have hiff : ∀ m ∈ Finset.range (2 * N),
        (-(N : ℤ) + (m : ℤ) + 1 ≤ w s ↔ m < k) := fun m _ ↦ by dsimp only [k, N]; omega
    calc
      ∑ m ∈ Finset.range (2 * N), (if -(N : ℤ) + (m : ℤ) + 1 ≤ w s then (1 : ℤ) else 0)
        = ∑ m ∈ Finset.range (2 * N), (if m < k then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun m hm ↦ by simp only [hiff m hm]
      _ = ∑ m ∈ (Finset.range (2 * N)).filter (· < k), (1 : ℤ) := by rw [Finset.sum_filter]
      _ = ∑ m ∈ Finset.range k, (1 : ℤ) := by
          congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; dsimp only [k, N]; omega
      _ = (k : ℤ) := by simp
      _ = w s + (N : ℤ) := by dsimp only [k, N]; omega
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hfinrankV]
  simp only [nsmul_eq_mul]
  ring

end AdaptedBasisEndpoint

section TensorHodgeEndpoint
variable {K V₁ V₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]

/-- Over a field $K$, the Cauchy tensor product of two exhaustive separated decreasing filtrations
on finite-dimensional $K$-vector spaces is again an exhaustive separated decreasing filtration. -/
theorem IsExhaustiveSeparatedDecreasing.cauchyTensorZFiltration
    {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁)
    (hF₂ : IsExhaustiveSeparatedDecreasing F₂) :
    IsExhaustiveSeparatedDecreasing (Submodule.cauchyTensorZFiltration F₁ F₂) := by
  obtain ⟨b₁, w₁, hb₁⟩ := hF₁.exists_isAdaptedZBasis
  obtain ⟨b₂, w₂, hb₂⟩ := hF₂.exists_isAdaptedZBasis
  exact (hb₁.cauchyTensor hb₂).isExhaustiveSeparatedDecreasing

/-- **Leibniz tensor-product identity for Hodge endpoints**: over a field $K$, if $F_1$ and $F_2$
are exhaustive separated decreasing filtrations on finite-dimensional $K$-vector spaces $V_1$ and
$V_2$, then
$t_H(F_1 \otimes F_2) = (\dim_K V_2)\,t_H(F_1) + (\dim_K V_1)\,t_H(F_2)$. -/
theorem hodgeEndpoint_cauchyTensorZFiltration
    {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁)
    (hF₂ : IsExhaustiveSeparatedDecreasing F₂) :
    hodgeEndpoint (cauchyTensorZFiltration F₁ F₂) =
      (Module.finrank K V₂ : ℤ) * hodgeEndpoint F₁ +
        (Module.finrank K V₁ : ℤ) * hodgeEndpoint F₂ := by
  obtain ⟨b₁, w₁, hb₁⟩ := hF₁.exists_isAdaptedZBasis
  obtain ⟨b₂, w₂, hb₂⟩ := hF₂.exists_isAdaptedZBasis
  rw [(hb₁.cauchyTensor hb₂).hodgeEndpoint_eq_sum, hb₁.hodgeEndpoint_eq_sum,
    hb₂.hodgeEndpoint_eq_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

end TensorHodgeEndpoint

end Submodule
